-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Scheduler.RunQueueThreadLinks

/-!
# A core's ready queues, read out in order

The kernel never walks a ready queue: it reads one head.  The frozen snapshot
(`Model/FrozenState.lean`) and the test harness do, so this file reads a core's
queues out along the threads' links, domain by domain and highest priority
first, and proves what the reading holds: exactly the queued threads, each
queue's in its queue order.
-/

namespace SeLe4n.Model.SystemState

open SeLe4n.Kernel (RunQueue)
open SeLe4n.Kernel.RunQueue
open SeLe4n.Kernel.LinkedQueue
open SeLe4n.Kernel.Concurrency (CoreId)

/-- The place of the ready queue of domain `d` and priority `p` in the reading
order: domains ascending, priorities descending. -/
def readyPlace (d p : Nat) : Nat := d * 256 + (255 - p)

/-- Core `c`'s ready queue at place `i`, read from its head along the threads'
links, at most `n` threads. -/
def readyQueueWalk (st : SystemState) (c : CoreId) (n i : Nat) : List SeLe4n.ThreadId :=
  walk (fun t => (st.runLinkOn c t).next) n
    ((st.scheduler.runQueueEndsOnCore c).headOf (i / 256) (255 - i % 256))

set_option compiler.extract_closed false in
/-- Core `c`'s queued threads, queue by queue in reading order.  No queue is
longer than the store has room, which bounds each walk. -/
def runQueueWalk (st : SystemState) (c : CoreId) : List SeLe4n.ThreadId :=
  let n := st.objects.capacity
  (List.range 4096).flatMap (readyQueueWalk st c n)

/-- The store holds no more objects than it has room for. -/
theorem keys_length_le_capacity (s : ObjectStore) : s.keys.length ≤ s.capacity := by
  unfold ObjectStore.keys ObjectStore.entries
  rw [List.length_map]
  refine Nat.le_trans (List.length_filterMap_le _ _) ?_
  rw [List.length_range]
  exact Nat.le_of_eq s.hCap

/-- A key's own class survives a reading that groups a list by key. -/
theorem filter_flatMap_classes {α : Type} (l : List α) (key : α → Nat) (k : Nat) :
    ∀ B : List Nat, B.Nodup →
      (B.flatMap fun b => l.filter (fun x => key x == b)).filter (fun x => key x == k) =
        if k ∈ B then l.filter (fun x => key x == k) else []
  | [], _ => rfl
  | b :: B, hN => by
    obtain ⟨hb, hB⟩ := List.nodup_cons.mp hN
    rw [List.flatMap_cons, List.filter_append, filter_flatMap_classes l key k B hB,
      List.filter_filter]
    by_cases e : k = b
    · subst e
      rw [ite_eq_right hb, ite_eq_left (List.mem_cons_self ..), List.append_nil]
      exact List.filter_congr fun x _ => by simp
    · have h0 : l.filter (fun x => key x == k && key x == b) = [] :=
        List.filter_eq_nil_iff.mpr fun x _ => by
          simp only [Bool.and_eq_true, beq_iff_eq, not_and]
          exact fun e1 e2 => e (e1.symm.trans e2)
      rw [h0, List.nil_append]
      simp only [List.mem_cons, e, false_or]

section Reading

variable {st : SystemState} {c : CoreId}

/-- A queued thread's place in the reading order. -/
noncomputable def placeOf (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId) : Nat :=
  readyPlace (st.runLinkOn c t).dom.val (st.runLinkOn c t).prio.val

/-- The threads of `l` in reading order: grouped by the ready queue each is
linked in, and in `l`'s order within a queue. -/
noncomputable def readingOrder (st : SystemState) (c : CoreId) (l : List SeLe4n.ThreadId) :
    List SeLe4n.ThreadId :=
  (List.range 4096).flatMap fun i => l.filter (fun t => placeOf st c t == i)

/-- Reading order commutes with a filter. -/
theorem readingOrder_filter (st : SystemState) (c : CoreId) (l : List SeLe4n.ThreadId)
    (q : SeLe4n.ThreadId → Bool) :
    (readingOrder st c l).filter q = readingOrder st c (l.filter q) := by
  unfold readingOrder
  rw [List.filter_flatMap]
  congr 1
  funext i
  rw [List.filter_filter, List.filter_filter]
  congr 1
  funext t
  exact Bool.and_comm _ _

theorem placeOf_lt (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId) :
    placeOf st c t < 4096 := by
  have h1 : (st.runLinkOn c t).dom.val < 16 := (st.runLinkOn c t).dom.val_lt
  unfold placeOf readyPlace; omega

theorem placeOf_eq_iff (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId) {d p : Nat}
    (hp : p < 256) :
    placeOf st c t = readyPlace d p ↔ inBucket (st.runLinkOn c) d p t = true := by
  have h1 : (st.runLinkOn c t).prio.val < 256 := (st.runLinkOn c t).prio.val_lt
  unfold placeOf readyPlace inBucket
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h; constructor <;> omega
  · rintro ⟨h2, h3⟩; rw [h2, h3]

/-- Under the link agreement each walk is its queue. -/
theorem readyQueueWalk_eq (h : st.runQueueRefinedOnCore c) {i : Nat} (hi : i < 4096) :
    readyQueueWalk st c st.objects.capacity i =
      (st.scheduler.runQueueOnCore c).toList.filter (fun t => placeOf st c t == i) := by
  have hq := h.bucket (i / 256) (255 - i % 256) (by omega) (by omega)
  have hf : (st.scheduler.runQueueOnCore c).toList.filter
        (inBucket (st.runLinkOn c) (i / 256) (255 - i % 256)) =
      (st.scheduler.runQueueOnCore c).toList.filter (fun t => placeOf st c t == i) := by
    refine List.filter_congr fun t _ => ?_
    have hi' : i = readyPlace (i / 256) (255 - i % 256) := by unfold readyPlace; omega
    rw [Bool.eq_iff_iff, ← placeOf_eq_iff st c t (by omega), ← hi', beq_iff_eq]
  rw [← hf]
  refine hq.walk_eq ?_
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  rw [← List.length_map (f := SeLe4n.ThreadId.toObjId)]
  refine Nat.le_trans ?_ (keys_length_le_capacity st.objects)
  refine length_le_of_nodup_mem ?_ ?_
  · exact List.Pairwise.map _ (fun a b hab e => hab (SeLe4n.ThreadId.toObjId_injective _ _ e))
      (RunQueue.toList_nodup _)
  · intro o ho
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho
    obtain ⟨tcb, hT, -⟩ := h.tcb_of_contains
      (mem_iff_contains.mp ((mem_toList_iff_mem _ t).mp ht))
    exact ObjectStore.mem_keys ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)

/-- The reading, grouped by place. -/
theorem runQueueWalk_eq (h : st.runQueueRefinedOnCore c) :
    st.runQueueWalk c = readingOrder st c (st.scheduler.runQueueOnCore c).toList := by
  unfold runQueueWalk readingOrder
  dsimp only
  rw [List.flatMap_def, List.flatMap_def]
  exact congrArg _ (List.map_congr_left fun i hi => readyQueueWalk_eq h (List.mem_range.mp hi))

/-- **The reading holds exactly the queued threads.** -/
theorem mem_runQueueWalk (h : st.runQueueRefinedOnCore c) (t : SeLe4n.ThreadId) :
    t ∈ st.runQueueWalk c ↔ t ∈ st.scheduler.runQueueOnCore c := by
  rw [runQueueWalk_eq h, readingOrder, List.mem_flatMap, ← mem_toList_iff_mem]
  constructor
  · rintro ⟨i, -, hi⟩; exact (List.mem_filter.mp hi).1
  · exact fun ht => ⟨placeOf st c t, List.mem_range.mpr (placeOf_lt st c t),
      List.mem_filter.mpr ⟨ht, beq_self_eq_true _⟩⟩

/-- **Each queue is read in its queue order.** -/
theorem runQueueWalk_filter_bucket (h : st.runQueueRefinedOnCore c) {d p : Nat} (hd : d < 16)
    (hp : p < 256) :
    (st.runQueueWalk c).filter (inBucket (st.runLinkOn c) d p) =
      (st.scheduler.runQueueOnCore c).toList.filter (inBucket (st.runLinkOn c) d p) := by
  have e : inBucket (st.runLinkOn c) d p = fun t => placeOf st c t == readyPlace d p := by
    funext t; rw [Bool.eq_iff_iff, ← placeOf_eq_iff st c t hp, beq_iff_eq]
  rw [e, runQueueWalk_eq h, readingOrder, filter_flatMap_classes _ _ _ _ List.nodup_range,
    ite_eq_left (List.mem_range.mpr (by unfold readyPlace; omega))]

end Reading

end SeLe4n.Model.SystemState
