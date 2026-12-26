-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Prelude
import SeLe4n.Kernel.Scheduler.ReadyRing
import SeLe4n.Kernel.Scheduler.ReadyTable

namespace SeLe4n.Kernel
open SeLe4n
open SeLe4n.Kernel.LinkedQueue

/-- One thread's place in a core's ready queues, as its TCB holds it: whether it
is queued, the domain and priority it is queued at, and the threads before and
after it there (codes, `LinkedQueue.code`; 0 at an end). -/
structure RunQueueLink where
  queued : Bool := false
  dom : DomainId := ⟨0⟩
  prio : Priority := ⟨0⟩
  prev : UInt64 := 0
  next : UInt64 := 0

set_option compiler.extract_closed false in
/-- The link of a thread with no place in the queue. -/
def RunQueueLink.none : RunQueueLink := {}

/-- **One core's run queue, as the proofs see it**: the queued threads in the
order they joined, each with the priority it is queued at.  It is ghost state
(`SchedulerState.runQueue`): the compiled kernel keeps each thread's place in
its TCB and the queues' ends in `RunQueueEnds`, and `RunQueue.Layout` says that
the two describe the queue. -/
structure RunQueue where
  /-- The queued threads and their priorities, first to join first. -/
  entries : List (ThreadId × Priority)
  /-- A thread is queued once. -/
  nodup : (entries.map Prod.fst).Nodup
  /-- The reserved id, which names no thread, is never queued. -/
  nonzero : ∀ t ∈ entries.map Prod.fst, t.val ≠ 0

namespace RunQueue

theorem ext_entries {a b : RunQueue} (h : a.entries = b.entries) : a = b := by
  cases a; cases b; cases h; rfl

/-- The queue with no thread. -/
noncomputable def empty : RunQueue := ⟨[], List.nodup_nil, by simp⟩

/-- The queued threads, in the order they joined the queue. -/
noncomputable def toList (rq : RunQueue) : List ThreadId := rq.entries.map Prod.fst

set_option compiler.extract_closed false in
/-- Whether the thread is queued. -/
noncomputable def contains (rq : RunQueue) (tid : ThreadId) : Bool := decide (tid ∈ rq.toList)

noncomputable instance : Membership ThreadId RunQueue where
  mem rq tid := rq.contains tid = true
noncomputable instance (tid : ThreadId) (rq : RunQueue) : Decidable (tid ∈ rq) :=
  inferInstanceAs (Decidable (rq.contains tid = true))

/-- The priority a queued thread is queued at; `none` for a thread not queued. -/
noncomputable def priorityOf (rq : RunQueue) (tid : ThreadId) : Option Priority :=
  (rq.entries.find? (fun e => e.1 == tid)).map Prod.snd

/-- The threads queued at `prio`, in queue order. -/
noncomputable def atPriority (rq : RunQueue) (prio : Priority) : List ThreadId :=
  rq.toList.filter (fun t => rq.priorityOf t == some prio)

/-- The highest priority with a queued thread. -/
noncomputable def maxPriority (rq : RunQueue) : Option Priority :=
  (rq.entries.map (fun e => e.2.val)).max?.map Priority.ofNat

/-- The threads at the highest queued priority, `[]` when empty. -/
noncomputable def maxPriorityBucket (rq : RunQueue) : List ThreadId :=
  match rq.maxPriority with
  | none => []
  | some prio => rq.atPriority prio

@[simp] theorem mem_iff_contains {rq : RunQueue} {tid : ThreadId} :
    tid ∈ rq ↔ rq.contains tid = true := Iff.rfl

theorem mem_toList_iff_mem (rq : RunQueue) (tid : ThreadId) : tid ∈ rq.toList ↔ tid ∈ rq := by
  simp [contains]

theorem toList_nodup (rq : RunQueue) : rq.toList.Nodup := rq.nodup

/-- No queued thread is the reserved id. -/
theorem ne_zero_of_contains (rq : RunQueue) {t : ThreadId} (h : rq.contains t = true) :
    t.val ≠ 0 := rq.nonzero t ((rq.mem_toList_iff_mem t).mpr h)

theorem contains_reserved (rq : RunQueue) : rq.contains ⟨0⟩ = false := by
  cases h : rq.contains ⟨0⟩
  · rfl
  · exact absurd rfl (rq.ne_zero_of_contains h)

/-- A queued thread is no reserved id, so it can be stored in a link word. -/
theorem ne_reserved_of_mem {rq : RunQueue} {t : ThreadId} (h : t ∈ rq) : t ≠ ⟨0⟩ :=
  fun e => rq.ne_zero_of_contains h (by rw [e]; rfl)

theorem contains_false_of_not_mem {rq : RunQueue} {tid : ThreadId}
    (h : ¬(tid ∈ rq)) : rq.contains tid = false := by
  cases hc : rq.contains tid <;> simp_all

@[simp] theorem toList_empty : (empty : RunQueue).toList = [] := rfl

theorem not_mem_empty (tid : ThreadId) : ¬(tid ∈ (empty : RunQueue)) := by
  rw [← mem_toList_iff_mem, toList_empty]; simp

theorem not_mem_toList_of_not_mem (rq : RunQueue) (tid : ThreadId)
    (h : ¬(tid ∈ rq)) : tid ∉ rq.toList := fun h' => h ((rq.mem_toList_iff_mem tid).mp h')

theorem code_eq_iff (x : ThreadId) (c : UInt64) : code x = c ↔ x = decode c := by
  constructor
  · intro h; rw [← h, decode_code]
  · intro h; rw [h]; rfl

theorem nodup_filter {l : List ThreadId} (f : ThreadId → Bool) (h : l.Nodup) :
    (l.filter f).Nodup := List.Pairwise.sublist List.filter_sublist h

/-- The priorities, thread by thread: an entry's thread reads its priority. -/
theorem find_append_single {l : List (ThreadId × Priority)} {t x : ThreadId} {p : Priority}
    (h : t ∉ l.map Prod.fst) :
    ((l ++ [(t, p)]).find? (fun e => e.1 == x)).map Prod.snd =
      if x = t then some p else (l.find? (fun e => e.1 == x)).map Prod.snd := by
  rw [List.find?_append]
  by_cases hx : x = t
  · subst hx
    have hn : l.find? (fun e => e.1 == x) = none := by
      rw [List.find?_eq_none]
      intro e he hc
      exact h (List.mem_map.mpr ⟨e, he, by simpa using hc⟩)
    simp [hn]
  · simp [hx, Ne.symm hx]

/-- Join the back of the queue at priority `prio`; a queue that already holds
the thread, and the reserved id, are left as they are. -/
noncomputable def insert (rq : RunQueue) (tid : ThreadId) (prio : Priority) : RunQueue :=
  if hc : rq.contains tid = true ∨ tid.val = 0 then rq
  else
    { entries := rq.entries ++ [(tid, prio)]
      nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨rq.nodup, by simp, fun a ha b hb e => hc (.inl ?_)⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        exact (rq.mem_toList_iff_mem tid).mp (hb ▸ e ▸ ha)
      nonzero := by
        intro t ht
        rw [List.map_append, List.mem_append] at ht
        rcases ht with ht | ht
        · exact rq.nonzero t ht
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ht
          exact ht ▸ fun e => hc (.inr e) }

/-- Join the front of the queue at priority `prio` (seL4's `tcbSchedEnqueue`;
`insert` is `tcbSchedAppend`); a thread already queued is left where it is. -/
noncomputable def insertHead (rq : RunQueue) (tid : ThreadId) (prio : Priority) : RunQueue :=
  if hc : rq.contains tid = true ∨ tid.val = 0 then rq
  else
    { entries := (tid, prio) :: rq.entries
      nodup := List.nodup_cons.mpr
        ⟨fun h => hc (.inl ((rq.mem_toList_iff_mem tid).mp h)), rq.nodup⟩
      nonzero := by
        intro t ht
        rcases List.mem_cons.mp ht with e | ht
        · exact e ▸ fun e => hc (.inr e)
        · exact rq.nonzero t ht }

/-- Leave the queue. -/
noncomputable def remove (rq : RunQueue) (tid : ThreadId) : RunQueue where
  entries := rq.entries.filter (fun e => decide (e.1 ≠ tid))
  nodup := List.Pairwise.sublist (List.filter_sublist.map _) rq.nodup
  nonzero := fun t ht => rq.nonzero t ((List.filter_sublist.map _).subset ht)

/-- Move a queued thread behind every other, at the priority it is queued at. -/
noncomputable def rotateToBack (rq : RunQueue) (tid : ThreadId) : RunQueue :=
  match rq.priorityOf tid with
  | some p => (rq.remove tid).insert tid p
  | none => rq

/-- Re-key `tid` at priority `prio` when the queue holds it (remove, then insert
at the new bucket's tail); a queue that does not hold `tid` is left as is. -/
noncomputable def rekey (rq : RunQueue) (tid : ThreadId) (prio : Priority) : RunQueue :=
  if rq.contains tid then (rq.remove tid).insert tid prio else rq

theorem insert_of_mem (rq : RunQueue) (tid : ThreadId) (prio : Priority) (h : tid ∈ rq) :
    rq.insert tid prio = rq := by
  unfold insert; rw [dite_eq_left (.inl (show rq.contains tid = true from h))]

/-- The reserved id, which names no thread, is never queued. -/
theorem insert_of_reserved (rq : RunQueue) (tid : ThreadId) (prio : Priority) (h0 : tid.val = 0) :
    rq.insert tid prio = rq := by
  unfold insert; rw [dite_eq_left (.inr h0)]

theorem entries_insert_not_mem (rq : RunQueue) (tid : ThreadId) (prio : Priority)
    (h : ¬(tid ∈ rq)) (h0 : tid.val ≠ 0) :
    (rq.insert tid prio).entries = rq.entries ++ [(tid, prio)] := by
  unfold insert; rw [dite_eq_right (fun e => e.elim h h0)]

theorem toList_insert_not_mem (rq : RunQueue) (tid : ThreadId) (prio : Priority)
    (h : ¬(tid ∈ rq)) (h0 : tid.val ≠ 0) : (rq.insert tid prio).toList = rq.toList ++ [tid] := by
  unfold toList; rw [entries_insert_not_mem rq tid prio h h0]; simp

theorem toList_insert (rq : RunQueue) (tid : ThreadId) (prio : Priority) (h0 : tid.val ≠ 0) :
    (rq.insert tid prio).toList = if tid ∈ rq then rq.toList else rq.toList ++ [tid] := by
  by_cases h : tid ∈ rq
  · rw [ite_eq_left h, insert_of_mem rq tid prio h]
  · rw [ite_eq_right h]; exact toList_insert_not_mem rq tid prio h h0

theorem contains_insert (rq : RunQueue) (tid : ThreadId) (prio : Priority) (x : ThreadId)
    (h0 : tid.val ≠ 0) :
    (rq.insert tid prio).contains x = (rq.contains x || x == tid) := by
  have h : x ∈ (rq.insert tid prio).toList ↔ x ∈ rq.toList ∨ x = tid := by
    rw [toList_insert rq tid prio h0]
    split
    · next hm => exact ⟨.inl, fun h => h.elim id fun e => e ▸ (rq.mem_toList_iff_mem tid).mpr hm⟩
    · simp
  unfold contains
  by_cases h1 : x ∈ rq.toList
  · rw [decide_eq_true (h.mpr (.inl h1)), decide_eq_true h1]; rfl
  · by_cases h2 : x = tid
    · rw [decide_eq_true (h.mpr (.inr h2)), h2]; simp
    · rw [decide_eq_false (fun hc => (h.mp hc).elim h1 h2), decide_eq_false h1, beq_false_of_ne h2]; rfl

theorem mem_insert (rq : RunQueue) (tid : ThreadId) (prio : Priority) (x : ThreadId)
    (h0 : tid.val ≠ 0) : x ∈ rq.insert tid prio ↔ x ∈ rq ∨ x = tid := by
  simp only [mem_iff_contains, contains_insert rq tid prio x h0, Bool.or_eq_true, beq_iff_eq]

/-- An insert keeps every queued thread queued. -/
theorem mem_insert_of_mem (rq : RunQueue) (tid : ThreadId) (prio : Priority) {x : ThreadId}
    (h : x ∈ rq) : x ∈ rq.insert tid prio := by
  by_cases h0 : tid.val = 0
  · rw [insert_of_reserved _ _ _ h0]; exact h
  · exact (mem_insert _ _ _ _ h0).mpr (.inl h)

/-- An insert queues no thread but the one it names. -/
theorem mem_of_mem_insert (rq : RunQueue) (tid : ThreadId) (prio : Priority) {x : ThreadId}
    (h : x ∈ rq.insert tid prio) : x ∈ rq ∨ x = tid := by
  by_cases h0 : tid.val = 0
  · rw [insert_of_reserved _ _ _ h0] at h; exact .inl h
  · exact (mem_insert _ _ _ _ h0).mp h

theorem insertHead_of_mem (rq : RunQueue) (tid : ThreadId) (prio : Priority) (h : tid ∈ rq) :
    rq.insertHead tid prio = rq := by
  unfold insertHead; rw [dite_eq_left (.inl (show rq.contains tid = true from h))]

/-- A head insert of the reserved id 0 changes nothing: id 0 is never queued. -/
theorem insertHead_of_reserved (rq : RunQueue) (tid : ThreadId) (prio : Priority)
    (h0 : tid.val = 0) : rq.insertHead tid prio = rq := by
  unfold insertHead; rw [dite_eq_left (.inr h0)]

theorem entries_insertHead_not_mem (rq : RunQueue) (tid : ThreadId) (prio : Priority)
    (h : ¬(tid ∈ rq)) (h0 : tid.val ≠ 0) :
    (rq.insertHead tid prio).entries = (tid, prio) :: rq.entries := by
  unfold insertHead; rw [dite_eq_right (fun e => e.elim h h0)]

theorem toList_insertHead_not_mem (rq : RunQueue) (tid : ThreadId) (prio : Priority)
    (h : ¬(tid ∈ rq)) (h0 : tid.val ≠ 0) : (rq.insertHead tid prio).toList = tid :: rq.toList := by
  unfold toList; rw [entries_insertHead_not_mem rq tid prio h h0]; rfl

theorem contains_insertHead (rq : RunQueue) (tid : ThreadId) (prio : Priority) (x : ThreadId)
    (h0 : tid.val ≠ 0) :
    (rq.insertHead tid prio).contains x = (rq.contains x || x == tid) := by
  by_cases hm : tid ∈ rq
  · rw [insertHead_of_mem rq tid prio hm]
    by_cases hx : x = tid
    · subst hx; rw [mem_iff_contains.mp hm]; rfl
    · simp [hx]
  · unfold contains
    rw [toList_insertHead_not_mem rq tid prio hm h0]
    by_cases h1 : x ∈ rq.toList <;> by_cases h2 : x = tid <;> simp [h1, h2]

/-- A head insert queues no thread but the one it names. -/
theorem mem_of_mem_insertHead (rq : RunQueue) (tid : ThreadId) (prio : Priority) {x : ThreadId}
    (h : x ∈ rq.insertHead tid prio) : x ∈ rq ∨ x = tid := by
  by_cases h0 : tid.val = 0
  · rw [insertHead_of_reserved _ _ _ h0] at h; exact .inl h
  · have hc := mem_iff_contains.mp h
    rw [contains_insertHead _ _ _ _ h0] at hc
    rcases Bool.or_eq_true _ _ |>.mp hc with hm | e
    · exact .inl (mem_iff_contains.mpr hm)
    · exact .inr (beq_iff_eq.mp e)

theorem toList_remove (rq : RunQueue) (tid : ThreadId) :
    (rq.remove tid).toList = rq.toList.filter (fun x => decide (x ≠ tid)) := by
  unfold toList remove; rw [List.filter_map]; rfl

theorem contains_remove (rq : RunQueue) (tid x : ThreadId) :
    (rq.remove tid).contains x = (rq.contains x && !(x == tid)) := by
  unfold contains; rw [toList_remove]
  by_cases h1 : x ∈ rq.toList <;> by_cases h2 : x = tid <;> simp [h1, h2]

theorem mem_remove (rq : RunQueue) (tid : ThreadId) (x : ThreadId) :
    x ∈ rq.remove tid ↔ x ∈ rq ∧ x ≠ tid := by
  simp only [mem_iff_contains, contains_remove, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq]

theorem not_mem_remove_self (rq : RunQueue) (tid : ThreadId) : ¬(tid ∈ rq.remove tid) := by
  rw [mem_remove]; exact fun ⟨_, hne⟩ => hne rfl

theorem remove_of_not_mem (rq : RunQueue) (tid : ThreadId) (h : tid ∉ rq) : rq.remove tid = rq := by
  refine ext_entries (List.filter_eq_self.mpr fun e he => decide_eq_true fun hc => h ?_)
  exact (rq.mem_toList_iff_mem tid).mp (hc ▸ List.mem_map_of_mem he)

theorem priorityOf_isSome_iff (rq : RunQueue) (tid : ThreadId) :
    (rq.priorityOf tid).isSome = true ↔ tid ∈ rq := by
  rw [← mem_toList_iff_mem]
  unfold priorityOf toList
  simp

theorem priorityOf_none_of_not_mem (rq : RunQueue) (tid : ThreadId) (h : tid ∉ rq) :
    rq.priorityOf tid = none := by
  cases hp : rq.priorityOf tid with
  | none => rfl
  | some p => exact absurd ((rq.priorityOf_isSome_iff tid).mp (by rw [hp]; rfl)) h

@[simp] theorem priorityOf_empty (tid : ThreadId) : (empty : RunQueue).priorityOf tid = none := rfl

theorem priorityOf_remove (rq : RunQueue) (tid x : ThreadId) :
    (rq.remove tid).priorityOf x = if x = tid then none else rq.priorityOf x := by
  by_cases hx : x = tid
  · rw [ite_eq_left hx, hx]; exact priorityOf_none_of_not_mem _ _ (rq.not_mem_remove_self tid)
  · rw [ite_eq_right hx]
    unfold priorityOf remove
    rw [List.find?_filter]
    congr 2
    funext e
    by_cases he : e.1 = x
    · subst he; simp [hx]
    · simp [he]

theorem priorityOf_insert (rq : RunQueue) (tid : ThreadId) (prio : Priority) (x : ThreadId)
    (h0 : tid.val ≠ 0) :
    (rq.insert tid prio).priorityOf x =
      if rq.contains tid then rq.priorityOf x
      else if x = tid then some prio else rq.priorityOf x := by
  by_cases hc : rq.contains tid
  · rw [ite_eq_left hc, insert_of_mem rq tid prio hc]
  · rw [ite_eq_right hc]
    unfold priorityOf
    rw [entries_insert_not_mem rq tid prio hc h0]
    exact find_append_single (rq.not_mem_toList_of_not_mem tid hc)

theorem priorityOf_insertHead (rq : RunQueue) (tid : ThreadId) (prio : Priority) (x : ThreadId)
    (h0 : tid.val ≠ 0) :
    (rq.insertHead tid prio).priorityOf x =
      if rq.contains tid then rq.priorityOf x
      else if x = tid then some prio else rq.priorityOf x := by
  by_cases hc : rq.contains tid
  · rw [ite_eq_left hc, insertHead_of_mem rq tid prio hc]
  · rw [ite_eq_right hc]
    unfold priorityOf
    rw [entries_insertHead_not_mem rq tid prio hc h0, List.find?_cons]
    by_cases hx : x = tid
    · subst hx; simp
    · simp [hx, show (tid == x) = false from by simp [Ne.symm hx]]

/-- A re-key moves no thread into or out of the queue. -/
@[simp] theorem contains_rekey (rq : RunQueue) (tid : ThreadId) (prio : Priority) (x : ThreadId) :
    (rq.rekey tid prio).contains x = rq.contains x := by
  unfold rekey
  split
  · rename_i h
    rw [contains_insert _ _ _ _ (rq.ne_zero_of_contains h), contains_remove]
    by_cases hx : x = tid
    · subst hx; rw [h, beq_self_eq_true]; rfl
    · rw [beq_false_of_ne hx]; cases rq.contains x <;> rfl
  · rfl

theorem mem_rekey (rq : RunQueue) (tid : ThreadId) (prio : Priority) (x : ThreadId) :
    x ∈ rq.rekey tid prio ↔ x ∈ rq := by
  simp only [mem_iff_contains, contains_rekey]

theorem rekey_of_contains {rq : RunQueue} {tid : ThreadId} (prio : Priority)
    (h : rq.contains tid = true) : rq.rekey tid prio = (rq.remove tid).insert tid prio := by
  unfold rekey; rw [ite_eq_left h]

theorem rotateToBack_of_not_mem (rq : RunQueue) (tid : ThreadId) (h : tid ∉ rq) :
    rq.rotateToBack tid = rq := by
  unfold rotateToBack; rw [priorityOf_none_of_not_mem rq tid h]

theorem rotateToBack_of_priorityOf {rq : RunQueue} {tid : ThreadId} {p : Priority}
    (h : rq.priorityOf tid = some p) : rq.rotateToBack tid = (rq.remove tid).insert tid p := by
  unfold rotateToBack; rw [h]

theorem mem_of_priorityOf {rq : RunQueue} {tid : ThreadId} {p : Priority}
    (h : rq.priorityOf tid = some p) : tid ∈ rq :=
  (rq.priorityOf_isSome_iff tid).mp (by rw [h]; rfl)

theorem priorityOf_of_mem {rq : RunQueue} {tid : ThreadId} (h : tid ∈ rq) :
    ∃ p, rq.priorityOf tid = some p :=
  Option.isSome_iff_exists.mp ((rq.priorityOf_isSome_iff tid).mpr h)

theorem toList_rotateToBack (rq : RunQueue) (tid : ThreadId) :
    (rq.rotateToBack tid).toList =
      if tid ∈ rq then rq.toList.filter (fun x => decide (x ≠ tid)) ++ [tid] else rq.toList := by
  by_cases hc : tid ∈ rq
  · obtain ⟨p, hp⟩ := priorityOf_of_mem hc
    rw [ite_eq_left hc, rotateToBack_of_priorityOf hp, toList_insert_not_mem _ _ _
      (rq.not_mem_remove_self tid) (rq.ne_zero_of_contains hc), toList_remove]
  · rw [ite_eq_right hc, rotateToBack_of_not_mem rq tid hc]

theorem contains_rotateToBack (rq : RunQueue) (tid t : ThreadId) :
    (rq.rotateToBack tid).contains t = rq.contains t := by
  by_cases hc : tid ∈ rq
  · obtain ⟨p, hp⟩ := priorityOf_of_mem hc
    rw [rotateToBack_of_priorityOf hp, ← rekey_of_contains p hc, contains_rekey]
  · rw [rotateToBack_of_not_mem rq tid hc]

theorem priorityOf_rotateToBack (rq : RunQueue) (tid x : ThreadId) :
    (rq.rotateToBack tid).priorityOf x = rq.priorityOf x := by
  by_cases hc : tid ∈ rq
  · obtain ⟨p, hp⟩ := priorityOf_of_mem hc
    rw [rotateToBack_of_priorityOf hp, priorityOf_insert _ _ _ _ (rq.ne_zero_of_contains hc),
      ite_eq_right (show ¬((rq.remove tid).contains tid = true) from rq.not_mem_remove_self tid),
      priorityOf_remove]
    by_cases hx : x = tid
    · rw [ite_eq_left hx, hx, hp]
    · rw [ite_eq_right hx, ite_eq_right hx]
  · rw [rotateToBack_of_not_mem rq tid hc]

theorem maxPriority_eq_none_iff (rq : RunQueue) : rq.maxPriority = none ↔ rq.toList = [] := by
  unfold maxPriority toList
  rw [Option.map_eq_none_iff, List.max?_eq_none_iff, List.map_eq_nil_iff, List.map_eq_nil_iff]

/-- A thread's entry in the queue is its priority. -/
theorem priorityOf_of_mem_entries {rq : RunQueue} {e : ThreadId × Priority} (h : e ∈ rq.entries) :
    rq.priorityOf e.1 = some e.2 := by
  have key : ∀ (l : List (ThreadId × Priority)), (l.map Prod.fst).Nodup → e ∈ l →
      l.find? (fun x => x.1 == e.1) = some e := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons y r ih =>
      intro hn hm
      rw [List.map_cons, List.nodup_cons] at hn
      rw [List.find?_cons]
      rcases List.mem_cons.mp hm with rfl | hm
      · simp
      · have : y.1 ≠ e.1 := fun hc => hn.1 (hc ▸ List.mem_map_of_mem hm)
        simp only [beq_false_of_ne this]
        exact ih hn.2 hm
  unfold priorityOf
  rw [key _ rq.nodup h]; rfl

theorem mem_entries_of_priorityOf {rq : RunQueue} {t : ThreadId} {p : Priority}
    (h : rq.priorityOf t = some p) : (t, p) ∈ rq.entries := by
  unfold priorityOf at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.mem_of_find?_eq_some he
  have h2 := List.find?_some he
  simp only [beq_iff_eq] at h2
  rw [← h2]; exact h1

/-- The highest priority is a queued thread's priority, and no queued thread's
priority exceeds it. -/
theorem maxPriority_spec (rq : RunQueue) (prio : Priority) (h : rq.maxPriority = some prio) :
    (∃ t, t ∈ rq ∧ rq.priorityOf t = some prio) ∧
      ∀ t q, rq.priorityOf t = some q → q.val ≤ prio.val := by
  unfold maxPriority at h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h1, h2⟩ := List.max?_eq_some_iff.mp hm
  constructor
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
    have := priorityOf_of_mem_entries he
    exact ⟨e.1, mem_of_priorityOf this, by rw [this]; exact congrArg some (Priority.ofNat_toNat _).symm⟩
  · intro t q ht
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp h1
    rw [show (Priority.ofNat e.2.val).val = e.2.val from Priority.toNat_ofNat e.2.val_lt]
    exact h2 _ (List.mem_map.mpr ⟨(t, q), mem_entries_of_priorityOf ht, rfl⟩)
theorem toList_filter_insert_neg' (rq : RunQueue) (tid : ThreadId) (prio : Priority)
    (p : ThreadId → Bool) (hp : p tid = false) :
    (rq.insert tid prio).toList.filter p = rq.toList.filter p := by
  by_cases h0 : tid.val = 0
  · rw [insert_of_reserved rq tid prio h0]
  rw [toList_insert _ _ _ h0]; split
  · rfl
  · rw [List.filter_append]; simp [hp]

theorem toList_filter_insert_neg (rq : RunQueue) (tid : ThreadId) (prio : Priority)
    (p : ThreadId → Bool) (hp : p tid = false) (_hNotMem : ¬(tid ∈ rq)) :
    (rq.insert tid prio).toList.filter p = rq.toList.filter p :=
  toList_filter_insert_neg' rq tid prio p hp

theorem toList_filter_remove_neg (rq : RunQueue) (tid : ThreadId)
    (p : ThreadId → Bool) (hp : p tid = false) :
    (rq.remove tid).toList.filter p = rq.toList.filter p := by
  rw [toList_remove, List.filter_filter]
  refine List.filter_congr (fun x _ => ?_)
  by_cases hx : x = tid
  · subst hx; simp [hp]
  · simp [hx]

/-- A re-key leaves the queue's order on every thread the filter drops `tid`
from unchanged. -/
theorem toList_filter_rekey_neg (rq : RunQueue) (tid : ThreadId) (prio : Priority)
    (p : ThreadId → Bool) (hp : p tid = false) :
    (rq.rekey tid prio).toList.filter p = rq.toList.filter p := by
  unfold rekey; split
  · rw [toList_filter_insert_neg' _ tid _ _ hp, toList_filter_remove_neg _ tid _ hp]
  · rfl

theorem toList_filter_rotateToBack_neg (rq : RunQueue) (tid : ThreadId)
    (p : ThreadId → Bool) (hp : p tid = false) :
    (rq.rotateToBack tid).toList.filter p = rq.toList.filter p := by
  rw [toList_rotateToBack]; split
  · rw [List.filter_append, List.filter_filter]
    simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
      List.append_nil]
    refine List.filter_congr (fun x _ => ?_)
    by_cases hx : x = tid
    · subst hx; simp [hp]
    · simp [hx]
  · rfl

theorem not_mem_remove_toList (rq : RunQueue) (tid : ThreadId) :
    tid ∉ (rq.remove tid).toList := by
  rw [toList_remove]; simp

theorem remove_preserves_toList_nodup (rq : RunQueue) (tid : ThreadId)
    (_ : rq.toList.Nodup) : (rq.remove tid).toList.Nodup := (rq.remove tid).toList_nodup

theorem insert_preserves_toList_nodup (rq : RunQueue) (tid : ThreadId) (prio : Priority)
    (_ : rq.toList.Nodup) : (rq.insert tid prio).toList.Nodup := (rq.insert tid prio).toList_nodup

theorem remove_toList_of_not_mem (rq : RunQueue) (tid : ThreadId) (h : tid ∉ rq) :
    (rq.remove tid).toList = rq.toList := by rw [remove_of_not_mem rq tid h]

-- ============================================================================
-- The queue as the threads and the core hold it
-- ============================================================================

/-- The links put a thread in the ready queue of domain `d` and priority `p`. -/
noncomputable def inBucket (lk : ThreadId → RunQueueLink) (d p : Nat) (t : ThreadId) : Bool :=
  (lk t).dom.val == d && (lk t).prio.val == p

/-- The last thread of the queue of domain `d` and priority `p`, 0 when none is:
the first thread's predecessor, since each queue is a ring (`IsRing`). -/
noncomputable def lastOf (lk : ThreadId → RunQueueLink) (e : RunQueueEnds) (d : DomainId)
    (p : Priority) : UInt64 :=
  if e.first d p = 0 then 0 else (lk (decode (e.first d p))).prev

/-- **The threads' links and the core's ready table describe the queue**: a
thread's link says it is queued exactly when the queue holds it, with the
priority the queue holds it at and a domain and priority the table has a queue
for, and the queue of each domain and priority is a ring through its threads'
links, in the order the threads joined, from the table's first thread. -/
structure Layout (lk : ThreadId → RunQueueLink) (e : RunQueueEnds) (rq : RunQueue) : Prop where
  link : ∀ t, rq.contains t = false → lk t = RunQueueLink.none
  queued : ∀ t p, rq.priorityOf t = some p →
    (lk t).queued = true ∧ (lk t).prio = p
  bucket : ∀ d p, d < 16 → p < 256 →
    IsRing (fun t => (lk t).next) (fun t => (lk t).prev) (e.headOf d p)
      (rq.toList.filter (inBucket lk d p))

theorem layout_empty : Layout (fun _ => RunQueueLink.none) RunQueueEnds.empty empty where
  link := fun _ _ => rfl
  queued := fun t p h => by cases h
  bucket := fun d p _ _ => by
    rw [RunQueueEnds.headOf_empty]; exact isRing_nil _ _

theorem Layout.queued_eq {lk e rq} (h : Layout lk e rq) (t : ThreadId) :
    (lk t).queued = rq.contains t := by
  cases hc : rq.contains t with
  | false => rw [h.link t hc]; rfl
  | true =>
    obtain ⟨p, hp⟩ := priorityOf_of_mem (rq := rq) (tid := t) hc
    exact (h.queued t p hp).1

/-- A layout reads the links only through their values. -/
theorem Layout.congr {lk lk' : ThreadId → RunQueueLink} {e rq} (h : Layout lk e rq)
    (he : ∀ t, lk' t = lk t) : Layout lk' e rq := by
  rw [show lk' = lk from funext he]; exact h

/-- The word at a queue's head names a queued thread or none. -/
theorem Layout.contains_of_head {lk e rq} (h : Layout lk e rq) {d p : Nat} (hd : d < 16)
    (hp : p < 256) {t : ThreadId} (h0 : t.val ≠ 0) (hc : code t = e.headOf d p) :
    rq.contains t = true ∧ inBucket lk d p t = true := by
  have hq := h.bucket d p hd hp
  have hm : t ∈ rq.toList.filter (inBucket lk d p) := by
    rw [hq.1] at hc
    cases hl : rq.toList.filter (inBucket lk d p) with
    | nil => rw [hl, headCode_nil] at hc; exact absurd hc (code_ne_zero h0)
    | cons x r => rw [hl, headCode_cons] at hc; rw [code_inj hc]; simp
  obtain ⟨a, b⟩ := List.mem_filter.mp hm
  exact ⟨(rq.mem_toList_iff_mem t).mp a, b⟩

/-- The word a queued thread's link holds names a thread of the same ready
queue. -/
theorem Layout.neighbour_mem {lk e rq} (h : Layout lk e rq) {t y : ThreadId}
    (hc : rq.contains t = true)
    (hy : code y = (lk t).prev ∨ code y = (lk t).next) :
    y ∈ rq.toList.filter (inBucket lk (lk t).dom.val (lk t).prio.val) := by
  have htb : t ∈ rq.toList.filter (inBucket lk (lk t).dom.val (lk t).prio.val) :=
    List.mem_filter.mpr ⟨(rq.mem_toList_iff_mem t).mpr hc, by simp [inBucket]⟩
  have hq := h.bucket _ _ (lk t).dom.val_lt (lk t).prio.val_lt
  rcases hy with hy | hy
  · obtain ⟨z, hz, e⟩ := hq.prev_mem htb
    exact code_inj (hy.trans e) ▸ hz
  · obtain ⟨z, hz, e⟩ := hq.next_mem htb
    exact code_inj (hy.trans e) ▸ hz

/-- WS-WQ WQ3.3: a queued thread is linkable: its code fits a packed link. -/
theorem Layout.linkable {lk e rq} (h : Layout lk e rq) {t : ThreadId}
    (hc : rq.contains t = true) : Linkable t :=
  (h.bucket _ _ (lk t).dom.val_lt (lk t).prio.val_lt).2.2 t
    (List.mem_filter.mpr ⟨(rq.mem_toList_iff_mem t).mpr hc, by simp [inBucket]⟩)

/-- The word a queued thread's link holds names a queued thread. -/
theorem Layout.contains_of_neighbour {lk e rq} (h : Layout lk e rq) {t y : ThreadId}
    (hc : rq.contains t = true) (_hy0 : y.val ≠ 0)
    (hy : code y = (lk t).prev ∨ code y = (lk t).next) : rq.contains y = true :=
  (rq.mem_toList_iff_mem y).mp (List.mem_filter.mp (h.neighbour_mem hc hy)).1

/-- WS-WQ WQ3.3: a queued thread's successor link is never `0`: it names a
member of its bucket's ring. -/
theorem Layout.next_ne_zero {lk e rq} (h : Layout lk e rq) {t : ThreadId}
    (hc : rq.contains t = true) : (lk t).next ≠ 0 := by
  have htb : t ∈ rq.toList.filter (inBucket lk (lk t).dom.val (lk t).prio.val) :=
    List.mem_filter.mpr ⟨(rq.mem_toList_iff_mem t).mpr hc, by simp [inBucket]⟩
  have hq := h.bucket _ _ (lk t).dom.val_lt (lk t).prio.val_lt
  obtain ⟨z, hz, e⟩ := hq.next_mem htb
  intro h0
  apply hq.ne_zero hz
  have : code z = 0 := e.symm.trans h0
  simp [code] at this
  simp [ThreadId.val, this]

/-- The last thread of a nonempty queue is in that queue. -/
theorem Layout.lastOf_mem {lk e rq} (h : Layout lk e rq) {d : DomainId} {p : Priority}
    (hf : e.first d p ≠ 0) {y : ThreadId} (hy : code y = lastOf lk e d p) :
    y ∈ rq.toList.filter (inBucket lk d.val p.val) := by
  unfold lastOf at hy
  rw [ite_eq_right hf] at hy
  have hq := h.bucket _ _ d.val_lt p.val_lt
  unfold RunQueueEnds.first at hf hy
  obtain ⟨f, hfm, hfe⟩ : ∃ f ∈ rq.toList.filter (inBucket lk d.val p.val), code f = e.headOf d.val p.val := by
    cases hl : rq.toList.filter (inBucket lk d.val p.val) with
    | nil => rw [hq.1, hl, headCode_nil] at hf; exact absurd rfl hf
    | cons x r => exact ⟨x, by simp, by rw [hq.1, hl, headCode_cons]⟩
  rw [← hfe, decode_code] at hy
  obtain ⟨z, hz, e⟩ := hq.prev_mem hfm
  exact code_inj (hy.trans e) ▸ hz

/-- The first thread of a nonempty queue is in that queue. -/
theorem Layout.first_mem {lk e rq} (h : Layout lk e rq) {d : DomainId} {p : Priority}
    {y : ThreadId} (h0 : y.val ≠ 0) (hy : code y = e.first d p) :
    y ∈ rq.toList.filter (inBucket lk d.val p.val) := by
  obtain ⟨a, b⟩ := h.contains_of_head d.val_lt p.val_lt h0 hy
  exact List.mem_filter.mpr ⟨(rq.mem_toList_iff_mem y).mpr a, b⟩

/-- WS-WQ WQ3.3: a queue's first word fits a packed link: `0`, or a member's
code. -/
theorem Layout.first_fits {lk e rq} (h : Layout lk e rq) (d : DomainId) (p : Priority) :
    (e.first d p).toNat < 2 ^ 32 := by
  have hq := h.bucket d.val p.val d.val_lt p.val_lt
  show (e.headOf d.val p.val).toNat < 2 ^ 32
  rw [hq.1]
  have hz := hq.2.2
  revert hz
  cases rq.toList.filter (inBucket lk d.val p.val) with
  | nil => intro _; simp
  | cons x r => intro hz; rw [headCode_cons]; exact (hz x (by simp)).2

private theorem filter_congr_mem {l : List ThreadId} {f g : ThreadId → Bool}
    (h : ∀ t ∈ l, f t = g t) : l.filter f = l.filter g := List.filter_congr h

private theorem bucket_disjoint {lk : ThreadId → RunQueueLink} {d p d' p' : Nat} {y : ThreadId}
    (h1 : inBucket lk d p y = true) (h2 : inBucket lk d' p' y = true) : d' = d ∧ p' = p := by
  unfold inBucket at h1 h2
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
  exact ⟨h2.1.symm.trans h1.1, h2.2.symm.trans h1.2⟩

/-- The newcomer's entry after a splice into queue `(d, p)`. -/
noncomputable def spliceSelf (lk : ThreadId → RunQueueLink) (e : RunQueueEnds) (t : ThreadId)
    (d : DomainId) (p : Priority) : RunQueueLink :=
  { queued := true, dom := d, prio := p,
    prev := if e.first d p = 0 then code t else lastOf lk e d p,
    next := if e.first d p = 0 then code t else e.first d p }

/-- Another thread's entry after a splice of `t` into queue `(d, p)`. -/
noncomputable def spliceOther (lk : ThreadId → RunQueueLink) (e : RunQueueEnds) (t : ThreadId)
    (d : DomainId) (p : Priority) (y : ThreadId) : RunQueueLink :=
  { lk y with
    next := if e.first d p ≠ 0 ∧ code y = lastOf lk e d p then code t else (lk y).next
    prev := if e.first d p ≠ 0 ∧ code y = e.first d p then code t else (lk y).prev }

/-- **The link writes of a thread joining a ready queue** — at the back and at
the front alike, the queue being a ring: the newcomer points forward at the
queue's first thread and back at its last (at itself when the queue was empty),
the last thread points forward at it and the first back at it; no other link
changes. -/
structure SpliceLinks (lk lk' : ThreadId → RunQueueLink) (e : RunQueueEnds) (t : ThreadId)
    (d : DomainId) (p : Priority) : Prop where
  self : lk' t = spliceSelf lk e t d p
  other : ∀ y, y ≠ t → lk' y = spliceOther lk e t d p y

/-- What a splice keeps and what it makes, before the queue it describes is
named: the links of every thread off the joined queue are kept, and the joined
queue's members with the newcomer form a ring read from either end. -/
private theorem Layout.splice {lk lk' : ThreadId → RunQueueLink} {e : RunQueueEnds} {rq : RunQueue}
    (h : Layout lk e rq) {t : ThreadId} {d : DomainId} {p : Priority}
    (hn : rq.contains t = false) (h0 : Linkable t) (hS : SpliceLinks lk lk' e t d p) :
    (∀ y, y ≠ t → rq.contains y = false → lk' y = RunQueueLink.none) ∧
    (∀ y, y ≠ t → (lk' y).queued = (lk y).queued ∧ (lk' y).dom = (lk y).dom ∧ (lk' y).prio = (lk y).prio) ∧
    (∀ d' p', d' < 16 → p' < 256 → ¬(d' = d.val ∧ p' = p.val) →
      IsRing (fun t => (lk' t).next) (fun t => (lk' t).prev) (e.headOf d' p')
        (rq.toList.filter (inBucket lk d' p'))) ∧
    IsRing (fun t => (lk' t).next) (fun t => (lk' t).prev)
        (if e.first d p = 0 then code t else e.first d p)
        (rq.toList.filter (inBucket lk d.val p.val) ++ [t]) ∧
      IsRing (fun t => (lk' t).next) (fun t => (lk' t).prev) (code t)
        (t :: rq.toList.filter (inBucket lk d.val p.val)) := by
  have hnm : ¬(t ∈ rq) := fun hm => by rw [mem_iff_contains.mp hm] at hn; cases hn
  have hnl : t ∉ rq.toList := rq.not_mem_toList_of_not_mem t hnm
  -- a thread a splice condition names is in the joined queue
  have hL : ∀ y, e.first d p ≠ 0 ∧ code y = lastOf lk e d p →
      y ∈ rq.toList.filter (inBucket lk d.val p.val) := fun y c => h.lastOf_mem c.1 c.2
  have hF : ∀ y, e.first d p ≠ 0 ∧ code y = e.first d p →
      y ∈ rq.toList.filter (inBucket lk d.val p.val) := fun y c =>
    h.first_mem (fun hy => c.1 (by rw [← c.2, eq_reserved hy]; rfl)) c.2
  refine ⟨fun y hyt hy => ?_, fun y hyt => ?_, fun d' p' hd' hp' hc => ?_, ?_⟩
  · have hyn : y ∉ rq.toList.filter (inBucket lk d.val p.val) := fun hm => by
      rw [(rq.mem_toList_iff_mem y).mp (List.mem_filter.mp hm).1] at hy; cases hy
    rw [hS.other y hyt, spliceOther, ite_eq_right (fun c => hyn (hL y c)), ite_eq_right (fun c => hyn (hF y c)),
      h.link y hy]
  · rw [hS.other y hyt, spliceOther]; exact ⟨rfl, rfl, rfl⟩
  · have hq := h.bucket d' p' hd' hp'
    refine isRing_congr (fun y hy => ?_) (fun y hy => ?_) hq
    · have hyt : y ≠ t := fun e => hnl (e ▸ (List.mem_filter.mp hy).1)
      show (lk' y).next = _
      rw [hS.other y hyt, spliceOther]
      exact ite_eq_right fun c => hc (bucket_disjoint (List.mem_filter.mp (hL y c)).2 (List.mem_filter.mp hy).2)
    · have hyt : y ≠ t := fun e => hnl (e ▸ (List.mem_filter.mp hy).1)
      show (lk' y).prev = _
      rw [hS.other y hyt, spliceOther]
      exact ite_eq_right fun c => hc (bucket_disjoint (List.mem_filter.mp (hF y c)).2 (List.mem_filter.mp hy).2)
  · have hq := h.bucket d.val p.val d.val_lt p.val_lt
    have hfe : e.first d p = e.headOf d.val p.val := rfl
    have hlast : ∀ (hf : e.headOf d.val p.val ≠ 0),
        lastOf lk e d p = (lk (decode (e.headOf d.val p.val))).prev := fun hf => by
      unfold lastOf; rw [ite_eq_right (hfe ▸ hf)]; rfl
    rw [hfe]
    refine isRing_splice hq (nodup_filter _ rq.toList_nodup)
      (fun hm => hnl (List.mem_filter.mp hm).1) h0 ?_ ?_ (fun y hy => ?_) (fun y hy => ?_)
    · show (lk' t).next = _; rw [hS.self, spliceSelf]; rfl
    · show (lk' t).prev = _
      rw [hS.self, spliceSelf]
      show (if e.first d p = 0 then code t else lastOf lk e d p) = _
      rw [hfe]
      by_cases hf : e.headOf d.val p.val = 0
      · rw [ite_eq_left hf, ite_eq_left hf]
      · rw [ite_eq_right hf, ite_eq_right hf, hlast hf]
    · have hyt : y ≠ t := fun e => hnl (e ▸ (List.mem_filter.mp hy).1)
      show (lk' y).next = _
      rw [hS.other y hyt, spliceOther]
      show (if e.first d p ≠ 0 ∧ code y = lastOf lk e d p then code t else (lk y).next) = _
      rw [hfe]
      by_cases hf : e.headOf d.val p.val = 0
      · rw [ite_eq_right (fun c => c.1 hf), ite_eq_right (fun c => c.1 hf)]
      · rw [hlast hf]
    · have hyt : y ≠ t := fun e => hnl (e ▸ (List.mem_filter.mp hy).1)
      show (lk' y).prev = _
      rw [hS.other y hyt, spliceOther]
      show (if e.first d p ≠ 0 ∧ code y = e.first d p then code t else (lk y).prev) = _
      rw [hfe]
      by_cases hy' : code y = e.headOf d.val p.val
      · rw [ite_eq_left ⟨hy' ▸ code_ne_zero (hq.ne_zero hy), hy'⟩, ite_eq_left hy']
      · rw [ite_eq_right (fun c => hy' c.2), ite_eq_right hy']

private theorem filter_single_self {lk : ThreadId → RunQueueLink} {t : ThreadId} {d : DomainId}
    {p : Priority} (ht : (lk t).dom = d ∧ (lk t).prio = p) :
    [t].filter (inBucket lk d.val p.val) = [t] := by
  simp [inBucket, ht.1, ht.2]

private theorem filter_single_other {lk : ThreadId → RunQueueLink} {t : ThreadId} {d : DomainId}
    {p : Priority} (ht : (lk t).dom = d ∧ (lk t).prio = p) {d' p' : Nat}
    (hc : ¬(d' = d.val ∧ p' = p.val)) : [t].filter (inBucket lk d' p') = [] := by
  simp only [List.filter_cons, List.filter_nil, inBucket, ht.1, ht.2]
  rw [ite_eq_right]
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact fun c => hc ⟨c.1.symm, c.2.symm⟩

/-- The heads of a table whose queue `(d, p)` had its first word set. -/
theorem headOf_setQueue (e : RunQueueEnds) (d : DomainId) (p : Priority) (w : UInt64) (d' p' : Nat) :
    (e.setQueue d p w).headOf d' p' = if d' = d.val ∧ p' = p.val then w else e.headOf d' p' := by
  unfold RunQueueEnds.setQueue
  exact RunQueueEnds.headOf_setEnds e d.val_lt p.val_lt w d' p'

/-- The heads of a table whose queue `(d, p)` may have had its first word set. -/
private theorem headOf_setQueue_if (e : RunQueueEnds) (d : DomainId) (p : Priority) (b : Prop)
    [Decidable b] (w : UInt64) (d' p' : Nat) :
    (if b then e.setQueue d p w else e).headOf d' p' =
      if d' = d.val ∧ p' = p.val then (if b then w else e.first d p) else e.headOf d' p' := by
  by_cases hb : b
  · rw [ite_eq_left hb]
    unfold RunQueueEnds.setQueue
    rw [RunQueueEnds.headOf_setEnds e d.val_lt p.val_lt]
    split <;> simp
  · rw [ite_eq_right hb]
    split
    · next hc => rw [hc.1, hc.2]; rfl
    · rfl

/-- A core's ready table once `t` joins the back of queue `(d, p)`: the queue's
first word is set only when the queue was empty. -/
def _root_.SeLe4n.Kernel.RunQueueEnds.append (e : RunQueueEnds) (d : DomainId) (p : Priority)
    (t : ThreadId) : RunQueueEnds :=
  if e.first d p = 0 then e.setQueue d p (code t) else e

/-- A core's ready table once `t` joins the front of queue `(d, p)`. -/
def _root_.SeLe4n.Kernel.RunQueueEnds.prepend (e : RunQueueEnds) (d : DomainId) (p : Priority)
    (t : ThreadId) : RunQueueEnds :=
  e.setQueue d p (code t)

/-- A core's ready table once `t`, whose forward link is `nx`, leaves queue
`(d, p)`: the queue empties when `t` was alone (its forward link names itself),
and passes its first word to `t`'s successor when `t` held it. -/
def _root_.SeLe4n.Kernel.RunQueueEnds.unlink (e : RunQueueEnds) (d : DomainId) (p : Priority)
    (t : ThreadId) (nx : UInt64) : RunQueueEnds :=
  if nx = code t then e.setQueue d p 0
  else if e.first d p = code t then e.setQueue d p nx else e

/-- **Joining the back of its ready queue**: the splice's link writes
(`SpliceLinks`), and the queue's first word set when the queue was empty. -/
theorem Layout.append {lk lk' : ThreadId → RunQueueLink} {e : RunQueueEnds} {rq : RunQueue}
    (h : Layout lk e rq) {t : ThreadId} {d : DomainId} {p : Priority}
    (hn : rq.contains t = false) (h0 : Linkable t) (hS : SpliceLinks lk lk' e t d p) :
    Layout lk' (e.append d p t) (rq.insert t p) := by
  unfold RunQueueEnds.append
  obtain ⟨hOff, hKeep, hOther, hJ, -⟩ := h.splice hn h0 hS
  have hnm : ¬(t ∈ rq) := fun hm => by rw [mem_iff_contains.mp hm] at hn; cases hn
  have hnl : t ∉ rq.toList := rq.not_mem_toList_of_not_mem t hnm
  have hT : (lk' t).dom = d ∧ (lk' t).prio = p := by rw [hS.self, spliceSelf]; exact ⟨rfl, rfl⟩
  have hb : ∀ y ∈ rq.toList, ∀ d' p', inBucket lk' d' p' y = inBucket lk d' p' y := by
    intro y hy d' p'
    have hyt : y ≠ t := fun e => hnl (e ▸ hy)
    unfold inBucket; rw [(hKeep y hyt).2.1, (hKeep y hyt).2.2]
  refine ⟨fun y hy => ?_, fun y q hq => ?_, fun d' p' hd' hp' => ?_⟩
  · rw [contains_insert _ _ _ _ h0.1, Bool.or_eq_false_iff] at hy
    exact hOff y (by simpa using hy.2) hy.1
  · rw [priorityOf_insert _ _ _ _ h0.1, ite_eq_right (by rw [hn]; decide)] at hq
    by_cases hyt : y = t
    · rw [ite_eq_left hyt] at hq; cases hq; subst hyt; rw [hS.self, spliceSelf]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hyt] at hq
      rw [(hKeep y hyt).1, (hKeep y hyt).2.2]; exact h.queued y q hq
  · rw [headOf_setQueue_if, toList_insert_not_mem rq t p hnm h0.1, List.filter_append,
      filter_congr_mem (fun y hy => hb y hy d' p')]
    by_cases hc : d' = d.val ∧ p' = p.val
    · rw [ite_eq_left hc, hc.1, hc.2, filter_single_self hT]
      exact hJ
    · rw [ite_eq_right hc, filter_single_other hT hc, List.append_nil]
      exact hOther d' p' hd' hp' hc

/-- **Joining the front of its ready queue** (seL4's `tcbSchedEnqueue`): the
same link writes, and the newcomer becomes the queue's first thread. -/
theorem Layout.prepend {lk lk' : ThreadId → RunQueueLink} {e : RunQueueEnds} {rq : RunQueue}
    (h : Layout lk e rq) {t : ThreadId} {d : DomainId} {p : Priority}
    (hn : rq.contains t = false) (h0 : Linkable t) (hS : SpliceLinks lk lk' e t d p) :
    Layout lk' (e.prepend d p t) (rq.insertHead t p) := by
  unfold RunQueueEnds.prepend
  obtain ⟨hOff, hKeep, hOther, -, hJ⟩ := h.splice hn h0 hS
  have hnm : ¬(t ∈ rq) := fun hm => by rw [mem_iff_contains.mp hm] at hn; cases hn
  have hnl : t ∉ rq.toList := rq.not_mem_toList_of_not_mem t hnm
  have hT : (lk' t).dom = d ∧ (lk' t).prio = p := by rw [hS.self, spliceSelf]; exact ⟨rfl, rfl⟩
  have hb : ∀ y ∈ rq.toList, ∀ d' p', inBucket lk' d' p' y = inBucket lk d' p' y := by
    intro y hy d' p'
    have hyt : y ≠ t := fun e => hnl (e ▸ hy)
    unfold inBucket; rw [(hKeep y hyt).2.1, (hKeep y hyt).2.2]
  refine ⟨fun y hy => ?_, fun y q hq => ?_, fun d' p' hd' hp' => ?_⟩
  · rw [contains_insertHead _ _ _ _ h0.1, Bool.or_eq_false_iff] at hy
    exact hOff y (by simpa using hy.2) hy.1
  · rw [priorityOf_insertHead _ _ _ _ h0.1, ite_eq_right (by rw [hn]; decide)] at hq
    by_cases hyt : y = t
    · rw [ite_eq_left hyt] at hq; cases hq; subst hyt; rw [hS.self, spliceSelf]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hyt] at hq
      rw [(hKeep y hyt).1, (hKeep y hyt).2.2]; exact h.queued y q hq
  · rw [headOf_setQueue, toList_insertHead_not_mem rq t p hnm h0.1, List.filter_cons,
      filter_congr_mem (fun y hy => hb y hy d' p')]
    by_cases hc : d' = d.val ∧ p' = p.val
    · rw [ite_eq_left hc, hc.1, hc.2,
        ite_eq_left (show inBucket lk' d.val p.val t = true by simp [inBucket, hT.1, hT.2])]
      exact hJ
    · rw [ite_eq_right hc, ite_eq_right (by
        simp only [inBucket, hT.1, hT.2, Bool.and_eq_true, beq_iff_eq]
        exact fun c => hc ⟨c.1.symm, c.2.symm⟩)]
      exact hOther d' p' hd' hp' hc

theorem filter_ne_mid {A B : List ThreadId} {t : ThreadId} (h : (A ++ t :: B).Nodup) :
    (A ++ t :: B).filter (fun x => decide (x ≠ t)) = A ++ B := by
  obtain ⟨hA, hndB, hAB⟩ := List.nodup_append.mp h
  have hB := (List.nodup_cons.mp hndB).1
  have hfA : A.filter (fun x => decide (x ≠ t)) = A := List.filter_eq_self.mpr fun x hx =>
    decide_eq_true (hAB x hx t (List.mem_cons_self ..))
  have hfB : B.filter (fun x => decide (x ≠ t)) = B := List.filter_eq_self.mpr fun x hx =>
    decide_eq_true fun e => hB (e ▸ hx)
  rw [List.filter_append, List.filter_cons, ite_eq_right (by simp), hfA, hfB]

/-- **Leaving its ready queue**: the thread before takes over the forward link
and the thread after the backward one; the queue's first word passes to the
next thread when the leaver held it, and becomes 0 when the leaver was alone
(its forward link names itself). -/
theorem Layout.unlink {lk lk' : ThreadId → RunQueueLink} {e : RunQueueEnds} {rq : RunQueue}
    (h : Layout lk e rq) {t : ThreadId} {x : RunQueueLink} (hx : lk t = x)
    (hc : rq.contains t = true) (ht : lk' t = RunQueueLink.none)
    (ho : ∀ y, y ≠ t → lk' y =
      { lk y with
        next := if code y = x.prev ∧ y.val ≠ 0 then x.next else (lk y).next
        prev := if code y = x.next ∧ y.val ≠ 0 then x.prev else (lk y).prev }) :
    Layout lk' (e.unlink x.dom x.prio t x.next) (rq.remove t) := by
  unfold RunQueueEnds.unlink
  subst hx
  obtain ⟨p, hp⟩ := priorityOf_of_mem (rq := rq) (tid := t) hc
  have hxd : (lk t).dom.val < 16 := (lk t).dom.val_lt
  have hxq : (lk t).prio.val < 256 := (lk t).prio.val_lt
  have hq0 := h.bucket _ _ hxd hxq
  have htb : t ∈ rq.toList.filter (inBucket lk (lk t).dom.val (lk t).prio.val) :=
    List.mem_filter.mpr ⟨(rq.mem_toList_iff_mem t).mpr hc, by simp [inBucket]⟩
  obtain ⟨A, B, hAB⟩ := List.append_of_mem htb
  have hndb : (A ++ t :: B).Nodup := hAB ▸ nodup_filter _ rq.toList_nodup
  have hnb : ∀ y, (code y = (lk t).prev ∨ code y = (lk t).next) →
      y ∈ rq.toList ∧ inBucket lk (lk t).dom.val (lk t).prio.val y = true := fun y hy =>
    List.mem_filter.mp (h.neighbour_mem hc hy)
  have hb : ∀ y, y ≠ t → ∀ d' p', inBucket lk' d' p' y = inBucket lk d' p' y := by
    intro y hy d' p'
    unfold inBucket; rw [ho y hy]
  -- the new heads
  have hH : ∀ d' p', (if (lk t).next = code t then e.setQueue (lk t).dom (lk t).prio 0
        else if e.first (lk t).dom (lk t).prio = code t then e.setQueue (lk t).dom (lk t).prio (lk t).next
        else e).headOf d' p' =
      if d' = (lk t).dom.val ∧ p' = (lk t).prio.val then
        (if (lk t).next = code t then 0
         else if e.headOf (lk t).dom.val (lk t).prio.val = code t then (lk t).next
         else e.headOf (lk t).dom.val (lk t).prio.val)
      else e.headOf d' p' := by
    intro d' p'
    by_cases h1 : (lk t).next = code t
    · rw [ite_eq_left h1, headOf_setQueue]
      split <;> simp
    · rw [ite_eq_right h1, headOf_setQueue_if]
      split
      · rfl
      · rfl
  refine ⟨fun y hy => ?_, fun y q hq => ?_, fun d' p' hd' hp' => ?_⟩
  · by_cases hyt : y = t
    · rw [hyt]; exact ht
    · rw [contains_remove, beq_false_of_ne hyt, Bool.not_false, Bool.and_true] at hy
      have hyn : ¬(y ∈ rq.toList) := fun hm => by
        rw [mem_iff_contains.mp ((rq.mem_toList_iff_mem y).mp hm)] at hy; cases hy
      rw [ho y hyt, ite_eq_right (fun c => hyn (hnb y (.inr c.1)).1),
        ite_eq_right (fun c => hyn (hnb y (.inl c.1)).1), h.link y hy]
  · rw [priorityOf_remove] at hq
    split at hq
    · cases hq
    · next hyt => rw [ho y hyt]; exact h.queued y q hq
  · rw [hH, toList_remove, List.filter_filter]
    have hf : rq.toList.filter (fun a => inBucket lk' d' p' a && decide (a ≠ t)) =
        (rq.toList.filter (inBucket lk d' p')).filter (fun a => decide (a ≠ t)) := by
      rw [List.filter_filter]
      refine filter_congr_mem (fun y _ => ?_)
      by_cases hyt : y = t
      · simp [hyt]
      · rw [hb y hyt, Bool.and_comm]
    rw [hf]
    by_cases hcc : d' = (lk t).dom.val ∧ p' = (lk t).prio.val
    · rw [ite_eq_left hcc, hcc.1, hcc.2, hAB, filter_ne_mid hndb]
      rw [hAB] at hq0
      have hne : ∀ z ∈ A ++ B, z ≠ t := by
        intro z hz hzt
        rw [← filter_ne_mid hndb] at hz
        exact absurd hzt (by simpa using (List.mem_filter.mp hz).2)
      have hz0 : ∀ z ∈ A ++ B, z.val ≠ 0 := fun z hz => hq0.ne_zero (by
        rcases List.mem_append.mp hz with hz | hz
        · exact List.mem_append_left _ hz
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hz))
      refine (isRing_unlink (nx := fun t => (lk t).next) (pv := fun t => (lk t).prev) hq0 hndb
        (fun z hz => ?_) (fun z hz => ?_)).2
      · show (lk' z).next = _
        rw [ho z (hne z hz)]; simp only [hz0 z hz, ne_eq, not_false_eq_true, and_true]
      · show (lk' z).prev = _
        rw [ho z (hne z hz)]; simp only [hz0 z hz, ne_eq, not_false_eq_true, and_true]
    · rw [ite_eq_right hcc]
      have hq := h.bucket d' p' hd' hp'
      have hnot : ∀ y, inBucket lk d' p' y = true →
          ¬(inBucket lk (lk t).dom.val (lk t).prio.val y = true) := fun y h1 h2 =>
        hcc (bucket_disjoint h2 h1)
      have hne : ∀ y ∈ rq.toList.filter (inBucket lk d' p'), y ≠ t := fun y hy hyt =>
        hnot y (List.mem_filter.mp hy).2 (by rw [hyt]; simp [inBucket])
      rw [List.filter_eq_self.mpr (fun y hy => decide_eq_true (hne y hy))]
      refine isRing_congr (fun y hy => ?_) (fun y hy => ?_) hq
      · show (lk' y).next = _
        rw [ho y (hne y hy)]
        exact ite_eq_right (fun c => hnot y (List.mem_filter.mp hy).2 (hnb y (.inl c.1)).2)
      · show (lk' y).prev = _
        rw [ho y (hne y hy)]
        exact ite_eq_right (fun c => hnot y (List.mem_filter.mp hy).2 (hnb y (.inr c.1)).2)

/-- **What the pick answers**: 0 exactly when no thread is queued in the domain;
otherwise a queued thread of the domain at a priority no other queued thread of
the domain exceeds, ahead of every other at that priority. -/
theorem Layout.pick_spec {lk e rq} (h : Layout lk e rq) (d : DomainId) :
    (e.pick d = 0 → ∀ t, rq.contains t = true → (lk t).dom ≠ d) ∧
    (e.pick d ≠ 0 → ∃ t r, e.pick d = code t ∧ rq.contains t = true ∧
      (lk t).dom = d ∧
      (∀ y, rq.contains y = true → (lk y).dom = d → (lk y).prio.val ≤ (lk t).prio.val) ∧
      rq.toList.filter (inBucket lk d.val (lk t).prio.val) = t :: r) := by
  have hd : d.val < 16 := d.val_lt
  have hdom : ∀ y, (lk y).dom = d ↔ (lk y).dom.val = d.val :=
    fun y => ⟨fun h => by rw [h], DomainId.ext⟩
  simp only [ne_eq, hdom]
  unfold RunQueueEnds.pick
  generalize d.val = d at *
  obtain ⟨h1, h2⟩ := e.topOf_spec d
  -- a queued thread of the domain makes its queue's head nonzero
  have key : ∀ y, rq.contains y = true → (lk y).dom.val = d →
      e.headOf d (lk y).prio.val ≠ 0 ∧ (lk y).prio.val < 256 := by
    intro y hy hyd
    obtain ⟨p, hp⟩ := priorityOf_of_mem (rq := rq) (tid := y) hy
    have hyq : (lk y).prio.val < 256 := (lk y).prio.val_lt
    have hq := h.bucket d _ hd hyq
    have hm : y ∈ rq.toList.filter (inBucket lk d (lk y).prio.val) :=
      List.mem_filter.mpr ⟨(rq.mem_toList_iff_mem y).mpr hy, by simp [inBucket, hyd]⟩
    refine ⟨fun hz => ?_, hyq⟩
    rw [hq.head_eq_zero_iff] at hz
    rw [hz] at hm; cases hm
  have hle : ∀ y, rq.contains y = true → (lk y).dom.val = d →
      e.topOf d < 256 ∧ (lk y).prio.val ≤ e.topOf d := by
    intro y hy hyd
    refine ⟨Nat.lt_of_not_le fun hc => (key y hy hyd).1 (h2 _ (.inr hc)),
      Nat.le_of_not_lt fun hc => (key y hy hyd).1 (h2 _ (.inl hc))⟩
  constructor
  · intro hz y hy hyd
    exact h1 (hle y hy hyd).1 hz
  · intro hz
    have ht : e.topOf d < 256 := Nat.lt_of_not_le fun hc => hz (h2 _ (.inr hc))
    have hq := h.bucket d _ hd ht
    cases hl : rq.toList.filter (inBucket lk d (e.topOf d)) with
    | nil =>
      rw [hl] at hq
      exact absurd hq.1 hz
    | cons t r =>
      have hm : t ∈ rq.toList.filter (inBucket lk d (e.topOf d)) := by rw [hl]; simp
      obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
      simp only [inBucket, Bool.and_eq_true, beq_iff_eq] at hm2
      have hct := (rq.mem_toList_iff_mem t).mp hm1
      refine ⟨t, r, ?_, hct, hm2.1, fun y hy hyd => hm2.2 ▸ (hle y hy hyd).2, hm2.2 ▸ hl⟩
      show e.headOf d (e.topOf d) = _
      rw [hq.1, hl]; simp

end RunQueue
end SeLe4n.Kernel
