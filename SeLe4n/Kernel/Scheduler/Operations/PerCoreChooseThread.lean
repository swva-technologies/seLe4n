-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Scheduler.Operations.Selection
import SeLe4n.Kernel.Scheduler.Invariant.PerCore
import SeLe4n.Kernel.Concurrency.Locks.RwLock
import SeLe4n.Kernel.Concurrency.Locks.Kind
-- WS-RR RR7.11: `maxLockSetSize`, so the `_size_le_maxLockSetSize` theorems
-- below can state the bound their names claim rather than the numeral it holds.
import SeLe4n.Kernel.Concurrency.Locks.LockSet
import SeLe4n.Kernel.Scheduler.SchedFootprint

/-!
# Per-core thread selection: lock-set, independence, soundness

The selection `chooseThreadEffectiveOnCore` lives in
`Scheduler.Operations.Selection`: it picks the head of the highest non-empty
ready queue of the core's active domain, in constant time, and selects it where
it holds budget (seL4's `chooseThread`).  This module proves what it does:

* the read-only lock footprint (`chooseThreadEffectiveOnCoreLockSet`);
* per-core independence: the selection on core `c` reads the object store and
  `c`'s own ready-queue ends and active domain
  (`chooseThreadEffectiveOnCore_frame`);
* soundness: the selected thread is queued on `c`, in the active domain, and
  holds budget;
* optimality: no queued thread of the active domain has a higher priority, and
  the selected thread is the first queued of its band
  (`chooseThreadEffectiveOnCore_selects_highest`,
  `chooseThreadEffectiveOnCore_selects_first`);
* completeness: nothing is selected only where no thread of the active domain is
  queued, or the queue's head holds no budget and leaves the queue at the end of
  the scheduling point (`chooseThreadEffectiveOnCore_none_cases`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (numCores CoreId bootCoreId allCores
  LockKey)

-- ============================================================================
-- §1  The selection's lock-set
-- ============================================================================

set_option compiler.extract_closed false in
/-- The lock footprint of `chooseThreadEffectiveOnCore c`: the object store,
read for the picked thread's TCB and scheduling context, and core `c`'s run
queue, read for its ends and active domain; in the kernel's lock order, object
domain first. -/
noncomputable def chooseThreadEffectiveOnCoreLockSet (c : CoreId) :
    List (LockKey × Concurrency.AccessMode) :=
  [ (LockKey.objStore, .read)
  , (LockKey.runQueue c, .read) ]

@[simp] theorem chooseThreadEffectiveOnCoreLockSet_length (c : CoreId) :
    (chooseThreadEffectiveOnCoreLockSet c).length = 2 := rfl

/-- The selection is a pure read: every lock of its footprint is taken in read
mode. -/
theorem chooseThreadEffectiveOnCoreLockSet_read_only (c : CoreId) :
    ∀ p ∈ chooseThreadEffectiveOnCoreLockSet c, p.2 = Concurrency.AccessMode.read := by
  intro p hp
  simp only [chooseThreadEffectiveOnCoreLockSet, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with h | h <;> subst h <;> rfl

/-- The object-store read lock guards the picked thread's TCB and scheduling
context. -/
theorem chooseThreadEffectiveOnCoreLockSet_contains_objStore_read (c : CoreId) :
    (LockKey.objStore, Concurrency.AccessMode.read)
      ∈ chooseThreadEffectiveOnCoreLockSet c := by
  simp [chooseThreadEffectiveOnCoreLockSet]

/-- Core `c`'s run-queue read lock is in the footprint. -/
theorem chooseThreadEffectiveOnCoreLockSet_contains_runQueue_read (c : CoreId) :
    (LockKey.runQueue c, Concurrency.AccessMode.read)
      ∈ chooseThreadEffectiveOnCoreLockSet c := by
  simp [chooseThreadEffectiveOnCoreLockSet]

/-- The footprint names each lock once. -/
theorem chooseThreadEffectiveOnCoreLockSet_keys_nodup (c : CoreId) :
    ((chooseThreadEffectiveOnCoreLockSet c).map (·.1)).Nodup := by
  simp [chooseThreadEffectiveOnCoreLockSet]

-- ============================================================================
-- §2  Per-core independence
-- ============================================================================

/-- `hasSufficientBudget` reads the state only through the object store. -/
theorem hasSufficientBudget_objects_congr (s₁ s₂ : SystemState) (tcb : TCB)
    (h : s₁.objects = s₂.objects) :
    hasSufficientBudget s₁ tcb = hasSufficientBudget s₂ tcb := by
  unfold hasSufficientBudget SystemState.getSchedContext?
  rw [h]

/-- The selection word reads the object store and core `c`'s ends and active
domain, and nothing else. -/
theorem chooseThreadEffectiveOnCoreCode_frame (s₁ s₂ : SystemState) (c : CoreId)
    (hObj : s₁.objects = s₂.objects)
    (hE : s₁.scheduler.runQueueEndsOnCore c = s₂.scheduler.runQueueEndsOnCore c)
    (hAD : s₁.scheduler.activeDomainOnCore c = s₂.scheduler.activeDomainOnCore c) :
    chooseThreadEffectiveOnCoreCode s₁ c = chooseThreadEffectiveOnCoreCode s₂ c := by
  have hT : ∀ t, s₁.getTcb? t = s₂.getTcb? t := fun t => by
    unfold SystemState.getTcb?; rw [hObj]
  unfold chooseThreadEffectiveOnCoreCode
  simp only [hE, hAD, hT, hasSufficientBudget_objects_congr s₁ s₂ _ hObj]

/-- **Per-core independence.**  Two states that agree on the object store and on
core `c`'s ready-queue ends and active domain agree on `c`'s selection, whatever
every other core's scheduler state holds. -/
theorem chooseThreadEffectiveOnCore_frame (s₁ s₂ : SystemState) (c : CoreId)
    (hObj : s₁.objects = s₂.objects)
    (hE : s₁.scheduler.runQueueEndsOnCore c = s₂.scheduler.runQueueEndsOnCore c)
    (hAD : s₁.scheduler.activeDomainOnCore c = s₂.scheduler.activeDomainOnCore c) :
    chooseThreadEffectiveOnCore s₁ c = chooseThreadEffectiveOnCore s₂ c := by
  unfold chooseThreadEffectiveOnCore
  rw [chooseThreadEffectiveOnCoreCode_frame s₁ s₂ c hObj hE hAD]

/-- The selection reads the threads' links and the core's ends, never the ghost
queue, so writing any core's ghost queue leaves it unchanged. -/
theorem chooseThreadEffectiveOnCore_independent_of_setRunQueueOnCore
    (s : SystemState) (c c' : CoreId) (rq : RunQueue) :
    chooseThreadEffectiveOnCore
        { s with scheduler := s.scheduler.setRunQueueOnCore c' rq } c
      = chooseThreadEffectiveOnCore s c :=
  chooseThreadEffectiveOnCore_frame _ _ c rfl rfl
    (SchedulerState.setRunQueueOnCore_activeDomainOnCore s.scheduler c' c rq)

/-- Another core's ready-queue ends are no part of core `c`'s selection. -/
theorem chooseThreadEffectiveOnCore_independent_of_setRunQueueEndsOnCore
    (s : SystemState) (c c' : CoreId) (e : RunQueueEnds) (h : c ≠ c') :
    chooseThreadEffectiveOnCore
        { s with scheduler := s.scheduler.setRunQueueEndsOnCore c' e } c
      = chooseThreadEffectiveOnCore s c :=
  chooseThreadEffectiveOnCore_frame _ _ c rfl
    (SchedulerState.setRunQueueEndsOnCore_runQueueEndsOnCore_ne _ _ _ _ (Ne.symm h)) rfl

/-- Another core's active domain is no part of core `c`'s selection. -/
theorem chooseThreadEffectiveOnCore_independent_of_setActiveDomainOnCore
    (s : SystemState) (c c' : CoreId) (d : SeLe4n.DomainId) (h : c ≠ c') :
    chooseThreadEffectiveOnCore
        { s with scheduler := s.scheduler.setActiveDomainOnCore c' d } c
      = chooseThreadEffectiveOnCore s c :=
  chooseThreadEffectiveOnCore_frame _ _ c rfl rfl
    (SchedulerState.setActiveDomainOnCore_activeDomainOnCore_ne s.scheduler c' c d (Ne.symm h))

/-- The selection does not read the current slot of any core: the current thread
is a consequence of selection, never an input to it. -/
theorem chooseThreadEffectiveOnCore_independent_of_setCurrentOnCore
    (s : SystemState) (c c' : CoreId) (v : Option SeLe4n.ThreadId) :
    chooseThreadEffectiveOnCore
        { s with scheduler := s.scheduler.setCurrentOnCore c' v } c
      = chooseThreadEffectiveOnCore s c :=
  chooseThreadEffectiveOnCore_frame _ _ c rfl rfl
    (SchedulerState.setCurrentOnCore_activeDomainOnCore s.scheduler c' c v)

-- ============================================================================
-- §3  Soundness
-- ============================================================================

/-- The selection never refuses. -/
theorem chooseThreadEffectiveOnCore_ne_error (st : SystemState) (c : CoreId)
    (e : KernelError) : chooseThreadEffectiveOnCore st c ≠ .error e := by
  unfold chooseThreadEffectiveOnCore; split <;> exact fun h => by cases h

/-- A selection of `tid` is the selection word `tid`, which is not the empty
word. -/
theorem chooseThreadEffectiveOnCore_some_iff (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) :
    chooseThreadEffectiveOnCore st c = .ok (some tid) ↔
      chooseThreadEffectiveOnCoreCode st c = tid.word ∧ tid.word ≠ 0 := by
  unfold chooseThreadEffectiveOnCore
  by_cases hk : chooseThreadEffectiveOnCoreCode st c = 0
  · rw [ite_eq_left hk, hk]
    exact ⟨fun h => (nomatch (Except.ok.inj h)), fun h => absurd h.1.symm h.2⟩
  · rw [ite_eq_right hk]
    constructor
    · intro h; cases h; exact ⟨rfl, hk⟩
    · intro h; rw [h.1]

/-- The chosen thread is no reserved id. -/
theorem chooseThreadEffectiveOnCore_some_ne_reserved
    (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (h : chooseThreadEffectiveOnCore st c = .ok (some tid)) : tid ≠ ⟨0⟩ := by
  intro e; subst e
  exact ((chooseThreadEffectiveOnCore_some_iff st c _).mp h).2 rfl

/-- **The budget filter.**  The selected thread is stored, holds budget, and is
in core `c`'s active domain. -/
theorem chooseThreadEffectiveOnCore_selected_has_budget
    (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (h : chooseThreadEffectiveOnCore st c = .ok (some tid)) :
    ∃ tcb : TCB, st.getTcb? tid = some tcb
      ∧ hasSufficientBudget st tcb = true
      ∧ tcb.domain = st.scheduler.activeDomainOnCore c := by
  obtain ⟨hK, h0⟩ := (chooseThreadEffectiveOnCore_some_iff st c tid).mp h
  obtain ⟨_, tcb, hT, hD, hB⟩ := chooseThreadEffectiveOnCoreCode_ne_zero h0 hK
  exact ⟨tcb, hT, hB, hD⟩

/-- **What the selection is**, where the threads' links agree with core `c`'s
queue: a queued thread of the active domain, of a priority no queued thread of
that domain exceeds, first queued of its band. -/
theorem chooseThreadEffectiveOnCore_some_spec
    (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (hR : st.runQueueRefinedOnCore c)
    (h : chooseThreadEffectiveOnCore st c = .ok (some tid)) :
    (st.scheduler.runQueueOnCore c).contains tid = true ∧
    (st.runLinkOn c tid).dom = st.scheduler.activeDomainOnCore c ∧
    (∀ y, (st.scheduler.runQueueOnCore c).contains y = true →
      (st.runLinkOn c y).dom = st.scheduler.activeDomainOnCore c →
      (st.runLinkOn c y).prio.val ≤ (st.runLinkOn c tid).prio.val) ∧
    ∃ r, (st.scheduler.runQueueOnCore c).toList.filter
      (RunQueue.inBucket (st.runLinkOn c) (st.scheduler.activeDomainOnCore c).val
        (st.runLinkOn c tid).prio.val) = tid :: r := by
  obtain ⟨hK, h0⟩ := (chooseThreadEffectiveOnCore_some_iff st c tid).mp h
  obtain ⟨hP, _⟩ := chooseThreadEffectiveOnCoreCode_ne_zero h0 hK
  obtain ⟨t, r, hE, hC, hD, hM, hF⟩ :=
    (hR.pick_spec (d := st.scheduler.activeDomainOnCore c)).2 (hP ▸ h0)
  have hEq : t = tid := by
    cases t; cases tid; exact congrArg SeLe4n.ThreadId.mk (hE.symm.trans hP.symm)
  subst hEq
  exact ⟨hC, hD, hM, r, hF⟩

/-- The selected thread is a genuine member of core `c`'s run queue. -/
theorem chooseThreadEffectiveOnCore_some_mem_runQueueOnCore
    (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (hR : st.runQueueRefinedOnCore c)
    (h : chooseThreadEffectiveOnCore st c = .ok (some tid)) :
    tid ∈ (st.scheduler.runQueueOnCore c).toList :=
  (RunQueue.mem_toList_iff_mem _ _).2
    (chooseThreadEffectiveOnCore_some_spec st c tid hR h).1

/-- A queued thread's recorded domain is its own. -/
theorem runLinkOn_dom_of_contains {st : SystemState} {c : CoreId} {y : SeLe4n.ThreadId}
    {tcb : TCB} (hR : st.runQueueRefinedOnCore c)
    (hC : (st.scheduler.runQueueOnCore c).contains y = true)
    (hT : st.getTcb? y = some tcb) : (st.runLinkOn c y).dom = tcb.domain := by
  have hQ : (st.runLinkOn c y).queued = true := by rw [hR.contains]; exact hC
  unfold SystemState.runLinkOn at hQ ⊢
  rw [hT] at hQ ⊢
  dsimp only at hQ ⊢
  unfold TCB.runLinkOn at hQ ⊢
  split at hQ
  · rename_i h; rw [ite_eq_left h]; rfl
  · exact absurd hQ Bool.false_ne_true

/-- A queued thread's recorded priority is the queue's. -/
theorem runLinkOn_prio_of_match {st : SystemState} {c : CoreId} {y : SeLe4n.ThreadId}
    {tcb : TCB} (hR : st.runQueueRefinedOnCore c) (hPM : schedulerPriorityMatchOnCore st c)
    (hC : (st.scheduler.runQueueOnCore c).contains y = true)
    (hT : st.getTcb? y = some tcb) : (st.runLinkOn c y).prio = tcb.priority := by
  have h1 := hPM y hC
  rw [hT] at h1
  have h2 := hR.priorityOf y
  rw [h1] at h2
  have hQ : (st.runLinkOn c y).queued = true := by rw [hR.contains]; exact hC
  simp only [hQ, ite_true] at h2
  exact Option.some.inj h2

/-- **Optimality.**  No thread queued on core `c` in its active domain has a
higher priority than the selected one, whether or not it holds budget. -/
theorem chooseThreadEffectiveOnCore_selects_highest
    (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId) (selTcb : TCB)
    (hR : st.runQueueRefinedOnCore c) (hPM : schedulerPriorityMatchOnCore st c)
    (hSel : chooseThreadEffectiveOnCore st c = .ok (some tid))
    (hSelTcb : st.getTcb? tid = some selTcb) :
    ∀ t ∈ (st.scheduler.runQueueOnCore c).toList, ∀ tcb : TCB,
      st.getTcb? t = some tcb →
      tcb.domain = st.scheduler.activeDomainOnCore c →
        tcb.priority.val ≤ selTcb.priority.val := by
  intro t ht tcb hT hD
  have hC := (RunQueue.mem_toList_iff_mem _ _).1 ht
  obtain ⟨hC', _, hM, _⟩ := chooseThreadEffectiveOnCore_some_spec st c tid hR hSel
  have h := hM t hC ((runLinkOn_dom_of_contains hR hC hT).trans hD)
  rwa [runLinkOn_prio_of_match hR hPM hC hT, runLinkOn_prio_of_match hR hPM hC' hSelTcb] at h

/-- **First in, first out.**  The selected thread stands before every other
queued thread of its domain and priority. -/
theorem chooseThreadEffectiveOnCore_selects_first
    (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (hR : st.runQueueRefinedOnCore c)
    (hSel : chooseThreadEffectiveOnCore st c = .ok (some tid)) :
    ((st.scheduler.runQueueOnCore c).toList.filter
      (RunQueue.inBucket (st.runLinkOn c) (st.scheduler.activeDomainOnCore c).val
        (st.runLinkOn c tid).prio.val)).head? = some tid := by
  obtain ⟨_, _, _, r, hF⟩ := chooseThreadEffectiveOnCore_some_spec st c tid hR hSel
  rw [hF]; rfl

/-- The selection only picks a thread in the core's active domain. -/
theorem chooseThreadEffectiveOnCore_respects_activeDomain
    (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hSel : chooseThreadEffectiveOnCore st c = .ok (some tid))
    (hTcb : st.getTcb? tid = some tcb) :
    tcb.domain = st.scheduler.activeDomainOnCore c := by
  obtain ⟨tcb', hT, _, hD⟩ := chooseThreadEffectiveOnCore_selected_has_budget st c tid hSel
  rw [hTcb] at hT; cases hT; exact hD

-- ============================================================================
-- §4  Completeness
-- ============================================================================

/-- **Nothing is selected for one of two reasons**: no queued thread is in the
active domain, or the first thread of the highest queue holds no budget, and the
scheduling point takes it off the queue (`parkUnfundedHeadOnCore`). -/
theorem chooseThreadEffectiveOnCore_none_cases
    (st : SystemState) (c : CoreId)
    (hR : st.runQueueRefinedOnCore c) (hRunnable : runnableThreadsAreTCBsOnCore st c)
    (h : chooseThreadEffectiveOnCore st c = .ok none) :
    (∀ t ∈ (st.scheduler.runQueueOnCore c).toList, ∀ tcb : TCB, st.getTcb? t = some tcb →
      tcb.domain ≠ st.scheduler.activeDomainOnCore c) ∨
    ∃ t ∈ (st.scheduler.runQueueOnCore c).toList, unfundedHeadCodeOnCore st c = t.word ∧
      t.word ≠ 0 ∧ ∃ tcb, st.getTcb? t = some tcb ∧ hasSufficientBudget st tcb = false := by
  have hK : chooseThreadEffectiveOnCoreCode st c = 0 := by
    unfold chooseThreadEffectiveOnCore at h
    by_cases hk : chooseThreadEffectiveOnCoreCode st c = 0
    · exact hk
    · rw [ite_eq_right hk] at h; cases h
  have hS := hR.pick_spec (d := st.scheduler.activeDomainOnCore c)
  by_cases hP : (st.scheduler.runQueueEndsOnCore c).pick (st.scheduler.activeDomainOnCore c) = 0
  · refine .inl fun t ht tcb hT hD => ?_
    have hC := (RunQueue.mem_toList_iff_mem _ _).1 ht
    exact hS.1 hP t hC ((runLinkOn_dom_of_contains hR hC hT).trans hD)
  · obtain ⟨t, r, hE, hC, hD, _, _⟩ := hS.2 hP
    have hMem := (RunQueue.mem_toList_iff_mem _ t).2 hC
    obtain ⟨tcb, hT⟩ := hRunnable t hMem
    have hD' := (runLinkOn_dom_of_contains hR hC hT).symm.trans hD
    have hw : (st.scheduler.runQueueEndsOnCore c).pick (st.scheduler.activeDomainOnCore c)
        = t.word := hE
    rw [hw] at hP
    have hB : hasSufficientBudget st tcb = false := by
      cases hB : hasSufficientBudget st tcb with
      | false => rfl
      | true =>
        unfold chooseThreadEffectiveOnCoreCode at hK
        have hT' : st.getTcb? ⟨t.word⟩ = some tcb := hT
        simp only [hw, ite_eq_right hP, hT', hD', hB, and_self, ite_true] at hK
        exact absurd hK hP
    refine .inr ⟨t, hMem, ?_, hP, tcb, hT, hB⟩
    unfold unfundedHeadCodeOnCore
    have hT' : st.getTcb? ⟨t.word⟩ = some tcb := hT
    simp only [hw, ite_eq_right hP, hT', hB, Bool.false_eq_true, ite_false]

/-- Where the head of the queue holds budget, nothing is selected only where no
thread of the active domain is queued. -/
theorem chooseThreadEffectiveOnCore_none_no_eligible
    (st : SystemState) (c : CoreId)
    (hR : st.runQueueRefinedOnCore c) (hRunnable : runnableThreadsAreTCBsOnCore st c)
    (hHead : unfundedHeadCodeOnCore st c = 0)
    (h : chooseThreadEffectiveOnCore st c = .ok none) :
    ∀ tid ∈ (st.scheduler.runQueueOnCore c).toList, ∀ tcb : TCB,
      st.getTcb? tid = some tcb →
      tcb.domain ≠ st.scheduler.activeDomainOnCore c := by
  rcases chooseThreadEffectiveOnCore_none_cases st c hR hRunnable h with h1 | ⟨t, _, hE, h0, _⟩
  · exact h1
  · exact absurd (hE.symm.trans hHead) h0

-- ============================================================================
-- §5  Decidability of the selection result
-- ============================================================================

/-- "Core `c`'s selection picks `tid`". -/
def chooseThreadEffectiveOnCoreSelects (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : Prop :=
  chooseThreadEffectiveOnCore st c = .ok (some tid)

noncomputable instance (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId) :
    Decidable (chooseThreadEffectiveOnCoreSelects st c tid) :=
  match h : chooseThreadEffectiveOnCore st c with
  | .ok (some t) =>
      if ht : t = tid then .isTrue (by simp [chooseThreadEffectiveOnCoreSelects, h, ht])
      else .isFalse (by simp [chooseThreadEffectiveOnCoreSelects, h, ht])
  | .ok none => .isFalse (by simp [chooseThreadEffectiveOnCoreSelects, h])
  | .error e => .isFalse (by simp [chooseThreadEffectiveOnCoreSelects, h])

/-- "Core `c`'s selection picks no thread". -/
def chooseThreadEffectiveOnCoreIdleFallback (st : SystemState) (c : CoreId) : Prop :=
  chooseThreadEffectiveOnCore st c = .ok none

noncomputable instance (st : SystemState) (c : CoreId) :
    Decidable (chooseThreadEffectiveOnCoreIdleFallback st c) :=
  match h : chooseThreadEffectiveOnCore st c with
  | .ok none => .isTrue (by simp [chooseThreadEffectiveOnCoreIdleFallback, h])
  | .ok (some t) => .isFalse (by simp [chooseThreadEffectiveOnCoreIdleFallback, h])
  | .error e => .isFalse (by simp [chooseThreadEffectiveOnCoreIdleFallback, h])

end SeLe4n.Kernel
