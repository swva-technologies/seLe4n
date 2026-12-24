-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Scheduler.Operations.Core

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (bootCoreId)

/-- WS-H12b: `setCurrentThread` preserves `queueCurrentConsistent` under
dequeue-on-dispatch: after removing `tid` from the run queue,
`setCurrentThread (some tid)` establishes `tid ∉ runnable`. -/
theorem setCurrentThread_preserves_queueCurrentConsistent
    (st st' : SystemState)
    (tid : SeLe4n.ThreadId)
    (hNotMem : tid ∉ st.scheduler.runnable)
    (hStep : setCurrentThread (some tid) st = .ok ((), st')) :
    queueCurrentConsistent st'.scheduler := by
  simp [setCurrentThread] at hStep
  cases hStep
  simp only [queueCurrentConsistent, SchedulerState.setCurrentOnCore_currentOnCore_self,
    SchedulerState.runnable, SchedulerState.setCurrentOnCore_runQueueOnCore]
  rcases SeLe4n.ThreadId.linkNorm_some_cases tid with e | e <;> rw [e]
  · trivial
  · exact hNotMem

theorem setCurrentThread_some_preserves_currentThreadValid
    (st st' : SystemState)
    (tid : SeLe4n.ThreadId)
    (hObj : ∃ tcb : TCB, st.objects[tid.toObjId]? = some (.tcb tcb))
    (hStep : setCurrentThread (some tid) st = .ok ((), st')) :
    currentThreadValid st' := by
  simp [setCurrentThread] at hStep
  cases hStep
  simp only [currentThreadValid, SchedulerState.setCurrentOnCore_currentOnCore_self]
  rcases SeLe4n.ThreadId.linkNorm_some_cases tid with e | e <;> rw [e]
  · trivial
  · exact hObj

/-- AK2-B helper: `saveOutgoingContext` modifies only ONE object at
`outTid.toObjId` (updating its registerContext field). For any other ObjId,
the lookup is literally unchanged. -/
theorem saveOutgoingContext_preserves_lookup_of_ne
    (st : SystemState) (oid : SeLe4n.ObjId)
    (hNe : ∀ outTid, (st.scheduler.currentOnCore bootCoreId) = some outTid → outTid.toObjId ≠ oid)
    (hObjInv : st.objects.invExt) :
    (saveOutgoingContext st).objects[oid]? = st.objects[oid]? := by
  unfold saveOutgoingContext
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none => rfl
  | some outTid =>
      dsimp only
      exact SystemState.updateTcb_objects_ne _ _ _ _ (hNe outTid hCur) hObjInv

/-- AK2-B helper: `saveOutgoingContext` preserves SchedContext lookups.
Used to discharge the SchedContext arm of the weak frame lemma. -/
theorem saveOutgoingContext_preserves_schedContext_lookup
    (st : SystemState) (scId : SchedContextId) (sc : SchedContext)
    (hSc : st.objects[scId.toObjId]? = some (.schedContext sc))
    (hObjInv : st.objects.invExt) :
    (saveOutgoingContext st).objects[scId.toObjId]? = some (.schedContext sc) := by
  unfold saveOutgoingContext
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none => exact hSc
  | some outTid =>
      dsimp only
      by_cases hEq : outTid.toObjId = scId.toObjId
      · -- The rewrite fires only where the key holds a TCB, and this key holds
        -- a SchedContext — so on this branch the update is the identity.
        cases hOut : st.getTcb? outTid with
        | none => rw [SystemState.updateTcb_eq_self_of_none hOut]; exact hSc
        | some outTcb =>
            exfalso
            have hRaw := (SystemState.getTcb?_eq_some_iff st outTid outTcb).mp hOut
            rw [hEq, hSc] at hRaw
            cases hRaw
      · rw [SystemState.updateTcb_objects_ne _ _ _ _ hEq hObjInv]
        exact hSc

/-- X2-C: `restoreIncomingContext` preserves `domainSchedule`. -/
theorem restoreIncomingContext_preserves_domainSchedule
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    (restoreIncomingContext st tid).scheduler.domainSchedule = st.scheduler.domainSchedule := by
  unfold restoreIncomingContext SystemState.getTcb?
  split <;> simp

/-- WS-H12c: Frame theorem for `contextMatchesCurrent`. If a state transition
preserves `machine.regs`, `scheduler.current`, and the object at the current
thread's ID, then `contextMatchesCurrent` is preserved. This is the primary
mechanism for proving IPC and capability operations preserve the invariant:
they never modify register context or machine registers. -/
theorem contextMatchesCurrent_frame
    (st st' : SystemState)
    (hInv : contextMatchesCurrent st)
    (hMachine : st'.machine.regs = st.machine.regs)
    (hCurrent : (st'.scheduler.currentOnCore bootCoreId) = (st.scheduler.currentOnCore bootCoreId))
    (hObjects : ∀ tid, (st.scheduler.currentOnCore bootCoreId) = some tid →
      st'.objects[tid.toObjId]? = st.objects[tid.toObjId]?) :
    contextMatchesCurrent st' := by
  simp only [contextMatchesCurrent]
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    have : (st'.scheduler.currentOnCore bootCoreId) = none := by rw [hCurrent, hCur]
    simp [this]
  | some tid =>
    have hCur' : (st'.scheduler.currentOnCore bootCoreId) = some tid := by rw [hCurrent, hCur]
    have hObjEq := hObjects tid hCur
    -- Extract the content of hInv before simp modifies it
    simp only [contextMatchesCurrent, hCur] at hInv
    simp only [hCur']
    rw [hObjEq]
    cases hObj : st.objects[tid.toObjId]? with
    | none => simp
    | some obj =>
      cases obj with
      | tcb tcb =>
        simp only [hObj] at hInv
        simp only
        rw [hMachine]; exact hInv
      | _ => simp

/-- Z4-S1: `refillSchedContext` is a no-op when the ObjId doesn't map to a
SchedContext (defensive fallback). -/
theorem refillSchedContext_noop
    (st : SystemState) (scId : SeLe4n.SchedContextId) (now : UInt64)
    (hNone : ∀ sc, st.objects[scId.toObjId]? ≠ some (.schedContext sc)) :
    refillSchedContext st scId now = st := by
  -- The refill is a typed update, which is the identity exactly when the typed
  -- lookup answers `none`; the raw hypothesis is what rules out its `some` arm.
  have hNone' : st.getSchedContext? scId = none := by
    cases h : st.getSchedContext? scId with
    | none => rfl
    | some sc =>
      exact absurd ((SystemState.getSchedContext?_eq_some_iff st scId sc).mp h) (hNone sc)
  unfold refillSchedContext
  exact SystemState.updateSchedContext_eq_self_of_none hNone' _

/-- Z4-Q2 (substantive): a tick that does not use the head up
(`SchedContext.tickExhausts`) leaves the SchedContext with `budgetRemaining > 0`
(WS-ZA ZA6.4: the charge is seL4-MCS's `refill_budget_check`).  Proves the CBS
budget accounting maintains the `budgetPositive` invariant through normal ticks. -/
theorem chargeBudget_positive_of_not_exhausted (sc : SchedContext) (start now : UInt64)
    (h : sc.tickExhausts start = false) :
    (sc.chargeBudget start 1 now).budgetRemaining.val > 0 :=
  sc.chargeBudget_tick_pos start now h

/-- Z4-T2: Removing a thread from the runnable list preserves `budgetPositive`
for remaining threads. Under dequeue-on-dispatch, the dequeued thread exits
the ∀-quantifier domain, so the invariant holds for the smaller set. -/
theorem budgetPositive_subset
    (st : SystemState)
    (hBp : budgetPositive st)
    (tid : SeLe4n.ThreadId) :
    ∀ tid', tid' ∈ st.scheduler.runnable → tid' ≠ tid →
      match st.getTcb? tid' with
      | some tcb =>
        match tcb.schedContextBinding with
        | .unbound => True
        | .bound scId | .donated scId _ =>
          match st.getSchedContext? scId with
          | some sc => sc.budgetRemaining.val > 0
          | none => True
      | none => True :=
  fun tid' hMem' _ => hBp tid' hMem'

