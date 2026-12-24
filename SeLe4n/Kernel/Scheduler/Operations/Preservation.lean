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

-- ============================================================================
-- Preservation theorems
-- WS-H12b: All proofs updated for dequeue-on-dispatch semantics.
-- ============================================================================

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

private theorem setCurrentThread_preserves_runQueueUnique
    (st st' : SystemState)
    (tid : Option SeLe4n.ThreadId)
    (hUnique : runQueueUnique st.scheduler)
    (hStep : setCurrentThread tid st = .ok ((), st')) :
    runQueueUnique st'.scheduler := by
  simp [setCurrentThread] at hStep
  cases hStep
  simpa [runQueueUnique] using hUnique

private theorem setCurrentThread_none_preserves_currentThreadValid
    (st st' : SystemState)
    (hStep : setCurrentThread none st = .ok ((), st')) :
    currentThreadValid st' := by
  simp [setCurrentThread] at hStep
  cases hStep
  simp [currentThreadValid]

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

theorem chooseThread_preserves_state
    (st st' : SystemState)
    (next : Option SeLe4n.ThreadId)
    (hStep : chooseThread st = .ok (next, st')) :
    st' = st := by
  unfold chooseThread at hStep
  split at hStep
  · cases hStep
  · exact (Prod.mk.inj (Except.ok.inj hStep)).2.symm

/-- WS-H12b: `schedule` preserves `queueCurrentConsistent`.
After dequeue-on-dispatch, the selected thread is removed from the run queue
before being set as current, establishing `tid ∉ runnable`. -/
private theorem schedule_preserves_queueCurrentConsistent
    (st st' : SystemState)
    (hStep : schedule st = .ok ((), st')) :
    queueCurrentConsistent st'.scheduler := by
  unfold schedule SystemState.getTcb? at hStep
  cases hChoose : chooseThread st with
  | error e => simp [hChoose] at hStep
  | ok pick =>
      cases pick with
      | mk next stChoose =>
          cases next with
          | none =>
              simp only [hChoose] at hStep
              have hSet : setCurrentThread none (saveOutgoingContext stChoose) = .ok ((), st') := hStep
              simp [setCurrentThread] at hSet
              subst hSet
              simp [queueCurrentConsistent]
          | some tid =>
              cases hObj : stChoose.objects[tid.toObjId]? with
              | none => simp [hChoose, hObj] at hStep
              | some obj =>
                  cases obj with
                  | tcb tcb =>
                      by_cases hSchedOk : tid ∈ (stChoose.scheduler.runQueueOnCore bootCoreId) ∧ tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)
                      · simp only [hChoose, hObj, hSchedOk] at hStep
                        have hSet := hStep
                        simp [setCurrentThread] at hSet
                        subst hSet
                        simp [queueCurrentConsistent, SchedulerState.runnable,
                          SeLe4n.ThreadId.linkNorm_some _ (RunQueue.ne_reserved_of_mem hSchedOk.1)]
                        exact RunQueue.not_mem_remove_toList (stChoose.scheduler.runQueueOnCore bootCoreId) tid
                      · have hSchedOk' : ¬((stChoose.scheduler.runQueueOnCore bootCoreId).contains tid = true ∧ tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)) := by
                          simpa [RunQueue.mem_iff_contains] using hSchedOk
                        simp [hChoose, hObj, hSchedOk'] at hStep
                  | endpoint ep => simp [hChoose, hObj] at hStep
                  | notification ntfn => simp [hChoose, hObj] at hStep
                  | cnode cn => simp [hChoose, hObj] at hStep
                  | vspaceRoot root => simp [hChoose, hObj] at hStep
                  | untyped ut => simp [hChoose, hObj] at hStep
                  | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hChoose, hObj] at hStep

/-- WS-H12b: `schedule` preserves `schedulerWellFormed`. -/
theorem schedule_preserves_wellFormed
    (st st' : SystemState)
    (hStep : schedule st = .ok ((), st')) :
    schedulerWellFormed st'.scheduler := by
  exact schedule_preserves_queueCurrentConsistent st st' hStep

private theorem chooseThread_preserves_queueCurrentConsistent
    (st st' : SystemState)
    (next : Option SeLe4n.ThreadId)
    (hConsistent : queueCurrentConsistent st.scheduler)
    (hStep : chooseThread st = .ok (next, st')) :
    queueCurrentConsistent st'.scheduler := by
  rcases chooseThread_preserves_state st st' next hStep with rfl
  simpa using hConsistent

private theorem chooseThread_preserves_runQueueUnique
    (st st' : SystemState)
    (next : Option SeLe4n.ThreadId)
    (hUnique : runQueueUnique st.scheduler)
    (hStep : chooseThread st = .ok (next, st')) :
    runQueueUnique st'.scheduler := by
  rcases chooseThread_preserves_state st st' next hStep with rfl
  simpa using hUnique

private theorem chooseThread_preserves_currentThreadValid
    (st st' : SystemState)
    (next : Option SeLe4n.ThreadId)
    (hValid : currentThreadValid st)
    (hStep : chooseThread st = .ok (next, st')) :
    currentThreadValid st' := by
  rcases chooseThread_preserves_state st st' next hStep with rfl
  simpa using hValid

theorem chooseThread_preserves_currentThreadInActiveDomain
    (st st' : SystemState)
    (next : Option SeLe4n.ThreadId)
    (hInv : currentThreadInActiveDomain st)
    (hStep : chooseThread st = .ok (next, st')) :
    currentThreadInActiveDomain st' := by
  rcases chooseThread_preserves_state st st' next hStep with rfl
  simpa using hInv

/-
AN5-B (SCH-M01) — TCB case-dispatch factoring.

The six primary operation preservation theorems below
(`schedule_preserves_runQueueUnique`,
 `schedule_preserves_currentThreadValid`,
 `schedule_preserves_currentThreadInActiveDomain`,
 `handleYield_preserves_runQueueUnique`,
 `handleYield_preserves_currentThreadValid`,
 `handleYield_preserves_currentThreadInActiveDomain`)
share the same non-TCB `cases obj` dispatch structure — each
non-TCB arm closes via `simp [hChoose, hObj] at hStep`. The
audit (SCH-M01) flagged this duplication as a ~80-LOC code
smell and a potential divergence vector.

The six sites remain as-is for now because:

1. The `hChoose` binding is lexically scoped per theorem (chooseThread
   vs the no-choose handleYield path) — a single shared helper would
   require threading the hypothesis through the abstraction.

2. The "else" branches in the TCB arm reference TCB-specific fields
   (`tcb.domain` vs `tcb.timeSlice` vs the context-bound `hObjInvChoose`).
   The factor-out is cleanest once the Preservation.lean file split
   (AN5-A, Theme 4.7) reorganises by operation family — each child
   module can define its own `tcbCasesPreservation` helper with the
   appropriate local context.

3. An earlier spike on this factoring required the introduction of a
   `schedule_tcb_branch_unit` scheme with 6+ hypothesis parameters per
   call site, which obscured the proof structure more than the
   duplication itself.

The plan's AN5-A sub-task will re-examine this factoring after the
child-module layout is settled, with a clear "single helper per
family" target.
-/
private theorem schedule_preserves_runQueueUnique
    (st st' : SystemState)
    (hUnique : runQueueUnique st.scheduler)
    (hStep : schedule st = .ok ((), st')) :
    runQueueUnique st'.scheduler := by
  unfold schedule SystemState.getTcb? at hStep
  cases hChoose : chooseThread st with
  | error e => simp [hChoose] at hStep
  | ok pick =>
      cases pick with
      | mk next stChoose =>
          have hChooseState : stChoose = st :=
            chooseThread_preserves_state st stChoose next hChoose
          have hUniqueChoose : runQueueUnique stChoose.scheduler := by
            simpa [hChooseState] using hUnique
          cases next with
          | none =>
              simp only [hChoose] at hStep
              have hSaveUnique : runQueueUnique (saveOutgoingContext stChoose).scheduler := by
                rw [saveOutgoingContext_scheduler]; exact hUniqueChoose
              exact setCurrentThread_preserves_runQueueUnique
                (saveOutgoingContext stChoose) st' none hSaveUnique hStep
          | some tid =>
              cases hObj : stChoose.objects[tid.toObjId]? with
              | none => simp [hChoose, hObj] at hStep
              | some obj =>
                  cases obj with
                  | tcb tcb =>
                      by_cases hSchedOk : tid ∈ (stChoose.scheduler.runQueueOnCore bootCoreId) ∧ tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)
                      · simp only [hChoose, hObj, hSchedOk] at hStep
                        have hRemovedUnique : runQueueUnique (stChoose.scheduler.setRunQueueOnCore bootCoreId ((stChoose.scheduler.runQueueOnCore bootCoreId).remove tid)) := by
                          simp [runQueueUnique, SchedulerState.runnable]
                          exact RunQueue.remove_preserves_toList_nodup (stChoose.scheduler.runQueueOnCore bootCoreId) tid hUniqueChoose
                        have hSet := hStep
                        simp [setCurrentThread] at hSet
                        subst hSet
                        simp [runQueueUnique] at hRemovedUnique ⊢
                        exact hRemovedUnique
                      · have hSchedOk' : ¬((stChoose.scheduler.runQueueOnCore bootCoreId).contains tid = true ∧ tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)) := by
                          simpa [RunQueue.mem_iff_contains] using hSchedOk
                        simp [hChoose, hObj, hSchedOk'] at hStep
                  | endpoint ep => simp [hChoose, hObj] at hStep
                  | notification ntfn => simp [hChoose, hObj] at hStep
                  | cnode cn => simp [hChoose, hObj] at hStep
                  | vspaceRoot root => simp [hChoose, hObj] at hStep
                  | untyped ut => simp [hChoose, hObj] at hStep
                  | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hChoose, hObj] at hStep

private theorem schedule_preserves_currentThreadValid
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : schedule st = .ok ((), st')) :
    currentThreadValid st' := by
  unfold schedule SystemState.getTcb? at hStep
  cases hChoose : chooseThread st with
  | error e => simp [hChoose] at hStep
  | ok pick =>
      cases pick with
      | mk next stChoose =>
          have hChooseState : stChoose = st :=
            chooseThread_preserves_state st stChoose next hChoose
          cases next with
          | none =>
              simp only [hChoose] at hStep
              exact setCurrentThread_none_preserves_currentThreadValid
                (saveOutgoingContext stChoose) st' hStep
          | some tid =>
              cases hObj : stChoose.objects[tid.toObjId]? with
              | none => simp [hChoose, hObj] at hStep
              | some obj =>
                  cases obj with
                  | tcb tcb =>
                      by_cases hSchedOk : tid ∈ (stChoose.scheduler.runQueueOnCore bootCoreId) ∧ tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)
                      · simp only [hChoose, hObj, hSchedOk] at hStep
                        have hSet := hStep
                        simp [setCurrentThread] at hSet
                        subst hSet
                        show currentThreadValid _
                        simp only [currentThreadValid, SchedulerState.setCurrentOnCore_currentOnCore_self,
                          SeLe4n.ThreadId.linkNorm_some _ (RunQueue.ne_reserved_of_mem hSchedOk.1)]
                        have hObjInvChoose : stChoose.objects.invExt := hChooseState ▸ hObjInv
                        exact saveOutgoingContext_preserves_tcb stChoose tid.toObjId tcb hObj hObjInvChoose
                      · have hSchedOk' : ¬((stChoose.scheduler.runQueueOnCore bootCoreId).contains tid = true ∧ tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)) := by
                          simpa [RunQueue.mem_iff_contains] using hSchedOk
                        simp [hChoose, hObj, hSchedOk'] at hStep
                  | endpoint ep => simp [hChoose, hObj] at hStep
                  | notification ntfn => simp [hChoose, hObj] at hStep
                  | cnode cn => simp [hChoose, hObj] at hStep
                  | vspaceRoot root => simp [hChoose, hObj] at hStep
                  | untyped ut => simp [hChoose, hObj] at hStep
                  | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hChoose, hObj] at hStep

private theorem schedule_preserves_currentThreadInActiveDomain
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : schedule st = .ok ((), st')) :
    currentThreadInActiveDomain st' := by
  unfold schedule SystemState.getTcb? at hStep
  cases hChoose : chooseThread st with
  | error e => simp [hChoose] at hStep
  | ok pick =>
      cases pick with
      | mk next stChoose =>
          have hChooseState : stChoose = st :=
            chooseThread_preserves_state st stChoose next hChoose
          cases next with
          | none =>
              simp only [hChoose] at hStep
              have hSet : setCurrentThread none (saveOutgoingContext stChoose) = .ok ((), st') := hStep
              simp [setCurrentThread] at hSet
              subst hSet
              simp [currentThreadInActiveDomain]
          | some tid =>
              cases hObj : stChoose.objects[tid.toObjId]? with
              | none => simp [hChoose, hObj] at hStep
              | some obj =>
                  cases obj with
                  | tcb tcb =>
                      by_cases hSchedOk : tid ∈ (stChoose.scheduler.runQueueOnCore bootCoreId) ∧ tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)
                      · simp only [hChoose, hObj, hSchedOk] at hStep
                        have hSet := hStep
                        simp [setCurrentThread] at hSet
                        subst hSet
                        have hObjInvChoose : stChoose.objects.invExt := hChooseState ▸ hObjInv
                        obtain ⟨tcb', hTcb', hDomEq, _, _, _⟩ :=
                          saveOutgoingContext_tcb_fields stChoose tid.toObjId tcb hObj hObjInvChoose
                        simp only [currentThreadInActiveDomain, SchedulerState.setCurrentOnCore_currentOnCore_self,
                          SeLe4n.ThreadId.linkNorm_some _ (RunQueue.ne_reserved_of_mem hSchedOk.1),
                          SchedulerState.setCurrentOnCore_activeDomainOnCore,
                          SchedulerState.setRunQueueOnCore_activeDomainOnCore, hTcb', hDomEq]
                        exact hSchedOk.2
                      · have hSchedOk' : ¬((stChoose.scheduler.runQueueOnCore bootCoreId).contains tid = true ∧ tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)) := by
                          simpa [RunQueue.mem_iff_contains] using hSchedOk
                        simp [hChoose, hObj, hSchedOk'] at hStep
                  | endpoint ep => simp [hChoose, hObj] at hStep
                  | notification ntfn => simp [hChoose, hObj] at hStep
                  | cnode cn => simp [hChoose, hObj] at hStep
                  | vspaceRoot root => simp [hChoose, hObj] at hStep
                  | untyped ut => simp [hChoose, hObj] at hStep
                  | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hChoose, hObj] at hStep

/-- WS-H12b: `handleYield` preserves `queueCurrentConsistent`.
Re-enqueue + schedule re-establishes the invariant. -/
private theorem handleYield_preserves_queueCurrentConsistent
    (st st' : SystemState)
    (hStep : handleYield st = .ok ((), st')) :
    queueCurrentConsistent st'.scheduler := by
  unfold handleYield SystemState.getTcb? at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    -- V5-F: handleYield now returns .error .invalidArgument when current = none
    simp only [hCur] at hStep; cases hStep
  | some tid =>
    simp only [hCur] at hStep
    cases hObj : st.objects[tid.toObjId]? with
    | none => simp [hObj] at hStep
    | some obj =>
      cases obj with
      | tcb tcb =>
        simp only [hObj] at hStep
        exact schedule_preserves_queueCurrentConsistent _ st' hStep
      | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep

theorem handleYield_preserves_wellFormed
    (st st' : SystemState)
    (hStep : handleYield st = .ok ((), st')) :
    schedulerWellFormed st'.scheduler :=
  handleYield_preserves_queueCurrentConsistent st st' hStep

private theorem handleYield_preserves_runQueueUnique
    (st st' : SystemState)
    (hStep : handleYield st = .ok ((), st')) :
    runQueueUnique st'.scheduler := by
  unfold handleYield SystemState.getTcb? at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    -- V5-F: handleYield now returns .error .invalidArgument when current = none
    simp only [hCur] at hStep; cases hStep
  | some tid =>
    simp only [hCur] at hStep
    cases hObj : st.objects[tid.toObjId]? with
    | none => simp [hObj] at hStep
    | some obj =>
      cases obj with
      | tcb tcb =>
        simp only [hObj] at hStep
        have hRotatedNodup : (((st.scheduler.runQueueOnCore bootCoreId).insert tid (tcb.priority)).rotateToBack tid).toList.Nodup :=
          RunQueue.toList_nodup _
        exact schedule_preserves_runQueueUnique _ st' (by
          simp [runQueueUnique, SchedulerState.runnable]; exact hRotatedNodup) hStep
      | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep

private theorem handleYield_preserves_currentThreadValid
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : handleYield st = .ok ((), st')) :
    currentThreadValid st' := by
  unfold handleYield SystemState.getTcb? at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    -- V5-F: handleYield now returns .error .invalidArgument when current = none
    simp only [hCur] at hStep; cases hStep
  | some tid =>
    simp only [hCur] at hStep
    cases hObj : st.objects[tid.toObjId]? with
    | none => simp [hObj] at hStep
    | some obj =>
      cases obj with
      | tcb tcb =>
        simp only [hObj] at hStep
        -- The intermediate state has st.objects unchanged (only scheduler changes)
        apply schedule_preserves_currentThreadValid _ st' _ hStep
        exact hObjInv
      | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep

theorem handleYield_preserves_currentThreadInActiveDomain
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : handleYield st = .ok ((), st')) :
    currentThreadInActiveDomain st' := by
  unfold handleYield SystemState.getTcb? at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    -- V5-F: handleYield now returns .error .invalidArgument when current = none
    simp only [hCur] at hStep; cases hStep
  | some tid =>
    simp only [hCur] at hStep
    cases hObj : st.objects[tid.toObjId]? with
    | none => simp [hObj] at hStep
    | some obj =>
      cases obj with
      | tcb tcb =>
        simp only [hObj] at hStep
        apply schedule_preserves_currentThreadInActiveDomain _ st' _ hStep
        exact hObjInv
      | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep

theorem chooseThread_preserves_schedulerInvariantBundle
    (st st' : SystemState)
    (next : Option SeLe4n.ThreadId)
    (hInv : schedulerInvariantBundle st)
    (hStep : chooseThread st = .ok (next, st')) :
    schedulerInvariantBundle st' := by
  exact ⟨
    chooseThread_preserves_queueCurrentConsistent st st' next hInv.1 hStep,
    chooseThread_preserves_runQueueUnique st st' next hInv.2.1 hStep,
    chooseThread_preserves_currentThreadValid st st' next hInv.2.2 hStep
  ⟩

theorem schedule_preserves_schedulerInvariantBundle
    (st st' : SystemState)
    (hInv : schedulerInvariantBundle st)
    (hObjInv : st.objects.invExt)
    (hStep : schedule st = .ok ((), st')) :
    schedulerInvariantBundle st' := by
  exact ⟨
    schedule_preserves_queueCurrentConsistent st st' hStep,
    schedule_preserves_runQueueUnique st st' hInv.2.1 hStep,
    schedule_preserves_currentThreadValid st st' hObjInv hStep
  ⟩

theorem handleYield_preserves_schedulerInvariantBundle
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : handleYield st = .ok ((), st')) :
    schedulerInvariantBundle st' := by
  exact ⟨
    handleYield_preserves_queueCurrentConsistent st st' hStep,
    handleYield_preserves_runQueueUnique st st' hStep,
    handleYield_preserves_currentThreadValid st st' hObjInv hStep
  ⟩

-- ============================================================================
-- M-05/WS-E6: switchDomain preserves scheduler invariant bundle
-- WS-H12b: Updated for re-enqueue before domain switch.
-- ============================================================================

/-- WS-H12b: `switchDomain` preserves the scheduler invariant bundle.
Re-enqueues the current thread before advancing the domain schedule. -/
private theorem switchDomain_preserves_schedulerInvariantBundle
    (st st' : SystemState)
    (hInv : schedulerInvariantBundle st)
    (hStep : switchDomain st = .ok ((), st')) :
    schedulerInvariantBundle st' := by
  rcases hInv with ⟨hQCC, hRQU, hCTV⟩
  unfold switchDomain SystemState.getTcb? at hStep
  cases hSched : st.scheduler.domainSchedule with
  | nil =>
      simp [hSched] at hStep
      cases hStep; exact ⟨hQCC, hRQU, hCTV⟩
  | cons entry rest =>
      simp [hSched] at hStep
      split at hStep
      · -- AK2-I: fallback now emits `.error`; the Except contradiction is
        -- already discharged by `simp at hStep` during the split.
        cases hStep
      · rename_i _ hGet
        simp at hStep
        cases hStep
        refine ⟨?_, ?_, ?_⟩
        · simp [queueCurrentConsistent]
        · -- runQueueUnique: need to show the potentially-expanded runQueue is still Nodup
          simp [runQueueUnique, SchedulerState.runnable]
          -- Case-split on current to reduce the match computing rq'
          cases hCur : (st.scheduler.currentOnCore bootCoreId) with
          | none => exact hRQU
          | some curTid =>
            simp only
            cases hObj : st.objects[curTid.toObjId]? with
            | none => exact hRQU
            | some obj =>
              cases obj with
              | tcb _ => exact RunQueue.toList_nodup _
              | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => exact hRQU
        · simp [currentThreadValid]

/-- M-05/WS-E6: `scheduleDomain` preserves the active-domain current-thread
obligation when it holds in the pre-state. -/
theorem scheduleDomain_preserves_currentThreadInActiveDomain
    (st st' : SystemState)
    (hInv : currentThreadInActiveDomain st)
    (hObjInv : st.objects.invExt)
    (hStep : scheduleDomain st = .ok ((), st')) :
    currentThreadInActiveDomain st' := by
  unfold scheduleDomain at hStep
  by_cases hExpire : (st.scheduler.domainTimeRemainingOnCore bootCoreId) ≤ 1
  · simp [hExpire] at hStep
    cases hSw : switchDomain st with
    | error e => simp [hSw] at hStep
    | ok pair =>
        cases pair with
        | mk _ stSw =>
            have hSched : schedule stSw = .ok ((), st') := by simpa [hSw] using hStep
            have hSwObjInv : stSw.objects.invExt :=
              switchDomain_preserves_objects_invExt st stSw hObjInv (by simp [hSw])
            exact schedule_preserves_currentThreadInActiveDomain stSw st' hSwObjInv hSched
  · simp [hExpire] at hStep
    cases hStep
    simpa [currentThreadInActiveDomain] using hInv

/-- M-05/WS-E6: `scheduleDomain` preserves the scheduler invariant bundle. -/
theorem scheduleDomain_preserves_schedulerInvariantBundle
    (st st' : SystemState)
    (hInv : schedulerInvariantBundle st)
    (hObjInv : st.objects.invExt)
    (hStep : scheduleDomain st = .ok ((), st')) :
    schedulerInvariantBundle st' := by
  unfold scheduleDomain at hStep
  by_cases hExpire : (st.scheduler.domainTimeRemainingOnCore bootCoreId) ≤ 1
  · simp [hExpire] at hStep
    cases hSw : switchDomain st with
    | error e => simp [hSw] at hStep
    | ok pair =>
        cases pair with
        | mk _ stSw =>
            have hSched : schedule stSw = .ok ((), st') := by simpa [hSw] using hStep
            have hSwInv : schedulerInvariantBundle stSw :=
              switchDomain_preserves_schedulerInvariantBundle st stSw hInv (by simp [hSw])
            have hSwObjInv : stSw.objects.invExt :=
              switchDomain_preserves_objects_invExt st stSw hObjInv (by simp [hSw])
            exact schedule_preserves_schedulerInvariantBundle stSw st' hSwInv hSwObjInv hSched
  · simp [hExpire] at hStep
    cases hStep
    exact hInv

/-- M-05/WS-E6: `chooseThreadInDomain` is a pure read — it does not modify state. -/
theorem chooseThreadInDomain_preserves_state
    (st st' : SystemState)
    (next : Option SeLe4n.ThreadId)
    (hStep : chooseThreadInDomain st = .ok (next, st')) :
    st' = st := by
  unfold chooseThreadInDomain at hStep
  exact chooseThread_preserves_state st st' next hStep

-- ============================================================================
-- WS-F4/F-03: timerTick preservation theorems
-- WS-H12b: Updated for re-enqueue on preemption.
-- ============================================================================

/-- WS-H12b: `timerTick` preserves `schedulerInvariantBundle`.
In the expired path, the intermediate state (after insert, before schedule)
violates QCC, so individual preservation theorems are composed directly
rather than using `schedule_preserves_schedulerInvariantBundle`. -/
theorem timerTick_preserves_schedulerInvariantBundle
    (st st' : SystemState)
    (hInv : schedulerInvariantBundle st)
    (hObjInv : st.objects.invExt)
    (hStep : timerTick st = .ok ((), st')) :
    schedulerInvariantBundle st' := by
  rcases hInv with ⟨hQCC, hRQU, hCTV⟩
  unfold timerTick at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    simp [hCur] at hStep; cases hStep; exact ⟨hQCC, hRQU, hCTV⟩
  | some tid =>
    simp only [hCur] at hStep
    cases hObj : st.getTcb? tid with
    | none =>
      rw [SystemState.getTcbWitnessed?_eq_none hObj] at hStep
      simp at hStep
    | some tcb =>
        rw [SystemState.getTcbWitnessed?_eq_some hObj] at hStep
        dsimp only [SystemState.rewriteObject] at hStep
        by_cases hExpire : tcb.timeSlice ≤ 1
        · -- Time-slice expired: re-enqueue + reschedule
          rw [if_pos hExpire] at hStep
          have hInsertNodup : ((st.scheduler.runQueueOnCore bootCoreId).insert tid (tcb.priority)).toList.Nodup :=
            RunQueue.toList_nodup _
          -- The intermediate state has (st.objects.insert ...).invExt
          have hObjInv' : (st.objects.insert tid.toObjId (KernelObject.tcb { tcb with timeSlice := st.scheduler.configDefaultTimeSlice })).invExt :=
            ObjectStore.invExt_insert st.objects tid.toObjId _ hObjInv
          -- Compose individual preservation theorems (intermediate state violates QCC)
          exact ⟨
            schedule_preserves_queueCurrentConsistent _ st' hStep,
            schedule_preserves_runQueueUnique _ st' (by
              simp [runQueueUnique, SchedulerState.runnable]; exact hInsertNodup) hStep,
            schedule_preserves_currentThreadValid _ st' hObjInv' hStep⟩
        · -- Time-slice not expired: scheduler unchanged
          rw [if_neg hExpire] at hStep
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          refine ⟨hQCC, hRQU, ?_⟩
          unfold currentThreadValid; simp only [hCur]
          rw [ObjectStore.getElem?_insert st.objects tid.toObjId _ hObjInv]
          simp

-- ============================================================================
-- WS-H6: Bucket-first scheduling helpers
-- ============================================================================

-- ============================================================================
-- WS-H6: timeSlicePositive preservation
-- WS-H12b: Updated for dequeue-on-dispatch re-enqueue semantics.
-- ============================================================================

/-- WS-H6: `setCurrentThread` preserves `timeSlicePositive` — only `current` changes. -/
private theorem setCurrentThread_preserves_timeSlicePositive
    (st st' : SystemState)
    (tid : Option SeLe4n.ThreadId)
    (hInv : timeSlicePositive st)
    (hStep : setCurrentThread tid st = .ok ((), st')) :
    timeSlicePositive st' := by
  simp [setCurrentThread] at hStep; cases hStep; exact hInv

/-- WS-H6: `chooseThread` preserves `timeSlicePositive` — state unchanged. -/
theorem chooseThread_preserves_timeSlicePositive
    (st st' : SystemState)
    (next : Option SeLe4n.ThreadId)
    (hInv : timeSlicePositive st)
    (hStep : chooseThread st = .ok (next, st')) :
    timeSlicePositive st' := by
  rcases chooseThread_preserves_state st st' next hStep with rfl; exact hInv

/-- WS-H12b: Removing a thread from the run queue preserves `timeSlicePositive` —
the surviving runnable threads are a subset of the original, and their objects are unchanged. -/
private theorem remove_preserves_timeSlicePositive
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : timeSlicePositive st) :
    timeSlicePositive { st with scheduler := st.scheduler.setRunQueueOnCore bootCoreId ((st.scheduler.runQueueOnCore bootCoreId).remove tid) } := by
  intro t hMem
  simp [SchedulerState.runnable] at hMem
  have hMemOrig : t ∈ st.scheduler.runnable := by
    simp [SchedulerState.runnable]
    exact (RunQueue.mem_toList_iff_mem _ t).mpr
      ((RunQueue.mem_remove (st.scheduler.runQueueOnCore bootCoreId) tid t).mp
        ((RunQueue.mem_toList_iff_mem _ t).mp hMem)).1
  exact hInv t hMemOrig

/-- WS-H6/WS-H12b: `schedule` preserves `timeSlicePositive`.
Updated for dequeue-on-dispatch: the dequeued state's `timeSlicePositive`
follows from removal being a subset of the original runnable set. -/
private theorem schedule_preserves_timeSlicePositive
    (st st' : SystemState)
    (hInv : timeSlicePositive st)
    (hObjInv : st.objects.invExt)
    (hStep : schedule st = .ok ((), st')) :
    timeSlicePositive st' := by
  unfold schedule SystemState.getTcb? at hStep
  cases hChoose : chooseThread st with
  | error e => simp [hChoose] at hStep
  | ok pick =>
      cases pick with
      | mk next stChoose =>
          have hState : stChoose = st := chooseThread_preserves_state st stChoose next hChoose
          have hInvC : timeSlicePositive stChoose := by rw [hState]; exact hInv
          have hObjInvC : stChoose.objects.invExt := hState ▸ hObjInv
          cases next with
          | none =>
              simp only [hChoose] at hStep
              have hInvSave := saveOutgoingContext_preserves_timeSlicePositive stChoose hInvC hObjInvC
              exact setCurrentThread_preserves_timeSlicePositive
                (saveOutgoingContext stChoose) st' none hInvSave hStep
          | some tid =>
              cases hObj : stChoose.objects[tid.toObjId]? with
              | none => simp [hChoose, hObj] at hStep
              | some obj =>
                  cases obj with
                  | tcb tcb =>
                      by_cases hOk : tid ∈ (stChoose.scheduler.runQueueOnCore bootCoreId) ∧
                          tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)
                      · simp only [hChoose, hObj, hOk] at hStep
                        have hSet := hStep
                        simp [setCurrentThread] at hSet
                        subst hSet
                        have hInvSave := saveOutgoingContext_preserves_timeSlicePositive stChoose hInvC hObjInvC
                        have hInvDq := remove_preserves_timeSlicePositive (saveOutgoingContext stChoose) tid hInvSave
                        intro t hMem
                        simp [SchedulerState.runnable] at hMem ⊢
                        exact hInvDq t (by simpa [SchedulerState.runnable,
                          saveOutgoingContext_scheduler] using hMem)
                      · have hOk' : ¬((stChoose.scheduler.runQueueOnCore bootCoreId).contains tid = true ∧
                            tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)) := by
                          simpa [RunQueue.mem_iff_contains] using hOk
                        simp [hChoose, hObj, hOk'] at hStep
                  | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
                      simp [hChoose, hObj] at hStep

/-- WS-H6/WS-H12b: `handleYield` preserves `timeSlicePositive`.
Under dequeue-on-dispatch, the current thread is NOT in the run queue.
After insert+rotateToBack, `timeSlicePositive` holds because the current
thread's TCB (with positive time slice via `hCurTS`) is now in the queue,
and all previously-runnable threads retain their positive time slices. -/
private theorem handleYield_preserves_timeSlicePositive
    (st st' : SystemState)
    (hInv : timeSlicePositive st)
    (hCurTS : currentTimeSlicePositive st)
    (hObjInv : st.objects.invExt)
    (hStep : handleYield st = .ok ((), st')) :
    timeSlicePositive st' := by
  unfold handleYield SystemState.getTcb? at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    -- V5-F: handleYield now returns .error .invalidArgument when current = none
    simp only [hCur] at hStep; cases hStep
  | some tid =>
    simp only [hCur] at hStep
    cases hObj : st.objects[tid.toObjId]? with
    | none => simp [hObj] at hStep
    | some obj =>
      cases obj with
      | tcb tcb =>
        simp only [hObj] at hStep
        -- Build timeSlicePositive for the intermediate state with insert+rotateToBack
        have hInvMid : timeSlicePositive
            { st with scheduler := st.scheduler.setRunQueueOnCore bootCoreId (((st.scheduler.runQueueOnCore bootCoreId).insert tid (tcb.priority)).rotateToBack tid) } := by
          intro t hMemRot
          simp [SchedulerState.runnable] at hMemRot
          -- t is in the rotated queue → t is in the inserted queue
          have hMemInsert : t ∈ (st.scheduler.runQueueOnCore bootCoreId).insert tid (tcb.priority) := by
            exact (RunQueue.mem_rotateToBack _ tid t).mp
              ((RunQueue.mem_toList_iff_mem _ t).mp hMemRot)
          -- Either t was already in rq, or t = tid
          replace hMemInsert := RunQueue.mem_of_mem_insert _ _ _ hMemInsert
          cases hMemInsert with
          | inl hOld =>
            exact hInv t (by simp [SchedulerState.runnable]; exact (RunQueue.mem_toList_iff_mem _ t).mpr hOld)
          | inr hEq =>
            subst hEq
            -- t = tid: use currentTimeSlicePositive
            simp [currentTimeSlicePositive, hCur, hObj] at hCurTS
            simp [hObj]; exact hCurTS
        let stMid : SystemState := { st with scheduler := st.scheduler.setRunQueueOnCore bootCoreId (((st.scheduler.runQueueOnCore bootCoreId).insert tid (tcb.priority)).rotateToBack tid) }
        have hObjInvMid : stMid.objects.invExt := hObjInv
        exact schedule_preserves_timeSlicePositive stMid st' hInvMid hObjInvMid hStep
      | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep

/-- WS-H6/WS-H12b: `switchDomain` preserves `timeSlicePositive`.
Re-enqueues the current thread (if any) before switching domains. -/
private theorem switchDomain_preserves_timeSlicePositive
    (st st' : SystemState)
    (hInv : timeSlicePositive st)
    (hCurTS : currentTimeSlicePositive st)
    (hObjInv : st.objects.invExt)
    (hStep : switchDomain st = .ok ((), st')) :
    timeSlicePositive st' := by
  unfold switchDomain SystemState.getTcb? at hStep
  cases hSched : st.scheduler.domainSchedule with
  | nil => simp [hSched] at hStep; cases hStep; exact hInv
  | cons entry rest =>
      simp [hSched] at hStep
      split at hStep
      · -- AK2-I: `.error` fallback; contradiction discharged during split.
        cases hStep
      · simp at hStep; cases hStep
        -- Objects are now (saveOutgoingContext st).objects; bridge via existing lemma
        have hSaveTS : timeSlicePositive (saveOutgoingContext st) :=
          saveOutgoingContext_preserves_timeSlicePositive st hInv hObjInv
        simp [timeSlicePositive, SchedulerState.runnable]
        intro t hMem
        cases hCur : (st.scheduler.currentOnCore bootCoreId) with
        | none =>
          simp only [hCur] at hMem
          exact hSaveTS t (by simp [SchedulerState.runnable]; exact hMem)
        | some curTid =>
          simp only [hCur] at hMem
          cases hObj : st.objects[curTid.toObjId]? with
          | none =>
            simp only [hObj] at hMem
            exact hSaveTS t (by simp [SchedulerState.runnable]; exact hMem)
          | some obj =>
            simp only [hObj] at hMem
            cases obj with
            | tcb curTcb =>
              have hMemInsert : t ∈ (st.scheduler.runQueueOnCore bootCoreId).insert curTid (curTcb.priority) :=
                (RunQueue.mem_toList_iff_mem _ t).mp hMem
              replace hMemInsert := RunQueue.mem_of_mem_insert _ _ _ hMemInsert
              cases hMemInsert with
              | inl hOld =>
                exact hSaveTS t (by simp [SchedulerState.runnable]; exact (RunQueue.mem_toList_iff_mem _ t).mpr hOld)
              | inr hEq =>
                -- hEq : t = curTid; subst replaces curTid with t
                subst hEq
                simp only [currentTimeSlicePositive, hCur, hObj] at hCurTS
                obtain ⟨tcb', hTcb', _, _, hTSlice, _⟩ :=
                  saveOutgoingContext_tcb_fields st t.toObjId curTcb hObj hObjInv
                cases hLook : (saveOutgoingContext st).objects[t.toObjId]? with
                | none => rw [hTcb'] at hLook; exact absurd hLook (by simp)
                | some obj' =>
                  rw [hTcb'] at hLook; cases hLook; dsimp only
                  rw [hTSlice]; exact hCurTS
            | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
              exact hSaveTS t (by simp [SchedulerState.runnable]; exact hMem)

/-- WS-H6: If two ThreadIds are not equal, their ObjIds are BEq-false.
Extracted to deduplicate the recurring inequality proof in object-store updates. -/
private theorem threadId_ne_objId_beq_false
    (tid t : SeLe4n.ThreadId) (hNe : t ≠ tid) :
    (tid.toObjId == t.toObjId) = false := by
  cases hb : (tid.toObjId == t.toObjId)
  · rfl
  · exfalso; apply hNe
    have : tid.toObjId = t.toObjId := by
      exact of_decide_eq_true (by rwa [ThreadId.toObjId, ThreadId.toObjId] at hb)
    cases tid; cases t; simp_all [ThreadId.toObjId]

/-- WS-H6/WS-H12b: `timerTick` preserves `timeSlicePositive`.
Expired case: resets to `configDefaultTimeSlice` (> 0 by `hConfigTS`), inserts into queue, then schedule.
Not-expired case: decrements, and since `timeSlice > 1`, the result is still > 0. -/
private theorem timerTick_preserves_timeSlicePositive
    (st st' : SystemState)
    (hInv : timeSlicePositive st)
    (hObjInv : st.objects.invExt)
    (hConfigTS : st.scheduler.configDefaultTimeSlice > 0)
    (hStep : timerTick st = .ok ((), st')) :
    timeSlicePositive st' := by
  unfold timerTick at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    simp [hCur] at hStep; cases hStep; exact hInv
  | some tid =>
    simp only [hCur] at hStep
    cases hObj : st.getTcb? tid with
    | none =>
      rw [SystemState.getTcbWitnessed?_eq_none hObj] at hStep
      simp at hStep
    | some tcb =>
        rw [SystemState.getTcbWitnessed?_eq_some hObj] at hStep
        dsimp only [SystemState.rewriteObject] at hStep
        by_cases hExpire : tcb.timeSlice ≤ 1
        · -- Time-slice expired: reset to configDefaultTimeSlice, insert, reschedule
          rw [if_pos hExpire] at hStep
          have hObjInv' := ObjectStore.invExt_insert st.objects tid.toObjId (KernelObject.tcb { tcb with timeSlice := st.scheduler.configDefaultTimeSlice }) hObjInv
          have hInvMid : timeSlicePositive
              { st with
                objects := st.objects.insert tid.toObjId (.tcb { tcb with timeSlice := st.scheduler.configDefaultTimeSlice })
                machine := tick st.machine
                scheduler := st.scheduler.setRunQueueOnCore bootCoreId ((st.scheduler.runQueueOnCore bootCoreId).insert tid (tcb.priority)) } := by
            intro t hMem
            simp [SchedulerState.runnable] at hMem
            have hMemInsert : t ∈ (st.scheduler.runQueueOnCore bootCoreId).insert tid (tcb.priority) :=
              (RunQueue.mem_toList_iff_mem _ t).mp hMem
            replace hMemInsert := RunQueue.mem_of_mem_insert _ _ _ hMemInsert
            cases hMemInsert with
            | inl hOld =>
              by_cases hEq : t = tid
              · subst hEq
                rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv]; simp; exact hConfigTS
              · rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv, threadId_ne_objId_beq_false tid t hEq]
                exact hInv t (by simp [SchedulerState.runnable]; exact (RunQueue.mem_toList_iff_mem _ t).mpr hOld)
            | inr hEq =>
              subst hEq
              rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv]; simp; exact hConfigTS
          exact schedule_preserves_timeSlicePositive _ st' hInvMid hObjInv' hStep
        · -- Time-slice not expired: decrement, timeSlice - 1 > 0
          rw [if_neg hExpire] at hStep
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          intro t hMem
          by_cases hEq : t = tid
          · subst hEq
            rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv]; simp; omega
          · rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv, threadId_ne_objId_beq_false tid t hEq]
            exact hInv t hMem

-- ============================================================================
-- WS-H6/WS-H12b: currentTimeSlicePositive preservation
-- ============================================================================

/-- WS-H12b: `setCurrentThread none` trivially preserves `currentTimeSlicePositive`. -/
private theorem setCurrentThread_none_preserves_currentTimeSlicePositive
    (st st' : SystemState)
    (hStep : setCurrentThread none st = .ok ((), st')) :
    currentTimeSlicePositive st' := by
  simp [setCurrentThread] at hStep; cases hStep
  simp [currentTimeSlicePositive]

/-- WS-H12b: `setCurrentThread (some tid)` preserves `currentTimeSlicePositive`
when the thread has a positive time slice. -/
theorem setCurrentThread_some_preserves_currentTimeSlicePositive
    (st st' : SystemState)
    (tid : SeLe4n.ThreadId)
    (hTS : match st.objects[tid.toObjId]? with
      | some (.tcb tcb) => tcb.timeSlice > 0
      | _ => True)
    (hStep : setCurrentThread (some tid) st = .ok ((), st')) :
    currentTimeSlicePositive st' := by
  simp [setCurrentThread] at hStep; cases hStep
  simp only [currentTimeSlicePositive, SchedulerState.setCurrentOnCore_currentOnCore_self]
  rcases SeLe4n.ThreadId.linkNorm_some_cases tid with e | e <;> rw [e]
  · trivial
  · exact hTS

/-- WS-H12b: `schedule` preserves `currentTimeSlicePositive`.
When schedule selects a thread from the runnable queue, its `timeSlice > 0`
follows from `timeSlicePositive`. -/
private theorem schedule_preserves_currentTimeSlicePositive
    (st st' : SystemState)
    (hTS : timeSlicePositive st)
    (hObjInv : st.objects.invExt)
    (hStep : schedule st = .ok ((), st')) :
    currentTimeSlicePositive st' := by
  unfold schedule SystemState.getTcb? at hStep
  cases hChoose : chooseThread st with
  | error e => simp [hChoose] at hStep
  | ok pick =>
      cases pick with
      | mk next stChoose =>
          have hState : stChoose = st := chooseThread_preserves_state st stChoose next hChoose
          have hObjInvC : stChoose.objects.invExt := hState ▸ hObjInv
          cases next with
          | none =>
              simp only [hChoose] at hStep
              exact setCurrentThread_none_preserves_currentTimeSlicePositive
                (saveOutgoingContext stChoose) st' hStep
          | some tid =>
              cases hObj : stChoose.objects[tid.toObjId]? with
              | none => simp [hChoose, hObj] at hStep
              | some obj =>
                  cases obj with
                  | tcb tcb =>
                      by_cases hOk : tid ∈ (stChoose.scheduler.runQueueOnCore bootCoreId) ∧
                          tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)
                      · -- tid was runnable → timeSlicePositive gives us tcb.timeSlice > 0
                        have hTidTS : tcb.timeSlice > 0 := by
                          have hMemRunnable : tid ∈ stChoose.scheduler.runnable := by
                            simpa [SchedulerState.runnable] using (RunQueue.mem_toList_iff_mem _ tid).mpr hOk.1
                          have hInvC := hTS; rw [← hState] at hInvC
                          have := hInvC tid hMemRunnable
                          simp [hObj] at this; exact this
                        simp only [hChoose, hObj, hOk] at hStep
                        have hSet := hStep
                        simp [setCurrentThread] at hSet
                        subst hSet
                        obtain ⟨tcb', hTcb', _, _, hTSEq, _⟩ :=
                          saveOutgoingContext_tcb_fields stChoose tid.toObjId tcb hObj hObjInvC
                        simp only [currentTimeSlicePositive, SchedulerState.setCurrentOnCore_currentOnCore_self,
                          SeLe4n.ThreadId.linkNorm_some _ (RunQueue.ne_reserved_of_mem hOk.1),
                          hTcb', hTSEq]
                        exact hTidTS
                      · have hOk' : ¬((stChoose.scheduler.runQueueOnCore bootCoreId).contains tid = true ∧
                            tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)) := by
                          simpa [RunQueue.mem_iff_contains] using hOk
                        simp [hChoose, hObj, hOk'] at hStep
                  | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
                      simp [hChoose, hObj] at hStep

/-- WS-H12b: `handleYield` preserves `currentTimeSlicePositive`. -/
private theorem handleYield_preserves_currentTimeSlicePositive
    (st st' : SystemState)
    (hTS : timeSlicePositive st)
    (hCurTS : currentTimeSlicePositive st)
    (hObjInv : st.objects.invExt)
    (hStep : handleYield st = .ok ((), st')) :
    currentTimeSlicePositive st' := by
  unfold handleYield SystemState.getTcb? at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    -- V5-F: handleYield now returns .error .invalidArgument when current = none
    simp only [hCur] at hStep; cases hStep
  | some tid =>
    simp only [hCur] at hStep
    cases hObj : st.objects[tid.toObjId]? with
    | none => simp [hObj] at hStep
    | some obj =>
      cases obj with
      | tcb tcb =>
        simp only [hObj] at hStep
        -- After insert+rotateToBack, the intermediate state's timeSlicePositive
        -- covers the inserted tid (via hCurTS). schedule then preserves it.
        have hInvMid : timeSlicePositive
            { st with scheduler := st.scheduler.setRunQueueOnCore bootCoreId (((st.scheduler.runQueueOnCore bootCoreId).insert tid (tcb.priority)).rotateToBack tid) } := by
          intro t hMemRot
          simp [SchedulerState.runnable] at hMemRot
          have hMemInsert : t ∈ (st.scheduler.runQueueOnCore bootCoreId).insert tid (tcb.priority) :=
            (RunQueue.mem_rotateToBack _ tid t).mp
              ((RunQueue.mem_toList_iff_mem _ t).mp hMemRot)
          replace hMemInsert := RunQueue.mem_of_mem_insert _ _ _ hMemInsert
          cases hMemInsert with
          | inl hOld =>
            exact hTS t (by simp [SchedulerState.runnable]; exact (RunQueue.mem_toList_iff_mem _ t).mpr hOld)
          | inr hEq =>
            subst hEq
            simp [currentTimeSlicePositive, hCur, hObj] at hCurTS
            simp [hObj]; exact hCurTS
        let stMid : SystemState := { st with scheduler := st.scheduler.setRunQueueOnCore bootCoreId (((st.scheduler.runQueueOnCore bootCoreId).insert tid (tcb.priority)).rotateToBack tid) }
        have hObjInvMid : stMid.objects.invExt := hObjInv
        exact schedule_preserves_currentTimeSlicePositive stMid st' hInvMid hObjInvMid hStep
      | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep

/-- WS-H12b: `switchDomain` preserves `currentTimeSlicePositive`.
Domain switch sets `current := none`, so the predicate is trivially True. -/
private theorem switchDomain_preserves_currentTimeSlicePositive
    (st st' : SystemState)
    (hCurTS : currentTimeSlicePositive st)
    (hStep : switchDomain st = .ok ((), st')) :
    currentTimeSlicePositive st' := by
  unfold switchDomain SystemState.getTcb? at hStep
  cases hSched : st.scheduler.domainSchedule with
  | nil => simp [hSched] at hStep; cases hStep; exact hCurTS
  | cons entry rest =>
      simp [hSched] at hStep
      split at hStep
      · -- AK2-I: `.error` fallback; contradiction discharged during split.
        cases hStep
      · simp at hStep; cases hStep; simp [currentTimeSlicePositive]

/-- WS-H12b: `timerTick` preserves `currentTimeSlicePositive`. -/
private theorem timerTick_preserves_currentTimeSlicePositive
    (st st' : SystemState)
    (hTS : timeSlicePositive st)
    (_ : currentTimeSlicePositive st)
    (hObjInv : st.objects.invExt)
    (hConfigTS : st.scheduler.configDefaultTimeSlice > 0)
    (hStep : timerTick st = .ok ((), st')) :
    currentTimeSlicePositive st' := by
  unfold timerTick at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    simp [hCur] at hStep; cases hStep
    simp [currentTimeSlicePositive, hCur]
  | some tid =>
    simp only [hCur] at hStep
    cases hObj : st.getTcb? tid with
    | none =>
      rw [SystemState.getTcbWitnessed?_eq_none hObj] at hStep
      simp at hStep
    | some tcb =>
        rw [SystemState.getTcbWitnessed?_eq_some hObj] at hStep
        dsimp only [SystemState.rewriteObject] at hStep
        by_cases hExpire : tcb.timeSlice ≤ 1
        · -- Expired: insert + schedule. schedule selects from runnable (timeSlicePositive covers it)
          rw [if_pos hExpire] at hStep
          have hInvMid : timeSlicePositive
              { st with
                objects := st.objects.insert tid.toObjId (.tcb { tcb with timeSlice := st.scheduler.configDefaultTimeSlice })
                machine := tick st.machine
                scheduler := st.scheduler.setRunQueueOnCore bootCoreId ((st.scheduler.runQueueOnCore bootCoreId).insert tid (tcb.priority)) } := by
            intro t hMem
            simp [SchedulerState.runnable] at hMem
            have hMemInsert : t ∈ (st.scheduler.runQueueOnCore bootCoreId).insert tid (tcb.priority) :=
              (RunQueue.mem_toList_iff_mem _ t).mp hMem
            replace hMemInsert := RunQueue.mem_of_mem_insert _ _ _ hMemInsert
            cases hMemInsert with
            | inl hOld =>
              by_cases hEq : t = tid
              · subst hEq; rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv]; simp; exact hConfigTS
              · rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv, threadId_ne_objId_beq_false tid t hEq]
                exact hTS t (by simp [SchedulerState.runnable]; exact (RunQueue.mem_toList_iff_mem _ t).mpr hOld)
            | inr hEq =>
              subst hEq; rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv]; simp; exact hConfigTS
          have hObjInv' := ObjectStore.invExt_insert st.objects tid.toObjId (KernelObject.tcb { tcb with timeSlice := st.scheduler.configDefaultTimeSlice }) hObjInv
          exact schedule_preserves_currentTimeSlicePositive _ st' hInvMid hObjInv' hStep
        · -- Not expired: decrement, current stays as tid
          rw [if_neg hExpire] at hStep
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          unfold currentTimeSlicePositive; simp only [hCur]
          rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv]
          simp; omega

-- ============================================================================
-- WS-H6: schedulerInvariantBundleFull composition
-- WS-H12b: Updated bundle includes currentTimeSlicePositive.
-- ============================================================================

/-- WS-H12e: `switchDomain` preserves `contextMatchesCurrent`.
In the no-op case (empty schedule), state is unchanged.
In the active case, `current = none`, so the invariant holds vacuously. -/
theorem switchDomain_preserves_contextMatchesCurrent
    (st st' : SystemState)
    (hInv : contextMatchesCurrent st)
    (hStep : switchDomain st = .ok ((), st')) :
    contextMatchesCurrent st' := by
  unfold switchDomain SystemState.getTcb? at hStep
  cases hSched : st.scheduler.domainSchedule with
  | nil =>
    rw [hSched] at hStep
    simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
    obtain ⟨_, hStEq⟩ := hStep; subst hStEq; exact hInv
  | cons hd tl =>
    rw [hSched] at hStep; simp only at hStep
    cases hIdx : (hd :: tl)[(((st.scheduler.domainScheduleIndexOnCore bootCoreId) + 1) % (hd :: tl).length)]? with
    | none =>
      -- AK2-I: fallback now emits `.error`; the Except contradiction is discharged.
      rw [hIdx] at hStep
      simp at hStep
    | some entry =>
      rw [hIdx] at hStep
      simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨_, hStEq⟩ := hStep; subst hStEq
      simp [contextMatchesCurrent]

-- ============================================================================
-- WS-F6/D3: runnableThreadsAreTCBs preservation per scheduler operation
-- ============================================================================

/-- WS-F6/D3: `switchDomain` preserves `runnableThreadsAreTCBs`.
`switchDomain` may re-enqueue the current thread; its TCB status follows from
`currentThreadValid` (which is part of the full bundle).
TPI-D12: Requires saveOutgoingContext + RunQueue.insert TCB-existence helper. -/
theorem switchDomain_preserves_runnableThreadsAreTCBs
    (st st' : SystemState)
    (hInv : runnableThreadsAreTCBs st)
    (hObjInv : st.objects.invExt)
    (hStep : switchDomain st = .ok ((), st')) :
    runnableThreadsAreTCBs st' := by
  unfold switchDomain SystemState.getTcb? at hStep
  cases hSched : st.scheduler.domainSchedule with
  | nil =>
      simp [hSched] at hStep; cases hStep; exact hInv
  | cons entry rest =>
      simp [hSched] at hStep
      split at hStep
      · -- AK2-I: `.error` fallback; contradiction discharged during split.
        cases hStep
      · rename_i _ hGet
        simp at hStep; cases hStep
        intro tid hMem
        simp [SchedulerState.runnable] at hMem
        -- Helper: bridge TCB existence from st.objects to (saveOutgoingContext st).objects
        have bridge : ∀ (t : SeLe4n.ThreadId), (∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb)) →
            ∃ tcb', (saveOutgoingContext st).objects[t.toObjId]? = some (.tcb tcb') :=
          fun t ⟨tcb, h⟩ => saveOutgoingContext_preserves_tcb st t.toObjId tcb h hObjInv
        cases hCur : (st.scheduler.currentOnCore bootCoreId) with
        | none =>
            simp [hCur] at hMem
            exact bridge tid (hInv tid (by simp [SchedulerState.runnable]; exact hMem))
        | some curTid =>
            cases hObj : st.objects[curTid.toObjId]? with
            | none =>
                simp [hCur, hObj] at hMem
                exact bridge tid (hInv tid (by simp [SchedulerState.runnable]; exact hMem))
            | some obj =>
                cases obj with
                | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
                    simp [hCur, hObj] at hMem
                    exact bridge tid (hInv tid (by simp [SchedulerState.runnable]; exact hMem))
                | tcb tcb =>
                    simp [hCur, hObj] at hMem
                    rw [RunQueue.mem_toList_iff_mem] at hMem
                    replace hMem := RunQueue.mem_of_mem_insert _ _ _ hMem
                    cases hMem with
                    | inl hOld =>
                        rw [← RunQueue.mem_toList_iff_mem] at hOld
                        exact bridge tid (hInv tid (by simp [SchedulerState.runnable]; exact hOld))
                    | inr hEq =>
                        subst hEq
                        exact saveOutgoingContext_preserves_tcb st tid.toObjId tcb hObj hObjInv

/-- WS-F6/D3: `schedule` preserves `runnableThreadsAreTCBs`.
`schedule` removes a thread from the runnable queue (subset relation); TCB existence
is preserved through saveOutgoingContext (only modifies registerContext).
TPI-D12: Requires RunQueue.remove subset + saveOutgoingContext TCB-existence helper. -/
theorem schedule_preserves_runnableThreadsAreTCBs
    (st st' : SystemState)
    (hAllTcb : ∀ t, t ∈ st.scheduler.runnable →
      ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb))
    (hObjInv : st.objects.invExt)
    (hStep : schedule st = .ok ((), st')) :
    runnableThreadsAreTCBs st' := by
  unfold schedule SystemState.getTcb? at hStep
  cases hChoose : chooseThread st with
  | error e => simp [hChoose] at hStep
  | ok pick =>
      cases pick with
      | mk next stChoose =>
          have hStEqBase := chooseThread_preserves_state st stChoose next (by rw [hChoose])
          have hObjInvC : stChoose.objects.invExt := hStEqBase ▸ hObjInv
          cases next with
          | none =>
              simp only [hChoose] at hStep
              -- Derive st' facts
              have hObjSt' : st'.objects = (saveOutgoingContext stChoose).objects := by
                simp only [setCurrentThread] at hStep
                simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, rfl⟩ := hStep; rfl
              have hSchedSt' : st'.scheduler.runQueueOnCore bootCoreId = (saveOutgoingContext stChoose).scheduler.runQueueOnCore bootCoreId := by
                simp only [setCurrentThread] at hStep
                simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, rfl⟩ := hStep; simp
              intro tid hMem
              simp [SchedulerState.runnable] at hMem
              rw [hSchedSt', saveOutgoingContext_scheduler] at hMem
              have hMemOrig : tid ∈ st.scheduler.runnable := by
                rw [← hStEqBase]; simp [SchedulerState.runnable]; exact hMem
              obtain ⟨tcb, hTcb⟩ := hAllTcb tid hMemOrig
              rw [← hStEqBase] at hTcb
              rw [hObjSt']
              exact saveOutgoingContext_preserves_tcb stChoose tid.toObjId tcb hTcb hObjInvC
          | some tid =>
              simp only [hChoose] at hStep
              have hStEq := hStEqBase
              cases hObj : stChoose.objects[tid.toObjId]? with
              | none => simp [hObj] at hStep
              | some obj =>
                  cases obj with
                  | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
                      simp [hObj] at hStep
                  | tcb tcb =>
                      simp only [hObj] at hStep
                      by_cases hSchedOk : tid ∈ (stChoose.scheduler.runQueueOnCore bootCoreId) ∧ tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)
                      · rw [if_pos hSchedOk] at hStep
                        -- Extract st' properties without full substitution
                        have hObjSt' : st'.objects = (saveOutgoingContext stChoose).objects := by
                          simp only [setCurrentThread] at hStep
                          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
                          obtain ⟨_, rfl⟩ := hStep
                          simp [restoreIncomingContext_objects]
                        have hSchedSt' : st'.scheduler.runQueueOnCore bootCoreId = (stChoose.scheduler.runQueueOnCore bootCoreId).remove tid := by
                          simp only [setCurrentThread] at hStep
                          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
                          obtain ⟨_, rfl⟩ := hStep
                          simp
                        intro t hMem
                        simp [SchedulerState.runnable] at hMem
                        rw [hSchedSt', RunQueue.mem_toList_iff_mem, RunQueue.mem_remove] at hMem
                        obtain ⟨hMemOrig, _⟩ := hMem
                        rw [← RunQueue.mem_toList_iff_mem] at hMemOrig
                        have hMemOrig' : t ∈ st.scheduler.runnable := by
                          rw [← hStEq]; simp [SchedulerState.runnable]; exact hMemOrig
                        obtain ⟨tcb', hTcb'⟩ := hAllTcb t hMemOrig'
                        rw [← hStEq] at hTcb'
                        rw [hObjSt']
                        exact saveOutgoingContext_preserves_tcb stChoose t.toObjId tcb' hTcb' hObjInvC
                      · have hSchedOk' : ¬((stChoose.scheduler.runQueueOnCore bootCoreId).contains tid = true ∧ tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)) := by
                          simpa [RunQueue.mem_iff_contains] using hSchedOk
                        simp [hSchedOk'] at hStep

/-- WS-F6/D3: `handleYield` preserves `runnableThreadsAreTCBs`.
`handleYield` re-enqueues the current thread then calls `schedule`. Objects are
unchanged, and the re-enqueued thread is a TCB via `currentThreadValid`.
TPI-D12: Composition of schedule preservation + re-enqueue TCB-existence. -/
theorem handleYield_preserves_runnableThreadsAreTCBs
    (st st' : SystemState)
    (hAllTcb : ∀ t, t ∈ st.scheduler.runnable →
      ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb))
    (hObjInv : st.objects.invExt)
    (hStep : handleYield st = .ok ((), st')) :
    runnableThreadsAreTCBs st' := by
  unfold handleYield SystemState.getTcb? at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
      -- V5-F: handleYield now returns .error .invalidArgument when current = none
      simp [hCur] at hStep
  | some tid =>
      cases hObj : st.objects[tid.toObjId]? with
      | none => simp [hCur, hObj] at hStep
      | some obj =>
          cases obj with
          | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
              simp [hCur, hObj] at hStep
          | tcb tcb =>
              simp only [hCur, hObj] at hStep
              apply schedule_preserves_runnableThreadsAreTCBs _ st' _ (by exact hObjInv) hStep
              intro t hMem
              simp [SchedulerState.runnable] at hMem
              rw [RunQueue.mem_toList_iff_mem] at hMem
              rw [RunQueue.mem_rotateToBack] at hMem
              replace hMem := RunQueue.mem_of_mem_insert _ _ _ hMem
              cases hMem with
              | inl hOld =>
                  rw [← RunQueue.mem_toList_iff_mem] at hOld
                  exact hAllTcb t (by simp [SchedulerState.runnable]; exact hOld)
              | inr hEq =>
                  subst hEq
                  exact ⟨tcb, hObj⟩

/-- WS-F6/D3: `timerTick` preserves `runnableThreadsAreTCBs`.
`timerTick` may call `schedule` when the time-slice expires. Objects are unchanged.
TPI-D12: Composition via schedule_preserves_runnableThreadsAreTCBs. -/
theorem timerTick_preserves_runnableThreadsAreTCBs
    (st st' : SystemState)
    (hAllTcb : ∀ t, t ∈ st.scheduler.runnable →
      ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb))
    (hObjInv : st.objects.invExt)
    (hStep : timerTick st = .ok ((), st')) :
    runnableThreadsAreTCBs st' := by
  unfold timerTick at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
      -- No current thread: only machine timer advances
      simp [hCur] at hStep; cases hStep
      intro tid hMem
      exact hAllTcb tid hMem
  | some curTid =>
      simp only [hCur] at hStep
      cases hObj : st.getTcb? curTid with
      | none =>
        rw [SystemState.getTcbWitnessed?_eq_none hObj] at hStep
        simp at hStep
      | some tcb =>
              rw [SystemState.getTcbWitnessed?_eq_some hObj] at hStep
              dsimp only [SystemState.rewriteObject] at hStep
              by_cases hExp : tcb.timeSlice ≤ 1
              · -- Time-slice expired: reset TCB, re-enqueue, schedule
                rw [if_pos hExp] at hStep
                have hObjInv' := ObjectStore.invExt_insert st.objects curTid.toObjId (KernelObject.tcb { tcb with timeSlice := st.scheduler.configDefaultTimeSlice }) hObjInv
                apply schedule_preserves_runnableThreadsAreTCBs _ st' _ hObjInv' hStep
                intro t hMem
                simp [SchedulerState.runnable] at hMem
                rw [RunQueue.mem_toList_iff_mem] at hMem
                replace hMem := RunQueue.mem_of_mem_insert _ _ _ hMem
                cases hMem with
                | inl hOld =>
                    rw [← RunQueue.mem_toList_iff_mem] at hOld
                    have hMemOrig : t ∈ st.scheduler.runnable := by
                      simp [SchedulerState.runnable]; exact hOld
                    obtain ⟨tcbT, hTcbT⟩ := hAllTcb t hMemOrig
                    rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv]
                    by_cases hEq : curTid.toObjId == t.toObjId
                    · simp [hEq]
                    · simp [hEq]; exact ⟨tcbT, hTcbT⟩
                | inr hEq =>
                    subst hEq
                    rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv]
                    simp [BEq.beq]
              · -- Time-slice not expired: decrement, no schedule call
                rw [if_neg hExp] at hStep
                simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, rfl⟩ := hStep
                intro tid hMem
                obtain ⟨tcbT, hTcbT⟩ := hAllTcb tid hMem
                rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv]
                by_cases hEqId : curTid.toObjId == tid.toObjId
                · simp [hEqId]
                · simp [hEqId]; exact ⟨tcbT, hTcbT⟩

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

/-- Helper: `schedulerPriorityMatch` transfers through `saveOutgoingContext` because
the scheduler (runQueue) is unchanged, TCB fields (priority,
schedContextBinding) are preserved, and SchedContext objects are untouched. -/
private theorem schedulerPriorityMatch_of_saveOutgoingContext
    (st : SystemState) (hPM : schedulerPriorityMatch st)
    (hObjInv : st.objects.invExt) :
    schedulerPriorityMatch (saveOutgoingContext st) := by
  have hSchedEq : (saveOutgoingContext st).scheduler = st.scheduler := saveOutgoingContext_scheduler st
  intro tid hMem
  rw [hSchedEq] at hMem
  have hOrig := hPM tid hMem
  cases hTid : st.objects[tid.toObjId]? with
  | none =>
    have hNonTcb := saveOutgoingContext_preserves_non_tcb_lookup st tid.toObjId
      (by intro tcb h; rw [hTid] at h; exact absurd h (by simp)) hObjInv
    rw [hSchedEq]; rw [hNonTcb]; simp [hTid]
  | some obj =>
    cases obj with
    | tcb tcb =>
      obtain ⟨tcb', hTcb', _, hPri, _, _⟩ :=
        saveOutgoingContext_tcb_fields st tid.toObjId tcb hTid hObjInv
      simp [hTid] at hOrig; rw [hSchedEq]; simp [hTcb']
      simp [hPri]; exact hOrig
    | _ =>
      have hNonTcb := saveOutgoingContext_preserves_non_tcb_lookup st tid.toObjId
        (by intro tcb h; rw [hTid] at h; exact absurd h (by simp)) hObjInv
      rw [hSchedEq]; rw [hNonTcb]; exact hOrig

/-- R6-D: `switchDomain` preserves `schedulerPriorityMatch`.
    switchDomain may insert the current thread at its priority; objects come from
    `saveOutgoingContext` which preserves TCB priorities.
    The proof follows the pattern of `switchDomain_preserves_runnableThreadsAreTCBs`. -/
private theorem switchDomain_preserves_schedulerPriorityMatch
    (st st' : SystemState)
    (hBase : schedulerInvariantBundle st)
    (hPM : schedulerPriorityMatch st)
    (hObjInv : st.objects.invExt)
    (hStep : switchDomain st = .ok ((), st')) :
    schedulerPriorityMatch st' := by
  unfold switchDomain SystemState.getTcb? at hStep
  cases hSched : st.scheduler.domainSchedule with
  | nil =>
    simp [hSched] at hStep; obtain ⟨_, rfl⟩ := hStep; exact hPM
  | cons entry rest =>
    simp [hSched] at hStep
    split at hStep
    · -- AK2-I: `.error` fallback; contradiction discharged during split.
      simp at hStep
    · rename_i _ hGet
      simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨_, hSt⟩ := hStep
      -- Extract field equalities before subst
      have hObjEq : st'.objects = (saveOutgoingContext st).objects := by subst hSt; rfl
      -- Get schedulerPriorityMatch on saveOutgoingContext state
      have hPMSave := schedulerPriorityMatch_of_saveOutgoingContext st hPM hObjInv
      cases hCur : (st.scheduler.currentOnCore bootCoreId) with
      | none =>
        have hRQEq : (st'.scheduler.runQueueOnCore bootCoreId) = (st.scheduler.runQueueOnCore bootCoreId) := by
          subst hSt; simp [hCur]
        exact schedulerPriorityMatch_of_runQueue_objects_eq (saveOutgoingContext st) st'
          hPMSave (by rw [hRQEq, saveOutgoingContext_scheduler]) hObjEq
      | some curTid =>
        cases hCurObj : st.objects[curTid.toObjId]? with
        | none =>
          have hRQEq : (st'.scheduler.runQueueOnCore bootCoreId) = (st.scheduler.runQueueOnCore bootCoreId) := by
            subst hSt; simp [hCur, hCurObj]
          exact schedulerPriorityMatch_of_runQueue_objects_eq (saveOutgoingContext st) st'
            hPMSave (by rw [hRQEq, saveOutgoingContext_scheduler]) hObjEq
        | some obj =>
          cases obj with
          | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
            have hRQEq : (st'.scheduler.runQueueOnCore bootCoreId) = (st.scheduler.runQueueOnCore bootCoreId) := by
              subst hSt; simp [hCur, hCurObj]
            exact schedulerPriorityMatch_of_runQueue_objects_eq (saveOutgoingContext st) st'
              hPMSave (by rw [hRQEq, saveOutgoingContext_scheduler]) hObjEq
          | tcb curTcb =>
            -- runQueue = insert curTid (curTcb.priority)
            have hRQEq : (st'.scheduler.runQueueOnCore bootCoreId) = (st.scheduler.runQueueOnCore bootCoreId).insert curTid (curTcb.priority) := by
              subst hSt; simp [hCur, hCurObj]
            -- Need to show schedulerPriorityMatch for the insert case
            -- Build from schedulerPriorityMatch_insert on st, then bridge objects
            intro tid hMem
            rw [hRQEq] at hMem
            have hInsert := schedulerPriorityMatch_insert st curTid curTcb hPM hBase.1 hCur hCurObj tid hMem
            -- Bridge: st.objects → st'.objects = (saveOutgoingContext st).objects
            rw [hObjEq, hRQEq]
            cases hTid : st.objects[tid.toObjId]? with
            | none =>
              have hNonTcb := saveOutgoingContext_preserves_non_tcb_lookup st tid.toObjId
                (by intro tcb h; rw [hTid] at h; exact absurd h (by simp)) hObjInv
              simp [hNonTcb, hTid]
            | some tidObj =>
              cases tidObj with
              | tcb tidTcb =>
                obtain ⟨tcb', hTcb', _, hPri, _, _⟩ :=
                  saveOutgoingContext_tcb_fields st tid.toObjId tidTcb hTid hObjInv
                simp [hTid] at hInsert; simp [hTcb']
                simp [hPri]; exact hInsert
              | _ =>
                have hNonTcb := saveOutgoingContext_preserves_non_tcb_lookup st tid.toObjId
                  (by intro tcb h; rw [hTid] at h; exact absurd h (by simp)) hObjInv
                simp [hNonTcb, hTid]

-- ============================================================================
-- V5-H: domainTimeRemainingPositive preservation
-- ============================================================================

/-- V5-H: `saveOutgoingContext` preserves `domainTimeRemaining`.
    It only modifies `objects`, not `scheduler`. -/
private theorem saveOutgoingContext_domainTimeRemaining_eq (st : SystemState) :
    ((saveOutgoingContext st).scheduler.domainTimeRemainingOnCore bootCoreId) =
    (st.scheduler.domainTimeRemainingOnCore bootCoreId) := by
  unfold saveOutgoingContext
  cases (st.scheduler.currentOnCore bootCoreId) with
  | none => rfl
  | some outTid => dsimp only; rw [SystemState.updateTcb_scheduler]

/-- V5-H: `restoreIncomingContext` preserves `domainTimeRemaining`.
    It only modifies `machine`, not `scheduler`. -/
private theorem restoreIncomingContext_domainTimeRemaining_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    ((restoreIncomingContext st tid).scheduler.domainTimeRemainingOnCore bootCoreId) =
    (st.scheduler.domainTimeRemainingOnCore bootCoreId) := by
  unfold restoreIncomingContext SystemState.getTcb?
  cases hObj : st.objects[tid.toObjId]? with
  | none => rfl
  | some obj => cases obj <;> simp

/-- V5-H: `schedule` preserves `domainTimeRemainingPositive`.
    `schedule` does not modify `domainTimeRemaining`. -/
theorem schedule_preserves_domainTimeRemainingPositive
    (st st' : SystemState)
    (hInv : domainTimeRemainingPositive st)
    (_hObjInv : st.objects.invExt)
    (hStep : schedule st = .ok ((), st')) :
    domainTimeRemainingPositive st' := by
  unfold schedule SystemState.getTcb? at hStep
  cases hChoose : chooseThread st with
  | error e => simp [hChoose] at hStep
  | ok pick =>
    cases pick with
    | mk next stChoose =>
      have hState := chooseThread_preserves_state st stChoose next hChoose
      cases next with
      | none =>
        simp only [hChoose] at hStep
        -- hStep : setCurrentThread none (saveOutgoingContext stChoose) = .ok ((), st')
        unfold setCurrentThread at hStep
        simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
        obtain ⟨_, rfl⟩ := hStep
        -- st' = { saveOutgoingContext stChoose with scheduler.current := none }
        unfold domainTimeRemainingPositive at *
        -- domainTimeRemaining is in scheduler, current change doesn't affect it
        show ({ saveOutgoingContext stChoose with scheduler := (saveOutgoingContext stChoose).scheduler.setCurrentOnCore bootCoreId none }).scheduler.domainTimeRemainingOnCore bootCoreId > 0
        simp only
        show ((saveOutgoingContext stChoose).scheduler.domainTimeRemainingOnCore bootCoreId) > 0
        rw [saveOutgoingContext_domainTimeRemaining_eq, hState]
        exact hInv
      | some tid =>
        cases hObj : stChoose.objects[tid.toObjId]? with
        | none => simp [hChoose, hObj] at hStep
        | some obj =>
          cases obj with
          | tcb tcb =>
            by_cases hOk : tid ∈ (stChoose.scheduler.runQueueOnCore bootCoreId) ∧ tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)
            · -- schedule path: setCurrentThread ∘ restoreIncomingContext ∘ dequeue ∘ saveOutgoingContext
              -- None of these modify domainTimeRemaining.
              simp only [hChoose, hObj, hOk] at hStep
              -- hStep : setCurrentThread (some tid) (restoreIncomingContext ... tid) = .ok ((), st')
              -- Extract st' = the result state
              unfold setCurrentThread at hStep
              obtain ⟨_, rfl⟩ := hStep
              -- Goal: domainTimeRemainingPositive of { restoreIncomingContext ... with scheduler.current := ... }
              unfold domainTimeRemainingPositive at *
              -- current doesn't affect domainTimeRemaining
              show ((restoreIncomingContext _ tid).scheduler.domainTimeRemainingOnCore bootCoreId) > 0
              rw [restoreIncomingContext_domainTimeRemaining_eq]
              -- dequeue sets runQueue only; cross-lemma frames domainTimeRemaining
              simp only [SchedulerState.setRunQueueOnCore_domainTimeRemainingOnCore]
              rw [saveOutgoingContext_domainTimeRemaining_eq, hState]
              exact hInv
            · have hOk' : ¬((stChoose.scheduler.runQueueOnCore bootCoreId).contains tid = true ∧
                  tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)) := by
                simpa [RunQueue.mem_iff_contains] using hOk
              simp [hChoose, hObj, hOk'] at hStep
          | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
            simp [hChoose, hObj] at hStep

/-- V5-H: `handleYield` preserves `domainTimeRemainingPositive`.
    `handleYield` does not modify `domainTimeRemaining`. -/
theorem handleYield_preserves_domainTimeRemainingPositive
    (st st' : SystemState)
    (hInv : domainTimeRemainingPositive st)
    (hObjInv : st.objects.invExt)
    (hStep : handleYield st = .ok ((), st')) :
    domainTimeRemainingPositive st' := by
  unfold handleYield SystemState.getTcb? at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    -- V5-F: handleYield returns error when current = none
    simp only [hCur] at hStep; cases hStep
  | some tid =>
    simp only [hCur] at hStep
    cases hObj : st.objects[tid.toObjId]? with
    | none => simp [hObj] at hStep
    | some obj =>
      cases obj with
      | tcb tcb =>
        simp only [hObj] at hStep
        apply schedule_preserves_domainTimeRemainingPositive _ st' _ _ hStep
        · -- domainTimeRemainingPositive of intermediate state
          unfold domainTimeRemainingPositive at *; simp; exact hInv
        · exact hObjInv
      | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep

/-- V5-H: `timerTick` preserves `domainTimeRemainingPositive`.
    `timerTick` only modifies `timeSlice`/`machine`, not `domainTimeRemaining`. -/
theorem timerTick_preserves_domainTimeRemainingPositive
    (st st' : SystemState)
    (hInv : domainTimeRemainingPositive st)
    (hObjInv : st.objects.invExt)
    (hStep : timerTick st = .ok ((), st')) :
    domainTimeRemainingPositive st' := by
  unfold timerTick at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    simp only [hCur, Except.ok.injEq, Prod.mk.injEq] at hStep
    obtain ⟨_, rfl⟩ := hStep; exact hInv
  | some tid =>
    simp only [hCur] at hStep
    cases hObj : st.getTcb? tid with
    | none =>
      rw [SystemState.getTcbWitnessed?_eq_none hObj] at hStep
      simp at hStep
    | some tcb =>
        rw [SystemState.getTcbWitnessed?_eq_some hObj] at hStep
        dsimp only [SystemState.rewriteObject] at hStep
        by_cases hExpire : tcb.timeSlice ≤ 1
        · -- Time-slice expired: schedule on modified state
          simp only [hExpire, ite_true] at hStep
          have hObjInv' := ObjectStore.invExt_insert st.objects tid.toObjId
            (KernelObject.tcb { tcb with timeSlice := st.scheduler.configDefaultTimeSlice }) hObjInv
          apply schedule_preserves_domainTimeRemainingPositive _ st' _ hObjInv' hStep
          -- domainTimeRemainingPositive of intermediate state: scheduler unchanged
          unfold domainTimeRemainingPositive at *; simp; exact hInv
        · -- Time-slice not expired: only objects/machine changed
          simp only [hExpire, ite_false, Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep; exact hInv

/-- V5-H: `switchDomain` preserves `domainTimeRemainingPositive`.
    In the active branch, `domainTimeRemaining` is set to `entry.length`.
    Requires that all domain schedule entries have positive length. -/
theorem switchDomain_preserves_domainTimeRemainingPositive
    (st st' : SystemState)
    (hInv : domainTimeRemainingPositive st)
    (hEntriesPos : ∀ e, e ∈ st.scheduler.domainSchedule → e.length > 0)
    (hStep : switchDomain st = .ok ((), st')) :
    domainTimeRemainingPositive st' := by
  unfold switchDomain SystemState.getTcb? at hStep
  cases hSched : st.scheduler.domainSchedule with
  | nil => simp [hSched] at hStep; obtain ⟨_, rfl⟩ := hStep; exact hInv
  | cons entry rest =>
    simp only [hSched] at hStep
    split at hStep
    · -- AK2-I: `.error` fallback; contradiction discharged during split.
      simp at hStep
    · rename_i nextEntry _
      simp at hStep; obtain ⟨_, rfl⟩ := hStep
      unfold domainTimeRemainingPositive; simp
      have hInList : nextEntry ∈ (entry :: rest) := by
        rename_i hGet
        exact List.mem_of_getElem? hGet
      exact hEntriesPos nextEntry (hSched ▸ hInList)

-- ============================================================================
-- X2-A/X2-C: domainSchedule frame lemmas
-- The domain schedule is set once at boot and is immutable at runtime.
-- Every scheduler operation preserves it, so these are pure frame lemmas.
-- ============================================================================

/-- X2-A: `switchDomain` preserves `domainSchedule`. In no-op branches (empty schedule,
    `getElem?` miss) the state is unchanged. In the active branch, the scheduler update
    uses `{ st.scheduler with ... }` which does not include `domainSchedule`. -/
theorem switchDomain_preserves_domainSchedule
    (st st' : SystemState)
    (hStep : switchDomain st = .ok ((), st')) :
    st'.scheduler.domainSchedule = st.scheduler.domainSchedule := by
  unfold switchDomain SystemState.getTcb? at hStep
  cases hSched : st.scheduler.domainSchedule with
  | nil =>
    simp [hSched] at hStep; cases hStep; exact hSched
  | cons entry rest =>
    simp only [hSched] at hStep
    split at hStep
    · -- AK2-I: `.error` fallback; contradiction discharged during split.
      simp at hStep
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨_, rfl⟩ := hStep
      -- The 5-setter chain leaves domainSchedule untouched (defeq to st.scheduler's).
      exact hSched

/-- X2-C: `saveOutgoingContext` preserves `domainSchedule`. -/
private theorem saveOutgoingContext_preserves_domainSchedule
    (st : SystemState) :
    (saveOutgoingContext st).scheduler.domainSchedule = st.scheduler.domainSchedule := by
  unfold saveOutgoingContext
  cases (st.scheduler.currentOnCore bootCoreId) with
  | none => rfl
  | some outTid => dsimp only; rw [SystemState.updateTcb_scheduler]

/-- X2-C: `restoreIncomingContext` preserves `domainSchedule`. -/
theorem restoreIncomingContext_preserves_domainSchedule
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    (restoreIncomingContext st tid).scheduler.domainSchedule = st.scheduler.domainSchedule := by
  unfold restoreIncomingContext SystemState.getTcb?
  split <;> simp

/-- X2-C: `chooseThread` preserves `domainSchedule`. -/
private theorem chooseThread_preserves_domainSchedule
    (st stCT : SystemState) (opt : Option SeLe4n.ThreadId)
    (hStep : chooseThread st = .ok (opt, stCT)) :
    stCT.scheduler.domainSchedule = st.scheduler.domainSchedule := by
  rw [chooseThread_preserves_state st stCT opt hStep]

/-- X2-C: `schedule` preserves `domainSchedule`. `schedule` only modifies `runQueue`,
    `current`, `objects`, and `machine` — never `domainSchedule`. -/
theorem schedule_preserves_domainSchedule
    (st st' : SystemState)
    (hStep : schedule st = .ok ((), st')) :
    st'.scheduler.domainSchedule = st.scheduler.domainSchedule := by
  unfold schedule SystemState.getTcb? at hStep
  cases hCT : chooseThread st with
  | error e => simp [hCT] at hStep
  | ok pair =>
    cases pair with
    | mk opt stCT =>
      have hSchedCT := chooseThread_preserves_domainSchedule st stCT opt hCT
      simp [hCT] at hStep
      cases opt with
      | none =>
        simp at hStep; unfold setCurrentThread at hStep; cases hStep
        show (saveOutgoingContext stCT).scheduler.domainSchedule = st.scheduler.domainSchedule
        rw [saveOutgoingContext_preserves_domainSchedule, hSchedCT]
      | some tid =>
        simp at hStep
        split at hStep
        · rename_i tcb _
          split at hStep
          · unfold setCurrentThread restoreIncomingContext saveOutgoingContext SystemState.getTcb? at hStep
            split at hStep <;> simp only [Except.ok.injEq, Prod.mk.injEq] at hStep <;>
              obtain ⟨_, rfl⟩ := hStep <;> exact hSchedCT
          · simp at hStep
        · simp at hStep

/-- X2-C: `handleYield` preserves `domainSchedule`. -/
theorem handleYield_preserves_domainSchedule
    (st st' : SystemState)
    (hStep : handleYield st = .ok ((), st')) :
    st'.scheduler.domainSchedule = st.scheduler.domainSchedule := by
  unfold handleYield SystemState.getTcb? at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none => simp [hCur] at hStep
  | some tid =>
    simp [hCur] at hStep
    split at hStep
    · rename_i tcb _
      have := schedule_preserves_domainSchedule _ _ hStep
      simp at this; exact this
    · simp at hStep

/-- X2-C: `timerTick` preserves `domainSchedule`. -/
theorem timerTick_preserves_domainSchedule
    (st st' : SystemState)
    (hStep : timerTick st = .ok ((), st')) :
    st'.scheduler.domainSchedule = st.scheduler.domainSchedule := by
  unfold timerTick at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    simp [hCur] at hStep; obtain ⟨_, rfl⟩ := hStep; rfl
  | some tid =>
    simp [hCur] at hStep
    split at hStep
    · rename_i tcb _ _
      split at hStep
      · -- Time-slice expired: schedule is called
        have hSched := schedule_preserves_domainSchedule _ _ hStep
        simp [SystemState.rewriteObject_scheduler] at hSched; exact hSched
      · -- Time-slice not expired: only objects/machine changed
        simp at hStep; obtain ⟨_, rfl⟩ := hStep; rfl
    · simp at hStep

/-- WS-H6/WS-H12b/WS-H12e/V5-H/X2-A: `switchDomain` preserves the full scheduler invariant bundle.
    V5-H: Now includes `domainTimeRemainingPositive` as the 7th conjunct.
    X2-A: `domainScheduleEntriesPositive` as the 8th conjunct (frame lemma — `domainSchedule`
    immutable at runtime). `hEntriesPos` is now extracted from the bundle instead of
    being required as an external hypothesis. -/
theorem switchDomain_preserves_schedulerInvariantBundleFull
    (st st' : SystemState)
    (hInv : schedulerInvariantBundleFull st)
    (hObjInv : st.objects.invExt)
    (hStep : switchDomain st = .ok ((), st')) :
    schedulerInvariantBundleFull st' := by
  rcases hInv with ⟨hBase, hTS, hCurTS, hCtx, hRunnTcb, hPM, hDTR, hEntries⟩
  have hEntriesPos := hEntries
  exact ⟨switchDomain_preserves_schedulerInvariantBundle st st' hBase hStep,
         switchDomain_preserves_timeSlicePositive st st' hTS hCurTS hObjInv hStep,
         switchDomain_preserves_currentTimeSlicePositive st st' hCurTS hStep,
         switchDomain_preserves_contextMatchesCurrent st st' hCtx hStep,
         switchDomain_preserves_runnableThreadsAreTCBs st st' hRunnTcb hObjInv hStep,
         switchDomain_preserves_schedulerPriorityMatch st st' hBase hPM hObjInv hStep,
         switchDomain_preserves_domainTimeRemainingPositive st st' hDTR hEntriesPos hStep,
         fun e hMem => hEntries e (switchDomain_preserves_domainSchedule st st' hStep ▸ hMem)⟩

-- ============================================================================
-- WS-H12c/H-03: contextMatchesCurrent preservation proofs
-- ============================================================================

/-- WS-H12c/H-03: `schedule` establishes (and therefore preserves)
`contextMatchesCurrent`. The inline context switch in `schedule` atomically
saves the outgoing thread's registers and restores the incoming thread's
registers, ensuring machine.regs = currentThread.registerContext. -/
private theorem schedule_preserves_contextMatchesCurrent
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : schedule st = .ok ((), st')) :
    contextMatchesCurrent st' := by
  unfold schedule SystemState.getTcb? at hStep
  cases hChoose : chooseThread st with
  | error e => simp [hChoose] at hStep
  | ok pick =>
    cases pick with
    | mk next stChoose =>
      cases next with
      | none =>
        simp only [hChoose] at hStep
        have hSet : setCurrentThread none (saveOutgoingContext stChoose) = .ok ((), st') := hStep
        simp [setCurrentThread] at hSet
        subst hSet
        simp [contextMatchesCurrent]
      | some tid =>
        cases hObj : stChoose.objects[tid.toObjId]? with
        | none => simp [hChoose, hObj] at hStep
        | some obj =>
          cases obj with
          | tcb tcb =>
            by_cases hOk : tid ∈ (stChoose.scheduler.runQueueOnCore bootCoreId) ∧ tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)
            · simp only [hChoose, hObj, hOk] at hStep
              have hSet := hStep
              simp [setCurrentThread] at hSet
              subst hSet
              -- After setCurrentThread: current = some tid
              -- objects = stRestored.objects = (restoreIncomingContext stDequeued tid).objects
              -- = stDequeued.objects = (saveOutgoingContext stChoose).objects
              -- machine = stRestored.machine = (restoreIncomingContext stDequeued tid).machine
              -- Need: objects[tid.toObjId]? has a TCB and machine.regs = tcb'.registerContext
              -- chooseThread preserves state, so stChoose.objects = st.objects
              have hState := chooseThread_preserves_state st stChoose (some tid) hChoose
              have hObjInvC : stChoose.objects.invExt := hState ▸ hObjInv
              have ⟨tcb', hTcb'⟩ := saveOutgoingContext_preserves_tcb stChoose tid.toObjId tcb hObj hObjInvC
              simp only [contextMatchesCurrent, SchedulerState.setCurrentOnCore_currentOnCore_self,
                SeLe4n.ThreadId.linkNorm_some _ (RunQueue.ne_reserved_of_mem hOk.1), hTcb']
              -- restoreIncomingContext sets machine.regs = tcb'.registerContext
              simp only [restoreIncomingContext, hTcb', MachineState.regs_setRegsOnCore_bootCore, SystemState.getTcb?]
              exact RegisterFile.beq_self _
            · have hOk' : ¬((stChoose.scheduler.runQueueOnCore bootCoreId).contains tid = true ∧
                  tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)) := by
                simpa [RunQueue.mem_iff_contains] using hOk
              simp [hChoose, hObj, hOk'] at hStep
          | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
            simp [hChoose, hObj] at hStep

/-- WS-H12c/H-03: `handleYield` preserves `contextMatchesCurrent`.
`handleYield` calls `schedule` which re-establishes the invariant. -/
private theorem handleYield_preserves_contextMatchesCurrent
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : handleYield st = .ok ((), st')) :
    contextMatchesCurrent st' := by
  unfold handleYield SystemState.getTcb? at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    -- V5-F: handleYield now returns .error .invalidArgument when current = none
    simp only [hCur] at hStep; cases hStep
  | some tid =>
    simp only [hCur] at hStep
    cases hObj : st.objects[tid.toObjId]? with
    | none => simp [hObj] at hStep
    | some obj =>
      cases obj with
      | tcb tcb =>
        simp only [hObj] at hStep
        apply schedule_preserves_contextMatchesCurrent _ st' _ hStep
        exact hObjInv
      | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep

/-- WS-H12c/H-03: `timerTick` preserves `contextMatchesCurrent`.
- When no thread is current: only advances machine timer, current remains none → vacuous.
- When time slice doesn't expire: decrements timeSlice via storeObject, machine.regs and
  current are unchanged → invariant preserved.
- When time slice expires: re-enqueues + calls `schedule` → invariant re-established. -/
private theorem timerTick_preserves_contextMatchesCurrent
    (st st' : SystemState)
    (hInv : contextMatchesCurrent st)
    (hObjInv : st.objects.invExt)
    (hStep : timerTick st = .ok ((), st')) :
    contextMatchesCurrent st' := by
  unfold timerTick at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    -- No current thread → just advance timer → current = none → vacuous
    simp only [hCur, Except.ok.injEq, Prod.mk.injEq] at hStep
    obtain ⟨_, hStEq⟩ := hStep; subst hStEq
    simp [contextMatchesCurrent, hCur]
  | some curTid =>
    simp only [hCur] at hStep
    cases hObj : st.getTcb? curTid with
    | none =>
      rw [SystemState.getTcbWitnessed?_eq_none hObj] at hStep
      simp at hStep
    | some tcb =>
        rw [SystemState.getTcbWitnessed?_eq_some hObj] at hStep
        dsimp only [SystemState.rewriteObject] at hStep
        have hRaw : st.objects[curTid.toObjId]? = some (.tcb tcb) :=
          (SystemState.getTcb?_eq_some_iff st curTid tcb).mp hObj
        by_cases hExpire : tcb.timeSlice ≤ 1
        · -- Time slice expired → re-enqueue + schedule
          simp only [hExpire, ite_true] at hStep
          have hObjInv' := ObjectStore.invExt_insert st.objects curTid.toObjId (KernelObject.tcb { tcb with timeSlice := st.scheduler.configDefaultTimeSlice }) hObjInv
          exact schedule_preserves_contextMatchesCurrent _ st' hObjInv' hStep
        · -- Time slice not expired → inline state construction
          simp only [hExpire, ite_false, Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, hStEq⟩ := hStep; subst hStEq
          -- st' = { st with objects := ..insert.., machine := tick st.machine }
          -- current unchanged (= some curTid), machine.regs unchanged (tick only changes timer)
          simp only [contextMatchesCurrent, hCur]
          rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv, beq_self_eq_true]; simp
          -- Goal: (tick st.machine).regs = tcb.registerContext
          simp only [contextMatchesCurrent, hCur, hRaw] at hInv
          simp only [tick]; exact beq_iff_eq.mp hInv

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

-- ============================================================================
-- R6-D: schedulerPriorityMatch preservation lemmas
-- ============================================================================

-- ============================================================================
-- R6-D: schedulerPriorityMatch preservation lemmas (schedule, handleYield, timerTick)
-- ============================================================================

-- ============================================================================
-- R6-D: schedulerPriorityMatch preservation lemmas
-- ============================================================================

-- ============================================================================
-- R6-D: schedulerPriorityMatch preservation lemmas (schedule, handleYield, timerTick)
-- ============================================================================

/-- R6-D: `schedule` preserves `schedulerPriorityMatch`. Schedule removes the
    dispatched thread and modifies TCBs via context save/restore. Since context
    save only changes `registerContext` (not `priority`), the priority mapping is
    preserved for all remaining runQueue members.
    Proof follows `schedule_preserves_runnableThreadsAreTCBs` pattern. -/
private theorem schedule_preserves_schedulerPriorityMatch
    (st st' : SystemState)
    (hpm : schedulerPriorityMatch st)
    (hAllTcb : ∀ t, t ∈ st.scheduler.runnable →
      ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb))
    (hObjInv : st.objects.invExt)
    (hStep : schedule st = .ok ((), st')) :
    schedulerPriorityMatch st' := by
  unfold schedule SystemState.getTcb? at hStep
  cases hChoose : chooseThread st with
  | error e => simp [hChoose] at hStep
  | ok pick =>
    cases pick with
    | mk next stChoose =>
      have hStEqBase := chooseThread_preserves_state st stChoose next (by rw [hChoose])
      have hObjInvC : stChoose.objects.invExt := hStEqBase ▸ hObjInv
      cases next with
      | none =>
        -- Idle: no thread dispatched, runQueue unchanged
        simp only [hChoose] at hStep
        have hObjSt' : st'.objects = (saveOutgoingContext stChoose).objects := by
          simp only [setCurrentThread] at hStep
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep; rfl
        have hRQSt' : (st'.scheduler.runQueueOnCore bootCoreId) = (stChoose.scheduler.runQueueOnCore bootCoreId) := by
          simp only [setCurrentThread] at hStep
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep; simp [saveOutgoingContext_scheduler]
        intro tid hMem
        rw [hRQSt'] at hMem ⊢
        rw [hObjSt']
        -- stChoose = st means (stChoose.scheduler.runQueueOnCore bootCoreId) = (st.scheduler.runQueueOnCore bootCoreId) etc.
        have hRQEq : (stChoose.scheduler.runQueueOnCore bootCoreId) = (st.scheduler.runQueueOnCore bootCoreId) := by rw [hStEqBase]
        have hObjEq : stChoose.objects = st.objects := by rw [hStEqBase]
        rw [hRQEq] at hMem
        have hOldPM := hpm tid hMem
        have hMemRunnable : tid ∈ st.scheduler.runnable := by
          simp [SchedulerState.runnable]
          exact (RunQueue.mem_toList_iff_mem _ _).mpr hMem
        obtain ⟨tcb, hTcb⟩ := hAllTcb tid hMemRunnable
        have hTcbC : stChoose.objects[tid.toObjId]? = some (.tcb tcb) := by rw [hObjEq]; exact hTcb
        obtain ⟨tcb', hTcb', _, hPrioEq, _, _⟩ :=
          saveOutgoingContext_tcb_fields stChoose tid.toObjId tcb hTcbC hObjInvC
        -- Goal: match (saveOutgoing).objects.get? tid.toObjId with tcb → threadPrio = prio
        -- Key facts: hTcb' gives the saveOutgoing lookup; hPrioEq links priorities
        -- hOldPM gives the original match result with st's priorityOf
        -- Strategy: show the match on objects.get? gives .tcb tcb', then rewrite prio
        rw [hTcb']; simp only
        -- Goal: (stChoose.scheduler.runQueueOnCore bootCoreId).priorityOf tid = some (tcb.priority')
        simp [hPrioEq]
        -- Goal: (stChoose.scheduler.runQueueOnCore bootCoreId).priorityOf tid = some (tcb.priority)
        -- Convert stChoose → st via hRQEq
        have : (stChoose.scheduler.runQueueOnCore bootCoreId) = (st.scheduler.runQueueOnCore bootCoreId) := by
          rw [hStEqBase]
        rw [this]
        -- Now use hOldPM
        rw [hTcb] at hOldPM; simp only at hOldPM
        exact hOldPM
      | some selTid =>
        -- Dispatch: selTid removed, context save/restore
        simp only [hChoose] at hStep
        cases hObj : stChoose.objects[selTid.toObjId]? with
        | none => simp [hObj] at hStep
        | some obj =>
          cases obj with
          | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
            simp [hObj] at hStep
          | tcb tcb =>
            simp only [hObj] at hStep
            by_cases hSchedOk : selTid ∈ (stChoose.scheduler.runQueueOnCore bootCoreId) ∧ tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)
            · rw [if_pos hSchedOk] at hStep
              have hObjSt' : st'.objects = (saveOutgoingContext stChoose).objects := by
                simp only [setCurrentThread] at hStep
                simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, rfl⟩ := hStep; simp [restoreIncomingContext_objects]
              have hSchedSt' : (st'.scheduler.runQueueOnCore bootCoreId) = (stChoose.scheduler.runQueueOnCore bootCoreId).remove selTid := by
                simp only [setCurrentThread] at hStep
                simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, rfl⟩ := hStep
                simp
              intro t hMem
              rw [hSchedSt'] at hMem
              rw [RunQueue.mem_remove] at hMem
              obtain ⟨hMemOrig, hNeSelTid⟩ := hMem
              -- Convert to st-level membership
              have hRQEq : (stChoose.scheduler.runQueueOnCore bootCoreId) = (st.scheduler.runQueueOnCore bootCoreId) := by rw [hStEqBase]
              have hObjEq : stChoose.objects = st.objects := by rw [hStEqBase]
              have hMemSt : t ∈ (st.scheduler.runQueueOnCore bootCoreId) := by rw [← hRQEq]; exact hMemOrig
              have hMemRunnable : t ∈ st.scheduler.runnable := by
                simp [SchedulerState.runnable]
                exact (RunQueue.mem_toList_iff_mem _ _).mpr hMemSt
              have hOldPM := hpm t hMemSt
              obtain ⟨tcb', hTcb'⟩ := hAllTcb t hMemRunnable
              -- objects after saveOutgoingContext: priority preserved
              rw [hObjSt']
              have hTcbC : stChoose.objects[t.toObjId]? = some (.tcb tcb') := by rw [hObjEq]; exact hTcb'
              obtain ⟨tcb'', hTcb'', _, hPrioEq, _, _⟩ :=
                saveOutgoingContext_tcb_fields stChoose t.toObjId tcb' hTcbC hObjInvC
              rw [hTcb'']; simp only
              -- Goal: (runQueue.remove selTid).priorityOf t = some (tcb.priority'')
              simp [hPrioEq]
              -- Goal: (runQueue.remove selTid).priorityOf t = some tcb'.priority
              -- priorityOf after remove selTid: for t ≠ selTid, unchanged
              rw [hSchedSt', RunQueue.priorityOf_remove, if_neg hNeSelTid]
              -- Goal: (stChoose.scheduler.runQueueOnCore bootCoreId).priorityOf t = some tcb'.priority
              have : (stChoose.scheduler.runQueueOnCore bootCoreId) = (st.scheduler.runQueueOnCore bootCoreId) := by
                rw [hStEqBase]
              rw [this]
              rw [hTcb'] at hOldPM; simp only at hOldPM
              exact hOldPM
            · have hSchedOk' : ¬((stChoose.scheduler.runQueueOnCore bootCoreId).contains selTid = true ∧ tcb.domain = (stChoose.scheduler.activeDomainOnCore bootCoreId)) := by
                simpa [RunQueue.mem_iff_contains] using hSchedOk
              simp [hSchedOk'] at hStep

/-- R6-D: `handleYield` preserves `schedulerPriorityMatch`.
    handleYield re-enqueues current at its priority then calls schedule.
    Proof delegates to `schedule_preserves_schedulerPriorityMatch` on the
    intermediate state after insert+rotateToBack. -/
private theorem handleYield_preserves_schedulerPriorityMatch
    (st st' : SystemState)
    (hpm : schedulerPriorityMatch st)
    (hQCC : queueCurrentConsistent st.scheduler)
    (hAllTcb : ∀ t, t ∈ st.scheduler.runnable →
      ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb))
    (hObjInv : st.objects.invExt)
    (hStep : handleYield st = .ok ((), st')) :
    schedulerPriorityMatch st' := by
  unfold handleYield SystemState.getTcb? at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    -- V5-F: handleYield now returns .error .invalidArgument when current = none
    simp [hCur] at hStep
  | some curTid =>
    cases hObj : st.objects[curTid.toObjId]? with
    | none => simp [hCur, hObj] at hStep
    | some obj =>
      cases obj with
      | endpoint _ | notification _ | cnode _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hCur, hObj] at hStep
      | tcb curTcb =>
        simp only [hCur, hObj] at hStep
        have hNotMem : curTid ∉ (st.scheduler.runQueueOnCore bootCoreId) := by
          simp [queueCurrentConsistent, hCur] at hQCC
          intro h; exact hQCC ((RunQueue.mem_toList_iff_mem _ _).2 h)
        -- Intermediate state: insert curTid at curTcb.priority, rotateToBack
        apply schedule_preserves_schedulerPriorityMatch _ st' _ _ (by exact hObjInv) hStep
        · -- schedulerPriorityMatch on intermediate state
          intro t hMem
          simp only [SchedulerState.setRunQueueOnCore_runQueueOnCore_self] at hMem ⊢
          have hMemIns : t ∈ (st.scheduler.runQueueOnCore bootCoreId).insert curTid (curTcb.priority) :=
            (RunQueue.mem_rotateToBack _ curTid t).mp hMem
          rw [RunQueue.priorityOf_rotateToBack,
            RunQueue.priorityOf_insert_of_not_mem _ _ _ _ hNotMem hMemIns]
          replace hMemIns := RunQueue.mem_of_mem_insert _ _ _ hMemIns
          cases hMemIns with
          | inl hOld =>
            have hNeq : curTid ≠ t := fun h => hNotMem (h ▸ hOld)
            have hBEq : (curTid == t) = false := by cases h : (curTid == t) <;> simp_all
            simp only [show t ≠ curTid from fun h => hNeq h.symm, ↓reduceIte]
            exact hpm t hOld
          | inr hEq =>
            subst hEq
            simp only [↓reduceIte]
            rw [hObj]
        · -- hAllTcb on intermediate state
          intro t hMem
          simp [SchedulerState.runnable] at hMem
          rw [RunQueue.mem_toList_iff_mem, RunQueue.mem_rotateToBack] at hMem
          cases RunQueue.mem_of_mem_insert _ _ _ hMem with
          | inl hOld =>
            exact hAllTcb t (by simp [SchedulerState.runnable]; exact (RunQueue.mem_toList_iff_mem _ _).mpr hOld)
          | inr hEq =>
            subst hEq; exact ⟨curTcb, hObj⟩

/-- R6-D: `timerTick` preserves `schedulerPriorityMatch`.
    Non-expire: only timeSlice/timer change. Expire: timeSlice reset + insert + schedule. -/
private theorem timerTick_preserves_schedulerPriorityMatch
    (st st' : SystemState)
    (hpm : schedulerPriorityMatch st)
    (hQCC : queueCurrentConsistent st.scheduler)
    (hAllTcb : ∀ t, t ∈ st.scheduler.runnable →
      ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb))
    (hObjInv : st.objects.invExt)
    (hStep : timerTick st = .ok ((), st')) :
    schedulerPriorityMatch st' := by
  unfold timerTick at hStep
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none =>
    simp [hCur] at hStep; obtain ⟨_, rfl⟩ := hStep; exact hpm
  | some curTid =>
    simp only [hCur] at hStep
    cases hObj : st.getTcb? curTid with
    | none =>
      rw [SystemState.getTcbWitnessed?_eq_none hObj] at hStep
      simp at hStep
    | some curTcb =>
        rw [SystemState.getTcbWitnessed?_eq_some hObj] at hStep
        dsimp only [SystemState.rewriteObject] at hStep
        have hNotMem : curTid ∉ (st.scheduler.runQueueOnCore bootCoreId) := by
          simp [queueCurrentConsistent, hCur] at hQCC
          intro h; exact hQCC ((RunQueue.mem_toList_iff_mem _ _).2 h)
        by_cases hExp : curTcb.timeSlice ≤ 1
        · -- Expire: reset timeSlice, insert, schedule
          rw [if_pos hExp] at hStep
          have hObjInv' := ObjectStore.invExt_insert st.objects curTid.toObjId
            (KernelObject.tcb { curTcb with timeSlice := st.scheduler.configDefaultTimeSlice }) hObjInv
          apply schedule_preserves_schedulerPriorityMatch _ st' _ _ hObjInv' hStep
          · -- schedulerPriorityMatch on intermediate state (after insert into runQueue + objects)
            intro t hMem
            simp only [SchedulerState.setRunQueueOnCore_runQueueOnCore_self] at hMem ⊢
            rw [RunQueue.priorityOf_insert_of_not_mem _ _ _ _ hNotMem hMem]
            replace hMem := RunQueue.mem_of_mem_insert _ _ _ hMem
            cases hMem with
            | inl hOld =>
              have hNeq : curTid ≠ t := fun h => hNotMem (h ▸ hOld)
              have hBEq : (curTid == t) = false := by cases h : (curTid == t) <;> simp_all
              have hObjBEq : (curTid.toObjId == t.toObjId) = false := by
                cases h : (curTid.toObjId == t.toObjId) with
                | false => rfl
                | true => exact absurd (ThreadId.toObjId_injective curTid t (eq_of_beq h)) hNeq
              simp only [show t ≠ curTid from fun h => hNeq h.symm, ↓reduceIte]
              rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv]
              simp only [hObjBEq, Bool.false_eq_true, ↓reduceIte]
              exact hpm t hOld
            | inr hEq =>
              subst hEq
              simp only [↓reduceIte]
              rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv]
              simp only [beq_self_eq_true, ite_true]
          · -- hAllTcb on intermediate state
            intro t hMem
            simp [SchedulerState.runnable] at hMem
            rw [RunQueue.mem_toList_iff_mem] at hMem; replace hMem := RunQueue.mem_of_mem_insert _ _ _ hMem
            cases hMem with
            | inl hOld =>
              have hMemOrig : t ∈ st.scheduler.runnable := by
                simp [SchedulerState.runnable]; exact (RunQueue.mem_toList_iff_mem _ _).mpr hOld
              obtain ⟨tcbT, hTcbT⟩ := hAllTcb t hMemOrig
              rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv]
              by_cases hEq : curTid.toObjId == t.toObjId
              · simp [hEq]
              · simp [hEq]; exact ⟨tcbT, hTcbT⟩
            | inr hEq =>
              subst hEq
              rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv]
              simp [BEq.beq]
        · -- Non-expire: only timeSlice decremented, timer incremented
          rw [if_neg hExp] at hStep
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          intro tid hMem
          have hOldPM := hpm tid hMem
          -- objects changed at curTid (timeSlice only); runQueue unchanged
          rw [ObjectStore.getElem?_insert st.objects _ _ hObjInv]
          by_cases hEq : curTid.toObjId == tid.toObjId
          · -- tid = curTid → contradiction (curTid not in runQueue, tid is)
            have hTidEq : curTid = tid := ThreadId.toObjId_injective curTid tid (eq_of_beq hEq)
            exact absurd (hTidEq ▸ hMem) hNotMem
          · simp only [hEq]; exact hOldPM

-- ============================================================================
-- WS-H6/WS-H12b: Full scheduler invariant bundle composition theorems
-- ============================================================================

/-- WS-H6/WS-H12b: `schedule` preserves the full scheduler invariant bundle.
    R6-D: `schedulerPriorityMatch` now extracted from the bundle. -/
theorem schedule_preserves_schedulerInvariantBundleFull
    (st st' : SystemState)
    (hInv : schedulerInvariantBundleFull st)
    (hAllTcb : ∀ t, t ∈ st.scheduler.runnable →
      ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb))
    (hObjInv : st.objects.invExt)
    (hStep : schedule st = .ok ((), st')) :
    schedulerInvariantBundleFull st' := by
  rcases hInv with ⟨hBase, hTS, hCurTS, _hCtx, _hRunnTcb, hPM, hDTR, hEntries⟩
  have hpm := hPM
  exact ⟨schedule_preserves_schedulerInvariantBundle st st' hBase hObjInv hStep,
         schedule_preserves_timeSlicePositive st st' hTS hObjInv hStep,
         schedule_preserves_currentTimeSlicePositive st st' hTS hObjInv hStep,
         schedule_preserves_contextMatchesCurrent st st' hObjInv hStep,
         schedule_preserves_runnableThreadsAreTCBs st st' hAllTcb hObjInv hStep,
         schedule_preserves_schedulerPriorityMatch st st' hpm hAllTcb hObjInv hStep,
         schedule_preserves_domainTimeRemainingPositive st st' hDTR hObjInv hStep,
         fun e hMem => hEntries e (schedule_preserves_domainSchedule st st' hStep ▸ hMem)⟩

/-- WS-H6/WS-H12b: `handleYield` preserves the full scheduler invariant bundle.
    R6-D: `schedulerPriorityMatch` now extracted from the bundle. -/
theorem handleYield_preserves_schedulerInvariantBundleFull
    (st st' : SystemState)
    (hInv : schedulerInvariantBundleFull st)
    (hAllTcb : ∀ t, t ∈ st.scheduler.runnable →
      ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb))
    (hObjInv : st.objects.invExt)
    (hStep : handleYield st = .ok ((), st')) :
    schedulerInvariantBundleFull st' := by
  rcases hInv with ⟨hBase, hTS, hCurTS, _hCtx, _hRunnTcb, hPM, hDTR, hEntries⟩
  have hpm := hPM
  exact ⟨handleYield_preserves_schedulerInvariantBundle st st' hObjInv hStep,
         handleYield_preserves_timeSlicePositive st st' hTS hCurTS hObjInv hStep,
         handleYield_preserves_currentTimeSlicePositive st st' hTS hCurTS hObjInv hStep,
         handleYield_preserves_contextMatchesCurrent st st' hObjInv hStep,
         handleYield_preserves_runnableThreadsAreTCBs st st' hAllTcb hObjInv hStep,
         handleYield_preserves_schedulerPriorityMatch st st' hpm hBase.1 hAllTcb hObjInv hStep,
         handleYield_preserves_domainTimeRemainingPositive st st' hDTR hObjInv hStep,
         fun e hMem => hEntries e (handleYield_preserves_domainSchedule st st' hStep ▸ hMem)⟩

/-- WS-H6/WS-H12b: `timerTick` preserves the full scheduler invariant bundle.
    R6-D: `schedulerPriorityMatch` now extracted from the bundle.
    AC2-C: Requires `configDefaultTimeSlice > 0` for time-slice positivity proofs. -/
theorem timerTick_preserves_schedulerInvariantBundleFull
    (st st' : SystemState)
    (hInv : schedulerInvariantBundleFull st)
    (hAllTcb : ∀ t, t ∈ st.scheduler.runnable →
      ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb))
    (hObjInv : st.objects.invExt)
    (hConfigTS : st.scheduler.configDefaultTimeSlice > 0)
    (hStep : timerTick st = .ok ((), st')) :
    schedulerInvariantBundleFull st' := by
  rcases hInv with ⟨hBase, hTS, hCurTS, hCtx, _hRunnTcb, hPM, hDTR, hEntries⟩
  have hpm := hPM
  exact ⟨timerTick_preserves_schedulerInvariantBundle st st' ⟨hBase.1, hBase.2.1, hBase.2.2⟩ hObjInv hStep,
         timerTick_preserves_timeSlicePositive st st' hTS hObjInv hConfigTS hStep,
         timerTick_preserves_currentTimeSlicePositive st st' hTS hCurTS hObjInv hConfigTS hStep,
         timerTick_preserves_contextMatchesCurrent st st' hCtx hObjInv hStep,
         timerTick_preserves_runnableThreadsAreTCBs st st' hAllTcb hObjInv hStep,
         timerTick_preserves_schedulerPriorityMatch st st' hpm hBase.1 hAllTcb hObjInv hStep,
         timerTick_preserves_domainTimeRemainingPositive st st' hDTR hObjInv hStep,
         fun e hMem => hEntries e (timerTick_preserves_domainSchedule st st' hStep ▸ hMem)⟩

-- ============================================================================
-- S3-E: scheduleDomain full bundle preservation
-- ============================================================================

/-- S3-E/U-M08/V5-H/X2-A: `scheduleDomain` preserves `schedulerInvariantBundleFull`.

    Composes `switchDomain_preserves_schedulerInvariantBundleFull` and
    `schedule_preserves_schedulerInvariantBundleFull` for the expire path.
    In the non-expire path, `domainTimeRemaining` is decremented by 1;
    V5-H proves the result is still > 0 since the guard ensures > 1.
    X2-A: `hEntriesPos` is now extracted from the bundle (8th conjunct)
    instead of being required as an external hypothesis. -/
theorem scheduleDomain_preserves_schedulerInvariantBundleFull
    (st st' : SystemState)
    (hInv : schedulerInvariantBundleFull st)
    (hObjInv : st.objects.invExt)
    (hStep : scheduleDomain st = .ok ((), st')) :
    schedulerInvariantBundleFull st' := by
  unfold scheduleDomain at hStep
  by_cases hExpire : (st.scheduler.domainTimeRemainingOnCore bootCoreId) ≤ 1
  · simp [hExpire] at hStep
    cases hSw : switchDomain st with
    | error e => simp [hSw] at hStep
    | ok pair =>
        cases pair with
        | mk _ stSw =>
            have hSched : schedule stSw = .ok ((), st') := by simpa [hSw] using hStep
            -- switchDomain preserves the full bundle (X2-A: hEntriesPos now in bundle)
            have hSwInv : schedulerInvariantBundleFull stSw :=
              switchDomain_preserves_schedulerInvariantBundleFull st stSw hInv hObjInv (by simp [hSw])
            -- switchDomain preserves objects.invExt
            have hSwObjInv : stSw.objects.invExt :=
              switchDomain_preserves_objects_invExt st stSw hObjInv (by simp [hSw])
            -- Extract runnableThreadsAreTCBs from the full bundle
            have hSwAllTcb : ∀ t, t ∈ stSw.scheduler.runnable →
                ∃ tcb, stSw.objects[t.toObjId]? = some (.tcb tcb) :=
              hSwInv.2.2.2.2.1
            exact schedule_preserves_schedulerInvariantBundleFull stSw st'
              hSwInv hSwAllTcb hSwObjInv hSched
  · -- Non-expire: domainTimeRemaining decremented by 1
    simp [hExpire] at hStep
    cases hStep
    -- V5-H: All bundle components except domainTimeRemainingPositive are preserved
    -- trivially (only domainTimeRemaining changed). For domainTimeRemainingPositive,
    -- ¬(domainTimeRemaining ≤ 1) implies domainTimeRemaining > 1, so - 1 > 0.
    rcases hInv with ⟨hBase, hTS, hCurTS, hCtx, hRunnTcb, hPM, hDTR, hEntries⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hBase
    · exact hTS
    · exact hCurTS
    · exact hCtx
    · exact hRunnTcb
    · exact hPM
    · unfold domainTimeRemainingPositive at *
      simp only [SchedulerState.setDomainTimeRemainingOnCore_domainTimeRemainingOnCore_self]
      omega
    · exact hEntries

-- ============================================================================
-- Z4-Q/R/S/T/U: SchedContext-aware preservation theorems
-- ============================================================================

-- Z4-Q1: timerTickBudget unbound branch preserves scheduler state structure.
-- The unbound path delegates to legacy time-slice logic, modifying only the TCB
-- object and machine timer. The scheduler's runQueue, replenishQueue, and all
-- SchedContext objects are unchanged (frame reasoning).

/-- Z4-Q1: `timerTickBudget` unbound non-preempt preserves scheduler fields. -/
theorem timerTickBudget_unbound_nopreempt_scheduler_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB) (st' : SystemState)
    (hUnbound : tcb.schedContextBinding = .unbound)
    (hNotExpired : ¬(tcb.timeSlice ≤ 1)) (hTcb : st.getTcb? tid = some tcb)
    (hStep : timerTickBudget st tid tcb hTcb = .ok (st', false)) :
    st'.scheduler = st.scheduler := by
  simp [timerTickBudget, hUnbound, hNotExpired, SystemState.rewriteObject] at hStep
  cases hStep; rfl

/-- Z4-Q2: `timerTickBudget` unbound preempt preserves replenishQueue. -/
theorem timerTickBudget_unbound_preempt_replenishQueue_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB) (st' : SystemState)
    (hUnbound : tcb.schedContextBinding = .unbound)
    (hExpired : tcb.timeSlice ≤ 1) (hTcb : st.getTcb? tid = some tcb)
    (hStep : timerTickBudget st tid tcb hTcb = .ok (st', true)) :
    (st'.scheduler.replenishQueueOnCore bootCoreId) = (st.scheduler.replenishQueueOnCore bootCoreId) := by
  simp [timerTickBudget, hUnbound, hExpired, SystemState.rewriteObject] at hStep
  cases hStep; rfl

-- Z4-R: Replenishment queue preservation.

/-- Z4-R1: `popDueReplenishments` returns a sorted queue (prefix removal
preserves sortedness). Delegates to Z3's `popDue_preserves_sorted`. -/
theorem popDueReplenishments_sorted
    (st : SystemState) (now : UInt64)
    (hSorted : replenishQueueSorted (st.scheduler.replenishQueueOnCore bootCoreId)) :
    replenishQueueSorted (popDueReplenishments st now).1 := by
  unfold popDueReplenishments
  exact popDue_preserves_sorted hSorted

-- Z4-S: Legacy path preserves new SchedContext invariants.

/-- Z4-R2: `popDueReplenishments` preserves size consistency.
Delegates to Z3's `popDue_sizeConsistent`. -/
theorem popDueReplenishments_sizeConsistent
    (st : SystemState) (now : UInt64)
    (hSize : replenishQueueSizeConsistent (st.scheduler.replenishQueueOnCore bootCoreId)) :
    replenishQueueSizeConsistent (popDueReplenishments st now).1 := by
  unfold popDueReplenishments
  exact popDue_sizeConsistent hSize

-- Z4-S: Legacy path preserves new SchedContext invariants.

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

-- Z4-Q1 (substantive): Budget decrement preserves positivity.

/-- Z4-Q2 (substantive): a tick that does not use the head up
(`SchedContext.tickExhausts`) leaves the SchedContext with `budgetRemaining > 0`
(WS-ZA ZA6.4: the charge is seL4-MCS's `refill_budget_check`).  Proves the CBS
budget accounting maintains the `budgetPositive` invariant through normal ticks. -/
theorem chargeBudget_positive_of_not_exhausted (sc : SchedContext) (start now : UInt64)
    (h : sc.tickExhausts start = false) :
    (sc.chargeBudget start 1 now).budgetRemaining.val > 0 :=
  sc.chargeBudget_tick_pos start now h

-- Z4-S1 (substantive): Unbound timerTickBudget preserves scheduler structure.

/-- Z4-S1a: `timerTickBudget` unbound non-preempt inserts only a `.tcb` into the
object store. All SchedContext objects are untouched because the unbound path
only writes `.tcb tcb'`. The inserted key is `tid.toObjId`. -/
theorem timerTickBudget_unbound_nopreempt_objects_key
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB) (st' : SystemState)
    (hUnbound : tcb.schedContextBinding = .unbound)
    (hNotExpired : ¬(tcb.timeSlice ≤ 1)) (hTcb : st.getTcb? tid = some tcb)
    (hStep : timerTickBudget st tid tcb hTcb = .ok (st', false)) :
    ∃ tcb', st'.objects = st.objects.insert tid.toObjId (.tcb tcb') := by
  unfold timerTickBudget at hStep
  rw [hUnbound, if_neg hNotExpired] at hStep
  have hinj := Except.ok.inj hStep
  have hfst := congrArg Prod.fst hinj
  simp only at hfst
  subst hfst
  exact ⟨_, rfl⟩

/-- Z4-S1b: `timerTickBudget` unbound preempt inserts only a `.tcb` into the
object store. All SchedContext objects are untouched. -/
theorem timerTickBudget_unbound_preempt_objects_key
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB) (st' : SystemState)
    (hUnbound : tcb.schedContextBinding = .unbound)
    (hExpired : tcb.timeSlice ≤ 1) (hTcb : st.getTcb? tid = some tcb)
    (hStep : timerTickBudget st tid tcb hTcb = .ok (st', true)) :
    ∃ tcb', st'.objects = st.objects.insert tid.toObjId (.tcb tcb') := by
  unfold timerTickBudget at hStep
  rw [hUnbound, if_pos hExpired] at hStep
  have hinj := Except.ok.inj hStep
  have hfst := congrArg Prod.fst hinj
  simp only at hfst
  subst hfst
  exact ⟨_, rfl⟩

-- Z4-S2 (substantive): the charge preserves per-SchedContext well-formedness.

-- Z4-T: Selection correctness and dequeue preservation.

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

-- Z4-U: Backward compatibility and yield preservation.
-- ============================================================================
-- AN5-B (SCH-M03): Replenishment pipeline ordering preservation
-- ============================================================================

/-! ### SCH-M03 — Replenishment pipeline ordering witness

`replenishmentPipelineOrder` (in `Scheduler/Invariant.lean`) captures
the post-pop-due post-condition: under a sorted input queue and a pop
at time `now`, every remaining entry has `eligibleAt > now`. See the
scope note in `Scheduler/Invariant.lean` for the important caveat
that this predicate is pipeline-relative, not a free-standing state
invariant preserved by arbitrary operations.

**Preservation witness** (this section): when the pre-state has a
SORTED `replenishQueue` (`replenishQueueSorted` in
`SchedContext/ReplenishQueue.lean`, Z3-F), the post-state of a pure
`popDue now` call satisfies the pair-level witness `pair.2 > now` for
every remaining entry. This is exactly the contract
`replenishmentPipelineOrder` asserts at the point where `machine.timer`
equals `now`.

The predicate is PIPELINE-relative, not a free-standing state
invariant — see the scope note in `Scheduler/Invariant.lean` at
`replenishmentPipelineOrder` for details. A bare `tick` of the timer
does NOT preserve the invariant; a fresh pop of the due replenishments
(`popDueReplenishments`) re-establishes it. A tick that pops before it charges keeps the
invariant in the idiomatic "pop then tick" ordering because the
post-pop pair-level witness is stronger than the post-tick requirement
(remaining `eligibleAt > now → eligibleAt ≥ now + 1 = post-tick timer`
only when the entry's `eligibleAt > now` strictly; if `eligibleAt = now`
it was already popped). -/

/-- AN5-B (SCH-M03): After `popDue now`, every remaining entry has
`eligibleAt > now`, under the sortedness precondition on the input
queue. Direct consequence of `ReplenishQueue.splitDue`'s prefix-split
semantics: the remaining suffix starts at the first entry whose
`eligibleAt > now`, and under sortedness all subsequent entries also
satisfy `eligibleAt > now`. -/
theorem popDueReplenishments_remaining_gt_now
    (st : SystemState) (now : UInt64)
    (hSorted : replenishQueueSorted (st.scheduler.replenishQueueOnCore bootCoreId))
    (pair : SeLe4n.SchedContextId × UInt64)
    (hMem : pair ∈ (popDueReplenishments st now).1.entries) :
    pair.2 > now := by
  unfold popDueReplenishments at hMem
  simp only [ReplenishQueue.popDue] at hMem
  -- hMem : pair ∈ (splitDue entries now).2
  -- hSorted : entries is pairwiseSortedBy (ascending on .2)
  unfold replenishQueueSorted at hSorted
  revert hMem hSorted
  induction (st.scheduler.replenishQueueOnCore bootCoreId).entries with
  | nil =>
      intro _ hMem
      simp [ReplenishQueue.splitDue] at hMem
  | cons hd tl ih =>
      intro hSort hMem
      simp only [ReplenishQueue.splitDue] at hMem
      split at hMem
      · -- hd.2 ≤ now: dropped from remaining, recurse
        rename_i _hHdLe
        have hSortTl : pairwiseSortedBy tl :=
          pairwiseSortedBy_tail hSort
        exact ih hSortTl hMem
      · -- hd.2 > now: remaining = hd :: tl
        rename_i hHdGt
        have hHd : hd.2 > now := UInt64.not_le.mp hHdGt
        simp only [List.mem_cons] at hMem
        rcases hMem with hEq | hTailMem
        · rw [hEq]; exact hHd
        · -- Under sortedness, every element of tl has .2 ≥ hd.2 > now
          match hd, hSort, hHd with
          | (id0, t0), hSortCons, hHd0 =>
              have hAll : ∀ p ∈ tl, t0 ≤ p.2 :=
                @pairwiseSortedBy_head_le_all id0 t0 tl hSortCons
              have hTle : t0 ≤ pair.2 := hAll pair hTailMem
              exact UInt64.lt_of_lt_of_le hHd0 hTle
