-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Scheduler.Operations.PerCoreWake
import SeLe4n.Kernel.Lifecycle.Suspend

/-!
# Resuming a thread on its home core

What `restoreToReadyOnCore`, `restoreToReadyWithWake` and `resumeThreadOnCore`
(`SeLe4n.Kernel.Lifecycle.Suspend`) establish: the object store stays well formed,
only the home core's run queue moves, the resumed thread is left in the `.Restart`
state, and a resume whose home core is another core asks that core to reschedule.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- The resume's ready mid-state keeps the object table well formed. -/
theorem resumeReadyMidState_objects_invExt
    (st : SystemState) (tid : SeLe4n.ThreadId) (hObjInv : st.objects.invExt) :
    (Lifecycle.Suspend.resumeReadyMidState st tid).objects.invExt := by
  unfold Lifecycle.Suspend.resumeReadyMidState
  exact SystemState.updateTcb_preserves_objects_invExt _ _ _
    (Lifecycle.Suspend.restoreToReady_invExt st tid hObjInv)

end SeLe4n.Kernel

namespace SeLe4n.Kernel.PriorityInheritance

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (bootCoreId CoreId SgiKind)
open SeLe4n.Kernel.Lifecycle.Suspend (restoreToReady restoreToReadyStaging
  restoreToReadyOnCore restoreToReadyMidState restoreToReadyWithWake
  resumeReadyMidState resumeThreadOnCore resumeContext resumeSchedulable)


-- ============================================================================
-- §5  SM5.F.5 / SM5.F.6 — restoreToReadyOnCore / restoreToReadyWithWake
-- ============================================================================

/-- WS-SM SM5.F.5: `restoreToReadyOnCore` preserves the object-store invariant —
each of the three steps (restore IPC clear, pipBoost recompute insert, per-core
enqueue) is an `invExt`-preserving `ObjectStore.insert` (or identity). -/
theorem restoreToReadyOnCore_preserves_objects_invExt (st : SystemState) (c : CoreId)
    (tid : ThreadId) (hInv : st.objects.invExt) :
    (restoreToReadyOnCore st c tid).objects.invExt := by
  unfold restoreToReadyOnCore
  apply enqueueRunnableOnCore_preserves_objects_invExt
  unfold restoreToReadyMidState
  exact SystemState.updateTcb_preserves_objects_invExt _ _ _
    (Lifecycle.Suspend.restoreToReady_invExt st tid hInv)

/-- WS-SM SM5.F.5 (frame): `restoreToReadyOnCore` on core `c` never writes any
core's `current` slot — the restore + pipBoost recompute touch only objects, the
per-core enqueue touches only core `c`'s run queue. -/
theorem restoreToReadyOnCore_currentOnCore (st : SystemState) (c c' : CoreId) (tid : ThreadId) :
    (restoreToReadyOnCore st c tid).scheduler.currentOnCore c' = st.scheduler.currentOnCore c' := by
  simp only [restoreToReadyOnCore, restoreToReadyMidState, enqueueRunnableOnCore_currentOnCore,
    SystemState.updateTcb_scheduler, Lifecycle.Suspend.restoreToReady_scheduler_eq]

/-- WS-SM SM5.F.5 (cross-core frame): `restoreToReadyOnCore` on core `c` leaves every
*other* core `c' ≠ c`'s run-queue slot untouched. -/
theorem restoreToReadyOnCore_runQueueOnCore_ne (st : SystemState) (c c' : CoreId)
    (tid : ThreadId) (h : c ≠ c') :
    (restoreToReadyOnCore st c tid).scheduler.runQueueOnCore c'
      = st.scheduler.runQueueOnCore c' := by
  simp only [restoreToReadyOnCore, restoreToReadyMidState]
  rw [enqueueRunnableOnCore_runQueueOnCore_ne _ c c' tid h]
  simp only [SystemState.updateTcb_scheduler, Lifecycle.Suspend.restoreToReady_scheduler_eq]

/-- WS-SM SM5.F.6 (PIP recomputation, plan §3.6 resume H3b): `restoreToReadyOnCore`
recomputes the resumed thread's `pipBoost` from the GLOBAL blocking graph
(`computeMaxWaiterPriority` of the restored state), and the per-core enqueue
preserves that recomputed value.  This is the SMP analogue of `resumeThread`'s
H3b PIP-readiness re-establishment — the boost is recomputed (cross-core correct)
*before* the thread re-enters its home core's run queue. -/
theorem restoreToReadyOnCore_pipBoost_recomputed (st : SystemState) (c : CoreId) (tid : ThreadId)
    (t1 : TCB) (hTcb1 : (restoreToReady st tid).getTcb? tid = some t1)
    (hInv : (restoreToReady st tid).objects.invExt) :
    ∃ t', (restoreToReadyOnCore st c tid).getTcb? tid = some t' ∧
      t'.pipBoost = computeMaxWaiterPriority (restoreToReady st tid) tid := by
  have hInv2 : (restoreToReadyMidState st tid).objects.invExt := by
    unfold restoreToReadyMidState
    exact SystemState.updateTcb_preserves_objects_invExt _ _ _ hInv
  have hSt2Tcb : (restoreToReadyMidState st tid).getTcb? tid
      = some { t1 with pipBoostCode := SeLe4n.Priority.optCode (computeMaxWaiterPriority (restoreToReady st tid) tid) } := by
    simp only [restoreToReadyMidState]
    rw [SystemState.updateTcb_getTcb?_self _ _ _ hInv, hTcb1]
    rfl
  unfold restoreToReadyOnCore
  -- The enqueue preserves `tid`'s pipBoost: no-op keeps the mid-state; the fresh
  -- branch sets only `ipcState` (`enqueueRunnableOnCore_makes_ready`).
  by_cases hRun : wakeDeclines (restoreToReadyMidState st tid) c tid = true
  · rw [enqueueRunnableOnCore_eq_self_of_declines _ _ _ hRun]
    exact ⟨_, hSt2Tcb, SeLe4n.Priority.ofOptCode_optCode _⟩
  · have hFresh : wakeDeclines (restoreToReadyMidState st tid) c tid = false := by
      simpa using hRun
    obtain ⟨t', h', ht⟩ := enqueueRunnableOnCore_makes_ready (restoreToReadyMidState st tid) c tid
      { t1 with pipBoostCode := SeLe4n.Priority.optCode (computeMaxWaiterPriority (restoreToReady st tid) tid) } hSt2Tcb hInv2 hFresh
    exact ⟨t', h', (TCB.proj_eq_of_withoutRunLinks_eq TCB.pipBoost ht).trans
      (SeLe4n.Priority.ofOptCode_optCode _)⟩

-- §5b  SM5.F.6 — restoreToReadyWithWake (cross-core resume wake)

/-- WS-ZA ZA6.33: the state `restoreToReadyWithWake` hands its gate: the ready
mid-state ended in the key hook, with the context resumed on the home core. -/
abbrev resumeWakeMidState (st : SystemState) (tid : ThreadId) : SystemState :=
  resumeContext (markKeyChangeFrom st (resumeReadyMidState st tid) tid) tid
    (determineTargetCore st tid)

/-- WS-SM SM5.F.6: `restoreToReadyWithWake`'s state component sets the resumed thread
`.Ready` (via `resumeReadyMidState`, PR #811 P2-3), resumes its context, and
enqueues it on its home core when it is schedulable (WS-ZA ZA6.33). -/
theorem restoreToReadyWithWake_state (st : SystemState) (tid : ThreadId) (ec : CoreId) :
    (restoreToReadyWithWake st tid ec).1 =
      if resumeSchedulable (resumeWakeMidState st tid) tid then
        enqueueRunnableOnCore (resumeWakeMidState st tid) (determineTargetCore st tid) tid
      else resumeWakeMidState st tid := by
  unfold restoreToReadyWithWake; dsimp only; split <;> rfl

/-- WS-SM SM5.F.6: a LOCAL resume (home = executing core) emits no SGI. -/
theorem restoreToReadyWithWake_no_sgi_if_local (st : SystemState) (tid : ThreadId) (ec : CoreId)
    (hLocal : determineTargetCore st tid = ec) :
    (restoreToReadyWithWake st tid ec).2 = none := by
  unfold restoreToReadyWithWake; dsimp only; split <;> simp [hLocal]

/-- WS-SM SM5.F.6: a REMOTE resume of a real, schedulable thread emits a
`.reschedule` SGI to its home core — the resumed thread newly enters that core's
run queue, so the core must re-evaluate.  Unlike `pipBoostWithWake` there is no
materiality guard: a schedulable resume genuinely makes the thread runnable. -/
theorem restoreToReadyWithWake_emits_sgi_if_remote (st : SystemState) (tid : ThreadId)
    (ec : CoreId) (tcb : TCB)
    (hRemote : determineTargetCore st tid ≠ ec) (hTcb : st.getTcb? tid = some tcb)
    (hSched : resumeSchedulable (resumeWakeMidState st tid) tid = true) :
    (restoreToReadyWithWake st tid ec).2 = some (determineTargetCore st tid, SgiKind.reschedule) := by
  have hRem : (determineTargetCore st tid == ec) = false := by
    cases h : (determineTargetCore st tid == ec) with
    | false => rfl
    | true => exact absurd (eq_of_beq h) hRemote
  unfold restoreToReadyWithWake; dsimp only
  rw [if_pos hSched]
  simp [hRem, hTcb]

/-- WS-SM SM5.F.6: any SGI `restoreToReadyWithWake` emits is a `.reschedule` to the
resumed thread's home core. -/
theorem restoreToReadyWithWake_sgi_is_reschedule (st : SystemState) (tid : ThreadId) (ec : CoreId)
    (tgt : CoreId) (k : SgiKind)
    (hSgi : (restoreToReadyWithWake st tid ec).2 = some (tgt, k)) :
    tgt = determineTargetCore st tid ∧ k = SgiKind.reschedule := by
  unfold restoreToReadyWithWake at hSgi; dsimp only at hSgi
  split at hSgi
  · dsimp only at hSgi
    split at hSgi
    · simp at hSgi
    · split at hSgi
      · simp at hSgi
      · simp only [Option.some.injEq, Prod.mk.injEq] at hSgi
        exact ⟨hSgi.1.symm, hSgi.2.symm⟩
  · cases hSgi

/-- WS-ZA ZA6.33: the gate's state keeps the object-store invariant. -/
theorem resumeWakeMidState_objects_invExt (st : SystemState) (tid : ThreadId)
    (hInv : st.objects.invExt) : (resumeWakeMidState st tid).objects.invExt := by
  unfold resumeWakeMidState
  apply Lifecycle.Suspend.resumeContext_objects_invExt
  rw [markKeyChangeFrom_objects]
  unfold resumeReadyMidState
  exact SystemState.updateTcb_preserves_objects_invExt _ _ _
    (Lifecycle.Suspend.restoreToReady_invExt st tid hInv)

/-- WS-ZA ZA6.33: the gate's state reads every thread as the ready mid-state does. -/
theorem resumeWakeMidState_getTcb? (st : SystemState) (tid : ThreadId)
    (hInv : st.objects.invExt) (x : ThreadId) :
    (resumeWakeMidState st tid).getTcb? x = (resumeReadyMidState st tid).getTcb? x := by
  have hK : (markKeyChangeFrom st (resumeReadyMidState st tid) tid).objects.invExt := by
    rw [markKeyChangeFrom_objects]; unfold resumeReadyMidState
    exact SystemState.updateTcb_preserves_objects_invExt _ _ _
      (Lifecycle.Suspend.restoreToReady_invExt st tid hInv)
  rw [resumeWakeMidState, Lifecycle.Suspend.resumeContext_getTcb? _ _ _ hK]
  exact SystemState.getTcb?_congr_at (by rw [markKeyChangeFrom_objects])

/-- WS-SM SM5.F.6: `restoreToReadyWithWake` preserves the object-store invariant —
the ready mid-state (a single TCB `insert`), the context resume, and the per-core
enqueue each preserve it. -/
theorem restoreToReadyWithWake_preserves_objects_invExt (st : SystemState) (tid : ThreadId)
    (ec : CoreId) (hInv : st.objects.invExt) :
    (restoreToReadyWithWake st tid ec).1.objects.invExt := by
  rw [restoreToReadyWithWake_state]
  split
  · exact enqueueRunnableOnCore_preserves_objects_invExt _ _ _
      (resumeWakeMidState_objects_invExt st tid hInv)
  · exact resumeWakeMidState_objects_invExt st tid hInv

-- ============================================================================
-- §11  SM5.F.6 — resumeThreadOnCore (the complete per-core resume)
-- ============================================================================
--
-- `restoreToReadyOnCore` (§5) is the IPC-clear+enqueue *helper* (parallel to the
-- shared `restoreToReady`); it deliberately does NOT set `threadState`.  The
-- complete per-core resume `resumeThreadOnCore` (the per-core analogue of
-- `resumeThread`) closes that gap: it validates the target is `.Inactive`, sets
-- `threadState := .Restart` (WS-SX SX4, seL4's `restart`), recomputes the GLOBAL `pipBoost`, enqueues on the home
-- core, and returns the cross-core `.reschedule` SGI for a remote resume.

/-- WS-SM SM5.F.6 (helper): the resume "ready mid-state" carries a TCB at `tid` whose
`threadState` is `.Restart` (WS-SX SX4, seL4's `restart`) — the H3c step `restoreToReadyOnCore` omits, isolated from
the run-queue enqueue. -/
theorem resumeReadyMidState_getTcb?_restart (st : SystemState) (tid : ThreadId) (tcb : TCB)
    (hGet : st.getTcb? tid = some tcb) (hInv : st.objects.invExt) :
    ∃ tm, (resumeReadyMidState st tid).getTcb? tid = some tm ∧ tm.threadState = .Restart := by
  have hst1Inv : (restoreToReady st tid).objects.invExt := Lifecycle.Suspend.restoreToReady_invExt st tid hInv
  have hst1 : (restoreToReady st tid).getTcb? tid
      = some tcb.restoredToReady := by
    unfold restoreToReady restoreToReadyStaging
    rw [SystemState.updateTcb_getTcb?_self _ _ _ hInv, hGet]
    rfl
  simp only [resumeReadyMidState]
  rw [SystemState.updateTcb_getTcb?_self _ _ _ hst1Inv, hst1]
  exact ⟨_, rfl, rfl⟩

/-- WS-ZA ZA6.3: the resume's ready mid-state keeps the thread's affinity, so its
home core. -/
theorem resumeReadyMidState_getTcb?_affinity (st : SystemState) (tid : ThreadId) (tcb : TCB)
    (hGet : st.getTcb? tid = some tcb) (hInv : st.objects.invExt) :
    ∃ tm, (resumeReadyMidState st tid).getTcb? tid = some tm ∧
      tm.cpuAffinity = tcb.cpuAffinity := by
  have hst1Inv : (restoreToReady st tid).objects.invExt := Lifecycle.Suspend.restoreToReady_invExt st tid hInv
  have hst1 : (restoreToReady st tid).getTcb? tid
      = some tcb.restoredToReady := by
    unfold restoreToReady restoreToReadyStaging
    rw [SystemState.updateTcb_getTcb?_self _ _ _ hInv, hGet]
    rfl
  simp only [resumeReadyMidState]
  rw [SystemState.updateTcb_getTcb?_self _ _ _ hst1Inv, hst1]
  exact ⟨_, rfl, rfl⟩

/-- WS-SM SM5.F.6 (helper, PR #811 P2-5): the resume "ready mid-state" leaves the
scheduler untouched — `restoreToReady` and the single TCB `insert` write only the
object store.  So every core's `current` slot is preserved through the resume's
object-writing prefix (used to discharge the `currentOnCore ec ≠ some tid` side
condition of the inline local reschedule's `handleRescheduleSgiOnCore_getTcb?_ne_current`). -/
theorem resumeReadyMidState_scheduler_eq (st : SystemState) (tid : ThreadId) :
    (resumeReadyMidState st tid).scheduler = st.scheduler := by
  simp only [resumeReadyMidState, SystemState.updateTcb_scheduler,
    Lifecycle.Suspend.restoreToReady_scheduler_eq]

/-- WS-SM SM8.B: and the machine state, register banks included.  Added beside
the scheduler frame for the per-core confinement consumer: SM5.I banks every
core's `RegisterFile` inside one `MachineState`, so a scheduler frame alone
never bounded this step's observable writes. -/
theorem resumeReadyMidState_machine_eq (st : SystemState) (tid : ThreadId) :
    (resumeReadyMidState st tid).machine = st.machine := by
  simp only [resumeReadyMidState, SystemState.updateTcb_machine,
    Lifecycle.Suspend.restoreToReady_machine_eq]

/-- WS-SM SM5.F.6 (plan §3.6, resume H3c): the **complete** per-core resume sets the
resumed thread's `threadState := .Restart` (WS-SX SX4, seL4's `restart`) — the run-queue
enqueue (no-op when already runnable, else `_makes_ready` which touches only `ipcState`)
preserves it, so the post-resume thread is genuinely `.Restart`.  This is the gap `restoreToReadyOnCore`
leaves and `resumeThreadOnCore` closes. -/
theorem resumeThreadOnCore_sets_threadState (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (ec : CoreId) (tcb : TCB) (st' : SystemState) (sgi : Option (CoreId × SgiKind))
    (hGet : st.getTcb? vtid.val = some tcb)
    (hInactive : tcb.threadState = .Inactive) (hInv : st.objects.invExt)
    (hNotCur : st.scheduler.currentOnCore ec ≠ some vtid.val)
    (h : resumeThreadOnCore st vtid ec = .ok (st', sgi)) :
    ∃ t', st'.getTcb? vtid.val = some t' ∧ t'.threadState = .Restart := by
  obtain ⟨tm, hmid, hmidReady⟩ := resumeReadyMidState_getTcb?_restart st vtid.val tcb hGet hInv
  have hkInv : (markKeyChangeFrom st (resumeReadyMidState st vtid.val) vtid.val).objects.invExt := by
    rw [markKeyChangeFrom_objects]; exact resumeReadyMidState_objects_invExt st vtid.val hInv
  -- The key hook writes flags alone, and the context's resume writes no thread.
  generalize hX : Lifecycle.Suspend.resumeContext
    (markKeyChangeFrom st (resumeReadyMidState st vtid.val) vtid.val) vtid.val
    (determineTargetCore st vtid.val) = X
  replace hmid : X.getTcb? vtid.val = some tm := by
    rw [← hX, Lifecycle.Suspend.resumeContext_getTcb? _ _ _ hkInv, markKeyChangeFrom_getTcb?]
    exact hmid
  have hmidInv : X.objects.invExt := by
    rw [← hX]; exact Lifecycle.Suspend.resumeContext_objects_invExt _ _ _ hkInv
  -- The enqueue keeps `tid` `.Restart` in `st3` (no-op-or-`_makes_ready`).
  have hst3 : ∃ t3, (enqueueRunnableOnCore X (determineTargetCore st vtid.val) vtid.val).getTcb?
        vtid.val = some t3 ∧ t3.threadState = .Restart := by
    by_cases hRun : wakeDeclines X (determineTargetCore st vtid.val) vtid.val = true
    · rw [SeLe4n.Kernel.enqueueRunnableOnCore_eq_self_of_declines _ _ _ hRun]
      exact ⟨tm, hmid, hmidReady⟩
    · have hFresh : wakeDeclines X (determineTargetCore st vtid.val) vtid.val = false := by
        simpa using hRun
      obtain ⟨t', h', ht⟩ := SeLe4n.Kernel.enqueueRunnableOnCore_makes_ready _ _ _ tm hmid hmidInv hFresh
      exact ⟨t', h', (TCB.proj_eq_of_withoutRunLinks_eq TCB.threadState ht).trans hmidReady⟩
  obtain ⟨t3, hst3get, hst3ready⟩ := hst3
  -- `tid` is not `ec`'s current in `st3` (the resume prefix preserves `currentOnCore`).
  have hst3cur : (enqueueRunnableOnCore X (determineTargetCore st vtid.val) vtid.val).scheduler.currentOnCore ec ≠ some vtid.val := by
    rw [SeLe4n.Kernel.enqueueRunnableOnCore_currentOnCore, ← hX,
      Lifecycle.Suspend.resumeContext_currentOnCore, markKeyChangeFrom_currentOnCore,
      resumeReadyMidState_scheduler_eq]
    exact hNotCur
  have hst3inv : (enqueueRunnableOnCore X (determineTargetCore st vtid.val) vtid.val).objects.invExt :=
    SeLe4n.Kernel.enqueueRunnableOnCore_preserves_objects_invExt _ _ _ hmidInv
  simp only [resumeThreadOnCore, hGet] at h
  rw [if_neg (by simp [hInactive])] at h
  simp only [hX] at h
  split at h
  · by_cases hLoc : (determineTargetCore st vtid.val == ec) = true
    · -- LOCAL: the inline `handleRescheduleSgiOnCore` frames out `tid` (not `ec`'s
      -- current), so `tid` keeps the `.Ready` it had in `st3`.
      simp only [hLoc, if_true] at h
      cases hH : handleRescheduleSgiOnCore
          (enqueueRunnableOnCore X (determineTargetCore st vtid.val) vtid.val) ec with
      | error e => rw [hH] at h; simp at h
      | ok st4 =>
        rw [hH] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hst4, _⟩ := h
        subst hst4
        have hM := handleRescheduleSgiOnCore_getTcb?_ne_current _ ec vtid.val st4 hst3inv hst3cur hH
        rw [hst3get] at hM
        obtain ⟨t4, h4, hE⟩ := TCB.exists_of_map_withoutRunLinks_eq hM
        exact ⟨t4, h4, (TCB.proj_eq_of_withoutRunLinks_eq TCB.threadState hE).trans hst3ready⟩
    · -- REMOTE: the result is the enqueued state `st3` directly.
      simp only [Bool.not_eq_true] at hLoc
      simp only [hLoc, Bool.false_eq_true, if_false] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hst', _⟩ := h
      subst hst'
      exact ⟨t3, hst3get, hst3ready⟩
  · -- POSTPONED (WS-ZA ZA6.33): nothing is enqueued; the thread is `.Ready`.
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hst', _⟩ := h
    subst hst'
    exact ⟨tm, hmid, hmidReady⟩

/-- WS-SM SM5.F.6: the complete per-core resume preserves the object-store invariant —
the object-writing prefix (`resumeReadyMidState`, the context's resume and
`enqueueRunnableOnCore`) preserves `invExt`, and the inline local reschedule
(`handleRescheduleSgiOnCore`) does too. -/
theorem resumeThreadOnCore_preserves_objects_invExt (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (ec : CoreId) (tcb : TCB) (st' : SystemState) (sgi : Option (CoreId × SgiKind))
    (hGet : st.getTcb? vtid.val = some tcb)
    (hInactive : tcb.threadState = .Inactive) (hInv : st.objects.invExt)
    (h : resumeThreadOnCore st vtid ec = .ok (st', sgi)) :
    st'.objects.invExt := by
  have hkInv : (markKeyChangeFrom st (resumeReadyMidState st vtid.val) vtid.val).objects.invExt := by
    rw [markKeyChangeFrom_objects]; exact resumeReadyMidState_objects_invExt st vtid.val hInv
  generalize hX : Lifecycle.Suspend.resumeContext
    (markKeyChangeFrom st (resumeReadyMidState st vtid.val) vtid.val) vtid.val
    (determineTargetCore st vtid.val) = X
  have hmidInv : X.objects.invExt := by
    rw [← hX]; exact Lifecycle.Suspend.resumeContext_objects_invExt _ _ _ hkInv
  have hst3inv : (enqueueRunnableOnCore X (determineTargetCore st vtid.val) vtid.val).objects.invExt :=
    SeLe4n.Kernel.enqueueRunnableOnCore_preserves_objects_invExt _ _ _ hmidInv
  simp only [resumeThreadOnCore, hGet] at h
  rw [if_neg (by simp [hInactive])] at h
  simp only [hX] at h
  split at h
  · by_cases hLoc : (determineTargetCore st vtid.val == ec) = true
    · simp only [hLoc, if_true] at h
      cases hH : handleRescheduleSgiOnCore
          (enqueueRunnableOnCore X (determineTargetCore st vtid.val) vtid.val) ec with
      | error e => rw [hH] at h; simp at h
      | ok st4 =>
        rw [hH] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hst4, _⟩ := h
        subst hst4
        exact handleRescheduleSgiOnCore_preserves_objects_invExt _ ec st4 hst3inv hH
    · simp only [Bool.not_eq_true] at hLoc
      simp only [hLoc, Bool.false_eq_true, if_false] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hst', _⟩ := h
      subst hst'
      exact hst3inv
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hst', _⟩ := h
    subst hst'
    exact hmidInv

/-- WS-SM SM5.F.6: resume of a non-`.Inactive` TCB is rejected with `illegalState`
(parity with `resumeThread`). -/
theorem resumeThreadOnCore_rejects_non_inactive (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (ec : CoreId) (tcb : TCB)
    (hGet : st.getTcb? vtid.val = some tcb)
    (hState : tcb.threadState ≠ .Inactive) :
    resumeThreadOnCore st vtid ec = .error .illegalState := by
  simp only [resumeThreadOnCore, hGet]
  rw [if_pos (by simpa using hState)]

/-- WS-SM SM5.F.6: resume of a non-TCB object (or absent slot) is rejected with
`invalidArgument` — the typed `getTcb?` returns `none` for both. -/
theorem resumeThreadOnCore_rejects_non_tcb (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (ec : CoreId) (hGet : st.getTcb? vtid.val = none) :
    resumeThreadOnCore st vtid ec = .error (.invalidArgument 0) := by
  simp only [resumeThreadOnCore, hGet]

/-- WS-SM SM5.F.6 (PR #811 P2-5): a LOCAL complete resume (home = executing core)
emits **no** cross-core SGI — the reschedule is processed inline on the executing core
(`handleRescheduleSgiOnCore`), never deferred to a remote core, and a postponed
thread (WS-ZA ZA6.33) is enqueued nowhere and pokes no core.  Stated as an
implication over a successful result (the inline reschedule may itself error on a
malformed run queue; on any `.ok` result the SGI component is `none`). -/
theorem resumeThreadOnCore_local_no_sgi (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (ec : CoreId) (tcb : TCB) (st' : SystemState) (sgi : Option (CoreId × SgiKind))
    (hGet : st.getTcb? vtid.val = some tcb)
    (hInactive : tcb.threadState = .Inactive)
    (hLocal : determineTargetCore st vtid.val = ec)
    (h : resumeThreadOnCore st vtid ec = .ok (st', sgi)) :
    sgi = none := by
  simp only [resumeThreadOnCore, hGet] at h
  rw [if_neg (by simp [hInactive])] at h
  simp only [hLocal, beq_self_eq_true, if_true] at h
  split at h
  · split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact h.2.symm
    · cases h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm

/-- WS-SM SM5.F.6: a REMOTE complete resume of a schedulable thread
(`resumeSchedulable`, WS-ZA ZA6.33) succeeds and returns the `.reschedule` SGI
to the resumed thread's home core. -/
theorem resumeThreadOnCore_remote_sgi (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (ec : CoreId) (tcb : TCB)
    (hGet : st.getTcb? vtid.val = some tcb)
    (hInactive : tcb.threadState = .Inactive)
    (hRemote : determineTargetCore st vtid.val ≠ ec)
    (hSched : Lifecycle.Suspend.resumeSchedulable (Lifecycle.Suspend.resumeContext
      (markKeyChangeFrom st (resumeReadyMidState st vtid.val) vtid.val) vtid.val
      (determineTargetCore st vtid.val)) vtid.val = true) :
    ∃ st', resumeThreadOnCore st vtid ec
      = .ok (st', some (determineTargetCore st vtid.val, SgiKind.reschedule)) := by
  simp only [resumeThreadOnCore, hGet]
  rw [if_neg (by simp [hInactive])]
  have hb : (determineTargetCore st vtid.val == ec) = false := by
    cases h : (determineTargetCore st vtid.val == ec) with
    | false => rfl
    | true => exact absurd (eq_of_beq h) hRemote
  simp only [hb, hSched]
  exact ⟨_, rfl⟩

/-- WS-SM SM5.F.6 (PR #811 P2-3): the cross-core resume wake leaves the resumed thread
genuinely `.Restart` — it never enqueues / pokes a core for a still-`.Inactive` TCB.  The
pure (state + SGI) analogue of `resumeThreadOnCore_sets_threadState`; the state path goes
through `resumeReadyMidState` (which sets `.Restart`). -/
theorem restoreToReadyWithWake_sets_threadState (st : SystemState) (tid : ThreadId) (ec : CoreId)
    (tcb : TCB) (hGet : st.getTcb? tid = some tcb) (hInv : st.objects.invExt) :
    ∃ t', (restoreToReadyWithWake st tid ec).1.getTcb? tid = some t' ∧ t'.threadState = .Restart := by
  rw [restoreToReadyWithWake_state]
  obtain ⟨tm, hmid0, hmidReady⟩ := resumeReadyMidState_getTcb?_restart st tid tcb hGet hInv
  have hmid : (resumeWakeMidState st tid).getTcb? tid = some tm :=
    (resumeWakeMidState_getTcb? st tid hInv tid).trans hmid0
  have hmidInv := resumeWakeMidState_objects_invExt st tid hInv
  split
  · by_cases hRun : wakeDeclines (resumeWakeMidState st tid) (determineTargetCore st tid) tid = true
    · rw [SeLe4n.Kernel.enqueueRunnableOnCore_eq_self_of_declines _ _ _ hRun]
      exact ⟨tm, hmid, hmidReady⟩
    · have hFresh : wakeDeclines (resumeWakeMidState st tid) (determineTargetCore st tid) tid = false := by
        simpa using hRun
      obtain ⟨t', h', ht⟩ := SeLe4n.Kernel.enqueueRunnableOnCore_makes_ready _ _ _ tm hmid hmidInv hFresh
      exact ⟨t', h', (TCB.proj_eq_of_withoutRunLinks_eq TCB.threadState ht).trans hmidReady⟩
  · exact ⟨tm, hmid, hmidReady⟩


end SeLe4n.Kernel.PriorityInheritance
