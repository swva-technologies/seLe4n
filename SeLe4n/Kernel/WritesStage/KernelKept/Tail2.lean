-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.KernelKept.Tail1
import SeLe4n.Kernel.WritesStage.IrqWrites

/-! # Ledger-keeping steps the capability-only dispatch reaches

Thread suspend, resume and restart, the scheduling-context bind, unbind and
yield-to, the affinity change and the ASID pool assignment: each keeps the
physical-write ledger. -/

namespace SeLe4n.Kernel.LedgerKept
open SeLe4n.Model SeLe4n.Kernel SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency (CoreId)
-- @@ SeLe4n.Kernel.Lifecycle.Suspend.clearPendingState
set_option maxHeartbeats 600000 in
@[simp] theorem clearPendingState_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.Lifecycle.Suspend.clearPendingState st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.clearPendingState; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem clearPendingState_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.Lifecycle.Suspend.clearPendingState st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.clearPendingState; ledger_pure

-- @@ SeLe4n.Kernel.Lifecycle.Suspend.clearPendingStateValid
set_option maxHeartbeats 600000 in
@[simp] theorem clearPendingStateValid_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.Lifecycle.Suspend.clearPendingStateValid st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.clearPendingStateValid; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem clearPendingStateValid_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.Lifecycle.Suspend.clearPendingStateValid st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.clearPendingStateValid; ledger_pure

-- @@ SeLe4n.Kernel.Lifecycle.Suspend.releaseRemoveThread
set_option maxHeartbeats 600000 in
@[simp] theorem releaseRemoveThread_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.Lifecycle.Suspend.releaseRemoveThread st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.releaseRemoveThread; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem releaseRemoveThread_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.Lifecycle.Suspend.releaseRemoveThread st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.releaseRemoveThread; ledger_pure

-- SKIP SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcKeepingContexts ['st tid tcb', '0', 'pure']

-- @@ SeLe4n.Kernel.handleRescheduleSgiOnCore
set_option maxHeartbeats 600000 in
theorem handleRescheduleSgiOnCore_physicalWrites {st st' : SystemState} {a1}
    (h : SeLe4n.Kernel.handleRescheduleSgiOnCore st a1 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  rw [handleRescheduleSgiOnCore_eq_state] at h; cases h; ledger_close
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (handleRescheduleSgiOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem handleRescheduleSgiOnCore_physicalWritesDrained {st st' : SystemState} {a1}
    (h : SeLe4n.Kernel.handleRescheduleSgiOnCore st a1 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  rw [handleRescheduleSgiOnCore_eq_state] at h; cases h; ledger_close
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (handleRescheduleSgiOnCore_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.Lifecycle.Suspend.suspendRescheduleOnCore
set_option maxHeartbeats 600000 in
theorem suspendRescheduleOnCore_physicalWrites {st st' : SystemState} {a1 a2 a3 r}
    (h : SeLe4n.Kernel.Lifecycle.Suspend.suspendRescheduleOnCore st a1 a2 a3 = .ok (st', r)) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.suspendRescheduleOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (suspendRescheduleOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem suspendRescheduleOnCore_physicalWritesDrained {st st' : SystemState} {a1 a2 a3 r}
    (h : SeLe4n.Kernel.Lifecycle.Suspend.suspendRescheduleOnCore st a1 a2 a3 = .ok (st', r)) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.suspendRescheduleOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (suspendRescheduleOnCore_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.Lifecycle.Suspend.restoreToReady
set_option maxHeartbeats 600000 in
@[simp] theorem restoreToReady_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.Lifecycle.Suspend.restoreToReady st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.restoreToReady; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem restoreToReady_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.Lifecycle.Suspend.restoreToReady st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.restoreToReady; ledger_pure

-- @@ SeLe4n.Kernel.Lifecycle.Suspend.resumeReadyMidState
set_option maxHeartbeats 600000 in
@[simp] theorem resumeReadyMidState_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.Lifecycle.Suspend.resumeReadyMidState st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.resumeReadyMidState; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem resumeReadyMidState_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.Lifecycle.Suspend.resumeReadyMidState st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.resumeReadyMidState; ledger_pure

-- @@ SeLe4n.Kernel.Lifecycle.Suspend.resumeContext
set_option maxHeartbeats 600000 in
@[simp] theorem resumeContext_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Lifecycle.Suspend.resumeContext st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.resumeContext; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem resumeContext_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Lifecycle.Suspend.resumeContext st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.resumeContext; ledger_pure

-- @@ SeLe4n.Kernel.Lifecycle.Suspend.resumeThreadOnCore
set_option maxHeartbeats 600000 in
theorem resumeThreadOnCore_physicalWrites {st st' : SystemState} {a1 a2 r}
    (h : SeLe4n.Kernel.Lifecycle.Suspend.resumeThreadOnCore st a1 a2 = .ok (st', r)) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.resumeThreadOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (resumeThreadOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem resumeThreadOnCore_physicalWritesDrained {st st' : SystemState} {a1 a2 r}
    (h : SeLe4n.Kernel.Lifecycle.Suspend.resumeThreadOnCore st a1 a2 = .ok (st', r)) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.resumeThreadOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (resumeThreadOnCore_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.Lifecycle.Suspend.restartCancel
set_option maxHeartbeats 600000 in
@[simp] theorem restartCancel_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Lifecycle.Suspend.restartCancel st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.restartCancel; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem restartCancel_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Lifecycle.Suspend.restartCancel st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.restartCancel; ledger_pure

-- @@ SeLe4n.Kernel.SchedContextOps.schedContextUnbind
set_option maxHeartbeats 600000 in
theorem schedContextUnbind_physicalWrites {st st' : SystemState} {a0 r0}
    (h : SeLe4n.Kernel.SchedContextOps.schedContextUnbind a0 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextUnbind at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextUnbind_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem schedContextUnbind_physicalWritesDrained {st st' : SystemState} {a0 r0}
    (h : SeLe4n.Kernel.SchedContextOps.schedContextUnbind a0 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextUnbind at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextUnbind_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.SchedContextOps.schedContextUnbindOnCore
set_option maxHeartbeats 600000 in
theorem schedContextUnbindOnCore_physicalWrites {st st' : SystemState} {a0 a1 r}
    (h : SeLe4n.Kernel.SchedContextOps.schedContextUnbindOnCore a0 a1 st = .ok (st', r)) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextUnbindOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextUnbindOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem schedContextUnbindOnCore_physicalWritesDrained {st st' : SystemState} {a0 a1 r}
    (h : SeLe4n.Kernel.SchedContextOps.schedContextUnbindOnCore a0 a1 st = .ok (st', r)) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextUnbindOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextUnbindOnCore_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.setThreadCpuAffinity
set_option maxHeartbeats 600000 in
theorem setThreadCpuAffinity_physicalWrites {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.setThreadCpuAffinity st a1 a2 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.setThreadCpuAffinity at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (setThreadCpuAffinity_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem setThreadCpuAffinity_physicalWritesDrained {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.setThreadCpuAffinity st a1 a2 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.setThreadCpuAffinity at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (setThreadCpuAffinity_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.setThreadCpuAffinityWithMigration
set_option maxHeartbeats 600000 in
theorem setThreadCpuAffinityWithMigration_physicalWrites {st st' : SystemState} {a1 a2 a3 r}
    (h : SeLe4n.Kernel.setThreadCpuAffinityWithMigration st a1 a2 a3 = .ok (st', r)) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.setThreadCpuAffinityWithMigration at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (setThreadCpuAffinityWithMigration_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem setThreadCpuAffinityWithMigration_physicalWritesDrained {st st' : SystemState} {a1 a2 a3 r}
    (h : SeLe4n.Kernel.setThreadCpuAffinityWithMigration st a1 a2 a3 = .ok (st', r)) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.setThreadCpuAffinityWithMigration at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (setThreadCpuAffinityWithMigration_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.SchedContextOps.schedContextBind
set_option maxHeartbeats 600000 in
theorem schedContextBind_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.SchedContextOps.schedContextBind a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextBind at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextBind_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem schedContextBind_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.SchedContextOps.schedContextBind a0 a1 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextBind at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextBind_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.SchedContextOps.schedContextUnbindNotificationObject
set_option maxHeartbeats 600000 in
theorem schedContextUnbindNotificationObject_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.SchedContextOps.schedContextUnbindNotificationObject a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextUnbindNotificationObject at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextUnbindNotificationObject_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem schedContextUnbindNotificationObject_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.SchedContextOps.schedContextUnbindNotificationObject a0 a1 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextUnbindNotificationObject at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextUnbindNotificationObject_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.asidPoolAssignFromCap
set_option maxHeartbeats 600000 in
theorem asidPoolAssignFromCap_physicalWrites {st st' : SystemState} {a0 a1 a2 r0}
    (h : SeLe4n.Kernel.asidPoolAssignFromCap a0 a1 a2 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.asidPoolAssignFromCap at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (asidPoolAssignFromCap_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem asidPoolAssignFromCap_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 r0}
    (h : SeLe4n.Kernel.asidPoolAssignFromCap a0 a1 a2 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.asidPoolAssignFromCap at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (asidPoolAssignFromCap_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.Lifecycle.Suspend.restartThreadOnCore
set_option maxHeartbeats 600000 in
theorem restartThreadOnCore_physicalWrites {st st' : SystemState} {a1 a2 r}
    (h : SeLe4n.Kernel.Lifecycle.Suspend.restartThreadOnCore st a1 a2 = .ok (st', r)) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.restartThreadOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (restartThreadOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem restartThreadOnCore_physicalWritesDrained {st st' : SystemState} {a1 a2 r}
    (h : SeLe4n.Kernel.Lifecycle.Suspend.restartThreadOnCore st a1 a2 = .ok (st', r)) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.restartThreadOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (restartThreadOnCore_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.Lifecycle.Suspend.suspendThreadOnCore
set_option maxHeartbeats 600000 in
theorem suspendThreadOnCore_physicalWrites {st st' : SystemState} {a1 a2 r}
    (h : SeLe4n.Kernel.Lifecycle.Suspend.suspendThreadOnCore st a1 a2 = .ok (st', r)) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.suspendThreadOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (suspendThreadOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem suspendThreadOnCore_physicalWritesDrained {st st' : SystemState} {a1 a2 r}
    (h : SeLe4n.Kernel.Lifecycle.Suspend.suspendThreadOnCore st a1 a2 = .ok (st', r)) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.suspendThreadOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (suspendThreadOnCore_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.SchedContextOps.schedContextUnbindAllOnCore
set_option maxHeartbeats 600000 in
theorem schedContextUnbindAllOnCore_physicalWrites {st st' : SystemState} {a0 a1 r}
    (h : SeLe4n.Kernel.SchedContextOps.schedContextUnbindAllOnCore a0 a1 st = .ok (st', r)) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextUnbindAllOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextUnbindAllOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem schedContextUnbindAllOnCore_physicalWritesDrained {st st' : SystemState} {a0 a1 r}
    (h : SeLe4n.Kernel.SchedContextOps.schedContextUnbindAllOnCore a0 a1 st = .ok (st', r)) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextUnbindAllOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextUnbindAllOnCore_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.SchedContextOps.schedContextUnbindThreadObjectOnCore
set_option maxHeartbeats 600000 in
theorem schedContextUnbindThreadObjectOnCore_physicalWrites {st st' : SystemState} {a0 a1 a2 r}
    (h : SeLe4n.Kernel.SchedContextOps.schedContextUnbindThreadObjectOnCore a0 a1 a2 st = .ok (st', r)) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextUnbindThreadObjectOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextUnbindThreadObjectOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem schedContextUnbindThreadObjectOnCore_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 r}
    (h : SeLe4n.Kernel.SchedContextOps.schedContextUnbindThreadObjectOnCore a0 a1 a2 st = .ok (st', r)) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextUnbindThreadObjectOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextUnbindThreadObjectOnCore_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.setThreadCpuAffinityOnCore
set_option maxHeartbeats 600000 in
theorem setThreadCpuAffinityOnCore_physicalWrites {st st' : SystemState} {a1 a2 a3 r}
    (h : SeLe4n.Kernel.setThreadCpuAffinityOnCore st a1 a2 a3 = .ok (st', r)) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.setThreadCpuAffinityOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (setThreadCpuAffinityOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem setThreadCpuAffinityOnCore_physicalWritesDrained {st st' : SystemState} {a1 a2 a3 r}
    (h : SeLe4n.Kernel.setThreadCpuAffinityOnCore st a1 a2 a3 = .ok (st', r)) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.setThreadCpuAffinityOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (setThreadCpuAffinityOnCore_physicalWritesDrained (by assumption)) ?_)


@[simp] theorem yieldToLinkPrefix_physicalWrites (st : SystemState) (c s caller t pc pt) :
    (SeLe4n.Kernel.SchedContextOps.yieldToLinkPrefix st c s caller t pc pt).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContextOps.yieldToLinkPrefix; ledger_pure

@[simp] theorem yieldToLinkPrefix_physicalWritesDrained (st : SystemState) (c s caller t pc pt) :
    (SeLe4n.Kernel.SchedContextOps.yieldToLinkPrefix st c s caller t pc pt).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContextOps.yieldToLinkPrefix; ledger_pure

@[simp] theorem yieldToLink_physicalWrites (st : SystemState) (c s caller t pc pt) :
    (SeLe4n.Kernel.SchedContextOps.yieldToLink st c s caller t pc pt).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContextOps.yieldToLink
  rw [handleRescheduleOnCoreState_physicalWrites, yieldToLinkPrefix_physicalWrites]

@[simp] theorem yieldToLink_physicalWritesDrained (st : SystemState) (c s caller t pc pt) :
    (SeLe4n.Kernel.SchedContextOps.yieldToLink st c s caller t pc pt).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContextOps.yieldToLink
  rw [handleRescheduleOnCoreState_physicalWritesDrained, yieldToLinkPrefix_physicalWritesDrained]

@[simp] theorem yieldToRequeue_physicalWrites (st : SystemState) (home t p) :
    (SeLe4n.Kernel.SchedContextOps.yieldToRequeue st home t p).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContextOps.yieldToRequeue; split <;> ledger_pure

@[simp] theorem yieldToRequeue_physicalWritesDrained (st : SystemState) (home t p) :
    (SeLe4n.Kernel.SchedContextOps.yieldToRequeue st home t p).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContextOps.yieldToRequeue; split <;> ledger_pure

@[simp] theorem yieldToBound_physicalWrites (st : SystemState) (c s caller t) :
    (SeLe4n.Kernel.SchedContextOps.yieldToBound st c s caller t).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContextOps.yieldToBound; dsimp only
  repeat' split
  all_goals simp only [setConsumed_physicalWrites, yieldToRequeue_physicalWrites,
    yieldToLink_physicalWrites, completeYieldFrom_physicalWrites, releasePlace_physicalWrites]

@[simp] theorem yieldToBound_physicalWritesDrained (st : SystemState) (c s caller t) :
    (SeLe4n.Kernel.SchedContextOps.yieldToBound st c s caller t).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContextOps.yieldToBound; dsimp only
  repeat' split
  all_goals simp only [setConsumed_physicalWritesDrained, yieldToRequeue_physicalWritesDrained,
    yieldToLink_physicalWritesDrained, completeYieldFrom_physicalWritesDrained,
    releasePlace_physicalWritesDrained]

theorem schedContextYieldToOnCore_physicalWrites {st st' : SystemState} {s c}
    (h : SeLe4n.Kernel.SchedContextOps.schedContextYieldToOnCore s c st = .ok st') :
    st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextYieldToOnCore at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (simp only [Except.ok.injEq] at h; subst h; simp only [yieldToBound_physicalWrites])
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextYieldToOnCore_physicalWrites (by assumption)) ?_)

theorem schedContextYieldToOnCore_physicalWritesDrained {st st' : SystemState} {s c}
    (h : SeLe4n.Kernel.SchedContextOps.schedContextYieldToOnCore s c st = .ok st') :
    st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextYieldToOnCore at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (simp only [Except.ok.injEq] at h; subst h; simp only [yieldToBound_physicalWritesDrained])
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextYieldToOnCore_physicalWritesDrained (by assumption)) ?_)

end SeLe4n.Kernel.LedgerKept
