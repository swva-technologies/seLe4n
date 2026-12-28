-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.KernelKept.Tail2

/-! # Ledger-keeping priority and scheduling-context configuration steps

The priority and maximum-priority changes, with the waiter requeues and the
run-queue bucket move they make, and the scheduling-context configure. -/

namespace SeLe4n.Kernel.LedgerKept
open SeLe4n.Model SeLe4n.Kernel SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency (CoreId)
-- @@ SeLe4n.Kernel.SchedContext.PriorityManagement.priorityRescheduleOnCore
set_option maxHeartbeats 600000 in
theorem priorityRescheduleOnCore_physicalWrites {st st' : SystemState} {a1 a2 a3 r}
    (h : SeLe4n.Kernel.SchedContext.PriorityManagement.priorityRescheduleOnCore st a1 a2 a3 = .ok (st', r)) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.priorityRescheduleOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (priorityRescheduleOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem priorityRescheduleOnCore_physicalWritesDrained {st st' : SystemState} {a1 a2 a3 r}
    (h : SeLe4n.Kernel.SchedContext.PriorityManagement.priorityRescheduleOnCore st a1 a2 a3 = .ok (st', r)) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.priorityRescheduleOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (priorityRescheduleOnCore_physicalWritesDrained (by assumption)) ?_)

-- SKIP SeLe4n.Kernel.removeFromNotificationWaitQueue ['st tid', '0', 'pure']

-- @@ SeLe4n.Kernel.SchedContext.PriorityManagement.updatePrioritySource
set_option maxHeartbeats 600000 in
@[simp] theorem updatePrioritySource_physicalWrites (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Kernel.SchedContext.PriorityManagement.updatePrioritySource st a1 a2 a3).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.updatePrioritySource; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem updatePrioritySource_physicalWritesDrained (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Kernel.SchedContext.PriorityManagement.updatePrioritySource st a1 a2 a3).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.updatePrioritySource; ledger_pure

-- @@ SeLe4n.Kernel.SchedContext.PriorityManagement.requeueEpWaiter
set_option maxHeartbeats 600000 in
@[simp] theorem requeueEpWaiter_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.SchedContext.PriorityManagement.requeueEpWaiter st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.requeueEpWaiter; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem requeueEpWaiter_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.SchedContext.PriorityManagement.requeueEpWaiter st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.requeueEpWaiter; ledger_pure

-- SKIP SeLe4n.Kernel.removeFromBlockingEndpoint ['st tid endpointId', '0', 'pure']

-- @@ SeLe4n.Kernel.SchedContext.PriorityManagement.requeueNtfnWaiter
set_option maxHeartbeats 600000 in
@[simp] theorem requeueNtfnWaiter_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.SchedContext.PriorityManagement.requeueNtfnWaiter st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.requeueNtfnWaiter; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem requeueNtfnWaiter_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.SchedContext.PriorityManagement.requeueNtfnWaiter st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.requeueNtfnWaiter; ledger_pure

-- @@ SeLe4n.Kernel.SchedContext.PriorityManagement.reprioritiseThread
set_option maxHeartbeats 600000 in
@[simp] theorem reprioritiseThread_physicalWrites (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Kernel.SchedContext.PriorityManagement.reprioritiseThread st a1 a2 a3).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.reprioritiseThread; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem reprioritiseThread_physicalWritesDrained (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Kernel.SchedContext.PriorityManagement.reprioritiseThread st a1 a2 a3).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.reprioritiseThread; ledger_pure

-- @@ SeLe4n.Kernel.SchedContext.PriorityManagement.migrateRunQueueBucketOnCore
set_option maxHeartbeats 600000 in
@[simp] theorem migrateRunQueueBucketOnCore_physicalWrites (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Kernel.SchedContext.PriorityManagement.migrateRunQueueBucketOnCore st a1 a2 a3).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.migrateRunQueueBucketOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem migrateRunQueueBucketOnCore_physicalWritesDrained (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Kernel.SchedContext.PriorityManagement.migrateRunQueueBucketOnCore st a1 a2 a3).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.migrateRunQueueBucketOnCore; ledger_pure

-- @@ SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore
set_option maxHeartbeats 600000 in
theorem applyPriorityChangeOnCore_physicalWrites {st st' : SystemState} {a1 a2 a3 a4 a5 r}
    (h : SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore st a1 a2 a3 a4 a5 = .ok (st', r)) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (applyPriorityChangeOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem applyPriorityChangeOnCore_physicalWritesDrained {st st' : SystemState} {a1 a2 a3 a4 a5 r}
    (h : SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore st a1 a2 a3 a4 a5 = .ok (st', r)) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (applyPriorityChangeOnCore_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.SchedContextOps.schedContextConfigure
set_option maxHeartbeats 600000 in
theorem schedContextConfigure_physicalWrites {st st' : SystemState} {a0 a1 a2 a3 a4 a5 r0}
    (h : SeLe4n.Kernel.SchedContextOps.schedContextConfigure a0 a1 a2 a3 a4 a5 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextConfigure at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextConfigure_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem schedContextConfigure_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 a3 a4 a5 r0}
    (h : SeLe4n.Kernel.SchedContextOps.schedContextConfigure a0 a1 a2 a3 a4 a5 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextConfigure at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextConfigure_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.SchedContextOps.schedControlConfigure
set_option maxHeartbeats 600000 in
theorem schedControlConfigure_physicalWrites {st st' : SystemState} {a0 a1 a2 a3 a4 a5 a6 r0}
    (h : SeLe4n.Kernel.SchedContextOps.schedControlConfigure a0 a1 a2 a3 a4 a5 a6 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContextOps.schedControlConfigure at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedControlConfigure_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem schedControlConfigure_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 a3 a4 a5 a6 r0}
    (h : SeLe4n.Kernel.SchedContextOps.schedControlConfigure a0 a1 a2 a3 a4 a5 a6 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContextOps.schedControlConfigure at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedControlConfigure_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.SchedContext.PriorityManagement.setPriorityOnCore
set_option maxHeartbeats 600000 in
theorem setPriorityOnCore_physicalWrites {st st' : SystemState} {a1 a2 a3 a4 r}
    (h : SeLe4n.Kernel.SchedContext.PriorityManagement.setPriorityOnCore st a1 a2 a3 a4 = .ok (st', r)) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.setPriorityOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (setPriorityOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem setPriorityOnCore_physicalWritesDrained {st st' : SystemState} {a1 a2 a3 a4 r}
    (h : SeLe4n.Kernel.SchedContext.PriorityManagement.setPriorityOnCore st a1 a2 a3 a4 = .ok (st', r)) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.setPriorityOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (setPriorityOnCore_physicalWritesDrained (by assumption)) ?_)

-- @@ SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriorityOnCore
set_option maxHeartbeats 600000 in
theorem setMCPriorityOnCore_physicalWrites {st st' : SystemState} {a1 a2 a3 a4 r}
    (h : SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriorityOnCore st a1 a2 a3 a4 = .ok (st', r)) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriorityOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (setMCPriorityOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem setMCPriorityOnCore_physicalWritesDrained {st st' : SystemState} {a1 a2 a3 a4 r}
    (h : SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriorityOnCore st a1 a2 a3 a4 = .ok (st', r)) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriorityOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (setMCPriorityOnCore_physicalWritesDrained (by assumption)) ?_)

end SeLe4n.Kernel.LedgerKept
