-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.KernelKept.Part6

/-! # Kernel steps that record no physical write, part 7

Continues `KernelKept/Part6.lean`; see `KernelKept/Part1.lean`. -/

namespace SeLe4n.Kernel.LedgerKept
open SeLe4n.Model SeLe4n.Kernel SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency (CoreId)

set_option maxHeartbeats 600000 in
@[simp] theorem discardPendingFault_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.discardPendingFault st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.discardPendingFault; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem discardPendingFault_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.discardPendingFault st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.discardPendingFault; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem retirePendingFaultForResume_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.retirePendingFaultForResume st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.retirePendingFaultForResume; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem retirePendingFaultForResume_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.retirePendingFaultForResume st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.retirePendingFaultForResume; ledger_pure

-- SKIP rewriteNotification ['MISSING']

set_option maxHeartbeats 600000 in
@[simp] theorem modifyObject_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.modifyObject st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.modifyObject; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem modifyObject_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.modifyObject st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.modifyObject; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem bindNotificationSchedLink_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.bindNotificationSchedLink st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.bindNotificationSchedLink; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem bindNotificationSchedLink_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.bindNotificationSchedLink st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.bindNotificationSchedLink; ledger_pure

set_option maxHeartbeats 600000 in
theorem schedContextBindNotification_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.schedContextBindNotification a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.schedContextBindNotification at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextBindNotification_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem schedContextBindNotification_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.schedContextBindNotification a0 a1 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.schedContextBindNotification at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextBindNotification_physicalWritesDrained (by assumption)) ?_)

-- SKIP schedContextBindPerform ['MISSING']

-- SKIP schedContextConfigure ['MISSING']

set_option maxHeartbeats 600000 in
theorem schedContextConsumedOnCore_physicalWrites {st st' : SystemState} {a0 a1}
    (h : SeLe4n.Kernel.schedContextConsumedOnCore a0 a1 st = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.schedContextConsumedOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextConsumedOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem schedContextConsumedOnCore_physicalWritesDrained {st st' : SystemState} {a0 a1}
    (h : SeLe4n.Kernel.schedContextConsumedOnCore a0 a1 st = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.schedContextConsumedOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (schedContextConsumedOnCore_physicalWritesDrained (by assumption)) ?_)

/-- WS-SX SX77.1: `GetAddress` writes its caller's return registers alone. -/
theorem pageGetAddressOnCore_physicalWrites {st st' : SystemState} {a0 a1}
    (h : SeLe4n.Kernel.Architecture.pageGetAddressOnCore a0 a1 st = .ok st') :
    st'.physicalWrites = st.physicalWrites := by
  obtain ⟨caller, w, -, rfl⟩ := SeLe4n.Kernel.Architecture.pageGetAddressOnCore_ok h
  ledger_close
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (pageGetAddressOnCore_physicalWrites (by assumption)) ?_)

/-- WS-SX SX77.2: as `pageGetAddressOnCore_physicalWrites`, for `Untyped_Describe`, which writes its caller's
reply registers alone. -/
theorem untypedDescribeOnCore_physicalWrites {qx : UInt64} {st st' : SystemState} {a0 a1}
    (h : SeLe4n.Kernel.Lifecycle.ObjectQueries.untypedDescribeOnCore a0 qx a1 st = .ok st') :
    st'.physicalWrites = st.physicalWrites := by
  obtain ⟨caller, w, -, rfl⟩ := SeLe4n.Kernel.Lifecycle.ObjectQueries.untypedDescribeOnCore_ok h
  ledger_close
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (untypedDescribeOnCore_physicalWrites (by assumption)) ?_)

/-- WS-SX SX77.2: as `pageGetAddressOnCore_physicalWrites`, for `CNode_SlotOccupied`, which writes its caller's
reply registers alone. -/
theorem cnodeSlotOccupiedOnCore_physicalWrites {qx : SeLe4n.Slot} {st st' : SystemState} {a0 a1}
    (h : SeLe4n.Kernel.Lifecycle.ObjectQueries.cnodeSlotOccupiedOnCore a0 qx a1 st = .ok st') :
    st'.physicalWrites = st.physicalWrites := by
  obtain ⟨caller, w, -, rfl⟩ := SeLe4n.Kernel.Lifecycle.ObjectQueries.cnodeSlotOccupiedOnCore_ok h
  ledger_close
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cnodeSlotOccupiedOnCore_physicalWrites (by assumption)) ?_)

/-- WS-SX SX77.1: `GetAddress` keeps the drained flag. -/
theorem pageGetAddressOnCore_physicalWritesDrained {st st' : SystemState} {a0 a1}
    (h : SeLe4n.Kernel.Architecture.pageGetAddressOnCore a0 a1 st = .ok st') :
    st'.physicalWritesDrained = st.physicalWritesDrained := by
  obtain ⟨caller, w, -, rfl⟩ := SeLe4n.Kernel.Architecture.pageGetAddressOnCore_ok h
  ledger_close
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (pageGetAddressOnCore_physicalWritesDrained (by assumption)) ?_)

/-- WS-SX SX77.2: as `pageGetAddressOnCore_physicalWritesDrained`, for `Untyped_Describe`, which writes its caller's
reply registers alone. -/
theorem untypedDescribeOnCore_physicalWritesDrained {qx : UInt64} {st st' : SystemState} {a0 a1}
    (h : SeLe4n.Kernel.Lifecycle.ObjectQueries.untypedDescribeOnCore a0 qx a1 st = .ok st') :
    st'.physicalWritesDrained = st.physicalWritesDrained := by
  obtain ⟨caller, w, -, rfl⟩ := SeLe4n.Kernel.Lifecycle.ObjectQueries.untypedDescribeOnCore_ok h
  ledger_close
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (untypedDescribeOnCore_physicalWritesDrained (by assumption)) ?_)

/-- WS-SX SX77.2: as `pageGetAddressOnCore_physicalWritesDrained`, for `CNode_SlotOccupied`, which writes its caller's
reply registers alone. -/
theorem cnodeSlotOccupiedOnCore_physicalWritesDrained {qx : SeLe4n.Slot} {st st' : SystemState} {a0 a1}
    (h : SeLe4n.Kernel.Lifecycle.ObjectQueries.cnodeSlotOccupiedOnCore a0 qx a1 st = .ok st') :
    st'.physicalWritesDrained = st.physicalWritesDrained := by
  obtain ⟨caller, w, -, rfl⟩ := SeLe4n.Kernel.Lifecycle.ObjectQueries.cnodeSlotOccupiedOnCore_ok h
  ledger_close
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cnodeSlotOccupiedOnCore_physicalWritesDrained (by assumption)) ?_)

-- SKIP schedContextUnbind ['MISSING']

-- SKIP schedContextUnbindAllOnCore ['MISSING']

-- SKIP schedContextUnbindNotificationObject ['MISSING']

-- SKIP schedContextUnbindOnCore ['MISSING']

set_option maxHeartbeats 600000 in
@[simp] theorem schedContextUnbindReply_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.schedContextUnbindReply st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.schedContextUnbindReply; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem schedContextUnbindReply_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.schedContextUnbindReply st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.schedContextUnbindReply; ledger_pure

-- SKIP schedContextUnbindThreadObjectOnCore ['MISSING']

-- SKIP schedContextYieldToOnCore ['MISSING']

-- SKIP schedControlConfigure ['MISSING']

set_option maxHeartbeats 600000 in
@[simp] theorem setYieldLink_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.setYieldLink st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.setYieldLink; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem setYieldLink_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.setYieldLink st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.setYieldLink; ledger_pure

-- SKIP settleReturnedContext ['MISSING']

end SeLe4n.Kernel.LedgerKept
