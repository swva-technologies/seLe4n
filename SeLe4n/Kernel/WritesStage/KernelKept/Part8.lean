-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.KernelKept.Part7

/-! # Kernel steps that record no physical write, part 8

Continues `KernelKept/Part7.lean`; see `KernelKept/Part1.lean`. -/

namespace SeLe4n.Kernel.LedgerKept
open SeLe4n.Model SeLe4n.Kernel SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency (CoreId)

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

set_option maxHeartbeats 600000 in
@[simp] theorem sliceExpireOnCore_physicalWrites (st : SystemState) (a1 a2 a3 a4) :
    (SeLe4n.Kernel.sliceExpireOnCore st a1 a2 a3 a4).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.sliceExpireOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem sliceExpireOnCore_physicalWritesDrained (st : SystemState) (a1 a2 a3 a4) :
    (SeLe4n.Kernel.sliceExpireOnCore st a1 a2 a3 a4).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.sliceExpireOnCore; ledger_pure

-- SKIP suspendRescheduleOnCore ['MISSING']

-- SKIP suspendThreadOnCore ['MISSING']

-- SKIP SeLe4n.Kernel.timeoutThread ['endpointId isReceiveQ tid executingCore st', '4', 'exOther']

set_option maxHeartbeats 600000 in
theorem unbindNotification_physicalWrites {st st' : SystemState} {a0 r0}
    (h : SeLe4n.Kernel.unbindNotification a0 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.unbindNotification at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (unbindNotification_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem unbindNotification_physicalWritesDrained {st st' : SystemState} {a0 r0}
    (h : SeLe4n.Kernel.unbindNotification a0 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.unbindNotification at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (unbindNotification_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
@[simp] theorem unbindSchedContextNotification_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.unbindSchedContextNotification st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.unbindSchedContextNotification; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem unbindSchedContextNotification_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.unbindSchedContextNotification st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.unbindSchedContextNotification; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem writeFaultRegistersToTcb_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.writeFaultRegistersToTcb st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.writeFaultRegistersToTcb; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem writeFaultRegistersToTcb_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.writeFaultRegistersToTcb st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.writeFaultRegistersToTcb; ledger_pure

set_option maxHeartbeats 600000 in
theorem yieldChargeOnCore_physicalWrites {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.yieldChargeOnCore st a1 a2 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.yieldChargeOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (yieldChargeOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem yieldChargeOnCore_physicalWritesDrained {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.yieldChargeOnCore st a1 a2 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.yieldChargeOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (yieldChargeOnCore_physicalWritesDrained (by assumption)) ?_)

-- SKIP yieldToLink ['MISSING']

-- SKIP yieldToRequeue ['MISSING']

end SeLe4n.Kernel.LedgerKept
