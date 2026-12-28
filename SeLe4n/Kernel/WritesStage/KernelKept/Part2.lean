-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.KernelKept.Part1

/-! # Kernel steps that record no physical write, part 2

Continues `KernelKept/Part1.lean`; see `KernelKept/Part1.lean`. -/

namespace SeLe4n.Kernel.LedgerKept
open SeLe4n.Model SeLe4n.Kernel SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency (CoreId)

set_option maxHeartbeats 600000 in
@[simp] theorem spendBudgetOnCore_physicalWrites (st : SystemState) (a1 a2 a3 a4 a5 a6 a7) :
    (SeLe4n.Kernel.spendBudgetOnCore st a1 a2 a3 a4 a5 a6 a7).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.spendBudgetOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem spendBudgetOnCore_physicalWritesDrained (st : SystemState) (a1 a2 a3 a4 a5 a6 a7) :
    (SeLe4n.Kernel.spendBudgetOnCore st a1 a2 a3 a4 a5 a6 a7).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.spendBudgetOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem budgetExhaustOnCore_physicalWrites (st : SystemState) (a1 a2 a3 a4 a5 a6 a7) :
    (SeLe4n.Kernel.budgetExhaustOnCore st a1 a2 a3 a4 a5 a6 a7).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.budgetExhaustOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem budgetExhaustOnCore_physicalWritesDrained (st : SystemState) (a1 a2 a3 a4 a5 a6 a7) :
    (SeLe4n.Kernel.budgetExhaustOnCore st a1 a2 a3 a4 a5 a6 a7).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.budgetExhaustOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cutCancelledCallerHead_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.Lifecycle.Suspend.cutCancelledCallerHead st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.cutCancelledCallerHead; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cutCancelledCallerHead_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.Lifecycle.Suspend.cutCancelledCallerHead st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.cutCancelledCallerHead; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem Kernel_Lifecycle_Suspend_cancelIpcKeepingContexts_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcKeepingContexts st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcKeepingContexts; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem Kernel_Lifecycle_Suspend_cancelIpcKeepingContexts_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcKeepingContexts st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcKeepingContexts; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cancelReplyHolder_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.cancelReplyHolder st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cancelReplyHolder; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cancelReplyHolder_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.cancelReplyHolder st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cancelReplyHolder; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cancelRecvBusyReply_physicalWrites (st : SystemState) (a0 a1 a2 a3) :
    (SeLe4n.Kernel.cancelRecvBusyReply a0 a1 a2 a3 st).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cancelRecvBusyReply; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cancelRecvBusyReply_physicalWritesDrained (st : SystemState) (a0 a1 a2 a3) :
    (SeLe4n.Kernel.cancelRecvBusyReply a0 a1 a2 a3 st).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cancelRecvBusyReply; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cancelYieldFrom_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.cancelYieldFrom st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cancelYieldFrom; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cancelYieldFrom_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.cancelYieldFrom st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cancelYieldFrom; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cancelYieldTo_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.cancelYieldTo st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cancelYieldTo; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cancelYieldTo_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.cancelYieldTo st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cancelYieldTo; ledger_pure

-- SKIP clearStashStage ['MISSING']

end SeLe4n.Kernel.LedgerKept
