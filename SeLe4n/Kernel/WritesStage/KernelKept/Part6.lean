-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.KernelKept.Part5

/-! # Kernel steps that record no physical write, part 6

Continues `KernelKept/Part5.lean`; see `KernelKept/Part1.lean`. -/

namespace SeLe4n.Kernel.LedgerKept
open SeLe4n.Model SeLe4n.Kernel SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency (CoreId)

set_option maxHeartbeats 600000 in
@[simp] theorem recordPendingFault_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.recordPendingFault st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.recordPendingFault; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem recordPendingFault_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.recordPendingFault st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.recordPendingFault; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem faultSuspendOnCore_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.faultSuspendOnCore st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.faultSuspendOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem faultSuspendOnCore_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.faultSuspendOnCore st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.faultSuspendOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cspaceInstallPerform_physicalWrites (st : SystemState) (a0 a1 a2 a3) :
    (SeLe4n.Kernel.cspaceInstallPerform a0 a1 a2 a3 st).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cspaceInstallPerform; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cspaceInstallPerform_physicalWritesDrained (st : SystemState) (a0 a1 a2 a3) :
    (SeLe4n.Kernel.cspaceInstallPerform a0 a1 a2 a3 st).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cspaceInstallPerform; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cspaceCopyPerform_physicalWrites (st : SystemState) (a0 a1 a2) :
    (SeLe4n.Kernel.cspaceCopyPerform a0 a1 a2 st).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cspaceCopyPerform; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cspaceCopyPerform_physicalWritesDrained (st : SystemState) (a0 a1 a2) :
    (SeLe4n.Kernel.cspaceCopyPerform a0 a1 a2 st).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cspaceCopyPerform; ledger_pure

set_option maxHeartbeats 600000 in
theorem mintReplyCap_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.mintReplyCap a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.mintReplyCap at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (mintReplyCap_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem mintReplyCap_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.mintReplyCap a0 a1 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.mintReplyCap at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (mintReplyCap_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem mintReplyCapWithCdt_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.mintReplyCapWithCdt a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.mintReplyCapWithCdt at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (mintReplyCapWithCdt_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem mintReplyCapWithCdt_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.mintReplyCapWithCdt a0 a1 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.mintReplyCapWithCdt at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (mintReplyCapWithCdt_physicalWritesDrained (by assumption)) ?_)

-- SKIP SeLe4n.Kernel.Architecture.pageTableMap ['tableId rootId vaddr a', '3', 'exP1']

-- SKIP SeLe4n.Kernel.Architecture.pageTableUnmap ['tableId a', '1', 'exP1']

-- SKIP priorityRescheduleOnCore ['MISSING']

set_option maxHeartbeats 600000 in
@[simp] theorem processOneReplenishmentOnCore_physicalWrites (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Kernel.processOneReplenishmentOnCore st a1 a2 a3).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.processOneReplenishmentOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem processOneReplenishmentOnCore_physicalWritesDrained (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Kernel.processOneReplenishmentOnCore st a1 a2 a3).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.processOneReplenishmentOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem removeFromEndpointWaitQueue_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.removeFromEndpointWaitQueue st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.removeFromEndpointWaitQueue; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem removeFromEndpointWaitQueue_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.removeFromEndpointWaitQueue st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.removeFromEndpointWaitQueue; ledger_pure

end SeLe4n.Kernel.LedgerKept
