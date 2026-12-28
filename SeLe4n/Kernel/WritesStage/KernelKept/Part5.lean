-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.KernelKept.Part4

/-! # Kernel steps that record no physical write, part 5

Continues `KernelKept/Part4.lean`; see `KernelKept/Part1.lean`. -/

namespace SeLe4n.Kernel.LedgerKept
open SeLe4n.Model SeLe4n.Kernel SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency (CoreId)

set_option maxHeartbeats 600000 in
theorem cspaceCopyChecked_physicalWrites {st st' : SystemState} {a0 a1 a2 a3 r0}
    (h : SeLe4n.Kernel.cspaceCopyChecked a0 a1 a2 a3 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cspaceCopyChecked at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceCopyChecked_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem cspaceCopyChecked_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 a3 r0}
    (h : SeLe4n.Kernel.cspaceCopyChecked a0 a1 a2 a3 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cspaceCopyChecked at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceCopyChecked_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
@[simp] theorem writeCallReturnWord_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Architecture.writeCallReturnWord st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Architecture.writeCallReturnWord; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem writeCallReturnWord_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Architecture.writeCallReturnWord st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Architecture.writeCallReturnWord; ledger_pure

set_option maxHeartbeats 600000 in
theorem cspaceMintChecked_physicalWrites {st st' : SystemState} {a0 a1 a2 a3 a4 r0}
    (h : SeLe4n.Kernel.cspaceMintChecked a0 a1 a2 a3 a4 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cspaceMintChecked at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceMintChecked_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem cspaceMintChecked_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 a3 a4 r0}
    (h : SeLe4n.Kernel.cspaceMintChecked a0 a1 a2 a3 a4 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cspaceMintChecked at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceMintChecked_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
@[simp] theorem nbRecvFailedTransfer_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.Architecture.nbRecvFailedTransfer st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Architecture.nbRecvFailedTransfer; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem nbRecvFailedTransfer_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.Architecture.nbRecvFailedTransfer st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Architecture.nbRecvFailedTransfer; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem receiveReturnSchedContext_physicalWrites (st : SystemState) (a0 a2) :
    (SeLe4n.Kernel.receiveReturnSchedContext a0 st a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.receiveReturnSchedContext; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem receiveReturnSchedContext_physicalWritesDrained (st : SystemState) (a0 a2) :
    (SeLe4n.Kernel.receiveReturnSchedContext a0 st a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.receiveReturnSchedContext; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem donateToSignalled_physicalWrites (st : SystemState) (a0 a2) :
    (SeLe4n.Kernel.donateToSignalled a0 st a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.donateToSignalled; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem donateToSignalled_physicalWritesDrained (st : SystemState) (a0 a2) :
    (SeLe4n.Kernel.donateToSignalled a0 st a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.donateToSignalled; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem sendSignalOnCore_physicalWrites (st : SystemState) (a0 a1 a2) :
    (SeLe4n.Kernel.sendSignalOnCore a0 a1 a2 st).1.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.sendSignalOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem sendSignalOnCore_physicalWritesDrained (st : SystemState) (a0 a1 a2) :
    (SeLe4n.Kernel.sendSignalOnCore a0 a1 a2 st).1.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.sendSignalOnCore; ledger_pure

set_option maxHeartbeats 600000 in
theorem bindNotificationChecked_physicalWrites {st st' : SystemState} {a0 a1 a2 r0}
    (h : SeLe4n.Kernel.bindNotificationChecked a0 a1 a2 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.bindNotificationChecked at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (bindNotificationChecked_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem bindNotificationChecked_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 r0}
    (h : SeLe4n.Kernel.bindNotificationChecked a0 a1 a2 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.bindNotificationChecked at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (bindNotificationChecked_physicalWritesDrained (by assumption)) ?_)

end SeLe4n.Kernel.LedgerKept
