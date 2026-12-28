-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.Kept
import SeLe4n.Kernel.Capability.Invariant.Preservation.Bookkeeping

/-! # The IPC steps that record no physical write

Every step below keeps the ledger (`physicalWrites`) and its drained flag: the
send, receive, call, reply and notification legs, the donation lend and return,
the queue and reply-stack edits and the release-queue moves they call.  A step
that returns a state carries two simp lemmas; a refusable step carries two
lemmas over its `.ok` equation, each registered with `ledger_step`
(`WritesStage/Kept.lean`), so a caller's proof is `ledger_ok h` or `ledger_pure`.
Steps that reach a badge or message store are counted in
`WritesStage/IpcWrites.lean` instead. -/

namespace SeLe4n.Kernel.LedgerKept
open SeLe4n.Model SeLe4n.Kernel SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency (CoreId)

/-! ### Loops over the cores -/

@[simp] theorem markReschedulePendingWhere_physicalWrites (st : SystemState) (p : CoreId → Bool)
    (cs : List CoreId) : (markReschedulePendingWhere st p cs).physicalWrites = st.physicalWrites :=
  markReschedulePendingWhere_extract_frame (·.physicalWrites)
    (fun _ _ => by first | rfl | simp [SystemState.markReschedulePendingOnCore]) st p cs

@[simp] theorem markReschedulePendingWhere_physicalWritesDrained (st : SystemState)
    (p : CoreId → Bool) (cs : List CoreId) :
    (markReschedulePendingWhere st p cs).physicalWritesDrained = st.physicalWritesDrained :=
  markReschedulePendingWhere_extract_frame (·.physicalWritesDrained)
    (fun _ _ => by first | rfl | simp [SystemState.markReschedulePendingOnCore]) st p cs

@[simp] theorem markKeyFlagsOver_physicalWrites (st : SystemState) (tid : SeLe4n.ThreadId)
    (rc : Nat) (w : Bool) (cs : List CoreId) :
    (markKeyFlagsOver st tid rc w cs).physicalWrites = st.physicalWrites :=
  markKeyFlagsOver_extract_frame (·.physicalWrites)
    (fun _ _ => by first | rfl | simp [SystemState.markReschedulePendingOnCore]) st tid rc w cs

@[simp] theorem markKeyFlagsOver_physicalWritesDrained (st : SystemState) (tid : SeLe4n.ThreadId)
    (rc : Nat) (w : Bool) (cs : List CoreId) :
    (markKeyFlagsOver st tid rc w cs).physicalWritesDrained = st.physicalWritesDrained :=
  markKeyFlagsOver_extract_frame (·.physicalWritesDrained)
    (fun _ _ => by first | rfl | simp [SystemState.markReschedulePendingOnCore]) st tid rc w cs

@[simp] theorem markQueuedOrCurrent_physicalWrites (tid : SeLe4n.ThreadId) :
    ∀ (st : SystemState) (cs : List CoreId),
      (markQueuedOrCurrent tid st cs).physicalWrites = st.physicalWrites
  | _, [] => rfl
  | st, c :: cs => by
    simp only [markQueuedOrCurrent]; rw [markQueuedOrCurrent_physicalWrites]
    split <;> first | rfl | simp [SystemState.markReschedulePendingOnCore]

@[simp] theorem markQueuedOrCurrent_physicalWritesDrained (tid : SeLe4n.ThreadId) :
    ∀ (st : SystemState) (cs : List CoreId),
      (markQueuedOrCurrent tid st cs).physicalWritesDrained = st.physicalWritesDrained
  | _, [] => rfl
  | st, c :: cs => by
    simp only [markQueuedOrCurrent]; rw [markQueuedOrCurrent_physicalWritesDrained]
    split <;> first | rfl | simp [SystemState.markReschedulePendingOnCore]

set_option maxHeartbeats 1000000 in
theorem storeObject_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Model.storeObject a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.storeObject at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeObject_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem storeObject_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Model.storeObject a0 a1 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.storeObject at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeObject_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem modifyTcb_physicalWrites {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.modifyTcb st a1 a2 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.modifyTcb at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (modifyTcb_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem modifyTcb_physicalWritesDrained {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.modifyTcb st a1 a2 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.modifyTcb at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (modifyTcb_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem storeTcbIpcStateAndMessage_physicalWrites {st st' : SystemState} {a1 a2 a3}
    (h : SeLe4n.Kernel.storeTcbIpcStateAndMessage st a1 a2 a3 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.storeTcbIpcStateAndMessage at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeTcbIpcStateAndMessage_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem storeTcbIpcStateAndMessage_physicalWritesDrained {st st' : SystemState} {a1 a2 a3}
    (h : SeLe4n.Kernel.storeTcbIpcStateAndMessage st a1 a2 a3 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.storeTcbIpcStateAndMessage at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeTcbIpcStateAndMessage_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
@[simp] theorem recordSendCap_physicalWrites (st : SystemState) (a1 a2 a3 a4) :
    (SeLe4n.Kernel.recordSendCap st a1 a2 a3 a4).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.recordSendCap; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem recordSendCap_physicalWritesDrained (st : SystemState) (a1 a2 a3 a4) :
    (SeLe4n.Kernel.recordSendCap st a1 a2 a3 a4).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.recordSendCap; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem ensureRunnable_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.ensureRunnable st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.ensureRunnable; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem ensureRunnable_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.ensureRunnable st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.ensureRunnable; ledger_pure

set_option maxHeartbeats 1000000 in
theorem storeTcbReceiveComplete_physicalWrites {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.storeTcbReceiveComplete st a1 a2 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.storeTcbReceiveComplete at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeTcbReceiveComplete_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem storeTcbReceiveComplete_physicalWritesDrained {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.storeTcbReceiveComplete st a1 a2 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.storeTcbReceiveComplete at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeTcbReceiveComplete_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
@[simp] theorem detachNtfnHead_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.detachNtfnHead st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.detachNtfnHead; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem detachNtfnHead_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.detachNtfnHead st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.detachNtfnHead; ledger_pure

set_option maxHeartbeats 1000000 in
theorem endpointQueuePopHead_physicalWrites {st st' : SystemState} {a0 a1 r0 r1}
    (h : SeLe4n.Kernel.endpointQueuePopHead a0 a1 st = .ok (r0, r1, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.endpointQueuePopHead at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (endpointQueuePopHead_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem endpointQueuePopHead_physicalWritesDrained {st st' : SystemState} {a0 a1 r0 r1}
    (h : SeLe4n.Kernel.endpointQueuePopHead a0 a1 st = .ok (r0, r1, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.endpointQueuePopHead at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (endpointQueuePopHead_physicalWritesDrained (by assumption)) ?_)


set_option maxHeartbeats 1000000 in
@[simp] theorem linkNtfnWaiter_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.linkNtfnWaiter st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.linkNtfnWaiter; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem linkNtfnWaiter_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.linkNtfnWaiter st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.linkNtfnWaiter; ledger_pure

set_option maxHeartbeats 1000000 in
theorem endpointQueueEnqueue_physicalWrites {st st' : SystemState} {a0 a1 a2}
    (h : SeLe4n.Kernel.endpointQueueEnqueue a0 a1 a2 st = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.endpointQueueEnqueue at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (endpointQueueEnqueue_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem endpointQueueEnqueue_physicalWritesDrained {st st' : SystemState} {a0 a1 a2}
    (h : SeLe4n.Kernel.endpointQueueEnqueue a0 a1 a2 st = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.endpointQueueEnqueue at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (endpointQueueEnqueue_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
@[simp] theorem removeRunnable_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.removeRunnable st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.removeRunnable; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem removeRunnable_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.removeRunnable st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.removeRunnable; ledger_pure

set_option maxHeartbeats 1000000 in
theorem endpointSendDual_physicalWrites {st st' : SystemState} {a0 a1 a2 r0}
    (h : SeLe4n.Kernel.endpointSendDual a0 a1 a2 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.endpointSendDual at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (endpointSendDual_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem endpointSendDual_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 r0}
    (h : SeLe4n.Kernel.endpointSendDual a0 a1 a2 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.endpointSendDual at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (endpointSendDual_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
@[simp] theorem wakeThread_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.wakeThread st a1 a2).1.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.wakeThread; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem wakeThread_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.wakeThread st a1 a2).1.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.wakeThread; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem endpointSendDualOnCore_physicalWrites (st : SystemState) (a0 a1 a2 a3) :
    (SeLe4n.Kernel.endpointSendDualOnCore a0 a1 a2 a3 st).1.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.endpointSendDualOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem endpointSendDualOnCore_physicalWritesDrained (st : SystemState) (a0 a1 a2 a3) :
    (SeLe4n.Kernel.endpointSendDualOnCore a0 a1 a2 a3 st).1.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.endpointSendDualOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem storeCNodeWith_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.storeCNodeWith st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.storeCNodeWith; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem storeCNodeWith_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.storeCNodeWith st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.storeCNodeWith; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem setCapFreeIndexWord_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.setCapFreeIndexWord st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.setCapFreeIndexWord; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem setCapFreeIndexWord_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.setCapFreeIndexWord st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.setCapFreeIndexWord; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem untypedSourceSetFull_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.untypedSourceSetFull st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.untypedSourceSetFull; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem untypedSourceSetFull_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.untypedSourceSetFull st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.untypedSourceSetFull; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem modifyCdt_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Model.SystemState.modifyCdt st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.modifyCdt; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem modifyCdt_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Model.SystemState.modifyCdt st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.modifyCdt; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem setSlotLinkWords_physicalWrites (st : SystemState) (a1 a2 a3 a4 a5) :
    (SeLe4n.Model.SystemState.setSlotLinkWords st a1 a2 a3 a4 a5).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.setSlotLinkWords; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem setSlotLinkWords_physicalWritesDrained (st : SystemState) (a1 a2 a3 a4 a5) :
    (SeLe4n.Model.SystemState.setSlotLinkWords st a1 a2 a3 a4 a5).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.setSlotLinkWords; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem linkAddChild_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.linkAddChild st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.linkAddChild; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem linkAddChild_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.linkAddChild st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.linkAddChild; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem cdtAddChild_physicalWrites (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Model.SystemState.cdtAddChild st a1 a2 a3).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.cdtAddChild; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem cdtAddChild_physicalWritesDrained (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Model.SystemState.cdtAddChild st a1 a2 a3).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.cdtAddChild; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem transferInstallPerform_physicalWrites (st : SystemState) (a0 a1 a2 a3 a4) :
    (SeLe4n.Kernel.transferInstallPerform a0 a1 a2 a3 a4 st).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.transferInstallPerform; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem transferInstallPerform_physicalWritesDrained (st : SystemState) (a0 a1 a2 a3 a4) :
    (SeLe4n.Kernel.transferInstallPerform a0 a1 a2 a3 a4 st).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.transferInstallPerform; ledger_pure

set_option maxHeartbeats 1000000 in
theorem storeDonationHeadClear_physicalWrites {st st' : SystemState} {a0}
    (h : SeLe4n.Kernel.storeDonationHeadClear a0 st = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.storeDonationHeadClear at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeDonationHeadClear_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem storeDonationHeadClear_physicalWritesDrained {st st' : SystemState} {a0}
    (h : SeLe4n.Kernel.storeDonationHeadClear a0 st = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.storeDonationHeadClear at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeDonationHeadClear_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem storeReplyReHead_physicalWrites {st st' : SystemState} {a0 a1}
    (h : SeLe4n.Kernel.storeReplyReHead a0 a1 st = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.storeReplyReHead at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeReplyReHead_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem storeReplyReHead_physicalWritesDrained {st st' : SystemState} {a0 a1}
    (h : SeLe4n.Kernel.storeReplyReHead a0 a1 st = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.storeReplyReHead at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeReplyReHead_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem storeDonationHeadPop_physicalWrites {st st' : SystemState} {a0 a1}
    (h : SeLe4n.Kernel.storeDonationHeadPop a0 a1 st = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.storeDonationHeadPop at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeDonationHeadPop_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem storeDonationHeadPop_physicalWritesDrained {st st' : SystemState} {a0 a1}
    (h : SeLe4n.Kernel.storeDonationHeadPop a0 a1 st = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.storeDonationHeadPop at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeDonationHeadPop_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem keepDonatedSchedContext_physicalWrites {st st' : SystemState} {a1 a2 a3}
    (h : SeLe4n.Kernel.keepDonatedSchedContext st a1 a2 a3 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.keepDonatedSchedContext at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (keepDonatedSchedContext_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem keepDonatedSchedContext_physicalWritesDrained {st st' : SystemState} {a1 a2 a3}
    (h : SeLe4n.Kernel.keepDonatedSchedContext st a1 a2 a3 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.keepDonatedSchedContext at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (keepDonatedSchedContext_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem keepDonatedSchedContextResolved_physicalWrites {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.keepDonatedSchedContextResolved st a1 a2 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.keepDonatedSchedContextResolved at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (keepDonatedSchedContextResolved_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem keepDonatedSchedContextResolved_physicalWritesDrained {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.keepDonatedSchedContextResolved st a1 a2 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.keepDonatedSchedContextResolved at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (keepDonatedSchedContextResolved_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
@[simp] theorem markReschedulePendingOnCore_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Model.SystemState.markReschedulePendingOnCore st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.markReschedulePendingOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem markReschedulePendingOnCore_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Model.SystemState.markReschedulePendingOnCore st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.markReschedulePendingOnCore; ledger_pure



set_option maxHeartbeats 1000000 in
@[simp] theorem markCandidacyGainFor_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.markCandidacyGainFor st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.markCandidacyGainFor; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem markCandidacyGainFor_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.markCandidacyGainFor st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.markCandidacyGainFor; ledger_pure


set_option maxHeartbeats 1000000 in
@[simp] theorem markKeyChangeFor_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.markKeyChangeFor st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.markKeyChangeFor; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem markKeyChangeFor_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.markKeyChangeFor st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.markKeyChangeFor; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem markKeyChangeFrom_physicalWrites (st : SystemState) (a0 a2) :
    (SeLe4n.Kernel.markKeyChangeFrom a0 st a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.markKeyChangeFrom; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem markKeyChangeFrom_physicalWritesDrained (st : SystemState) (a0 a2) :
    (SeLe4n.Kernel.markKeyChangeFrom a0 st a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.markKeyChangeFrom; ledger_pure

set_option maxHeartbeats 1000000 in
theorem returnDonatedSchedContext_physicalWrites {st st' : SystemState} {a1 a2 a3 a4}
    (h : SeLe4n.Kernel.returnDonatedSchedContext st a1 a2 a3 a4 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.returnDonatedSchedContext at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (returnDonatedSchedContext_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem returnDonatedSchedContext_physicalWritesDrained {st st' : SystemState} {a1 a2 a3 a4}
    (h : SeLe4n.Kernel.returnDonatedSchedContext st a1 a2 a3 a4 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.returnDonatedSchedContext at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (returnDonatedSchedContext_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem returnDonatedSchedContextResolved_physicalWrites {st st' : SystemState} {a1 a2 a3}
    (h : SeLe4n.Kernel.returnDonatedSchedContextResolved st a1 a2 a3 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.returnDonatedSchedContextResolved at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (returnDonatedSchedContextResolved_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem returnDonatedSchedContextResolved_physicalWritesDrained {st st' : SystemState} {a1 a2 a3}
    (h : SeLe4n.Kernel.returnDonatedSchedContextResolved st a1 a2 a3 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.returnDonatedSchedContextResolved at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (returnDonatedSchedContextResolved_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem popHeldReplyHead_physicalWrites {st st' : SystemState} {a1 a2 a3}
    (h : SeLe4n.Kernel.popHeldReplyHead st a1 a2 a3 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.popHeldReplyHead at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (popHeldReplyHead_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem popHeldReplyHead_physicalWritesDrained {st st' : SystemState} {a1 a2 a3}
    (h : SeLe4n.Kernel.popHeldReplyHead st a1 a2 a3 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.popHeldReplyHead at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (popHeldReplyHead_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem cleanupPreReceiveDonationChecked_physicalWrites {st st' : SystemState} {a1}
    (h : SeLe4n.Kernel.cleanupPreReceiveDonationChecked st a1 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cleanupPreReceiveDonationChecked at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cleanupPreReceiveDonationChecked_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem cleanupPreReceiveDonationChecked_physicalWritesDrained {st st' : SystemState} {a1}
    (h : SeLe4n.Kernel.cleanupPreReceiveDonationChecked st a1 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cleanupPreReceiveDonationChecked at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cleanupPreReceiveDonationChecked_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
@[simp] theorem releaseSetPrev_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.releaseSetPrev st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.releaseSetPrev; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem releaseSetPrev_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.releaseSetPrev st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.releaseSetPrev; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem mapSchedContextInPlace_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.mapSchedContextInPlace st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.mapSchedContextInPlace; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem mapSchedContextInPlace_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.mapSchedContextInPlace st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.mapSchedContextInPlace; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem releaseUnlinkOn_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.releaseUnlinkOn st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.releaseUnlinkOn; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem releaseUnlinkOn_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.releaseUnlinkOn st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.releaseUnlinkOn; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem releaseRemoveOn_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.releaseRemoveOn st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.releaseRemoveOn; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem releaseRemoveOn_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.releaseRemoveOn st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.releaseRemoveOn; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem releaseLinkIn_physicalWrites (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Model.SystemState.releaseLinkIn st a1 a2 a3).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.releaseLinkIn; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem releaseLinkIn_physicalWritesDrained (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Model.SystemState.releaseLinkIn st a1 a2 a3).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.releaseLinkIn; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem releaseInsertFresh_physicalWrites (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Model.SystemState.releaseInsertFresh st a1 a2 a3).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.releaseInsertFresh; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem releaseInsertFresh_physicalWritesDrained (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Model.SystemState.releaseInsertFresh st a1 a2 a3).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.releaseInsertFresh; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem releaseInsertOn_physicalWrites (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Model.SystemState.releaseInsertOn st a1 a2 a3).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.releaseInsertOn; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem releaseInsertOn_physicalWritesDrained (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Model.SystemState.releaseInsertOn st a1 a2 a3).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.releaseInsertOn; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem migrateSchedContextReplenishment_physicalWrites (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Kernel.migrateSchedContextReplenishment st a1 a2 a3).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.migrateSchedContextReplenishment; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem migrateSchedContextReplenishment_physicalWritesDrained (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Kernel.migrateSchedContextReplenishment st a1 a2 a3).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.migrateSchedContextReplenishment; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem preReceiveReturnMigration_physicalWrites (st : SystemState) (a0 a2) :
    (SeLe4n.Kernel.preReceiveReturnMigration a0 st a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.preReceiveReturnMigration; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem preReceiveReturnMigration_physicalWritesDrained (st : SystemState) (a0 a2) :
    (SeLe4n.Kernel.preReceiveReturnMigration a0 st a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.preReceiveReturnMigration; ledger_pure

set_option maxHeartbeats 1000000 in
theorem cleanupPreReceiveDonationMigrated_physicalWrites {st st' : SystemState} {a1}
    (h : SeLe4n.Kernel.cleanupPreReceiveDonationMigrated st a1 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cleanupPreReceiveDonationMigrated at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cleanupPreReceiveDonationMigrated_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem cleanupPreReceiveDonationMigrated_physicalWritesDrained {st st' : SystemState} {a1}
    (h : SeLe4n.Kernel.cleanupPreReceiveDonationMigrated st a1 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cleanupPreReceiveDonationMigrated at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cleanupPreReceiveDonationMigrated_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem linkReply_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Model.SystemState.linkReply a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.linkReply at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (linkReply_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem linkReply_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Model.SystemState.linkReply a0 a1 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.linkReply at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (linkReply_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem linkCallerReply_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Model.SystemState.linkCallerReply a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.linkCallerReply at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (linkCallerReply_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem linkCallerReply_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Model.SystemState.linkCallerReply a0 a1 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.linkCallerReply at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (linkCallerReply_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
@[simp] theorem recordReplyStasher_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.recordReplyStasher st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.recordReplyStasher; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem recordReplyStasher_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.recordReplyStasher st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.recordReplyStasher; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem endpointReceiveDualOnCore_physicalWrites (st : SystemState) (a0 a1 a2 a3) :
    (SeLe4n.Kernel.endpointReceiveDualOnCore a0 a1 a2 a3 st).1.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.endpointReceiveDualOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem endpointReceiveDualOnCore_physicalWritesDrained (st : SystemState) (a0 a1 a2 a3) :
    (SeLe4n.Kernel.endpointReceiveDualOnCore a0 a1 a2 a3 st).1.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.endpointReceiveDualOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
theorem storeDonationFramePush_physicalWrites {st st' : SystemState} {a0 a1 a2 a3}
    (h : SeLe4n.Kernel.storeDonationFramePush a0 a1 a2 a3 st = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.storeDonationFramePush at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeDonationFramePush_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem storeDonationFramePush_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 a3}
    (h : SeLe4n.Kernel.storeDonationFramePush a0 a1 a2 a3 st = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.storeDonationFramePush at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeDonationFramePush_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem donateSchedContext_physicalWrites {st st' : SystemState} {a1 a2 a3}
    (h : SeLe4n.Kernel.donateSchedContext st a1 a2 a3 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.donateSchedContext at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (donateSchedContext_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem donateSchedContext_physicalWritesDrained {st st' : SystemState} {a1 a2 a3}
    (h : SeLe4n.Kernel.donateSchedContext st a1 a2 a3 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.donateSchedContext at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (donateSchedContext_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem donateSchedContextValid_physicalWrites {st st' : SystemState} {a1 a2 a3}
    (h : SeLe4n.Kernel.donateSchedContextValid st a1 a2 a3 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.donateSchedContextValid at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (donateSchedContextValid_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem donateSchedContextValid_physicalWritesDrained {st st' : SystemState} {a1 a2 a3}
    (h : SeLe4n.Kernel.donateSchedContextValid st a1 a2 a3 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.donateSchedContextValid at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (donateSchedContextValid_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem applyCallDonation_physicalWrites {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.applyCallDonation st a1 a2 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.applyCallDonation at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (applyCallDonation_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem applyCallDonation_physicalWritesDrained {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.applyCallDonation st a1 a2 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.applyCallDonation at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (applyCallDonation_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem applyCallDonationOnCore_physicalWrites {st st' : SystemState} {a1 a2 a3 a4}
    (h : SeLe4n.Kernel.applyCallDonationOnCore st a1 a2 a3 a4 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.applyCallDonationOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (applyCallDonationOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem applyCallDonationOnCore_physicalWritesDrained {st st' : SystemState} {a1 a2 a3 a4}
    (h : SeLe4n.Kernel.applyCallDonationOnCore st a1 a2 a3 a4 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.applyCallDonationOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (applyCallDonationOnCore_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem applyRendezvousCallDonation_physicalWrites {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.applyRendezvousCallDonation st a1 a2 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.applyRendezvousCallDonation at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (applyRendezvousCallDonation_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem applyRendezvousCallDonation_physicalWritesDrained {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.applyRendezvousCallDonation st a1 a2 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.applyRendezvousCallDonation at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (applyRendezvousCallDonation_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem applyReceiveRendezvousDonation_physicalWrites {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.applyReceiveRendezvousDonation st a1 a2 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.applyReceiveRendezvousDonation at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (applyReceiveRendezvousDonation_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem applyReceiveRendezvousDonation_physicalWritesDrained {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.applyReceiveRendezvousDonation st a1 a2 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.applyReceiveRendezvousDonation at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (applyReceiveRendezvousDonation_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem linkServerStashedReplyCore_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Model.SystemState.linkServerStashedReplyCore a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.linkServerStashedReplyCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (linkServerStashedReplyCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem linkServerStashedReplyCore_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Model.SystemState.linkServerStashedReplyCore a0 a1 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.linkServerStashedReplyCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (linkServerStashedReplyCore_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem linkServerStashedReply_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Model.SystemState.linkServerStashedReply a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.linkServerStashedReply at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (linkServerStashedReply_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem linkServerStashedReply_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Model.SystemState.linkServerStashedReply a0 a1 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.linkServerStashedReply at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (linkServerStashedReply_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
@[simp] theorem endpointCallOnCore_physicalWrites (st : SystemState) (a0 a1 a2 a3) :
    (SeLe4n.Kernel.endpointCallOnCore a0 a1 a2 a3 st).1.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.endpointCallOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem endpointCallOnCore_physicalWritesDrained (st : SystemState) (a0 a1 a2 a3) :
    (SeLe4n.Kernel.endpointCallOnCore a0 a1 a2 a3 st).1.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.endpointCallOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem descheduleAt_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.descheduleAt st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.descheduleAt; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem descheduleAt_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.descheduleAt st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.descheduleAt; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem descheduleAtPlacement_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.descheduleAtPlacement st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.descheduleAtPlacement; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem descheduleAtPlacement_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.descheduleAtPlacement st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.descheduleAtPlacement; ledger_pure

set_option maxHeartbeats 1000000 in
theorem consumeReply_physicalWrites {st st' : SystemState} {a0 r0}
    (h : SeLe4n.Model.SystemState.consumeReply a0 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.consumeReply at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (consumeReply_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem consumeReply_physicalWritesDrained {st st' : SystemState} {a0 r0}
    (h : SeLe4n.Model.SystemState.consumeReply a0 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.consumeReply at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (consumeReply_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem consumeCallerReply_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Model.SystemState.consumeCallerReply a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.consumeCallerReply at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (consumeCallerReply_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem consumeCallerReply_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Model.SystemState.consumeCallerReply a0 a1 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.consumeCallerReply at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (consumeCallerReply_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem cutReplyFrameStores_physicalWrites {st st' : SystemState} {a1 a2 a3 a4}
    (h : SeLe4n.Kernel.cutReplyFrameStores st a1 a2 a3 a4 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cutReplyFrameStores at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cutReplyFrameStores_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem cutReplyFrameStores_physicalWritesDrained {st st' : SystemState} {a1 a2 a3 a4}
    (h : SeLe4n.Kernel.cutReplyFrameStores st a1 a2 a3 a4 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cutReplyFrameStores at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cutReplyFrameStores_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem cutReplyFrameOut_physicalWrites {st st' : SystemState} {a1}
    (h : SeLe4n.Kernel.cutReplyFrameOut st a1 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cutReplyFrameOut at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cutReplyFrameOut_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem cutReplyFrameOut_physicalWritesDrained {st st' : SystemState} {a1}
    (h : SeLe4n.Kernel.cutReplyFrameOut st a1 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cutReplyFrameOut at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cutReplyFrameOut_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
@[simp] theorem cutReplyFrameOutOrSelf_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.cutReplyFrameOutOrSelf st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cutReplyFrameOutOrSelf; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem cutReplyFrameOutOrSelf_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.cutReplyFrameOutOrSelf st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cutReplyFrameOutOrSelf; ledger_pure

set_option maxHeartbeats 1000000 in
theorem removeCallerReplyFrame_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.removeCallerReplyFrame a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.removeCallerReplyFrame at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (removeCallerReplyFrame_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem removeCallerReplyFrame_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.removeCallerReplyFrame a0 a1 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.removeCallerReplyFrame at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (removeCallerReplyFrame_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem storeTcbIpcStateAndMessage_fromTcb_physicalWrites {st st' : SystemState} {a1 a2 a3 a4}
    (h : SeLe4n.Kernel.storeTcbIpcStateAndMessage_fromTcb st a1 a2 a3 a4 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.storeTcbIpcStateAndMessage_fromTcb at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeTcbIpcStateAndMessage_fromTcb_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem storeTcbIpcStateAndMessage_fromTcb_physicalWritesDrained {st st' : SystemState} {a1 a2 a3 a4}
    (h : SeLe4n.Kernel.storeTcbIpcStateAndMessage_fromTcb st a1 a2 a3 a4 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.storeTcbIpcStateAndMessage_fromTcb at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeTcbIpcStateAndMessage_fromTcb_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
@[simp] theorem endpointReplyOnCore_physicalWrites (st : SystemState) (a0 a1 a2 a3) :
    (SeLe4n.Kernel.endpointReplyOnCore a0 a1 a2 a3 st).1.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.endpointReplyOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem endpointReplyOnCore_physicalWritesDrained (st : SystemState) (a0 a1 a2 a3) :
    (SeLe4n.Kernel.endpointReplyOnCore a0 a1 a2 a3 st).1.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.endpointReplyOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
theorem returnUnheldSchedContext_physicalWrites {st st' : SystemState} {a1 a2 a3}
    (h : SeLe4n.Kernel.returnUnheldSchedContext st a1 a2 a3 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.returnUnheldSchedContext at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (returnUnheldSchedContext_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem returnUnheldSchedContext_physicalWritesDrained {st st' : SystemState} {a1 a2 a3}
    (h : SeLe4n.Kernel.returnUnheldSchedContext st a1 a2 a3 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.returnUnheldSchedContext at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (returnUnheldSchedContext_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem returnUnheldSchedContextResolved_physicalWrites {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.returnUnheldSchedContextResolved st a1 a2 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.returnUnheldSchedContextResolved at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (returnUnheldSchedContextResolved_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem returnUnheldSchedContextResolved_physicalWritesDrained {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.returnUnheldSchedContextResolved st a1 a2 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.returnUnheldSchedContextResolved at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (returnUnheldSchedContextResolved_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem severUnheldSchedContext_physicalWrites {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.severUnheldSchedContext st a1 a2 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.severUnheldSchedContext at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (severUnheldSchedContext_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem severUnheldSchedContext_physicalWritesDrained {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.severUnheldSchedContext st a1 a2 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.severUnheldSchedContext at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (severUnheldSchedContext_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem severUnheldSchedContextResolved_physicalWrites {st st' : SystemState} {a1}
    (h : SeLe4n.Kernel.severUnheldSchedContextResolved st a1 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.severUnheldSchedContextResolved at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (severUnheldSchedContextResolved_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem severUnheldSchedContextResolved_physicalWritesDrained {st st' : SystemState} {a1}
    (h : SeLe4n.Kernel.severUnheldSchedContextResolved st a1 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.severUnheldSchedContextResolved at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (severUnheldSchedContextResolved_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
@[simp] theorem releaseRemoveAnywhere_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Model.SystemState.releaseRemoveAnywhere st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.releaseRemoveAnywhere; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem releaseRemoveAnywhere_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Model.SystemState.releaseRemoveAnywhere st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.releaseRemoveAnywhere; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem purgeReplenishment_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.SchedContextOps.purgeReplenishment st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContextOps.purgeReplenishment; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem purgeReplenishment_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.SchedContextOps.purgeReplenishment st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContextOps.purgeReplenishment; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem releasePlace_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.releasePlace st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.releasePlace; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem releasePlace_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.releasePlace st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.releasePlace; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem settleReturnedContext_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.SchedContextOps.settleReturnedContext st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContextOps.settleReturnedContext; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem settleReturnedContext_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.SchedContextOps.settleReturnedContext st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContextOps.settleReturnedContext; ledger_pure

set_option maxHeartbeats 1000000 in
theorem popUnheldReplyHead_physicalWrites {st st' : SystemState} {a1 a2 a3}
    (h : SeLe4n.Kernel.popUnheldReplyHead st a1 a2 a3 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.popUnheldReplyHead at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (popUnheldReplyHead_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem popUnheldReplyHead_physicalWritesDrained {st st' : SystemState} {a1 a2 a3}
    (h : SeLe4n.Kernel.popUnheldReplyHead st a1 a2 a3 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.popUnheldReplyHead at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (popUnheldReplyHead_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
@[simp] theorem descheduleKeepingCurrentOnCore_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.descheduleKeepingCurrentOnCore st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.descheduleKeepingCurrentOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem descheduleKeepingCurrentOnCore_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.descheduleKeepingCurrentOnCore st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.descheduleKeepingCurrentOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem descheduleReturnedHolder_physicalWrites (st : SystemState) (a0 a1 a3) :
    (SeLe4n.Kernel.descheduleReturnedHolder a0 a1 st a3).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.descheduleReturnedHolder; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem descheduleReturnedHolder_physicalWritesDrained (st : SystemState) (a0 a1 a3) :
    (SeLe4n.Kernel.descheduleReturnedHolder a0 a1 st a3).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.descheduleReturnedHolder; ledger_pure

set_option maxHeartbeats 1000000 in
theorem applyReplyDonationOnCore_physicalWrites {st st' : SystemState} {a1 a2 a3 a4 a5}
    (h : SeLe4n.Kernel.applyReplyDonationOnCore st a1 a2 a3 a4 a5 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.applyReplyDonationOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (applyReplyDonationOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem applyReplyDonationOnCore_physicalWritesDrained {st st' : SystemState} {a1 a2 a3 a4 a5}
    (h : SeLe4n.Kernel.applyReplyDonationOnCore st a1 a2 a3 a4 a5 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.applyReplyDonationOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (applyReplyDonationOnCore_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
@[simp] theorem endpointReplyCrossCoreDispatch_physicalWrites (st : SystemState) (a0 a1 a2 a3 a5) :
    (SeLe4n.Kernel.endpointReplyCrossCoreDispatch a0 a1 a2 a3 st a5).1.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.endpointReplyCrossCoreDispatch; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem endpointReplyCrossCoreDispatch_physicalWritesDrained (st : SystemState) (a0 a1 a2 a3 a5) :
    (SeLe4n.Kernel.endpointReplyCrossCoreDispatch a0 a1 a2 a3 st a5).1.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.endpointReplyCrossCoreDispatch; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem endpointReplyCrossCoreDispatchChecked_physicalWrites (st : SystemState) (a0 a1 a2 a3 a4 a6) :
    (SeLe4n.Kernel.endpointReplyCrossCoreDispatchChecked a0 a1 a2 a3 a4 st a6).1.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.endpointReplyCrossCoreDispatchChecked; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem endpointReplyCrossCoreDispatchChecked_physicalWritesDrained (st : SystemState) (a0 a1 a2 a3 a4 a6) :
    (SeLe4n.Kernel.endpointReplyCrossCoreDispatchChecked a0 a1 a2 a3 a4 st a6).1.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.endpointReplyCrossCoreDispatchChecked; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem applyFaultRestart_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.applyFaultRestart st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.applyFaultRestart; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem applyFaultRestart_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.applyFaultRestart st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.applyFaultRestart; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem faultAbandonOnCore_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.faultAbandonOnCore st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.faultAbandonOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem faultAbandonOnCore_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.faultAbandonOnCore st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.faultAbandonOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem faultReplyApplyOnCore_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.faultReplyApplyOnCore st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.faultReplyApplyOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem faultReplyApplyOnCore_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.faultReplyApplyOnCore st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.faultReplyApplyOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem faultReplyOnCore_physicalWrites (st : SystemState) (a0 a1 a2 a3 a4 a6) :
    (SeLe4n.Kernel.faultReplyOnCore a0 a1 a2 a3 a4 st a6).1.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.faultReplyOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem faultReplyOnCore_physicalWritesDrained (st : SystemState) (a0 a1 a2 a3 a4 a6) :
    (SeLe4n.Kernel.faultReplyOnCore a0 a1 a2 a3 a4 st a6).1.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.faultReplyOnCore; ledger_pure


set_option maxHeartbeats 1000000 in
@[simp] theorem notificationSignalOnCore_physicalWrites (st : SystemState) (a0 a1 a2) :
    (SeLe4n.Kernel.notificationSignalOnCore a0 a1 a2 st).1.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.notificationSignalOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem notificationSignalOnCore_physicalWritesDrained (st : SystemState) (a0 a1 a2) :
    (SeLe4n.Kernel.notificationSignalOnCore a0 a1 a2 st).1.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.notificationSignalOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
theorem endpointQueueRemove_physicalWrites {st st' : SystemState} {a0 a1 a2}
    (h : SeLe4n.Kernel.endpointQueueRemove a0 a1 a2 st = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.endpointQueueRemove at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (endpointQueueRemove_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem endpointQueueRemove_physicalWritesDrained {st st' : SystemState} {a0 a1 a2}
    (h : SeLe4n.Kernel.endpointQueueRemove a0 a1 a2 st = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.endpointQueueRemove at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (endpointQueueRemove_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem endpointQueueRemoveStep_physicalWrites {st st' : SystemState} {a0 a1 a2 r0}
    (h : SeLe4n.Kernel.endpointQueueRemoveStep a0 a1 a2 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.endpointQueueRemoveStep at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (endpointQueueRemoveStep_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem endpointQueueRemoveStep_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 r0}
    (h : SeLe4n.Kernel.endpointQueueRemoveStep a0 a1 a2 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.endpointQueueRemoveStep at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (endpointQueueRemoveStep_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem storeTcbSignalBoundWoken_physicalWrites {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.storeTcbSignalBoundWoken st a1 a2 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.storeTcbSignalBoundWoken at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeTcbSignalBoundWoken_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem storeTcbSignalBoundWoken_physicalWritesDrained {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.storeTcbSignalBoundWoken st a1 a2 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.storeTcbSignalBoundWoken at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (storeTcbSignalBoundWoken_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
@[simp] theorem notificationSignalBoundOnCore_physicalWrites (st : SystemState) (a0 a1 a2) :
    (SeLe4n.Kernel.notificationSignalBoundOnCore a0 a1 a2 st).1.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.notificationSignalBoundOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem notificationSignalBoundOnCore_physicalWritesDrained (st : SystemState) (a0 a1 a2) :
    (SeLe4n.Kernel.notificationSignalBoundOnCore a0 a1 a2 st).1.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.notificationSignalBoundOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem notificationWaitOnCore_physicalWrites (st : SystemState) (a0 a1 a2) :
    (SeLe4n.Kernel.notificationWaitOnCore a0 a1 a2 st).1.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.notificationWaitOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem notificationWaitOnCore_physicalWritesDrained (st : SystemState) (a0 a1 a2) :
    (SeLe4n.Kernel.notificationWaitOnCore a0 a1 a2 st).1.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.notificationWaitOnCore; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem notificationWaitCrossCoreDispatchChecked_physicalWrites (st : SystemState) (a0 a1 a2 a3) :
    (SeLe4n.Kernel.notificationWaitCrossCoreDispatchChecked a0 a1 a2 a3 st).1.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.notificationWaitCrossCoreDispatchChecked; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem notificationWaitCrossCoreDispatchChecked_physicalWritesDrained (st : SystemState) (a0 a1 a2 a3) :
    (SeLe4n.Kernel.notificationWaitCrossCoreDispatchChecked a0 a1 a2 a3 st).1.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.notificationWaitCrossCoreDispatchChecked; ledger_pure

set_option maxHeartbeats 1000000 in
theorem replyRecvPopDonation_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.replyRecvPopDonation a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.replyRecvPopDonation at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (replyRecvPopDonation_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem replyRecvPopDonation_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.replyRecvPopDonation a0 a1 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.replyRecvPopDonation at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (replyRecvPopDonation_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
@[simp] theorem replyRecvHolderDeschedule_physicalWrites (st : SystemState) (a0 a1) :
    (SeLe4n.Kernel.replyRecvHolderDeschedule a0 a1 st).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.replyRecvHolderDeschedule; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem replyRecvHolderDeschedule_physicalWritesDrained (st : SystemState) (a0 a1) :
    (SeLe4n.Kernel.replyRecvHolderDeschedule a0 a1 st).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.replyRecvHolderDeschedule; ledger_pure

set_option maxHeartbeats 1000000 in
theorem replyRecvPostReceiveDonation_physicalWrites {st st' : SystemState} {a0 a1 a2 r0}
    (h : SeLe4n.Kernel.replyRecvPostReceiveDonation a0 a1 a2 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.replyRecvPostReceiveDonation at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (replyRecvPostReceiveDonation_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem replyRecvPostReceiveDonation_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 r0}
    (h : SeLe4n.Kernel.replyRecvPostReceiveDonation a0 a1 a2 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.replyRecvPostReceiveDonation at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (replyRecvPostReceiveDonation_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
@[simp] theorem writeDeliveredFrameToTcb_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Architecture.writeDeliveredFrameToTcb st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Architecture.writeDeliveredFrameToTcb; ledger_pure

set_option maxHeartbeats 1000000 in
@[simp] theorem writeDeliveredFrameToTcb_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Architecture.writeDeliveredFrameToTcb st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Architecture.writeDeliveredFrameToTcb; ledger_pure

set_option maxHeartbeats 1000000 in
theorem cspaceInsertSlot_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.cspaceInsertSlot a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cspaceInsertSlot at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceInsertSlot_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem cspaceInsertSlot_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.cspaceInsertSlot a0 a1 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cspaceInsertSlot at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (cspaceInsertSlot_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem ipcTransferSingleCap_physicalWrites {st st' : SystemState} {a0 a1 a2 r0}
    (h : SeLe4n.Kernel.ipcTransferSingleCap a0 a1 a2 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.ipcTransferSingleCap at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (ipcTransferSingleCap_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 1000000 in
theorem ipcTransferSingleCap_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 r0}
    (h : SeLe4n.Kernel.ipcTransferSingleCap a0 a1 a2 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.ipcTransferSingleCap at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (ipcTransferSingleCap_physicalWritesDrained (by assumption)) ?_)

end SeLe4n.Kernel.LedgerKept
