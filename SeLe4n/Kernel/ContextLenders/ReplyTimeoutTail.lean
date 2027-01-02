-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.ContextLenders.Reply
import SeLe4n.Kernel.ContextLenders.TimeoutTick

/-! # The reply's timeout tail keeps the lenders' flow

WS-SX SX69.2.  seL4's `doReplyTransfer` re-faults an answered thread whose
context's refill is not ready: the tail clears the context's consumed time,
deschedules the thread and sends a timeout fault to its handler as a Call that
lends nothing.  The clear keeps the context's stack head, the deschedule writes
run links alone, and the Call links one caller on a free reply
(`endpointCallWithCapsOnCore_preserves_lendingLabelsEqual`), reading the
donation chain's well-formedness at the descheduled state, which the clear and
the deschedule keep. -/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- A context's read-modify-write keeping its stack head frames the chain. -/
theorem donationChainFrame_updateSchedContext (st : SystemState) (scId : SchedContextId)
    (f : SchedContext → SchedContext) (hf : ∀ x, (f x).scReply = x.scReply)
    (hInv : st.objects.invExt) : donationChainFrame st (st.updateSchedContext scId f) := by
  unfold SystemState.updateSchedContext
  split
  · rename_i sc h _
    exact donationChainFrame_rewriteObject_schedContext h (hf sc) _ hInv
  · exact donationChainFrame.refl _

/-- **The reply's re-fault keeps the lenders' flow**: the consumed-time clear,
the deschedule, and the timeout fault's Call that lends nothing, the woken
handler's frame and the fault record. -/
theorem replyTimeoutRefault_preserves_lendingLabelsEqual {ctx : LabelingContext}
    (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId) (scId : SchedContextId)
    (hInv : st.objects.invExt) (hChain : donationChainWellFormed st)
    (hFlow : lendingLabelsEqual ctx st) :
    lendingLabelsEqual ctx (_root_.SeLe4n.Kernel.replyTimeoutRefault st c t scId) := by
  unfold _root_.SeLe4n.Kernel.replyTimeoutRefault
  split
  · exact hFlow
  dsimp only
  have F1 := LendersFrame.updateSchedContext st scId SchedContext.updateConsumed (fun _ => rfl) hInv
  have F2 := F1.andThen fun h => LendersFrame.descheduleAtPlacement _ t h
  have hCh := donationChainWellFormed_of_frame
    (donationChainFrame.of_objectsAgreeOffRunLinks (descheduleAtPlacement_objectsAgreeOffRunLinks _ t))
    (donationChainWellFormed_of_frame
      (donationChainFrame_updateSchedContext st scId SchedContext.updateConsumed (fun _ => rfl) hInv)
      hChain)
  generalize descheduleAtPlacement (st.updateSchedContext scId SchedContext.updateConsumed) t = X
    at F2 hCh ⊢
  generalize Fault.timeout _ _ = f
  generalize Architecture.faultContextOfThread X t _ 0 = fctx
  rcases timeoutFaultDeliverOnCore_shape X t f fctx c with hD | ⟨tgt, -, hD⟩
  · rw [hD]; exact F2.stage hFlow
  have h1 := endpointCallWithCapsOnCore_preserves_lendingLabelsEqual (ctx := ctx) tgt.endpoint t
    (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c X F2.invExt hCh
  obtain ⟨-, hI1⟩ := endpointCallWithCapsOnCore_stepCovers c (endpointId := tgt.endpoint)
    (caller := t) (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply)
    (executingCore := c) F2.invExt
  rcases hD with ⟨st', e, hC, hD⟩ | ⟨st', summary, sgi?, hC, hD⟩ <;> rw [hD] <;>
    rw [hC] at h1 hI1 <;> dsimp only at h1 hI1
  · exact h1 (F2.stage hFlow)
  have K2 := chainObjectsKept.stageWokenDelivery st'
    ((X.getEndpoint? tgt.endpoint).bind (·.recvHead)) summary.capInfo hI1
  have hI2 := (stageWokenDelivery_keyFrame st'
    ((X.getEndpoint? tgt.endpoint).bind (·.recvHead)) summary.capInfo hI1).2.2
  exact LendersStage.of_kept (chainObjectsKept.recordPendingFault _ t _ hI2)
    (LendersStage.of_kept K2 (h1 (F2.stage hFlow)))

/-- **The reply's timeout tail keeps the lenders' flow**: nothing, or the
re-fault (`replyTimeoutRefault_preserves_lendingLabelsEqual`). -/
theorem LendersStage.replyTimeoutTail {ctx : LabelingContext} (c : CoreId) (st : SystemState)
    (t : SeLe4n.ThreadId) (a : Bool) (hInv : st.objects.invExt)
    (hChain : donationChainWellFormed st) :
    LendersStage ctx st (_root_.SeLe4n.Kernel.replyTimeoutTail ctx c st t a) := by
  unfold _root_.SeLe4n.Kernel.replyTimeoutTail
  split
  · exact replyTimeoutRefault_preserves_lendingLabelsEqual st c t _ hInv hChain
  · exact LendersStage.refl _
  · exact LendersStage.refl _

namespace LendersStep

/-- **The checked reply transfer** (seL4 `doReplyTransfer`): the reply leg,
then its timeout tail. -/
theorem replyTransferOnCoreChecked {ctx : LabelingContext} {replier callerTid : SeLe4n.ThreadId}
    {mi : MessageInfo} {regs : Array SeLe4n.RegValue} {msg : IpcMessage} {grant : Bool}
    {c : CoreId} {st st' : SystemState} (hInv : st.objects.invExt)
    (hLink : replyCallerLinkageReciprocal st) (hChain : donationChainWellFormed st) {keep : Bool}
    (h : _root_.SeLe4n.Kernel.replyTransferOnCoreChecked ctx replier callerTid mi regs msg grant c
      st keep = .ok ((), st')) : LendersStep ctx st st' := by
  obtain ⟨s1, hD, rfl⟩ := (replyTransferOnCoreChecked_ok_iff).mp h
  have F := replyDeliverOnCoreChecked hInv hLink hD
  have hCh1 := replyDeliverOnCoreChecked_preserves_donationChainWellFormed hInv hChain hD
  exact ⟨F.stage.trans (LendersStage.replyTimeoutTail c s1 callerTid _ F.invExt hCh1),
    replyTimeoutTail_objects_invExt ctx c s1 callerTid _ F.invExt⟩

end LendersStep

end SeLe4n.Kernel
