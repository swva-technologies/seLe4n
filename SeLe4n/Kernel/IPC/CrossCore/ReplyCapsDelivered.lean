-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.CallCapsDelivered
import SeLe4n.Kernel.IPC.CrossCore.LongReplyInPlace
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyInPlace

/-!
# A capability-carrying reply, delivered in place

seL4's `doReplyTransfer` runs `doIPCTransfer` on no endpoint under the reply
capability's grant right: the replier's extra capabilities go to the caller's
receive slot, none unwraps, and the caller's frame reports the transfer.  The
specification wakes the caller holding the message, walks the server's
priority chain, transfers on the state that left (reading the replier's
request and the caller's receive slot from the state before the reply), then
stages the caller's frame with the report.  The in-place reply
(`performReplyCapsDelivered`) wakes the caller holding nothing, walks the same
chain, runs the transfer in place (`capTransferK` with no endpoint to unwrap
at) and writes the frame carrying the report straight into the caller's
registers (`replyRendezvousCaps_eq_delivered`), which is the checked reply's
answer when its dispatch runs in place (`replyTransferChecked_caps_inPlace`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood

/-- **The reply that transfers capabilities, delivered**: the caller woken
without the message, the server's priority walk, the transfer in place on no
endpoint, then the caller's frame with the transfer's report.  The replier and
the caller enter as the words the transfer reads of them, read before the
reply's writes. -/
@[noinline] def performReplyCapsDelivered (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (svf : SeLe4n.ObjId) (svr : AccessRightSet) (sb : SeLe4n.VAddr)
    (srn : SeLe4n.ObjId) (srg : UInt64) (srz : UInt8) (count : Nat)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8) : SystemState :=
  let X := (PriorityInheritance.propagatePipChainCrossCore
    (storeReplyRendezvousReady st c server rid) server core).1
  capTransferK X c.toObjId svf svr sb srn srg srz count rvf rvr rb rrn rrg rrz
    fun free dcn dsl n a0 b0 a1 b1 a2 b2 =>
    deliverCapsFrame
      (capStepsInfo c.toObjId false a0 b0 a1 b1 a2 b2 dcn dsl X 0 n free 0 0)
      (capStepsApply c.toObjId false rvf rvr rb a0 b0 a1 b1 a2 b2 dcn dsl 0 n free X)
      c layout rf len badgeWord badged

/-- **The specification's reply transfer after the in-place dispatch is the
delivered reply**, for a message of at most four words read in the replier's
registers: the transfer on no endpoint after the reply's writes and the
priority walk, then the caller's stage with the transfer's report. -/
theorem replyRendezvousCaps_eq_delivered (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId) (stcb ct : TCB)
    (count : Nat)
    (hSz : Architecture.regMessageLength layout len ≤ 4) :
    (match receiveTransferCaps (frameCapRequestOf st stcb count) none (capTargetOf st ct)
        (PriorityInheritance.propagatePipChainCrossCore
          (storeReplyRendezvous st c server rid
            { registers := Architecture.regMessageBody layout rf len,
              badge := SeLe4n.Badge.opt badgeWord badged }) server core).1 with
      | .ok (s, st'') =>
        (.ok ((), Architecture.stageDeliveredMessage st'' c s.capInfo) :
          Except KernelError (Unit × SystemState))
      | .error e => .error e) =
      .ok ((), performReplyCapsDelivered st c server rid layout rf len badgeWord badged core
        stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
        stcb.rootNode stcb.rootGuard stcb.rootGuardSize count
        ct.bufferFrame ct.bufferRights ct.ipcBuffer
        ct.rootNode ct.rootGuard ct.rootGuardSize) := by
  have hA := (ipcBufferReadsAgree_propagatePipChainCrossCore _ server core).trans
    (ipcBufferReadsAgree_storeReplyRendezvousReady st c server rid)
  unfold performReplyCapsDelivered
  have hK := capTransferK_eq_at
    (PriorityInheritance.propagatePipChainCrossCore
      (storeReplyRendezvousReady st c server rid) server core).1
    c.toObjId false stcb count ct
    (fun i Y => deliverCapsFrame i Y c layout rf len badgeWord badged)
  simp only [transferEndpoint?, Bool.false_eq_true, ↓reduceIte] at hK
  rw [hK, hA.frameCapRequestOf, hA.capTargetOf]
  rw [storeReplyRendezvous_eq_hold _ _ _ _ _, propagatePipChainCrossCore_msg _ _ _ _ _ _ _]
  generalize (PriorityInheritance.propagatePipChainCrossCore
    (storeReplyRendezvousReady st c server rid) server core).1 = Y0
  rw [receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) c _ _ _ Y0]
  obtain ⟨s, Y1, hT⟩ := receiveTransferCaps_ok (frameCapRequestOf st stcb count) none
    (capTargetOf st ct) Y0
  rw [hT]
  simp only [mapStepState]
  rw [stageDeliveredMessage_holdMessage_caps _ _ _ _
      (by rw [Architecture.regMessageBody_size]; exact hSz),
    returnFrameOfMessage_regMessageBody_caps]
  rfl

/-! ### The request a routed reply makes -/

/-- **A replier whose frame asks for the count its message-info word names**:
under the grant right, the reply's request (`replyCapRequest`) is the request
for `routedExtraCaps` of the replier's saved registers.  Every frame the entry
routes to a reply arm decodes (`ReplyFrameCounted.of_decode`), so the arms read
the count off the register and never decode the frame again. -/
def ReplyFrameCounted (st : SystemState) (replier : SeLe4n.ThreadId) : Prop :=
  ∀ stcb, st.getTcb? replier = some stcb →
    replyCapRequest st replier true =
      frameCapRequestOf st stcb (routedExtraCaps stcb.registerContext)

/-- A replier whose saved registers `rf` decode, under any code, as an operation
that reads overflow words (a reply or a reply-receive, short, long or clamped
to its inline words), asks for the count its message-info word names. -/
theorem ReplyFrameCounted.of_decode {st : SystemState} {tid : SeLe4n.ThreadId}
    {rf : SeLe4n.RegisterFile} {op : Nat} {d : SyscallDecodeResult}
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hD : Architecture.RegisterDecode.decodeSyscallArgsFromState op st tid
      SeLe4n.arm64DefaultLayout rf 32 = .ok d)
    (hO : Architecture.RegisterDecode.syscallReadsOverflow d.syscallId = true) :
    ReplyFrameCounted st tid := by
  intro stcb hS
  have hRf := hFrame stcb hS
  subst hRf
  obtain ⟨s, hB⟩ := Architecture.RegisterDecode.decodeSyscallArgsFromState_blockedSender hD hO
  obtain ⟨mi, hM, hX, -⟩ := decodeSyscallArgsFromState_msgInfo hD
  rw [← Architecture.RegisterDecode.decodeMsgInfoWord_readReg] at hM
  have hC : routedExtraCaps stcb.registerContext = d.msgInfo.extraCaps := by
    rw [hX, decodeMsgInfoWord_extraCaps hM]; rfl
  unfold replyCapRequest
  rw [hS]
  simp only [senderFrameCapRequest, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    blockedSenderDecode, hB, hC]
  rfl

/-- **The checked reply transfer that moves capabilities, in place**: under
the flow gate and `replyWakesInPlace`, a granting reply of at most four words
to an unfaulted caller blocked on it, from a replier whose frame asks for the
count its message-info word names (`ReplyFrameCounted`), commits
`performReplyCapsDelivered`'s state. -/
theorem replyTransferChecked_caps_inPlace (ctx : LabelingContext) (st : SystemState)
    (replier c server : SeLe4n.ThreadId) (ct stcb : TCB) (ep : SeLe4n.ObjId)
    (rid : SeLe4n.ReplyId) (mi' : MessageInfo) (regs : Array SeLe4n.RegValue)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (hSz : Architecture.regMessageLength layout len ≤ 4)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep (some server))
    (hRO : ct.replyObject = some rid)
    (hSRes : server.isReserved = false)
    (hG : replyWakesAnyInPlace st c rid = true)
    (hNoF : ct.faultWords.isFault = false)
    (hFlow : securityFlowsTo (ctx.threadLabelOf replier) (ctx.threadLabelOf c) = true)
    (hS : st.getTcb? replier = some stcb)
    (hRq : ReplyFrameCounted st replier)
    (keep : Bool := false) :
    replyTransferOnCoreChecked ctx replier c mi' regs
        { registers := Architecture.regMessageBody layout rf len,
          badge := SeLe4n.Badge.opt badgeWord badged } true core st keep =
      .ok ((), performReplyCapsDelivered st c server rid layout rf len badgeWord badged core
        stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
        stcb.rootNode stcb.rootGuard stcb.rootGuardSize (routedExtraCaps stcb.registerContext)
        ct.bufferFrame ct.bufferRights ct.ipcBuffer ct.rootNode ct.rootGuard ct.rootGuardSize) := by
  have hPF : ct.pendingFault = none := TCB.pendingFault_eq_none_of_not_isFault hNoF
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hNF : threadHasPendingFault st c = false := by
    simp only [threadHasPendingFault, hTc, Option.bind_some, hPF, Option.isSome_none]
  have hSz' : ¬ (Architecture.regMessageBody layout rf len).size > maxMessageRegisters := by
    rw [Architecture.regMessageBody_size]
    have : (4 : Nat) ≤ maxMessageRegisters := by decide
    omega
  obtain ⟨sgi, hD⟩ := replyDispatch_inPlace st replier c server ct ep rid
    { registers := Architecture.regMessageBody layout rf len,
      badge := SeLe4n.Badge.opt badgeWord badged } core hSz' hT hIpc hRO hSRes hG keep
  unfold replyTransferOnCoreChecked
  rw [hNF, endpointReplyCrossCoreDispatchChecked_flow_allowed _ _ _ _ _ _ hFlow keep]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hD]
  simp only []
  have hTgt : receiverCapTarget? st c = capTargetOf st ct := by
    unfold receiverCapTarget? capTargetOf; rw [hTc]
  unfold replyTransferCaps
  rw [hRq stcb hS, hTgt]
  exact replyRendezvousCaps_eq_delivered st c server rid layout rf len badgeWord badged core
    stcb ct _ hSz

end SeLe4n.Kernel
