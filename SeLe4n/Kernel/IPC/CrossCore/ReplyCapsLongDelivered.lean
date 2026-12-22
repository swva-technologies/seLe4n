-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.ReplyCapsReturnDelivered

/-!
# A long reply that transfers capabilities, delivered in place

seL4's `doReplyTransfer` runs `doIPCTransfer` whatever the message's length:
`transferCaps`, then the inline words and the words the replier's IPC buffer
holds past them.  A reply of more than four words to a caller the reply wakes
in place (`performReplyDeliveredLong`) writes its own state in place; here the
transfer runs in place after those writes (`capTransferK`, on no endpoint) and
the long frame is written last with the transfer's report
(`deliverLongCapsFrame`).  The count is the replier's frame's, under the grant
right, and none without it, so the same writer answers a reply whose transfer
moves nothing.  Every other reply-stack shape runs the written pop first
(`LongReplyPopDelivered.lean`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood
open Architecture.RegisterDecode

/-- The long reply's message: the replier's inline words, then its overflow
words, with the badge of the capability it replies on. -/
abbrev longReplyMessage (st : SystemState) (replier : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) :
    IpcMessage :=
  longSendMessage SeLe4n.arm64DefaultLayout rf st replier len (SeLe4n.Badge.opt badgeWord badged)

/-- The capability transfer and long frame on the state `X` a reply's own
writes left, the replier and the caller entering as the words the transfer
reads of them. -/
@[inline] def replyCapsLongTail (X : SystemState) (c replier : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (svf : SeLe4n.ObjId) (svr : AccessRightSet) (sb : SeLe4n.VAddr)
    (srn : SeLe4n.ObjId) (srg : UInt64) (srz : UInt8) (count : Nat)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8) : SystemState :=
  capTransferK X c.toObjId svf svr sb srn srg srz count rvf rvr rb rrn rrg rrz
    fun free dcn dsl n a0 b0 a1 b1 a2 b2 =>
    deliverLongCapsFrame
      (capStepsInfo c.toObjId false a0 b0 a1 b1 a2 b2 dcn dsl X 0 n free 0 0)
      (capStepsApply c.toObjId false rvf rvr rb a0 b0 a1 b1 a2 b2 dcn dsl 0 n free X)
      c SeLe4n.arm64DefaultLayout rf len replier badgeWord badged

/-- **The long reply that transfers capabilities, delivered**: the caller woken
without the message, the server's priority walk, the transfer in place on no
endpoint, then the long frame with the transfer's report. -/
@[noinline] def performReplyCapsDeliveredLong (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (rf : SeLe4n.RegisterFile) (len : Nat) (replier : SeLe4n.ThreadId)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (svf : SeLe4n.ObjId) (svr : AccessRightSet) (sb : SeLe4n.VAddr)
    (srn : SeLe4n.ObjId) (srg : UInt64) (srz : UInt8) (count : Nat)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8) : SystemState :=
  replyCapsLongTail (PriorityInheritance.propagatePipChainCrossCore
      (storeReplyRendezvousReady st c server rid) server core).1
    c replier rf len badgeWord badged svf svr sb srn srg srz count rvf rvr rb rrn rrg rrz

/-- What a routed long reply or reply-receive pins about its length. -/
theorem routedReplyLong_length (st : SystemState) (replier : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) (sid : SyscallId)
    (bw : SeLe4n.Badge) (bd : Bool)
    (hR : (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyLong capAddr mi ∧
        sid = .reply) ∨
      (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyRecvLong capAddr mi ∧
        sid = .replyRecv)) :
    4 ≤ mi.length ∧
      ¬ (longReplyMessage st replier rf mi.length bw bd).registers.size > maxMessageRegisters := by
  obtain ⟨hGt, hMax, -⟩ := decodeSyscallArgsFromState_of_routedReplyLongAny st replier rf capAddr
    mi sid (by rcases hR with h | h; exact .inl h; exact .inr (.inl h))
  have hSz4 : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  rw [hSz4] at hGt
  refine ⟨by omega, ?_⟩
  rw [longSendMessage_size _ _ _ _ _ _ hSz4 (by omega)]
  omega

/-- **The checked long reply that transfers capabilities, in place**: under
the flow gate and `replyWakesInPlace`, a reply of more than four words to an
unfaulted caller blocked on it, from a replier whose frame routes as a long
reply or reply-receive with every overflow slot reading, commits
`performReplyCapsDeliveredLong`'s state. -/
theorem replyTransferChecked_capsLong_inPlace (ctx : LabelingContext) (st : SystemState)
    (replier c server : SeLe4n.ThreadId) (ct stcb : TCB) (ep : SeLe4n.ObjId)
    (rid : SeLe4n.ReplyId) (mi' : MessageInfo) (regs : Array SeLe4n.RegValue)
    (rf : SeLe4n.RegisterFile) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : Concurrency.CoreId) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) (sid : SyscallId)
    (g : Bool)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep (some server))
    (hRO : ct.replyObject = some rid)
    (hSRes : server.isReserved = false)
    (hG : replyWakesAnyInPlace st c rid = true)
    (hNoF : ct.faultWords.isFault = false)
    (hFlow : securityFlowsTo (ctx.threadLabelOf replier) (ctx.threadLabelOf c) = true)
    (hS : st.getTcb? replier = some stcb) (hRf : stcb.registerContext = rf)
    (hR : (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyLong capAddr mi ∧
        sid = .reply) ∨
      (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyRecvLong capAddr mi ∧
        sid = .replyRecv))
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st replier j = .ok w)
    (keep : Bool := false) :
    replyTransferOnCoreChecked ctx replier c mi' regs
        (longReplyMessage st replier rf mi.length badgeWord badged) g core st keep =
      .ok ((), performReplyCapsDeliveredLong st c server rid rf mi.length replier badgeWord
        badged core stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
          stcb.rootNode stcb.rootGuard stcb.rootGuardSize
        (if g then routedExtraCaps rf else 0) ct.bufferFrame ct.bufferRights ct.ipcBuffer
          ct.rootNode ct.rootGuard ct.rootGuardSize) := by
  obtain ⟨hLen, hSz'⟩ := routedReplyLong_length st replier rf capAddr mi sid badgeWord badged hR
  have hPF : ct.pendingFault = none := TCB.pendingFault_eq_none_of_not_isFault hNoF
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hNF : threadHasPendingFault st c = false := by
    simp only [threadHasPendingFault, hTc, Option.bind_some, hPF, Option.isSome_none]
  obtain ⟨sgi, hD⟩ := replyDispatch_inPlace st replier c server ct ep rid
    (longReplyMessage st replier rf mi.length badgeWord badged) core hSz' hT hIpc hRO hSRes hG keep
  have hA := (ipcBufferReadsAgree_propagatePipChainCrossCore _ server core).trans
    (ipcBufferReadsAgree_storeReplyRendezvousReady st c server rid)
  unfold replyTransferOnCoreChecked
  rw [hNF, endpointReplyCrossCoreDispatchChecked_flow_allowed _ _ _ _ _ _ hFlow keep]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hD]
  simp only []
  have hTgt : receiverCapTarget? st c = capTargetOf st ct := by
    unfold receiverCapTarget? capTargetOf; rw [hTc]
  unfold replyTransferCaps
  rw [replyCapRequest_of_routedReplyLong st replier stcb rf capAddr mi sid g hS hRf hR hRead, hTgt]
  rw [storeReplyRendezvous_eq_hold _ _ _ _ _, propagatePipChainCrossCore_msg _ _ _ _ _ _ _]
  unfold performReplyCapsDeliveredLong replyCapsLongTail
  exact replyHeldCapsLong_eq_delivered st _ c replier rf mi.length badgeWord badged stcb ct _
     hA hLen

end SeLe4n.Kernel
