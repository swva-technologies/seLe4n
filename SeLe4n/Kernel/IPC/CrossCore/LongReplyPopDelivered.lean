-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.ReplyCapsLongDelivered
import SeLe4n.Kernel.IPC.CrossCore.LongFaultAnswerInPlace
import SeLe4n.Kernel.IPC.CrossCore.FaultPopDelivered

/-!
# A long reply on every reply-stack shape, written in place

A reply of more than four words whose caller the reply does not wake in its
slots alone (`replyWakesAnyInPlace`) runs the written pop (`replyPopWritten`)
after the reply leg, as the short reply does: on a donated reply object, to a
caller recording no server, or on a reply object linked to nothing.  A faulted
caller is then answered from the replier's registers and IPC buffer
(`performFaultAnswerLong`, seL4's `handleFaultReply`); any other runs the
capability transfer in place and writes the long frame last
(`replyCapsLongTail`, seL4's `doReplyTransfer`).  Each form is proven the
specification's wherever the pop's refusal code, read on the entry state, reads
nothing.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood SeLe4n.Kernel.Concurrency
open Architecture.RegisterDecode

/-- The written dispatch of a fault reply keeps every buffer read. -/
theorem ipcBufferReadsAgree_replyDispatchWritten_empty (st : SystemState) (c : SeLe4n.ThreadId)
    (server? : Option SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (core : CoreId) (keep : Bool) :
    ipcBufferReadsAgree (replyDispatchWritten st c server? rid IpcMessage.empty core keep) st := by
  unfold replyDispatchWritten
  cases server? with
  | none =>
      exact (ipcBufferReadsAgree_replyPopWritten _ rid c _ keep core).trans
        (ipcBufferReadsAgree_storeFaultReplyLeg st c rid)
  | some s =>
      exact (ipcBufferReadsAgree_propagatePipChainCrossCore _ s core).trans
        ((ipcBufferReadsAgree_replyPopWritten _ rid c _ keep core).trans
          (ipcBufferReadsAgree_storeFaultReplyRendezvous st c s rid))

/-! ## The long fault reply -/

/-- **A long fault reply to a caller whose server is recorded, answered**: the
reply leg with no message, the written pop, the server's priority walk, then
the fault answer from the replier's registers and IPC buffer. -/
@[noinline] def performFaultReplyPopAnswerLong (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (core : CoreId) (kind label : Nat)
    (ip sp lr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) (replier : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (len : Nat) (keepCurrent : Bool := false) (recv : Bool := false) : SystemState :=
  let S1 := storeFaultReplyRendezvous st c server rid
  performFaultAnswerLong (bif recv then replyRecvPopWritten S1 rid c (determineTargetCore S1 c)
      else (PriorityInheritance.propagatePipChainCrossCore
        (replyPopWritten S1 rid c (determineTargetCore S1 c) keepCurrent core) server core).1)
    c kind label ip sp lr x0 x1 x2 x3 x4 x5 x6 x7 replier rf len

/-- **A long fault reply to a caller recording no server, answered**: the reply
leg with no message, the written pop, then the fault answer. -/
@[noinline] def performFaultReplyPopUnheldAnswerLong (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (core : CoreId) (kind label : Nat)
    (ip sp lr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) (replier : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (len : Nat) (keepCurrent : Bool := false) (recv : Bool := false) : SystemState :=
  let S1 := storeFaultReplyLeg st c rid
  performFaultAnswerLong (bif recv then replyRecvPopWritten S1 rid c (determineTargetCore S1 c)
      else replyPopWritten S1 rid c (determineTargetCore S1 c) keepCurrent core)
    c kind label ip sp lr x0 x1 x2 x3 x4 x5 x6 x7 replier rf len

/-- **The checked long fault reply, written**: a reply of `len` words, more
than four, to a faulted caller blocked on it, the pop's refusal code reading
nothing, commits the fault answer over `replyDispatchWritten`'s state, for every
reply-stack shape. -/
theorem faultReplyTransferChecked_popWrittenLong (ctx : LabelingContext) (st : SystemState)
    (replier c : SeLe4n.ThreadId) (server? : Option SeLe4n.ThreadId) (ct : TCB)
    (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId) (len extraCaps label : Nat)
    (rf : SeLe4n.RegisterFile) (msg : IpcMessage) (grant : Bool) (core : CoreId)
    (hLen : 4 ≤ len)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep server?)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false)
    (hSRes : ∀ x, server? = some x → x.isReserved = false)
    (hK : replyPopRefusalCode st rid c = 0)
    (hF : ct.faultWords.isFault = true)
    (keep : Bool := false) :
    replyTransferOnCoreChecked ctx replier c
        { length := len, extraCaps := extraCaps, label := label }
        (Architecture.regMessageRegs SeLe4n.arm64DefaultLayout rf ++
          (overflowRegsFrom st replier 0 (len - 4)).toArray) msg grant core
        st keep =
      .ok ((), performFaultAnswerLong (replyDispatchWritten st c server? rid IpcMessage.empty core keep)
        c ct.faultKind label ct.faultIp ct.faultSp ct.faultLr
        ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5 ct.faultX6 ct.faultX7
        replier rf len) := by
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hLC := storeLeavesIndexAndTypes_of_getTcb? hTc
  have hPre : replyPopRefusalPre? st rid c = none := by rw [← replyPopRefusalCode_eq, hK]; rfl
  obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp ((SeLe4n.ThreadId.toValid?_isSome_iff c).mpr hCRes)
  obtain ⟨sgi, hD⟩ := endpointReplyCrossCoreDispatch_written st replier c server? ct ep rid
    IpcMessage.empty core keep cv (by simp [IpcMessage.empty, maxMessageRegisters]) hT hIpc hRO hCRes hLC hcv
    (fun x hx => (SeLe4n.ThreadId.toValid?_isSome_iff _).mpr (hSRes x hx)) hPre
  obtain ⟨tf, hPF⟩ : ∃ tf, ct.pendingFault = some tf :=
    Option.isSome_iff_exists.mp (by rw [TCB.pendingFault_isSome]; exact hF)
  have hHas : threadHasPendingFault st c = true := by
    simp only [threadHasPendingFault, hTc, Option.bind_some, hPF, Option.isSome_some]
  have hW := (ipcBufferReadsAgree_replyDispatchWritten_empty st c server? rid core keep).words
  unfold replyTransferOnCoreChecked
  rw [hHas]
  simp only [↓reduceIte]
  unfold faultReplyOnCore
  rw [hTc]
  simp only [hPF]
  rw [hD]
  simp only []
  rw [faultReplyApplyOnCore_decode_eq_performFaultAnswerLong _ c ct tf hPF _ _ replier rf len
    (replyWordOr_longSendRegs st _ replier rf len extraCaps label hLen hW)]

/-- The long fault answer over the written dispatch with a server recorded is
`performFaultReplyPopAnswerLong`. -/
theorem performFaultReplyPopAnswerLong_eq (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (core : CoreId) (kind label : Nat)
    (ip sp lr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) (replier : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (len : Nat) (keep : Bool) :
    performFaultAnswerLong (replyDispatchWritten st c (some server) rid IpcMessage.empty core keep)
        c kind label ip sp lr x0 x1 x2 x3 x4 x5 x6 x7 replier rf len =
      performFaultReplyPopAnswerLong st c server rid core kind label ip sp lr x0 x1 x2 x3 x4 x5
        x6 x7 replier rf len keep := rfl

/-- The long fault answer over the written dispatch with no server recorded is
`performFaultReplyPopUnheldAnswerLong`. -/
theorem performFaultReplyPopUnheldAnswerLong_eq (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (core : CoreId) (kind label : Nat)
    (ip sp lr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) (replier : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (len : Nat) (keep : Bool) :
    performFaultAnswerLong (replyDispatchWritten st c none rid IpcMessage.empty core keep)
        c kind label ip sp lr x0 x1 x2 x3 x4 x5 x6 x7 replier rf len =
      performFaultReplyPopUnheldAnswerLong st c rid core kind label ip sp lr x0 x1 x2 x3 x4 x5
        x6 x7 replier rf len keep := rfl

/-! ## The long reply that transfers capabilities -/

/-- **A long reply to a caller whose server is recorded that transfers
capabilities, delivered**: the reply leg with the caller woken holding no
message, the written pop, the server's priority walk, the transfer in place on
no endpoint, then the long frame with the transfer's report.  A count of none
moves nothing, so the same writer answers a reply whose transfer is inert. -/
@[noinline] def performReplyPopCapsDeliveredLong (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (rf : SeLe4n.RegisterFile) (len : Nat) (replier : SeLe4n.ThreadId)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : CoreId)
    (svf : SeLe4n.ObjId) (svr : AccessRightSet) (sb : SeLe4n.VAddr)
    (srn : SeLe4n.ObjId) (srg : UInt64) (srz : UInt8) (count : Nat)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8)
    (keepCurrent : Bool := false) (recv : Bool := false) : SystemState :=
  let S1 := storeReplyRendezvousReady st c server rid
  replyCapsLongTail (replyCapsHeldPop S1 rid c server keepCurrent core recv)
    c replier rf len badgeWord badged svf svr sb srn srg srz count rvf rvr rb rrn rrg rrz

/-- **A long reply to a caller recording no server that transfers
capabilities, delivered**: the reply leg, the written pop, the transfer, then
the long frame. -/
@[noinline] def performReplyPopUnheldCapsDeliveredLong (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (rf : SeLe4n.RegisterFile) (len : Nat) (replier : SeLe4n.ThreadId)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : CoreId)
    (svf : SeLe4n.ObjId) (svr : AccessRightSet) (sb : SeLe4n.VAddr)
    (srn : SeLe4n.ObjId) (srg : UInt64) (srz : UInt8) (count : Nat)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8)
    (keepCurrent : Bool := false) (recv : Bool := false) : SystemState :=
  let S1 := storeReplyLegReady st c rid
  replyCapsLongTail (replyCapsUnheldPop S1 rid c keepCurrent core recv)
    c replier rf len badgeWord badged svf svr sb srn srg srz count rvf rvr rb rrn rrg rrz

/-- **The checked long reply to a caller whose server is recorded, written**:
under the flow gate, a reply of more than four words to an unfaulted caller
blocked on it, the pop's refusal code reading nothing, from a replier whose
frame routes as a long reply or reply-receive with every overflow slot reading,
commits `performReplyPopCapsDeliveredLong`'s state, for every reply-stack shape
and under either grant right. -/
theorem replyTransferChecked_popCapsWrittenLong (ctx : LabelingContext) (st : SystemState)
    (replier c server : SeLe4n.ThreadId) (ct stcb : TCB) (ep : SeLe4n.ObjId)
    (rid : SeLe4n.ReplyId) (mi' : MessageInfo) (regs : Array SeLe4n.RegValue)
    (rf : SeLe4n.RegisterFile) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : CoreId) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) (sid : SyscallId)
    (g : Bool)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep (some server))
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false) (hSRes : server.isReserved = false)
    (hK : replyPopRefusalCode st rid c = 0)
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
      .ok ((), performReplyPopCapsDeliveredLong st c server rid rf mi.length replier badgeWord
        badged core stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
          stcb.rootNode stcb.rootGuard stcb.rootGuardSize
        (if g then routedExtraCaps rf else 0) ct.bufferFrame ct.bufferRights ct.ipcBuffer
          ct.rootNode ct.rootGuard ct.rootGuardSize
        keep) := by
  obtain ⟨hLen, hSz'⟩ := routedReplyLong_length st replier rf capAddr mi sid badgeWord badged hR
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hLC := storeLeavesIndexAndTypes_of_getTcb? hTc
  have hPre : replyPopRefusalPre? st rid c = none := by
    rw [← replyPopRefusalCode_eq, hK]; rfl
  obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp ((SeLe4n.ThreadId.toValid?_isSome_iff c).mpr hCRes)
  obtain ⟨sgi, hD⟩ := endpointReplyCrossCoreDispatch_written st replier c (some server) ct ep rid
    _ core keep cv hSz' hT hIpc hRO hCRes hLC hcv
    (fun x hx => by cases hx; exact (SeLe4n.ThreadId.toValid?_isSome_iff _).mpr hSRes) hPre
  have hPF : ct.pendingFault = none := TCB.pendingFault_eq_none_of_not_isFault hNoF
  have hNF : threadHasPendingFault st c = false := by
    simp only [threadHasPendingFault, hTc, Option.bind_some, hPF, Option.isSome_none]
  have hTgt : receiverCapTarget? st c = capTargetOf st ct := by
    unfold receiverCapTarget? capTargetOf; rw [hTc]
  have hAX := (ipcBufferReadsAgree_propagatePipChainCrossCore _ server core).trans
    ((ipcBufferReadsAgree_replyPopWritten _ rid c
      (determineTargetCore (storeReplyRendezvousReady st c server rid) c) keep core).trans
      (ipcBufferReadsAgree_storeReplyRendezvousReady st c server rid))
  unfold replyTransferOnCoreChecked
  rw [hNF, endpointReplyCrossCoreDispatchChecked_flow_allowed _ _ _ _ _ _ hFlow keep]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hD]
  simp only []
  unfold replyDispatchWritten
  simp only [SystemState.unlinkReplyWaiterOpt]
  rw [show (storeReplyLeg st c rid (longReplyMessage st replier rf mi.length badgeWord badged)).unlinkReplyWaiter c server = storeReplyRendezvous st c server rid (longReplyMessage st replier rf mi.length badgeWord badged) from rfl,
    storeReplyRendezvous_eq_hold _ _ _ _ _]
  rw [determineTargetCore_msg c id _ id, replyPopWritten_msg c id _ id,
    propagatePipChainCrossCore_msg _ _ _ _ _ _ _]
  unfold replyTransferCaps
  rw [replyCapRequest_of_routedReplyLong st replier stcb rf capAddr mi sid g hS hRf hR hRead, hTgt]
  unfold performReplyPopCapsDeliveredLong replyCapsHeldPop replyCapsLongTail
  exact replyHeldCapsLong_eq_delivered st _ c replier rf mi.length badgeWord badged stcb ct _
    hAX hLen

/-- **The checked long reply to a caller recording no server, written**: as
`replyTransferChecked_popCapsWrittenLong`, committing
`performReplyPopUnheldCapsDeliveredLong`'s state. -/
theorem replyTransferChecked_popUnheldCapsWrittenLong (ctx : LabelingContext) (st : SystemState)
    (replier c : SeLe4n.ThreadId) (ct stcb : TCB) (ep : SeLe4n.ObjId)
    (rid : SeLe4n.ReplyId) (mi' : MessageInfo) (regs : Array SeLe4n.RegValue)
    (rf : SeLe4n.RegisterFile) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : CoreId) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) (sid : SyscallId)
    (g : Bool)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep none)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false)
    (hK : replyPopRefusalCode st rid c = 0)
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
      .ok ((), performReplyPopUnheldCapsDeliveredLong st c rid rf mi.length replier badgeWord
        badged core stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
          stcb.rootNode stcb.rootGuard stcb.rootGuardSize
        (if g then routedExtraCaps rf else 0) ct.bufferFrame ct.bufferRights ct.ipcBuffer
          ct.rootNode ct.rootGuard ct.rootGuardSize
        keep) := by
  obtain ⟨hLen, hSz'⟩ := routedReplyLong_length st replier rf capAddr mi sid badgeWord badged hR
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hLC := storeLeavesIndexAndTypes_of_getTcb? hTc
  have hPre : replyPopRefusalPre? st rid c = none := by
    rw [← replyPopRefusalCode_eq, hK]; rfl
  obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp ((SeLe4n.ThreadId.toValid?_isSome_iff c).mpr hCRes)
  obtain ⟨sgi, hD⟩ := endpointReplyCrossCoreDispatch_written st replier c none ct ep rid
    _ core keep cv hSz' hT hIpc hRO hCRes hLC hcv (fun x hx => by cases hx) hPre
  have hPF : ct.pendingFault = none := TCB.pendingFault_eq_none_of_not_isFault hNoF
  have hNF : threadHasPendingFault st c = false := by
    simp only [threadHasPendingFault, hTc, Option.bind_some, hPF, Option.isSome_none]
  have hTgt : receiverCapTarget? st c = capTargetOf st ct := by
    unfold receiverCapTarget? capTargetOf; rw [hTc]
  have hAX := (ipcBufferReadsAgree_replyPopWritten _ rid c
      (determineTargetCore (storeReplyLegReady st c rid) c) keep core).trans
      (ipcBufferReadsAgree_storeReplyLegReady st c rid)
  unfold replyTransferOnCoreChecked
  rw [hNF, endpointReplyCrossCoreDispatchChecked_flow_allowed _ _ _ _ _ _ hFlow keep]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hD]
  simp only []
  unfold replyDispatchWritten
  simp only [SystemState.unlinkReplyWaiterOpt]
  rw [storeReplyLeg_eq_hold _ _ _ _]
  rw [determineTargetCore_msg c id _ id, replyPopWritten_msg c id _ id]
  unfold replyTransferCaps
  rw [replyCapRequest_of_routedReplyLong st replier stcb rf capAddr mi sid g hS hRf hR hRead, hTgt]
  unfold performReplyPopUnheldCapsDeliveredLong replyCapsUnheldPop replyCapsLongTail
  exact replyHeldCapsLong_eq_delivered st _ c replier rf mi.length badgeWord badged stcb ct _
    hAX hLen

end SeLe4n.Kernel
