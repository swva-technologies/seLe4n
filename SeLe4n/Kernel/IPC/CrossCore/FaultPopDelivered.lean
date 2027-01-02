/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReplyPopDelivered
import SeLe4n.Kernel.IPC.CrossCore.FaultAnswerInPlace

/-!
# A fault reply on every reply-stack shape, answered in place

seL4's `handleFaultReply` behind `doReplyTransfer`: the reply leg's writes with
no message, the written pop (`replyPopWritten`), then the fault answer (`performFaultAnswer`).
`faultReplyTransferChecked_popWritten` states the checked transfer wherever the
pop's refusal code reads nothing, on every reply-stack shape and whether the
reply object is present or not; the reply arm routes to
`performFaultReplyPopAnswer` / `performFaultReplyPopAnswer`.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model SeLe4n.Kernel.Concurrency

/-- **A fault reply, answered**: the reply leg with no message
(`storeFaultReplyLeg`), the written pop, then the fault answer. -/
@[noinline] def performFaultReplyPopAnswer (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (core : CoreId) (kind label : Nat)
    (ip sp lr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (n : Nat)
    (keepCurrent : Bool := false) (recv : Bool := false) : SystemState :=
  let S1 := storeFaultReplyLeg st c rid
  performFaultAnswer (bif recv then replyRecvPopWritten S1 rid c (determineTargetCore S1 c)
      else replyPopWritten S1 rid c (determineTargetCore S1 c) keepCurrent core)
    c kind label ip sp lr x0 x1 x2 x3 x4 x5 x6 x7 layout rf n

/-- **The checked fault reply, written**: a reply to a faulted caller blocked
on it, the pop's refusal code reading nothing, commits the fault answer over
`replyDispatchWritten`'s state, for every reply-stack shape. -/
theorem faultReplyDeliverChecked_popWritten (ctx : LabelingContext) (st : SystemState)
    (replier c : SeLe4n.ThreadId) (ct : TCB)
    (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId)
    (mi : MessageInfo) (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (msg : IpcMessage) (grant : Bool) (core : CoreId)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false)
    (hK : replyPopRefusalCode st rid c = 0)
    (hF : ct.faultWords.isFault = true)
    (keep : Bool := false) :
    replyDeliverOnCoreChecked ctx replier c mi (Architecture.regMessageRegs layout rf) msg grant core
        st keep =
      .ok ((), performFaultAnswer (replyDispatchWritten st c rid IpcMessage.empty core keep)
        c ct.faultKind mi.label ct.faultIp ct.faultSp ct.faultLr
        ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5 ct.faultX6 ct.faultX7
        layout rf (min mi.length layout.msgRegs.size)) := by
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hLC := storeLeavesIndexAndTypes_of_getTcb? hTc
  have hPre : replyPopRefusalPre? st rid c = none := by rw [← replyPopRefusalCode_eq, hK]; rfl
  obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp ((SeLe4n.ThreadId.toValid?_isSome_iff c).mpr hCRes)
  obtain ⟨sgi, hD⟩ := endpointReplyCrossCoreDispatch_written st replier c ct ep rid
    IpcMessage.empty core keep cv (by simp [IpcMessage.empty, maxMessageRegisters]) hT hIpc hRO hCRes hLC hcv
    hPre
  obtain ⟨tf, hPF⟩ : ∃ tf, ct.pendingFault = some tf :=
    Option.isSome_iff_exists.mp (by rw [TCB.pendingFault_isSome]; exact hF)
  have hHas : threadHasPendingFault st c = true := by
    simp only [threadHasPendingFault, hTc, Option.bind_some, hPF, Option.isSome_some]
  unfold replyDeliverOnCoreChecked
  rw [hHas]
  simp only [↓reduceIte]
  unfold faultReplyOnCore
  rw [hTc]
  simp only [hPF]
  rw [hD]
  simp only []
  rw [faultReplyApplyOnCore_decode_eq_performFaultAnswer _ c ct tf hPF mi _ layout rf
    (min mi.length layout.msgRegs.size)
    (by simp only [Architecture.regMessageRegs, Array.size_map])
    (fun i _ => wordAt_regMessageRegs layout rf i)]

/-- The checked transfer: the delivery above, then the reply's timeout tail. -/
theorem faultReplyTransferChecked_popWritten (ctx : LabelingContext) (st : SystemState)
    (replier c : SeLe4n.ThreadId) (ct : TCB)
    (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId)
    (mi : MessageInfo) (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (msg : IpcMessage) (grant : Bool) (core : CoreId)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false)
    (hK : replyPopRefusalCode st rid c = 0)
    (hF : ct.faultWords.isFault = true)
    (keep : Bool := false) :
    replyTransferOnCoreChecked ctx replier c mi (Architecture.regMessageRegs layout rf) msg grant core
        st keep =
      .ok ((), replyTimeoutTail ctx core
        (performFaultAnswer (replyDispatchWritten st c rid IpcMessage.empty core keep)
        c ct.faultKind mi.label ct.faultIp ct.faultSp ct.faultLr
        ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5 ct.faultX6 ct.faultX7
        layout rf (min mi.length layout.msgRegs.size))
        c (answersTimeoutFault st c)) := by
  rw [replyTransferOnCoreChecked_eq, faultReplyDeliverChecked_popWritten ctx st replier c ct ep rid mi layout rf msg grant core hT hIpc hRO hCRes hK hF keep]
  rfl

/-- The fault answer over the written dispatch is
`performFaultReplyPopAnswer`. -/
theorem performFaultReplyPopAnswer_eq (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (core : CoreId) (kind label : Nat)
    (ip sp lr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (n : Nat) (keep : Bool) :
    performFaultAnswer (replyDispatchWritten st c rid IpcMessage.empty core keep)
        c kind label ip sp lr x0 x1 x2 x3 x4 x5 x6 x7 layout rf n =
      performFaultReplyPopAnswer st c rid core kind label ip sp lr x0 x1 x2 x3 x4 x5 x6 x7
        layout rf n keep := rfl

end SeLe4n.Kernel
