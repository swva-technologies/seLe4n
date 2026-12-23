-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.RefusalCarryingDispatch
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyInPlace
import SeLe4n.Kernel.IPC.CrossCore.DeliveredInPlace
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallDonatingInPlace
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyDonatedInPlace
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyHeldInPlace
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyUnheldInPlace
import SeLe4n.Kernel.IPC.CrossCore.EndpointReceiveInPlace
import SeLe4n.Kernel.IPC.CrossCore.FaultReceiveInPlace
import SeLe4n.Kernel.IPC.CrossCore.InertCapTransferInPlace
import SeLe4n.Kernel.IPC.CrossCore.LongSendInPlace
import SeLe4n.Kernel.IPC.CrossCore.LongReplyInPlace
import SeLe4n.Kernel.IPC.CrossCore.FaultAnswerInPlace
import SeLe4n.Kernel.IPC.CrossCore.CapTransferDelivered
import SeLe4n.Kernel.IPC.CrossCore.CallCapsDelivered
import SeLe4n.Kernel.IPC.CrossCore.ReplyCapsDelivered
import SeLe4n.Kernel.IPC.CrossCore.LongCapsDelivered
import SeLe4n.Kernel.IPC.CrossCore.ReplyCapsLongDelivered
import SeLe4n.Kernel.IPC.CrossCore.LongFaultAnswerInPlace
import SeLe4n.Kernel.IPC.CrossCore.ReceiveCallDonatingInPlace
import SeLe4n.Kernel.IPC.CrossCore.ReplyLegFrame
import SeLe4n.Kernel.IPC.CrossCore.ReceiveReturnRefusal
import SeLe4n.Kernel.IPC.CrossCore.ReceiveCleanupWritten
import SeLe4n.Kernel.IPC.CrossCore.ReceivePostCommute
import SeLe4n.Kernel.IPC.CrossCore.ReplyRecvLegRefusal
import SeLe4n.Kernel.IPC.CrossCore.SendWritten
import SeLe4n.Kernel.IPC.CrossCore.CallWritten
import SeLe4n.Kernel.IPC.CrossCore.CallCapsWritten
import SeLe4n.Kernel.IPC.CrossCore.ReplyPopRefusalCode
import SeLe4n.Kernel.IPC.CrossCore.ReplyPopDelivered
import SeLe4n.Kernel.IPC.CrossCore.FaultPopDelivered
import SeLe4n.Kernel.IPC.CrossCore.LongReplyPopDelivered

/-!
# The endpoint syscalls, refusing in the state they were refused in

WS-ZA ZA4.7.  `RefusalCarryingDispatch` gives the signal, the wait and the yield
dispatches that refuse in the state they were handed; this module gives the
endpoint syscalls theirs, each proven equal to `RefusalCarrying.ofKernel` of
the specification's dispatch.  A send with no capabilities to transfer checks
everything before its first write (`endpointSendCrossCoreDispatchChecked_error_state`),
so the state goes to the send and nothing keeps it for a refusal.  A receive
that names no reply object and blocks makes its writes in place, after every
check (`receiveBlock_inPlace_eq`), so it too holds no pre-state.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open Architecture.RegisterDecode
open Architecture.SyscallArgDecode

/-- WS-ZA ZA4.7: **a frame that routes as a capability-free send or call**, read
for the sender `tid` whose saved registers `rf` are: whatever endpoint it
names, it asks to transfer no capability, and a present sender's message is the
inline words of `rf` (`sendFrame_of_routed`). -/
theorem routedSenderFrame (st : SystemState) (tid : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .send capAddr mi ∨
      registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .call capAddr mi) :
    (∀ endpointId badge grant grantReply, sendCapRequest st endpointId tid (.frame badge grant grantReply) = none) ∧
      ∀ badge grant grantReply, (st.getTcb? tid).isSome = true →
        sendPayloadMessage st tid (.frame badge grant grantReply) =
          { registers := Architecture.regMessageBody SeLe4n.arm64DefaultLayout rf mi.length,
            badge := badge } := by
  cases hT : st.getTcb? tid with
  | none =>
    refine ⟨fun endpointId _ _ _ => ?_, fun _ _ _ h => by cases h⟩
    unfold sendCapRequest
    split
    · rfl
    · rw [hT]
  | some tcb =>
    have hRf := hFrame tcb hT
    subst hRf
    exact ⟨fun endpointId badge grant grantReply =>
        (sendFrame_of_routed st tid tcb hT capAddr mi hR endpointId badge grant grantReply).2,
      fun badge grant grantReply _ => (sendFrame_of_routed st tid tcb hT capAddr mi hR tid.toObjId badge
        grant grantReply).1⟩

/-- **The message a routed capability-carrying frame of at most four words
sends**: its inline words, as a capability-free send's
(`decodeSyscallArgsFromState_of_routedTransferring`). -/
theorem routedTransferringMessage (st : SystemState) (tid : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) (sid : SyscallId)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .transferring sid capAddr mi)
    (hLen : mi.length ≤ 4) :
    ∀ badge grant grantReply, (st.getTcb? tid).isSome = true →
      sendPayloadMessage st tid (.frame badge grant grantReply) =
        { registers := Architecture.regMessageBody SeLe4n.arm64DefaultLayout rf mi.length,
          badge := badge } := by
  intro badge grant grantReply hS
  obtain ⟨tcb, hT⟩ := Option.isSome_iff_exists.mp hS
  have hRf := hFrame tcb hT
  subst hRf
  obtain ⟨-, -, -, hShort, -⟩ :=
    Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedTransferring st tid _ _ 32
      sid capAddr mi hR
  have hDec : blockedSenderDecode st tid tcb = _ := hShort hLen
  simp only [sendPayloadMessage, senderFrameDecode, hT, hDec, senderFrameMessage]
  rfl

/-- **A capability-carrying send's or call's frame, as its arm reads it**: a
routed `.transferring` frame whose overflow slots all read when it has more
than four words, or one with an overflow slot that does not read, clamped to
its four inline words as seL4's `handleInvocation` clamps a message with no IPC
buffer (`clampedFrameDecode`). -/
def TransferringFrameRouted (st : SystemState) (tid : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) (sid : SyscallId) :
    Prop :=
  (registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .transferring sid capAddr mi ∧
    (4 < mi.length → ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w)) ∨
  ∃ mi0, registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .transferring sid capAddr mi0 ∧
    mi = { mi0 with length := 4 } ∧
    ∃ j e, j < mi0.length - 4 ∧ Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .error e

/-- A frame of more than four words is not clamped. -/
theorem TransferringFrameRouted.long {st : SystemState} {tid : SeLe4n.ThreadId}
    {rf : SeLe4n.RegisterFile} {capAddr : SeLe4n.CPtr} {mi : MessageInfo} {sid : SyscallId}
    (hTr : TransferringFrameRouted st tid rf capAddr mi sid) (hGt : 4 < mi.length) :
    registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .transferring sid capAddr mi ∧
      (4 < mi.length → ∀ j, j < mi.length - 4 →
        ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w) := by
  rcases hTr with h | ⟨mi0, -, rfl, -⟩
  · exact h
  · exact absurd hGt (Nat.lt_irrefl 4)

/-- The decode of a clamped capability-carrying frame. -/
theorem TransferringFrameRouted.clampedDecode {st : SystemState} {tid : SeLe4n.ThreadId}
    {rf : SeLe4n.RegisterFile} {capAddr : SeLe4n.CPtr} {mi0 : MessageInfo} {sid : SyscallId}
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .transferring sid capAddr mi0)
    (hUn : ∃ j e, j < mi0.length - 4 ∧
      Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .error e) :
    decodeSyscallArgsFromState (blockedSenderCode SeLe4n.arm64DefaultLayout rf) st tid SeLe4n.arm64DefaultLayout rf 32 =
      .ok (clampedFrameDecode sid rf capAddr mi0) := by
  obtain ⟨j, e, hj, h0⟩ := hUn
  exact decodeSyscallArgsFromState_of_routedReplyLong_clamped st tid rf capAddr mi0 sid
    (.inr (.inr ⟨hR, by omega⟩)) j hj e h0

/-- The message a routed capability-carrying frame of at most four words sends,
clamped or not: its inline words. -/
theorem TransferringFrameRouted.message {st : SystemState} {tid : SeLe4n.ThreadId}
    {rf : SeLe4n.RegisterFile} {capAddr : SeLe4n.CPtr} {mi : MessageInfo} {sid : SyscallId}
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hTr : TransferringFrameRouted st tid rf capAddr mi sid) (hLen : mi.length ≤ 4) :
    ∀ badge grant grantReply, (st.getTcb? tid).isSome = true →
      sendPayloadMessage st tid (.frame badge grant grantReply) =
        { registers := Architecture.regMessageBody SeLe4n.arm64DefaultLayout rf mi.length,
          badge := badge } := by
  rcases hTr with ⟨hR, -⟩ | ⟨mi0, hR, rfl, hUn⟩
  · exact routedTransferringMessage st tid rf capAddr mi sid hFrame hR hLen
  · intro badge grant grantReply hS
    obtain ⟨tcb, hT⟩ := Option.isSome_iff_exists.mp hS
    have hRf := hFrame tcb hT
    subst hRf
    simp only [sendPayloadMessage, senderFrameDecode, hT, blockedSenderDecode,
      TransferringFrameRouted.clampedDecode hR hUn, senderFrameMessage, clampedFrameDecode]
    rfl

/-- The request a routed capability-carrying frame of at most four words makes,
clamped or not (`sendCapRequest_routed`). -/
theorem TransferringFrameRouted.sendCapRequest {st : SystemState} {epId : SeLe4n.ObjId}
    {tid r : SeLe4n.ThreadId} {stcb : TCB} {rf : SeLe4n.RegisterFile} {capAddr : SeLe4n.CPtr}
    {mi : MessageInfo} {sid : SyscallId} (b : Option SeLe4n.Badge) (g gr : Bool)
    (hRecv : (st.getEndpoint? epId).bind (·.receiveQ.head) = some r)
    (hS : st.getTcb? tid = some stcb) (hRf : stcb.registerContext = rf)
    (hTr : TransferringFrameRouted st tid rf capAddr mi sid) (hLen : mi.length ≤ 4) :
    sendCapRequest st epId tid (.frame b g gr) =
      frameCapRequestOf st stcb (if g then routedExtraCaps rf else 0) := by
  rcases hTr with ⟨hR, -⟩ | ⟨mi0, hR, -, hUn⟩
  · exact sendCapRequest_routed st epId tid r stcb rf capAddr mi sid b g gr hRecv hS hRf hR hLen
  · unfold SeLe4n.Kernel.sendCapRequest
    rw [hRecv]
    simp only [hS]
    unfold sendPayloadCapRequest senderFrameCapRequest
    cases g
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, frameCapRequestOf_zero]
    · subst hRf
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, blockedSenderDecode,
        TransferringFrameRouted.clampedDecode hR hUn, routedExtraCaps_eq hR, clampedFrameDecode]
      rfl

/-- The checked send arm (`dispatchWithCapChecked`'s `.send` case) through the
specification's send, refusing in the state it was handed
(`endpointSendCheckedArmGeneralR_eq`).  As the specification's, it is handed
only the capability's badge and grant right: the words are read from the
sender's frame. -/
noncomputable def endpointSendCheckedArmGeneralR (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (cap : Capability) : RefusalCarrying Unit :=
  fun st =>
    match cap.target with
    | .object epId =>
        if sendDropsMessage ctx (Syscall.wordSendBlocks (callerSyscallWord st tid)) st tid epId then
          .ok ((), st)
        else
        let woken? := (st.getEndpoint? epId).bind (·.receiveQ.head)
        match endpointSendCrossCoreDispatchChecked ctx epId tid
            (.frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply))
            executingCore st with
        | (st', .ok (summary, _)) =>
            .ok ((), Architecture.stageWokenDelivery (clearWokenReceiverStashPure woken? st')
              woken? summary.capInfo)
        | (st', .error e) => .error (e, st')
    | _ => .error (.invalidCapability 0, st)

/-- The general send arm is the specification's for a sender whose frame asks
to transfer no capability: a refusal then precedes every write
(`endpointSendCrossCoreDispatchChecked_error_state`). -/
theorem endpointSendCheckedArmGeneralR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (st : SystemState)
    (hSend : decoded.syscallId = .send)
    (hReq : ∀ endpointId badge grant grantReply,
      sendCapRequest st endpointId tid (.frame badge grant grantReply) = none) :
    endpointSendCheckedArmGeneralR ctx tid executingCore cap st =
      RefusalCarrying.ofKernel (dispatchWithCapChecked ctx decoded tid executingCore gate cap)
        st := by
  simp only [endpointSendCheckedArmGeneralR, RefusalCarrying.ofKernel, dispatchWithCapChecked,
    dispatchCapabilityOnly, hSend]
  cases cap.target with
  | object epId =>
    simp only
    by_cases hD : sendDropsMessage ctx (Syscall.wordSendBlocks (callerSyscallWord st tid)) st tid
        epId = true
    · simp only [hD, ↓reduceIte]
    simp only [Bool.not_eq_true] at hD
    simp only [hD, Bool.false_eq_true, ↓reduceIte]
    rcases hRun : endpointSendCrossCoreDispatchChecked ctx epId tid
        (.frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply)) executingCore st with
      ⟨st', _ | ⟨summary, sgi⟩⟩
    · have hst := endpointSendCrossCoreDispatchChecked_error_state ctx epId tid _
        executingCore st _ (hReq _ _ _ _) (by rw [hRun])
      rw [hRun] at hst
      simp only at hst
      rw [hst]
    · simp only [clearWokenReceiverStash_eq_pure]
  | _ => rfl

/-- **A checked send to a waiting receiver, in place up to its transfer**: the
in-place rendezvous and the receiver's wake, then the specification's transfer
of the sender's request to the receiver's side, both read before the
rendezvous. -/
theorem sendDispatchChecked_inPlace_transfer (ctx : LabelingContext) (st : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (sender r : SeLe4n.ThreadId) (rt : TCB)
    (payload : SendPayload) (msg : IpcMessage) (executingCore : Concurrency.CoreId)
    (hM : sendPayloadMessage st sender payload = msg)
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = some r)
    (hT : st.getTcb? r = some rt) (hS : (st.getTcb? sender).isSome = true)
    (hW : sendWakesInPlace st endpointId r rt.queueNext = true)
    (hFlow : endpointFlowGate ctx endpointId (ctx.threadLabelOf sender)
      (ctx.endpointLabelOf endpointId) = true) :
    endpointSendCrossCoreDispatchChecked ctx endpointId sender payload executingCore st =
      match receiveTransferCaps (sendCapRequest st endpointId sender payload) (some endpointId)
          (receiverCapTarget? st r)
          (wakeThread (storeSendRendezvous st endpointId r rt.queueNext msg) r executingCore).1 with
      | .ok (s, st'') =>
        (st'', .ok (s, (wakeThread (storeSendRendezvous st endpointId r rt.queueNext msg) r
          executingCore).2))
      | .error e =>
        ((wakeThread (storeSendRendezvous st endpointId r rt.queueNext msg) r executingCore).1,
          .error e) := by
  obtain ⟨sTcb, hSTcb⟩ := Option.isSome_iff_exists.mp hS
  unfold endpointSendCrossCoreDispatchChecked
  rw [if_pos hFlow]
  unfold endpointSendDualWithCapsOnCore
  rw [endpointSendDualOnCore_eq_impl]
  unfold endpointSendDualOnCoreImpl
  simp only [sendWakesInPlaceCode_eq, storeSendRendezvousCode_eq, TCB.ofLinkCode_queueNextCode,
    hE, hH, hSTcb, hT, hW, hM, ↓reduceIte, Option.bind_some]
  cases sendCapRequest st endpointId sender payload with
  | none => rfl
  | some _ =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    split <;> next h => rw [h]

/-- **What a sender blocked by a routed capability-carrying send of at most
four words sends**: the inline words of its saved registers, under its badge
(`decodeSyscallArgsFromState_of_routedTransferring`). -/
theorem blockedSender_of_routedTransferring (st : SystemState) (s : SeLe4n.ThreadId) (sTcb : TCB)
    (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    {sid : SyscallId}
    (h : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext)
      SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
      .transferring sid capAddr mi)
    (hLen : mi.length ≤ 4) (hF : sTcb.ipcFaultSend = false) :
    blockedSenderMessage st s sTcb =
      { registers := Architecture.regMessageBody SeLe4n.arm64DefaultLayout
          sTcb.registerContext mi.length,
        badge := sTcb.ipcBadgeView } := by
  obtain ⟨-, -, -, hShort, -⟩ :=
    Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedTransferring st s _ _ 32
      sid capAddr mi h
  unfold blockedSenderMessage blockedSenderMessageOf blockedSenderDecode
  rw [hShort hLen]
  simp only [hF, Bool.false_eq_true, ↓reduceIte, senderFrameMessage]
  rfl


/-- **What a blocked sender of a capability-carrying frame within the inline
words sends**: the request its frame makes for the count its message-info word
names under its grant right (`frameCapRequestOf`), and, on the state its pop
leaves, the first `len` inline words of its saved registers under its badge. -/
def BlockedSenderCaps (st : SystemState) (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId)
    (sTcb : TCB) (len : Nat) : Prop :=
  blockedSenderCapRequest st s sTcb =
      frameCapRequestOf st sTcb
        (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) ∧
    blockedSenderMessage (storePopHead st endpointId false s sTcb.queueNext) s sTcb =
      { registers := Architecture.regMessageBody SeLe4n.arm64DefaultLayout
          sTcb.registerContext len,
        badge := sTcb.ipcBadgeView }

/-- A frame that routes as a capability-carrying send or call of at most four
words sends its request and its inline words. -/
theorem BlockedSenderCaps.of_routed {st : SystemState} {endpointId : SeLe4n.ObjId}
    {s : SeLe4n.ThreadId} {sTcb : TCB} {sid : SyscallId} {capAddr : SeLe4n.CPtr}
    {mi : MessageInfo}
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext)
      SeLe4n.arm64DefaultLayout sTcb.registerContext 32 = .transferring sid capAddr mi)
    (hLen : mi.length ≤ 4) (hF : sTcb.ipcFaultSend = false) :
    BlockedSenderCaps st endpointId s sTcb mi.length := by
  refine ⟨?_, blockedSender_of_routedTransferring _ s sTcb capAddr mi hR hLen hF⟩
  simp only [blockedSenderCapRequest, hF, Bool.false_eq_true, ↓reduceIte]
  exact senderFrameCapRequest_routed st s sTcb _ capAddr mi sid _ rfl hR hLen

/-- **A capability-carrying frame of more than four words whose first overflow
slot does not read decodes clamped** to its four inline words
(`clampedFrameDecode`, seL4's `handleInvocation` with no IPC buffer), keeping
the capability count its message-info word names. -/
theorem blockedSenderDecode_routedTransferring_clamped (Y : SystemState) (s : SeLe4n.ThreadId)
    (sTcb : TCB) {sid : SyscallId} {capAddr : SeLe4n.CPtr} {mi : MessageInfo}
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext)
      SeLe4n.arm64DefaultLayout sTcb.registerContext 32 = .transferring sid capAddr mi)
    (hGt : 4 < mi.length) {e : Architecture.IpcBufferRead.IpcBufferReadError}
    (h0 : Architecture.IpcBufferRead.ipcBufferReadMr Y s 0 = .error e) :
    blockedSenderDecode Y s sTcb = .ok (clampedFrameDecode sid sTcb.registerContext capAddr mi) := by
  obtain ⟨hSid, -, -, -, hLong⟩ :=
    Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedTransferring Y s _ _ 32
      sid capAddr mi hR
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  have hRd : syscallReadsOverflow sid = true := by rcases hSid with rfl | rfl <;> rfl
  unfold blockedSenderDecode
  rw [hLong (by rw [hSz]; exact hGt)]
  rw [mergeOverflowWords_clamped Y s _ _ capAddr mi hRd
    ⟨_, by rw [List.range_eq_range']
           exact mapM_readOverflowWord_error Y s (mi.length - 4) 0
             ⟨0, e, Nat.zero_le _, by omega, h0⟩⟩]

/-- A capability-carrying frame of more than four words whose first overflow
slot does not read sends its request and its four inline words. -/
theorem BlockedSenderCaps.of_clamped {st : SystemState} {endpointId : SeLe4n.ObjId}
    {s : SeLe4n.ThreadId} {sTcb : TCB} {sid : SyscallId} {capAddr : SeLe4n.CPtr}
    {mi : MessageInfo}
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext)
      SeLe4n.arm64DefaultLayout sTcb.registerContext 32 = .transferring sid capAddr mi)
    (hGt : 4 < mi.length) (hF : sTcb.ipcFaultSend = false)
    (hUn : overflowWordsRead st s = false) :
    BlockedSenderCaps st endpointId s sTcb 4 := by
  obtain ⟨e, h0⟩ : ∃ e, Architecture.IpcBufferRead.ipcBufferReadMr st s 0 = .error e := by
    unfold overflowWordsRead at hUn
    rw [Architecture.IpcBufferRead.ipcBufferReadMrK_eq] at hUn
    cases h : Architecture.IpcBufferRead.ipcBufferReadMr st s 0 with
    | error e => exact ⟨e, rfl⟩
    | ok w => rw [h] at hUn; cases hUn
  have hP : Architecture.IpcBufferRead.ipcBufferReadMr
      (storePopHead st endpointId false s sTcb.queueNext) s 0 = .error e := by
    rw [(ipcBufferReadsAgree_storePopHead st endpointId false s sTcb.queueNext).ipcBufferReadMr]
    exact h0
  refine ⟨?_, ?_⟩
  · unfold blockedSenderCapRequest senderFrameCapRequest
    rw [blockedSenderDecode_routedTransferring_clamped st s sTcb hR hGt h0]
    cases sTcb.ipcCanGrant
    · simp only [hF, Bool.false_eq_true, ↓reduceIte, Bool.not_false, frameCapRequestOf_zero]
    · simp only [hF, Bool.false_eq_true, ↓reduceIte, Bool.not_true, routedExtraCaps_eq hR]
      rfl
  · unfold blockedSenderMessage blockedSenderMessageOf
    rw [blockedSenderDecode_routedTransferring_clamped _ s sTcb hR hGt hP]
    simp only [hF, Bool.false_eq_true, ↓reduceIte, senderFrameMessage, clampedFrameDecode]
    rfl

/-- A capability-carrying frame within the inline words, or one whose first
overflow slot does not read, sends its request and its first `min len 4`
inline words (`BlockedSenderCaps.of_routed`, `BlockedSenderCaps.of_clamped`). -/
theorem BlockedSenderCaps.of_short {st : SystemState} {endpointId : SeLe4n.ObjId}
    {s : SeLe4n.ThreadId} {sTcb : TCB} {sid : SyscallId} {capAddr : SeLe4n.CPtr}
    {mi : MessageInfo}
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext)
      SeLe4n.arm64DefaultLayout sTcb.registerContext 32 = .transferring sid capAddr mi)
    (hF : sTcb.ipcFaultSend = false)
    (hC : (decide (mi.length ≤ 4) || !overflowWordsRead st s) = true) :
    BlockedSenderCaps st endpointId s sTcb (min mi.length 4) := by
  by_cases hLen : mi.length ≤ 4
  · rw [Nat.min_eq_left hLen]
    exact BlockedSenderCaps.of_routed hR hLen hF
  · have hUn : overflowWordsRead st s = false := by
      simpa [hLen] using hC
    rw [Nat.min_eq_right (by omega)]
    exact BlockedSenderCaps.of_clamped hR (by omega) hF hUn

/-- A frame past the short take is long and its overflow slots read. -/
theorem longCapsFrame_of_not {st : SystemState} {s : SeLe4n.ThreadId} {len : Nat}
    (hC : ¬(decide (len ≤ 4) || !overflowWordsRead st s) = true) :
    4 < len ∧ overflowWordsRead st s = true := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hC
  refine ⟨by omega, ?_⟩
  simpa using hC.2
/-- **The take of a blocked capability-carrying send whose transfer transfers
nothing, in place**: as `receiveTake_delivered_of_message_ok` (asking only that
the sender is no caller and that the specification's receive succeeded), the
receiver taking none of the
capabilities the sender asks to transfer (`capTransferInert`), so the WithCaps
receive, run after the take, which writes no CNode, transfers none and writes
nothing (`receiveTransferCaps_of_inert`). -/
theorem receiveTakeCaps_delivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (receiver : SeLe4n.ThreadId) (replyId : Option SeLe4n.ReplyId)
    (core : Concurrency.CoreId) (s : SeLe4n.ThreadId) (sTcb : TCB)
    (len : Nat)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendQ.head = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    {S0 : SystemState} {d0 : SeLe4n.ThreadId}
    {sgi0 : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hNC : senderNotCaller sTcb = true)
    (hD : endpointReceiveDualOnCore endpointId receiver replyId core st = (S0, .ok (d0, sgi0)))
    (hS : BlockedSenderCaps st endpointId s sTcb len)
    (hInert : capTransferInert st endpointId (receiverCapTarget? st receiver)
      (receiveCapRequest st endpointId) = true) :
    let P := storePopHead st endpointId false s sTcb.queueNext
    let W := wakeThread (P.updateTcb s receiverReady) s core
    let S4 := W.1.updateTcb receiver (callReceiverTcb (blockedSenderMessage P s sTcb))
    let f := Architecture.regMessageFrame SeLe4n.arm64DefaultLayout sTcb.registerContext
      len sTcb.ipcBadgeView
    (∃ summary : CapTransferSummary, summary.capInfo = 0 ∧
      endpointReceiveDualWithCapsOnCore endpointId receiver replyId
        core st = (S4, .ok (s, summary, W.2))) ∧
      rendezvousDequeuedCall S4 s = false ∧
      Architecture.stageDeliveredMessage S4
          receiver 0 =
        performReceiveDelivered st endpointId s sTcb.queueNextCode receiver core
          f.x0 f.x1 f.x2 f.x3 f.x4 f.x5 := by
  intro P W S4 f
  obtain ⟨hTake, -, h3⟩ := receiveTake_delivered_of_message_ok st S0 endpointId ep receiver
    replyId core s d0 sTcb len sgi0 hE hH hT hNC hD
    hS.2
  obtain ⟨-, hDQ, -⟩ := receiveTake_ok_take st S0 endpointId ep receiver replyId core s d0
    sTcb sgi0 hE hH hT hNC hD
  refine ⟨?_, hDQ, h3⟩
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE,
      Option.bind_some, hH]
  have hTr := receiveTransferCaps_of_inert hInert
    (getCNode?_receiveTake st endpointId receiver s sTcb.queueNext
      (blockedSenderMessage (storePopHead st endpointId false s sTcb.queueNext) s sTcb) core)
  refine ⟨{ results := #[] }, rfl, ?_⟩
  unfold endpointReceiveDualWithCapsOnCore
  rw [hTake]
  simp only [hSnd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hTr]
  rfl

/-- A thread kept up to its link words reads the same rendezvous guard: a
state that keeps a non-caller's thread dequeues no caller there. -/
theorem rendezvousDequeuedCall_of_keepsBindings {B S : SystemState} (h : KeepsBindings B S)
    (t : SeLe4n.ThreadId) (hB : rendezvousDequeuedCall B t = false) :
    rendezvousDequeuedCall S t = false := by
  unfold rendezvousDequeuedCall lookupTcb at *
  cases hRes : t.isReserved
  · simp only [hRes, Bool.false_eq_true, ↓reduceIte] at hB ⊢
    cases hS : S.getTcb? t with
    | none => rfl
    | some t' =>
      obtain ⟨t0, h0, e0⟩ := h t t' ((SystemState.getTcb?_eq_some_iff _ _ _).mp hS)
      rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr h0] at hB
      have hI : t'.ipcState = t0.ipcState := by
        have h' := congrArg TCB.ipcState (show t'.withoutLinks = t0.withoutLinks from e0)
        exact h'
      simp only [hI]
      exact hB
  · simp

/-- **The take of a blocked capability-carrying send that transfers, delivered**:
where the specification's receive succeeded on a sender that is no caller
(`receiveTake_ok_take`), the WithCaps receive takes the sender in place and runs the specification's
transfer on the state the take left, the rendezvous hands off no donation, and
staging the receiver's message with the transfer's report writes `performTakeCapsDelivered`'s state. -/
theorem receiveTakeCapsTransfer_delivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (receiver : SeLe4n.ThreadId) (replyId : Option SeLe4n.ReplyId)
    (core : Concurrency.CoreId) (s : SeLe4n.ThreadId) (sTcb rt : TCB)
    (len : Nat)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendQ.head = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hRT : st.getTcb? receiver = some rt)
    {S0 : SystemState} {d0 : SeLe4n.ThreadId}
    {sgi0 : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hNC : senderNotCaller sTcb = true)
    (hD : endpointReceiveDualOnCore endpointId receiver replyId core st = (S0, .ok (d0, sgi0)))
    (hS : BlockedSenderCaps st endpointId s sTcb len) :
    let P := storePopHead st endpointId false s sTcb.queueNext
    let W := wakeThread (P.updateTcb s receiverReady) s core
    ∃ (summary : CapTransferSummary) (st'' : SystemState),
      endpointReceiveDualWithCapsOnCore endpointId receiver replyId core st =
        (st'', .ok (s, summary, W.2)) ∧
      rendezvousDequeuedCall st'' s = false ∧
      Architecture.stageDeliveredMessage st''
          receiver summary.capInfo =
        performTakeCapsDelivered st endpointId s sTcb.queueNextCode receiver core
          SeLe4n.arm64DefaultLayout len
          (Architecture.badgeWordIf (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 0)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 1)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 2)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 3)
          sTcb.bufferFrame sTcb.bufferRights sTcb.ipcBuffer
          sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
          rt.bufferFrame rt.bufferRights rt.ipcBuffer
          rt.rootNode rt.rootGuard rt.rootGuardSize := by
  intro P W
  obtain ⟨-, hDQ, -⟩ := receiveTake_ok_take st S0 endpointId ep receiver replyId core s d0
    sTcb sgi0 hE hH hT hNC hD
  let S4 := W.1.updateTcb receiver (callReceiverTcb (blockedSenderMessage P s sTcb))
  obtain ⟨hTake, h2, -⟩ := receiveTake_delivered_of_message_ok st S0 endpointId ep receiver
    replyId core s d0 sTcb len sgi0 hE hH hT hNC hD
    hS.2
  have hMsg := hS.2
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE,
      Option.bind_some, hH]
  have hS4 : S4 = (W.1.updateTcb receiver receiverReady).mapTcbInPlace receiver
      (holdMessage (blockedSenderMessage P s sTcb)) := by
    show W.1.updateTcb receiver _ = _
    rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
      SystemState.updateTcb_eq_mapTcbInPlace _ _ _, SystemState.mapTcbInPlace_mapTcbInPlace,
      holdMessage_receiverReady]
  have hReq : receiveCapRequest st endpointId =
      frameCapRequestOf st sTcb
        (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) := by
    simp only [receiveCapRequest, hSnd, (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT]
    exact hS.1
  have hA := ipcBufferReadsAgree_takeReady st endpointId s sTcb.queueNext receiver core
  obtain ⟨summary, Y1, hTY⟩ := receiveTransferCaps_ok
    (frameCapRequestOf st sTcb (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0))
    (some endpointId) (capTargetOf st rt) (W.1.updateTcb receiver receiverReady)
  have hTr : receiveTransferCaps (receiveCapRequest st endpointId) (some endpointId)
      (receiverCapTarget? st receiver) S4 =
        .ok (summary, Y1.mapTcbInPlace receiver (holdMessage (blockedSenderMessage P s sTcb))) := by
    rw [hReq, receiverCapTarget?_eq_capTargetOf hRT, hS4,
      receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) receiver _ _ _ _, hTY]
    rfl
  refine ⟨summary, Y1.mapTcbInPlace receiver (holdMessage (blockedSenderMessage P s sTcb)), ?_, ?_, ?_⟩
  · have hTr' := hTr
    simp only [S4, W, P] at hTr'
    unfold endpointReceiveDualWithCapsOnCore
    rw [hTake]
    simp only [hSnd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hTr']
    rfl
  · have hK0 : KeepsBindings S4 S4 := KeepsBindings.refl S4
    have hK := receiveTransferCaps_keepsBindings _ _ _ hK0 hTr
    exact rendezvousDequeuedCall_of_keepsBindings hK s
      hDQ
  · rw [stageDeliveredMessage_holdMessage_caps _ _ _ _
        (by rw [hMsg, Architecture.regMessageBody_size]
            simp only [Architecture.regMessageLength]
            have : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
            omega),
      hMsg, TCB.ipcBadgeView_eq_opt, returnFrameOfMessage_regMessageBody_caps]
    have hKY : KeepsBindings (W.1.updateTcb receiver receiverReady) Y1 :=
      receiveTransferCaps_keepsBindings _ _ _ (KeepsBindings.refl _) hTY
    have hFrame : ∀ g, writeDeliveredFrameIfReady
        Y1
        receiver (regMessageFrameCapsW SeLe4n.arm64DefaultLayout sTcb.registerContext len
          (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged summary.capInfo) g =
        finishTakeCaps summary.capInfo Y1 s receiver SeLe4n.arm64DefaultLayout len
          (Architecture.badgeWordIf (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 0)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 1)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 2)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 3) := by
      intro g
      unfold writeDeliveredFrameIfReady finishTakeCaps
      cases hZ : Y1.getTcb? receiver with
      | none =>
        exact (mapTcbInPlace_eq_self_of_getTcb?_none _ _ _
          (by rw [hZ])).symm
      | some t =>
        simp only [ready_of_keepsBindings_receiverReady hKY hZ, ↓reduceIte]
        rfl
    rw [hFrame]
    unfold performTakeCapsDelivered
    have hK := capTransferK_eq
      ((wakeThread ((storePopHead st endpointId false s
        (ThreadId.ofLinkCode sTcb.queueNextCode)).updateTcb s receiverReady) s core).1.updateTcb
          receiver receiverReady)
      endpointId sTcb (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) rt
      (fun i Y => finishTakeCaps i Y s receiver SeLe4n.arm64DefaultLayout len
          (Architecture.badgeWordIf (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 0)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 1)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 2)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 3))
    simp only at hK
    rw [hK]
    rw [TCB.ofLinkCode_queueNextCode, hA.frameCapRequestOf,
      hA.capTargetOf]
    rw [hTY]

/-- **The take of a blocked call that transfers capabilities, delivered**: the
caller popped and blocked on the reply, the reply object linked, the receiver
made ready, the transfer in place, with `donating` the caller's context `scId` lent
to the receiver in place on the state the transfer left (migrating its
replenishments from `donorHome` to `doneeHome`), the receiver's priority walk,
then the receiver's frame with the transfer's report, its words read from the
caller's saved registers `rf`, which the take leaves unwritten.  One body for
both kinds of call, so the transfer's word reads are compiled once. -/
@[noinline] def performCallTakeCapsLending (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId) (nextCode : UInt64)
    (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome core : Concurrency.CoreId) (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (svf : SeLe4n.ObjId) (svr : AccessRightSet) (sb : SeLe4n.VAddr)
    (srn : SeLe4n.ObjId) (srg : UInt64) (srz : UInt8) (count : Nat)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8) (donating : Bool)
    (rr dn : Bool) (holder rs : SeLe4n.ThreadId) : SystemState :=
  let X := storeReceiveCallReady st endpointId s nextCode receiver rid
  capTransferK X endpointId svf svr sb srn srg srz count rvf rvr rb rrn rrg rrz
    fun free dcn dsl n a0 b0 a1 b1 a2 b2 =>
    finishCallCaps (capStepsInfo endpointId true a0 b0 a1 b1 a2 b2 dcn dsl X 0 n free 0 0)
      (receiveCallMidW rr dn holder rs
        (capStepsApply endpointId true rvf rvr rb a0 b0 a1 b1 a2 b2 dcn dsl 0 n free X)
        s receiver scId donorHome doneeHome core donating)
      receiver core layout rf len badgeWord badged

/-- **The take of a blocked capability-carrying call that transfers,
delivered**: the WithCaps receive takes the caller in place and runs the
specification's transfer on the state the take left; the transfer keeps every
thread's binding and carries every thread, so the rendezvous still dequeues a
caller and donates nothing, and runs the receiver's priority walk; the caller
stays blocked, so its completion stages nothing, and staging the receiver's
message with the transfer's report writes `performCallTakeCapsLending`'s
state, lending nothing. -/
theorem receiveCallTakeCapsTransfer_delivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (core : Concurrency.CoreId) (s : SeLe4n.ThreadId) (sTcb rt : TCB)
    (len : Nat)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendQ.head = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hRT : st.getTcb? receiver = some rt)
    {S0 : SystemState} {d0 : SeLe4n.ThreadId}
    {sgi0 : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hNC : callerLinksReply sTcb true = true)
    (hDNL : callLendsNothing st receiver sTcb = true)
    {scId : SeLe4n.SchedContextId} {donorHome doneeHome : Concurrency.CoreId}
    {rr dn : Bool} {holder rs : SeLe4n.ThreadId}
    (hD : endpointReceiveDualOnCore endpointId receiver (some rid) core st = (S0, .ok (d0, sgi0)))
    (hS : BlockedSenderCaps st endpointId s sTcb len) :
    ∃ (summary : CapTransferSummary) (st'' : SystemState),
      endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
        (st'', .ok (s, summary, none)) ∧
      receiveRendezvousHandoffG rr dn holder rs st'' receiver s core =
        .ok (PriorityInheritance.propagatePipChainCrossCore
          (receiveCallMidW rr dn holder rs st'' s receiver scId donorHome doneeHome core false)
          receiver core).1 ∧
      Architecture.stageDeliveredMessage (PriorityInheritance.propagatePipChainCrossCore
          (receiveCallMidW rr dn holder rs st'' s receiver scId donorHome doneeHome core false)
          receiver core).1
        receiver summary.capInfo =
        performCallTakeCapsLending st endpointId s sTcb.queueNextCode receiver rid
          scId donorHome doneeHome core
          SeLe4n.arm64DefaultLayout sTcb.registerContext len
          (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.bufferFrame sTcb.bufferRights sTcb.ipcBuffer
          sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
          rt.bufferFrame rt.bufferRights rt.ipcBuffer
          rt.rootNode rt.rootGuard rt.rootGuardSize false
        rr dn holder rs := by
  obtain ⟨hTake, hIpc, hBs, hBr, hSRes, hRRes, hRS⟩ := receiveCallTake_ok_take st S0 endpointId ep
    receiver rid core s d0 sTcb sgi0 hE hH hT hNC hD
  have hDN : callDonatesNothing sTcb rt = true := by
    revert hDNL; unfold callLendsNothing; rw [hRT]; exact id
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE,
      Option.bind_some, hH]
  have hMsg := hS.2
  have hReq : receiveCapRequest st endpointId =
      frameCapRequestOf st sTcb
        (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) := by
    simp only [receiveCapRequest, hSnd, hTs]
    exact hS.1
  have hA := ipcBufferReadsAgree_storeReceiveCallReady st endpointId s sTcb.queueNextCode
    receiver rid
  obtain ⟨summary, Y1, hTY⟩ := receiveTransferCaps_ok
    (frameCapRequestOf st sTcb (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0))
    (some endpointId) (capTargetOf st rt)
    (storeReceiveCallReady st endpointId s sTcb.queueNextCode receiver rid)
  have hS4 := receiveCallTakeState_eq_hold st endpointId s sTcb receiver rid
  have hTr : receiveTransferCaps (receiveCapRequest st endpointId) (some endpointId)
      (receiverCapTarget? st receiver) (receiveCallTakeState st endpointId s sTcb receiver rid) =
        .ok (summary, Y1.mapTcbInPlace receiver (holdMessage (blockedSenderMessage
          (storePopHead st endpointId false s sTcb.queueNext) s sTcb))) := by
    rw [hReq, receiverCapTarget?_eq_capTargetOf hRT, hS4,
      receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) receiver _ _ _ _, hTY]
    rfl
  have hC := receiveTransferCaps_carriesThreads _ _ _ (CarriesThreads.refl _) hTr
  obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIpc
  obtain ⟨x', hx', e'⟩ := hC s x ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx)
  have hxI' : x'.ipcState = .blockedOnReply endpointId (some receiver) := by
    have h' := congrArg TCB.ipcState (show x'.withoutLinks = x.withoutLinks from e')
    rw [← hxI]; exact h'
  refine ⟨summary, Y1.mapTcbInPlace receiver (holdMessage (blockedSenderMessage
    (storePopHead st endpointId false s sTcb.queueNext) s sTcb)), ?_, ?_, ?_⟩
  · unfold endpointReceiveDualWithCapsOnCore
    rw [hTake]
    simp only [hSnd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hTr]
  · have hK := receiveTransferCaps_keepsBindings _ _ _ (KeepsBindings.refl _) hTr
    have hCall : rendezvousDequeuedCall (Y1.mapTcbInPlace receiver (holdMessage
        (blockedSenderMessage (storePopHead st endpointId false s sTcb.queueNext) s sTcb))) s =
          true := by
      unfold rendezvousDequeuedCall
      simp only [lookupTcb, hSRes, Bool.false_eq_true, ↓reduceIte,
        (SystemState.getTcb?_eq_some_iff _ _ _).mpr hx', hxI']
    obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp
      ((SeLe4n.ThreadId.toValid?_isSome_iff s).mpr hSRes)
    obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp
      ((SeLe4n.ThreadId.toValid?_isSome_iff receiver).mpr hRRes)
    have hNone0 : callDonationSchedContext? (receiveCallTakeState st endpointId s sTcb receiver rid)
        s receiver = none := by
      rw [callDonationSchedContext?_congr (s := st) hBs hBr, callDonationSchedContext?_eq_bindings]
      simp only [lookupTcb, hRRes, hSRes, Bool.false_eq_true, ↓reduceIte, hRT, hTs,
        Option.map_some]
      revert hDN
      unfold callDonatesNothing
      cases rt.schedContextBinding <;> cases sTcb.schedContextBinding <;>
        simp [donationOfBindings, SchedContextBinding.scId?]
    have hNone := callDonationSchedContext?_none_of_sameSchedContextBindings
      hK.sameSchedContextBindings s receiver hNone0
    exact receiveRendezvousHandoffG_call_nothing_ok hsv hrv hCall hNone scId donorHome doneeHome
  · obtain ⟨x'', hx'', hxI''⟩ := propagatePipChainCrossCore_ipcStateCarried _ receiver core
      s x' ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hx')
    rw [receiveCallMidW_msg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hRS,
      propagatePipChainCrossCore_msg _ _ _ _ _ _ _,
      stageDeliveredMessage_holdMessage_caps _ _ _ _
        (by rw [hMsg, Architecture.regMessageBody_size]
            simp only [Architecture.regMessageLength]
            have : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
            omega),
      hMsg, TCB.ipcBadgeView_eq_opt, returnFrameOfMessage_regMessageBody_caps]
    unfold performCallTakeCapsLending
    have hK := capTransferK_eq (storeReceiveCallReady st endpointId s sTcb.queueNextCode receiver rid)
      endpointId sTcb (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) rt
      (fun i Y => finishCallCaps i
        (receiveCallMidW rr dn holder rs Y s receiver scId donorHome doneeHome core false)
        receiver core SeLe4n.arm64DefaultLayout sTcb.registerContext
        len (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged)
    simp only at hK
    rw [hK, hA.frameCapRequestOf, hA.capTargetOf, hTY]
    rfl

/-- **A transfer keeps what a thread's binding and home read**: a state that
keeps every thread of `B` up to its link words and carries every thread of `B`
reads each thread's off-link fields as `B` does. -/
theorem getTcb?_map_of_keepsCarries {B Y : SystemState} (hK : KeepsBindings B Y)
    (hC : CarriesThreads B Y) {α : Type} (f : TCB → α) (hf : ∀ t, f t.withoutLinks = f t)
    (r : SeLe4n.ThreadId) : (Y.getTcb? r).map f = (B.getTcb? r).map f := by
  cases hY : Y.getTcb? r with
  | some t' =>
    obtain ⟨t, hB, hE⟩ := hK r t' ((SystemState.getTcb?_eq_some_iff _ _ _).mp hY)
    rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr hB]
    simp only [Option.map_some]
    rw [← hf t', ← hf t, show t'.withoutLinks = t.withoutLinks from hE]
  | none =>
    cases hB : B.getTcb? r with
    | none => rfl
    | some t =>
      obtain ⟨t', hY', -⟩ := hC r t ((SystemState.getTcb?_eq_some_iff _ _ _).mp hB)
      rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr hY'] at hY
      cases hY

/-- **The capability-carrying call take that lends and succeeds, delivered**:
as `receiveCallTakeCapsTransfer_delivered` for a caller whose call lends its
context (`callLendsNothing` false).  The transfer keeps every thread's binding
and home, so the rendezvous lends the caller's context from the state the
transfer left (`applyRendezvousCallDonation_ok_lend`), in place. -/
theorem receiveCallTakeCapsDonating_delivered_ok (st S1 S2 : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (core : Concurrency.CoreId) (s d : SeLe4n.ThreadId) (sTcb rt : TCB)
    (len : Nat) (summary : CapTransferSummary)
    (sgi : Option (Concurrency.CoreId × Concurrency.SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendQ.head = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hRT : st.getTcb? receiver = some rt)
    {S0 : SystemState} {d0 : SeLe4n.ThreadId}
    {sgi0 : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hNC : callerLinksReply sTcb true = true)
    (hDL : callLendsNothing st receiver sTcb = false)
    (hD : endpointReceiveDualOnCore endpointId receiver (some rid) core st = (S0, .ok (d0, sgi0)))
    (hS : BlockedSenderCaps st endpointId s sTcb len)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
      (S1, .ok (d, summary, sgi)))
    {rr dn : Bool} {holder rs : SeLe4n.ThreadId}
    (h2 : receiveRendezvousHandoffG rr dn holder rs S1 receiver d core = .ok S2) :
    Architecture.stageDeliveredMessage S2 receiver summary.capInfo =
      performCallTakeCapsLending st endpointId s sTcb.queueNextCode receiver rid
        ⟨sTcb.scBindingScCode⟩ (determineTargetCore st s) (determineTargetCore st receiver) core
        SeLe4n.arm64DefaultLayout sTcb.registerContext len
        (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.bufferFrame sTcb.bufferRights sTcb.ipcBuffer
        sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
        rt.bufferFrame rt.bufferRights rt.ipcBuffer rt.rootNode rt.rootGuard rt.rootGuardSize true
        rr dn holder rs := by
  obtain ⟨hTake, hIpc, hBs, hBr, hSRes, hRRes, hRS⟩ := receiveCallTake_ok_take st S0 endpointId ep
    receiver rid core s d0 sTcb sgi0 hE hH hT hNC hD
  have hDN : callDonatesNothing sTcb rt = false := by
    revert hDL; unfold callLendsNothing; rw [hRT]; exact id
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE,
      Option.bind_some, hH]
  have hMsg := hS.2
  have hReq : receiveCapRequest st endpointId =
      frameCapRequestOf st sTcb
        (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) := by
    simp only [receiveCapRequest, hSnd, hTs]
    exact hS.1
  have hA := ipcBufferReadsAgree_storeReceiveCallReady st endpointId s sTcb.queueNextCode
    receiver rid
  obtain ⟨summary', Y1, hTY⟩ := receiveTransferCaps_ok
    (frameCapRequestOf st sTcb (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0))
    (some endpointId) (capTargetOf st rt)
    (storeReceiveCallReady st endpointId s sTcb.queueNextCode receiver rid)
  have hS4 := receiveCallTakeState_eq_hold st endpointId s sTcb receiver rid
  have hTr : receiveTransferCaps (receiveCapRequest st endpointId) (some endpointId)
      (receiverCapTarget? st receiver) (receiveCallTakeState st endpointId s sTcb receiver rid) =
        .ok (summary', Y1.mapTcbInPlace receiver (holdMessage (blockedSenderMessage
          (storePopHead st endpointId false s sTcb.queueNext) s sTcb))) := by
    rw [hReq, receiverCapTarget?_eq_capTargetOf hRT, hS4,
      receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) receiver _ _ _ _, hTY]
    rfl
  have hC := receiveTransferCaps_carriesThreads _ _ _ (CarriesThreads.refl _) hTr
  have hK := receiveTransferCaps_keepsBindings _ _ _ (KeepsBindings.refl _) hTr
  unfold endpointReceiveDualWithCapsOnCore at h1
  rw [hTake] at h1
  simp only [hSnd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hTr, Prod.mk.injEq,
    Except.ok.injEq] at h1
  obtain ⟨rfl, rfl, rfl, -⟩ := h1
  generalize hM : blockedSenderMessage (storePopHead st endpointId false s sTcb.queueNext) s sTcb
    = msg at hMsg hK hC h2
  obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIpc
  obtain ⟨x', hx', e'⟩ := hC s x ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx)
  have hxI' : x'.ipcState = .blockedOnReply endpointId (some receiver) := by
    have h' := congrArg TCB.ipcState (show x'.withoutLinks = x.withoutLinks from e')
    rw [← hxI]; exact h'
  have hCall : rendezvousDequeuedCall (Y1.mapTcbInPlace receiver (holdMessage msg)) s = true := by
    unfold rendezvousDequeuedCall
    simp only [lookupTcb, hSRes, Bool.false_eq_true, ↓reduceIte,
      (SystemState.getTcb?_eq_some_iff _ _ _).mpr hx', hxI']
  have hB : ∀ r, ((Y1.mapTcbInPlace receiver (holdMessage msg)).getTcb? r).map
      TCB.schedContextBinding = (st.getTcb? r).map TCB.schedContextBinding := fun r =>
    (getTcb?_map_of_keepsCarries hK hC _ (fun _ => rfl) r).trans
      (receiveCallTakeState_bindings st endpointId s sTcb receiver rid r)
  have hAff : ∀ r, determineTargetCore (Y1.mapTcbInPlace receiver (holdMessage msg)) r =
      determineTargetCore st r := fun r => by
    have h := (getTcb?_map_of_keepsCarries hK hC TCB.cpuAffinity (fun _ => rfl) r).trans
      (receiveCallTakeState_cpuAffinity st endpointId s sTcb receiver rid r)
    unfold determineTargetCore
    revert h
    cases (Y1.mapTcbInPlace receiver (holdMessage msg)).getTcb? r <;>
      cases st.getTcb? r <;> simp_all
  have hDonId : callDonationSchedContext? (Y1.mapTcbInPlace receiver (holdMessage msg)) s
      receiver = some ⟨sTcb.scBindingScCode⟩ := by
    rw [callDonationSchedContext?_congr (s := st) (hB s) (hB receiver),
      callDonationSchedContext?_eq_bindings]
    simp only [lookupTcb, hRRes, hSRes, Bool.false_eq_true, ↓reduceIte, hRT, hTs,
      Option.map_some]
    exact donationOfBindings_of_lends hDN
  obtain rfl := receiveRendezvousHandoffG_call_lend hCall hDonId h2
  rw [hAff, hAff]
  rw [receiveCallMidW_msg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hRS,
    propagatePipChainCrossCore_msg _ _ _ _ _ _ _,
    stageDeliveredMessage_holdMessage_caps _ _ _ _
      (by rw [hMsg, Architecture.regMessageBody_size]
          simp only [Architecture.regMessageLength]
          have : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
          omega),
    hMsg, TCB.ipcBadgeView_eq_opt, returnFrameOfMessage_regMessageBody_caps]
  unfold performCallTakeCapsLending
  have hKk := capTransferK_eq (storeReceiveCallReady st endpointId s sTcb.queueNextCode receiver rid)
    endpointId sTcb (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) rt
    (fun i Y => finishCallCaps i (receiveCallMidW rr dn holder rs Y s receiver ⟨sTcb.scBindingScCode⟩
      (determineTargetCore st s) (determineTargetCore st receiver) core true) receiver core SeLe4n.arm64DefaultLayout
      sTcb.registerContext len (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged)
  simp only at hKk
  rw [hKk, hA.frameCapRequestOf, hA.capTargetOf, hTY]
  rfl

/-- **The take of a blocked capability-carrying send of more than four words
that transfers, delivered**: as `receiveTakeCapsTransfer_delivered`, the
sender's overflow slots all reading; the transfer writes no buffer word, so the
overflow words copied after it are the ones the specification held. -/
theorem receiveTakeCapsTransferLong_delivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (receiver : SeLe4n.ThreadId) (replyId : Option SeLe4n.ReplyId)
    (core : Concurrency.CoreId) (s : SeLe4n.ThreadId) (sTcb rt : TCB)
    (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendQ.head = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hRT : st.getTcb? receiver = some rt)
    {S0 : SystemState} {d0 : SeLe4n.ThreadId}
    {sgi0 : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hNC : senderNotCaller sTcb = true)
    (hD : endpointReceiveDualOnCore endpointId receiver replyId core st = (S0, .ok (d0, sgi0)))
    {sid : SyscallId}
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext)
      SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
      .transferring sid capAddr mi)
    (hGt : 4 < mi.length)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st s j = .ok w)
    (hF : sTcb.ipcFaultSend = false) :
    let P := storePopHead st endpointId false s sTcb.queueNext
    let W := wakeThread (P.updateTcb s receiverReady) s core
    ∃ (summary : CapTransferSummary) (st'' : SystemState),
      endpointReceiveDualWithCapsOnCore endpointId receiver replyId core st =
        (st'', .ok (s, summary, W.2)) ∧
      rendezvousDequeuedCall st'' s = false ∧
      Architecture.stageDeliveredMessage st''
          receiver summary.capInfo =
        performTakeCapsDeliveredLong st endpointId s sTcb.queueNextCode receiver core mi.length
          (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 0)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 1)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 2)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 3)
          sTcb.bufferFrame sTcb.bufferRights sTcb.ipcBuffer
          sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
          rt.bufferFrame rt.bufferRights rt.ipcBuffer
          rt.rootNode rt.rootGuard rt.rootGuardSize := by
  intro P W
  obtain ⟨hTake, hDQ, -⟩ := receiveTake_ok_take st S0 endpointId ep receiver replyId core s d0
    sTcb sgi0 hE hH hT hNC hD
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE,
      Option.bind_some, hH]
  have hAP := ipcBufferReadsAgree_storePopHead st endpointId false s sTcb.queueNext
  have hReadP : ∀ j, j < mi.length - 4 → ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr P s j =
      .ok w := fun j hj => by
    show ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr
      (storePopHead st endpointId false s sTcb.queueNext) s j = .ok w
    rw [hAP.ipcBufferReadMr]; exact hRead j hj
  have hMsg := (blockedSender_of_routedLongTransferring P s sTcb capAddr mi sid hR hGt hReadP
    hF).2
  have hS4 : W.1.updateTcb receiver (callReceiverTcb (blockedSenderMessage P s sTcb)) =
      (W.1.updateTcb receiver receiverReady).mapTcbInPlace receiver
        (holdMessage (blockedSenderMessage P s sTcb)) := by
    rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
      SystemState.updateTcb_eq_mapTcbInPlace _ _ _, SystemState.mapTcbInPlace_mapTcbInPlace,
      holdMessage_receiverReady]
  have hReq : receiveCapRequest st endpointId =
      frameCapRequestOf st sTcb
        (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) := by
    simp only [receiveCapRequest, hSnd, (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT]
    exact (blockedSender_of_routedLongTransferring st s sTcb capAddr mi sid hR hGt hRead hF).1
  have hA := ipcBufferReadsAgree_takeReady st endpointId s sTcb.queueNext receiver core
  obtain ⟨summary, Y1, hTY⟩ := receiveTransferCaps_ok
    (frameCapRequestOf st sTcb (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0))
    (some endpointId) (capTargetOf st rt) (W.1.updateTcb receiver receiverReady)
  have hTr : receiveTransferCaps (receiveCapRequest st endpointId) (some endpointId)
      (receiverCapTarget? st receiver)
        (W.1.updateTcb receiver (callReceiverTcb (blockedSenderMessage P s sTcb))) =
        .ok (summary, Y1.mapTcbInPlace receiver (holdMessage (blockedSenderMessage P s sTcb))) := by
    rw [hReq, receiverCapTarget?_eq_capTargetOf hRT, hS4,
      receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) receiver _ _ _ _, hTY]
    rfl
  refine ⟨summary, Y1.mapTcbInPlace receiver (holdMessage (blockedSenderMessage P s sTcb)), ?_, ?_, ?_⟩
  · have hTr' := hTr
    simp only [W, P] at hTr'
    unfold endpointReceiveDualWithCapsOnCore
    rw [hTake]
    simp only [hSnd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hTr']
    rfl
  · have hK0 : KeepsBindings (W.1.updateTcb receiver (callReceiverTcb
        (blockedSenderMessage P s sTcb))) (W.1.updateTcb receiver (callReceiverTcb
        (blockedSenderMessage P s sTcb))) := KeepsBindings.refl _
    have hK := receiveTransferCaps_keepsBindings _ _ _ hK0 hTr
    exact rendezvousDequeuedCall_of_keepsBindings hK s
      hDQ
  · have hKY : KeepsBindings (W.1.updateTcb receiver receiverReady) Y1 :=
      receiveTransferCaps_keepsBindings _ _ _ (KeepsBindings.refl _) hTY
    have hAY : ipcBufferReadsAgree (W.1.updateTcb receiver receiverReady) P :=
      (ipcBufferReadsAgree_updateTcb _ receiver receiverReady (fun _ => ⟨rfl, rfl⟩)).trans
        ((ipcBufferReadsAgree_wakeThread _ s core).trans
          (ipcBufferReadsAgree_updateTcb _ s receiverReady (fun _ => ⟨rfl, rfl⟩)))
    have hAZ : ipcWordReadsAgree Y1 P :=
      (ipcWordReadsAgree_receiveTransferCaps _ _ _ hTY).trans hAY.words
    have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
    have hFin : finishTakeCapsLong summary.capInfo Y1 s receiver mi.length
        (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 0)
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 1)
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 2)
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 3) =
        deliverLongCapsFrame summary.capInfo Y1
          receiver SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length s
          (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged := by
      unfold finishTakeCapsLong deliverLongCapsFrame
      cases hZ : Y1.getTcb? receiver with
      | none =>
        unfold deliverLongSendFrameWords deliverLongSendFrame
        rw [hZ]
      | some t =>
        have hZ' := hZ
        exact deliverLongSendFrameWords_eq _ receiver SeLe4n.arm64DefaultLayout
          sTcb.registerContext _ s _ _ _ t hZ (ready_of_keepsBindings_receiverReady hKY hZ')
    rw [hMsg, TCB.ipcBadgeView_eq_opt,
      ← deliverLongCapsFrame_eq _ P receiver s SeLe4n.arm64DefaultLayout sTcb.registerContext
        mi.length _ _ summary.capInfo hAZ hSz (by omega), ← hFin]
    unfold performTakeCapsDeliveredLong
    have hK := capTransferK_eq
      ((wakeThread ((storePopHead st endpointId false s
        (ThreadId.ofLinkCode sTcb.queueNextCode)).updateTcb s receiverReady) s core).1.updateTcb
          receiver receiverReady)
      endpointId sTcb (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) rt
      (fun i Y => finishTakeCapsLong i Y s receiver mi.length
          (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 0)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 1)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 2)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 3))
    simp only at hK
    rw [hK]
    rw [TCB.ofLinkCode_queueNextCode, hA.frameCapRequestOf,
      hA.capTargetOf]
    rw [hTY]

/-- **The take of a blocked long call that transfers capabilities,
delivered**: as `performCallTakeCapsLending`, the receiver's frame carrying the
overflow words past the inline registers. -/
@[noinline] def performCallTakeCapsLendingLong (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId) (nextCode : UInt64)
    (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome core : Concurrency.CoreId) (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (svf : SeLe4n.ObjId) (svr : AccessRightSet) (sb : SeLe4n.VAddr)
    (srn : SeLe4n.ObjId) (srg : UInt64) (srz : UInt8) (count : Nat)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8) (donating : Bool)
    (rr dn : Bool) (holder rs : SeLe4n.ThreadId) : SystemState :=
  let X := storeReceiveCallReady st endpointId s nextCode receiver rid
  capTransferK X endpointId svf svr sb srn srg srz count rvf rvr rb rrn rrg rrz
    fun free dcn dsl n a0 b0 a1 b1 a2 b2 =>
    finishCallCapsLong (capStepsInfo endpointId true a0 b0 a1 b1 a2 b2 dcn dsl X 0 n free 0 0)
      (receiveCallMidW rr dn holder rs
        (capStepsApply endpointId true rvf rvr rb a0 b0 a1 b1 a2 b2 dcn dsl 0 n free X)
        s receiver scId donorHome doneeHome core donating)
      receiver core layout rf len s badgeWord badged

/-- **The take of a blocked capability-carrying call of more than four words
that transfers, delivered**: as `receiveCallTakeCapsTransfer_delivered`, the
caller's overflow slots all reading; the transfer writes no buffer word, so the
overflow words copied after it are the ones the specification held. -/
theorem receiveCallTakeCapsTransferLong_delivered (st : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (core : Concurrency.CoreId) (s : SeLe4n.ThreadId) (sTcb rt : TCB)
    (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendQ.head = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hRT : st.getTcb? receiver = some rt)
    {S0 : SystemState} {d0 : SeLe4n.ThreadId}
    {sgi0 : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hNC : callerLinksReply sTcb true = true)
    (hDNL : callLendsNothing st receiver sTcb = true)
    {scId : SeLe4n.SchedContextId} {donorHome doneeHome : Concurrency.CoreId}
    {rr dn : Bool} {holder rs : SeLe4n.ThreadId}
    (hD : endpointReceiveDualOnCore endpointId receiver (some rid) core st = (S0, .ok (d0, sgi0)))
    {sid : SyscallId}
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext)
      SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
      .transferring sid capAddr mi)
    (hGt : 4 < mi.length)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st s j = .ok w)
    (hF : sTcb.ipcFaultSend = false) :
    ∃ (summary : CapTransferSummary) (st'' : SystemState),
      endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
        (st'', .ok (s, summary, none)) ∧
      receiveRendezvousHandoffG rr dn holder rs st'' receiver s core =
        .ok (PriorityInheritance.propagatePipChainCrossCore
          (receiveCallMidW rr dn holder rs st'' s receiver scId donorHome doneeHome core false)
          receiver core).1 ∧
      Architecture.stageDeliveredMessage (PriorityInheritance.propagatePipChainCrossCore
          (receiveCallMidW rr dn holder rs st'' s receiver scId donorHome doneeHome core false)
          receiver core).1
        receiver summary.capInfo =
        performCallTakeCapsLendingLong st endpointId s sTcb.queueNextCode receiver rid
          scId donorHome doneeHome core
          SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length
          (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.bufferFrame sTcb.bufferRights sTcb.ipcBuffer
          sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
          rt.bufferFrame rt.bufferRights rt.ipcBuffer
          rt.rootNode rt.rootGuard rt.rootGuardSize false
        rr dn holder rs := by
  obtain ⟨hTake, hIpc, hBs, hBr, hSRes, hRRes, hRS⟩ := receiveCallTake_ok_take st S0 endpointId ep
    receiver rid core s d0 sTcb sgi0 hE hH hT hNC hD
  have hDN : callDonatesNothing sTcb rt = true := by
    revert hDNL; unfold callLendsNothing; rw [hRT]; exact id
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE,
      Option.bind_some, hH]
  have hAP := ipcBufferReadsAgree_storePopHead st endpointId false s sTcb.queueNext
  have hReadP : ∀ j, j < mi.length - 4 → ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr
      (storePopHead st endpointId false s sTcb.queueNext) s j = .ok w := fun j hj => by
    rw [hAP.ipcBufferReadMr]; exact hRead j hj
  have hMsg := (blockedSender_of_routedLongTransferring
    (storePopHead st endpointId false s sTcb.queueNext) s sTcb capAddr mi sid hR hGt hReadP
      hF).2
  have hReq : receiveCapRequest st endpointId =
      frameCapRequestOf st sTcb
        (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) := by
    simp only [receiveCapRequest, hSnd, hTs]
    exact (blockedSender_of_routedLongTransferring st s sTcb capAddr mi sid hR hGt hRead hF).1
  have hA := ipcBufferReadsAgree_storeReceiveCallReady st endpointId s sTcb.queueNextCode
    receiver rid
  obtain ⟨summary, Y1, hTY⟩ := receiveTransferCaps_ok
    (frameCapRequestOf st sTcb (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0))
    (some endpointId) (capTargetOf st rt)
    (storeReceiveCallReady st endpointId s sTcb.queueNextCode receiver rid)
  have hS4 := receiveCallTakeState_eq_hold st endpointId s sTcb receiver rid
  have hTr : receiveTransferCaps (receiveCapRequest st endpointId) (some endpointId)
      (receiverCapTarget? st receiver) (receiveCallTakeState st endpointId s sTcb receiver rid) =
        .ok (summary, Y1.mapTcbInPlace receiver (holdMessage (blockedSenderMessage
          (storePopHead st endpointId false s sTcb.queueNext) s sTcb))) := by
    rw [hReq, receiverCapTarget?_eq_capTargetOf hRT, hS4,
      receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) receiver _ _ _ _, hTY]
    rfl
  have hC := receiveTransferCaps_carriesThreads _ _ _ (CarriesThreads.refl _) hTr
  obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIpc
  obtain ⟨x', hx', e'⟩ := hC s x ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx)
  have hxI' : x'.ipcState = .blockedOnReply endpointId (some receiver) := by
    have h' := congrArg TCB.ipcState (show x'.withoutLinks = x.withoutLinks from e')
    rw [← hxI]; exact h'
  refine ⟨summary, Y1.mapTcbInPlace receiver (holdMessage (blockedSenderMessage
    (storePopHead st endpointId false s sTcb.queueNext) s sTcb)), ?_, ?_, ?_⟩
  · unfold endpointReceiveDualWithCapsOnCore
    rw [hTake]
    simp only [hSnd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hTr]
  · have hK := receiveTransferCaps_keepsBindings _ _ _ (KeepsBindings.refl _) hTr
    have hCall : rendezvousDequeuedCall (Y1.mapTcbInPlace receiver (holdMessage
        (blockedSenderMessage (storePopHead st endpointId false s sTcb.queueNext) s sTcb))) s =
          true := by
      unfold rendezvousDequeuedCall
      simp only [lookupTcb, hSRes, Bool.false_eq_true, ↓reduceIte,
        (SystemState.getTcb?_eq_some_iff _ _ _).mpr hx', hxI']
    obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp
      ((SeLe4n.ThreadId.toValid?_isSome_iff s).mpr hSRes)
    obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp
      ((SeLe4n.ThreadId.toValid?_isSome_iff receiver).mpr hRRes)
    have hNone0 : callDonationSchedContext? (receiveCallTakeState st endpointId s sTcb receiver rid)
        s receiver = none := by
      rw [callDonationSchedContext?_congr (s := st) hBs hBr, callDonationSchedContext?_eq_bindings]
      simp only [lookupTcb, hRRes, hSRes, Bool.false_eq_true, ↓reduceIte, hRT, hTs,
        Option.map_some]
      revert hDN
      unfold callDonatesNothing
      cases rt.schedContextBinding <;> cases sTcb.schedContextBinding <;>
        simp [donationOfBindings, SchedContextBinding.scId?]
    have hNone := callDonationSchedContext?_none_of_sameSchedContextBindings
      hK.sameSchedContextBindings s receiver hNone0
    exact receiveRendezvousHandoffG_call_nothing_ok hsv hrv hCall hNone scId donorHome doneeHome
  · obtain ⟨x'', hx'', hxI''⟩ := propagatePipChainCrossCore_ipcStateCarried _ receiver core
      s x' ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hx')
    have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
    have hAZ : ipcWordReadsAgree (PriorityInheritance.propagatePipChainCrossCore
        (receiveCallMidW rr dn holder rs Y1 s receiver scId donorHome doneeHome core false)
        receiver core).1 (storePopHead st endpointId false s sTcb.queueNext) :=
      (ipcBufferReadsAgree_propagatePipChainCrossCore _ receiver core).words.trans
        ((receiveCallMidW_noLend_bufferReadsAgree rr dn holder rs Y1 s receiver scId donorHome
          doneeHome core).words.trans
        ((ipcWordReadsAgree_receiveTransferCaps _ _ _ hTY).trans (hA.trans hAP.symm).words))
    rw [receiveCallMidW_msg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hRS,
      propagatePipChainCrossCore_msg _ _ _ _ _ _ _, hMsg, TCB.ipcBadgeView_eq_opt,
      ← deliverLongCapsFrame_eq _ _ receiver s SeLe4n.arm64DefaultLayout sTcb.registerContext
        mi.length _ _ summary.capInfo hAZ hSz
        (by omega)]
    unfold performCallTakeCapsLendingLong
    have hK := capTransferK_eq (storeReceiveCallReady st endpointId s sTcb.queueNextCode receiver rid)
      endpointId sTcb (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) rt
      (fun i Y => finishCallCapsLong i
        (receiveCallMidW rr dn holder rs Y s receiver scId donorHome doneeHome core false)
        receiver core SeLe4n.arm64DefaultLayout
        sTcb.registerContext mi.length s (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged)
    simp only at hK
    rw [hK, hA.frameCapRequestOf, hA.capTargetOf, hTY]
    rfl

/-- **The long capability-carrying call take that lends and succeeds,
delivered**: as `receiveCallTakeCapsDonating_delivered_ok` for a frame past the
inline words whose overflow slots all read; the lend writes no buffer word, so
the overflow words copied after it are the caller's. -/
theorem receiveCallTakeCapsDonatingLong_delivered_ok (st S1 S2 : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (core : Concurrency.CoreId) (s d : SeLe4n.ThreadId) (sTcb rt : TCB)
    (capAddr : SeLe4n.CPtr) (mi : MessageInfo) (summary : CapTransferSummary)
    (sgi : Option (Concurrency.CoreId × Concurrency.SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendQ.head = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hRT : st.getTcb? receiver = some rt)
    {S0 : SystemState} {d0 : SeLe4n.ThreadId}
    {sgi0 : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hNC : callerLinksReply sTcb true = true)
    (hDL : callLendsNothing st receiver sTcb = false)
    (hD : endpointReceiveDualOnCore endpointId receiver (some rid) core st = (S0, .ok (d0, sgi0)))
    {sid : SyscallId}
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext)
      SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
      .transferring sid capAddr mi)
    (hGt : 4 < mi.length)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st s j = .ok w)
    (hF : sTcb.ipcFaultSend = false)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
      (S1, .ok (d, summary, sgi)))
    {rr dn : Bool} {holder rs : SeLe4n.ThreadId}
    (h2 : receiveRendezvousHandoffG rr dn holder rs S1 receiver d core = .ok S2) :
    Architecture.stageDeliveredMessage S2 receiver summary.capInfo =
      performCallTakeCapsLendingLong st endpointId s sTcb.queueNextCode receiver rid
        ⟨sTcb.scBindingScCode⟩ (determineTargetCore st s) (determineTargetCore st receiver) core
        SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length
        (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.bufferFrame sTcb.bufferRights sTcb.ipcBuffer
        sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
        rt.bufferFrame rt.bufferRights rt.ipcBuffer rt.rootNode rt.rootGuard rt.rootGuardSize true
        rr dn holder rs := by
  obtain ⟨hTake, hIpc, hBs, hBr, hSRes, hRRes, hRS⟩ := receiveCallTake_ok_take st S0 endpointId ep
    receiver rid core s d0 sTcb sgi0 hE hH hT hNC hD
  have hDN : callDonatesNothing sTcb rt = false := by
    revert hDL; unfold callLendsNothing; rw [hRT]; exact id
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE,
      Option.bind_some, hH]
  have hAP := ipcBufferReadsAgree_storePopHead st endpointId false s sTcb.queueNext
  have hReadP : ∀ j, j < mi.length - 4 → ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr
      (storePopHead st endpointId false s sTcb.queueNext) s j = .ok w := fun j hj => by
    rw [hAP.ipcBufferReadMr]; exact hRead j hj
  have hMsg := (blockedSender_of_routedLongTransferring
    (storePopHead st endpointId false s sTcb.queueNext) s sTcb capAddr mi sid hR hGt hReadP
      hF).2
  have hReq : receiveCapRequest st endpointId =
      frameCapRequestOf st sTcb
        (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) := by
    simp only [receiveCapRequest, hSnd, hTs]
    exact (blockedSender_of_routedLongTransferring st s sTcb capAddr mi sid hR hGt hRead hF).1
  have hA := ipcBufferReadsAgree_storeReceiveCallReady st endpointId s sTcb.queueNextCode
    receiver rid
  obtain ⟨summary', Y1, hTY⟩ := receiveTransferCaps_ok
    (frameCapRequestOf st sTcb (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0))
    (some endpointId) (capTargetOf st rt)
    (storeReceiveCallReady st endpointId s sTcb.queueNextCode receiver rid)
  have hS4 := receiveCallTakeState_eq_hold st endpointId s sTcb receiver rid
  have hTr : receiveTransferCaps (receiveCapRequest st endpointId) (some endpointId)
      (receiverCapTarget? st receiver) (receiveCallTakeState st endpointId s sTcb receiver rid) =
        .ok (summary', Y1.mapTcbInPlace receiver (holdMessage (blockedSenderMessage
          (storePopHead st endpointId false s sTcb.queueNext) s sTcb))) := by
    rw [hReq, receiverCapTarget?_eq_capTargetOf hRT, hS4,
      receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) receiver _ _ _ _, hTY]
    rfl
  have hC := receiveTransferCaps_carriesThreads _ _ _ (CarriesThreads.refl _) hTr
  have hK := receiveTransferCaps_keepsBindings _ _ _ (KeepsBindings.refl _) hTr
  unfold endpointReceiveDualWithCapsOnCore at h1
  rw [hTake] at h1
  simp only [hSnd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hTr, Prod.mk.injEq,
    Except.ok.injEq] at h1
  obtain ⟨rfl, rfl, rfl, -⟩ := h1
  generalize hM : blockedSenderMessage (storePopHead st endpointId false s sTcb.queueNext) s sTcb
    = msg at hMsg hK hC h2
  obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIpc
  obtain ⟨x', hx', e'⟩ := hC s x ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx)
  have hxI' : x'.ipcState = .blockedOnReply endpointId (some receiver) := by
    have h' := congrArg TCB.ipcState (show x'.withoutLinks = x.withoutLinks from e')
    rw [← hxI]; exact h'
  have hCall : rendezvousDequeuedCall (Y1.mapTcbInPlace receiver (holdMessage msg)) s = true := by
    unfold rendezvousDequeuedCall
    simp only [lookupTcb, hSRes, Bool.false_eq_true, ↓reduceIte,
      (SystemState.getTcb?_eq_some_iff _ _ _).mpr hx', hxI']
  have hB : ∀ r, ((Y1.mapTcbInPlace receiver (holdMessage msg)).getTcb? r).map
      TCB.schedContextBinding = (st.getTcb? r).map TCB.schedContextBinding := fun r =>
    (getTcb?_map_of_keepsCarries hK hC _ (fun _ => rfl) r).trans
      (receiveCallTakeState_bindings st endpointId s sTcb receiver rid r)
  have hAff : ∀ r, determineTargetCore (Y1.mapTcbInPlace receiver (holdMessage msg)) r =
      determineTargetCore st r := fun r => by
    have h := (getTcb?_map_of_keepsCarries hK hC TCB.cpuAffinity (fun _ => rfl) r).trans
      (receiveCallTakeState_cpuAffinity st endpointId s sTcb receiver rid r)
    unfold determineTargetCore
    revert h
    cases (Y1.mapTcbInPlace receiver (holdMessage msg)).getTcb? r <;>
      cases st.getTcb? r <;> simp_all
  have hDonId : callDonationSchedContext? (Y1.mapTcbInPlace receiver (holdMessage msg)) s
      receiver = some ⟨sTcb.scBindingScCode⟩ := by
    rw [callDonationSchedContext?_congr (s := st) (hB s) (hB receiver),
      callDonationSchedContext?_eq_bindings]
    simp only [lookupTcb, hRRes, hSRes, Bool.false_eq_true, ↓reduceIte, hRT, hTs,
      Option.map_some]
    exact donationOfBindings_of_lends hDN
  obtain rfl := receiveRendezvousHandoffG_call_lend hCall hDonId h2
  rw [hAff, hAff]
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  have hAZ : ipcWordReadsAgree (PriorityInheritance.propagatePipChainCrossCore
      (receiveCallMidW rr dn holder rs Y1 s receiver ⟨sTcb.scBindingScCode⟩
        (determineTargetCore st s) (determineTargetCore st receiver) core true) receiver core).1
      (storePopHead st endpointId false s sTcb.queueNext) :=
    (ipcBufferReadsAgree_propagatePipChainCrossCore _ receiver core).words.trans
      ((receiveCallMidW_bufferReadsAgree rr dn holder rs Y1 s receiver _ _ _ core true).words.trans
      ((ipcWordReadsAgree_receiveTransferCaps _ _ _ hTY).trans (hA.trans hAP.symm).words))
  rw [receiveCallMidW_msg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hRS,
    propagatePipChainCrossCore_msg _ _ _ _ _ _ _, hMsg, TCB.ipcBadgeView_eq_opt,
    ← deliverLongCapsFrame_eq _ _ receiver s SeLe4n.arm64DefaultLayout sTcb.registerContext
      mi.length _ _ summary'.capInfo hAZ hSz
      (by omega)]
  unfold performCallTakeCapsLendingLong
  have hKk := capTransferK_eq (storeReceiveCallReady st endpointId s sTcb.queueNextCode receiver rid)
    endpointId sTcb (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) rt
    (fun i Y => finishCallCapsLong i (receiveCallMidW rr dn holder rs Y s receiver ⟨sTcb.scBindingScCode⟩
      (determineTargetCore st s) (determineTargetCore st receiver) core true) receiver core SeLe4n.arm64DefaultLayout
      sTcb.registerContext mi.length s (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged)
  simp only at hKk
  rw [hKk, hA.frameCapRequestOf, hA.capTargetOf, hTY]
  rfl

/-- **The no-link take of a blocked capability-carrying call that transfers,
delivered**: under `receiveCallNoLinkTakesInPlace`, the WithCaps receive takes
the caller in place -- popped, `.ready` and `Inactive`, linked to no reply, as
seL4's `receiveIPC` leaves a Call it links to nothing -- and runs the
specification's transfer on the state the take left, the rendezvous hands off
nothing, and staging the receiver's message with the transfer's report writes
`performCallNoLinkTakeCapsDelivered`'s state. -/
theorem receiveCallNoLinkTakeCapsTransfer_delivered (st : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId) (core : Concurrency.CoreId) (s : SeLe4n.ThreadId)
    (sTcb rt : TCB) (len : Nat)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendQ.head = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hRT : st.getTcb? receiver = some rt)
    {S0 : SystemState} {d0 : SeLe4n.ThreadId}
    {sgi0 : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hNC : callerLinksNoReply sTcb replyId.isSome = true)
    (hD : endpointReceiveDualOnCore endpointId receiver replyId core st = (S0, .ok (d0, sgi0)))
    (hS : BlockedSenderCaps st endpointId s sTcb len) :
    ∃ (summary : CapTransferSummary) (st'' : SystemState),
      endpointReceiveDualWithCapsOnCore endpointId receiver replyId core st =
        (st'', .ok (s, summary, none)) ∧
      rendezvousDequeuedCall st'' s = false ∧
      Architecture.stageDeliveredMessage st'' receiver summary.capInfo =
        performCallNoLinkTakeCapsDelivered st endpointId s sTcb.queueNextCode receiver
          SeLe4n.arm64DefaultLayout len
          (Architecture.badgeWordIf (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 0)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 1)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 2)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 3)
          sTcb.bufferFrame sTcb.bufferRights sTcb.ipcBuffer
          sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
          rt.bufferFrame rt.bufferRights rt.ipcBuffer
          rt.rootNode rt.rootGuard rt.rootGuardSize := by
  obtain ⟨hTake, hDq⟩ := receiveCallNoLinkTake_ok_take st S0 endpointId ep receiver replyId core s
    d0 sTcb sgi0 hE hH hT hNC hD
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE,
      Option.bind_some, hH]
  have hA := ipcBufferReadsAgree_callNoLinkTakeReady st endpointId s sTcb.queueNext receiver
  have hMsg := hS.2
  generalize hP : storePopHead st endpointId false s sTcb.queueNext = P at hTake hDq hA hMsg
  have hS4 : receiveCallNoLinkTakeState st endpointId s sTcb receiver =
      ((((P.updateTcb s receiverReady).updateTcb s (TCB.inactiveAfterCall true))).updateTcb receiver
        receiverReady).mapTcbInPlace receiver (holdMessage (blockedSenderMessage P s sTcb)) := by
    unfold receiveCallNoLinkTakeState
    rw [hP, SystemState.updateTcb_eq_mapTcbInPlace
        ((P.updateTcb s receiverReady).updateTcb s (TCB.inactiveAfterCall true)) receiver _,
      SystemState.updateTcb_eq_mapTcbInPlace
        ((P.updateTcb s receiverReady).updateTcb s (TCB.inactiveAfterCall true)) receiver _,
      SystemState.mapTcbInPlace_mapTcbInPlace, holdMessage_receiverReady]
  rw [hS4] at hTake hDq
  have hReq : receiveCapRequest st endpointId =
      frameCapRequestOf st sTcb
        (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) := by
    simp only [receiveCapRequest, hSnd, (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT]
    exact hS.1
  obtain ⟨summary, Y1, hTY⟩ := receiveTransferCaps_ok
    (frameCapRequestOf st sTcb (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0))
    (some endpointId) (capTargetOf st rt)
    ((((P.updateTcb s receiverReady).updateTcb s (TCB.inactiveAfterCall true))).updateTcb receiver receiverReady)
  have hTr : receiveTransferCaps (receiveCapRequest st endpointId) (some endpointId)
      (receiverCapTarget? st receiver)
        (((((P.updateTcb s receiverReady).updateTcb s (TCB.inactiveAfterCall true))).updateTcb receiver
          receiverReady).mapTcbInPlace receiver (holdMessage (blockedSenderMessage P s sTcb))) =
        .ok (summary, Y1.mapTcbInPlace receiver (holdMessage (blockedSenderMessage P s sTcb))) := by
    rw [hReq, receiverCapTarget?_eq_capTargetOf hRT,
      receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) receiver _ _ _ _, hTY]
    rfl
  refine ⟨summary, Y1.mapTcbInPlace receiver (holdMessage (blockedSenderMessage P s sTcb)), ?_, ?_, ?_⟩
  · unfold endpointReceiveDualWithCapsOnCore
    rw [hTake]
    simp only [hSnd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hTr]
  · have hK0 := KeepsBindings.refl (((((P.updateTcb s receiverReady).updateTcb s
        (TCB.inactiveAfterCall true))).updateTcb receiver receiverReady).mapTcbInPlace receiver
          (holdMessage (blockedSenderMessage P s sTcb)))
    have hK := receiveTransferCaps_keepsBindings _ _ _ hK0 hTr
    exact rendezvousDequeuedCall_of_keepsBindings hK s hDq
  · rw [stageDeliveredMessage_holdMessage_caps _ _ _ _
        (by rw [hMsg, Architecture.regMessageBody_size]
            simp only [Architecture.regMessageLength]
            have : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
            omega),
      hMsg, TCB.ipcBadgeView_eq_opt, returnFrameOfMessage_regMessageBody_caps]
    have hKY : KeepsBindings ((((P.updateTcb s receiverReady).updateTcb s (TCB.inactiveAfterCall true))).updateTcb
        receiver receiverReady) Y1 :=
      receiveTransferCaps_keepsBindings _ _ _ (KeepsBindings.refl _) hTY
    have hFrame : ∀ g, writeDeliveredFrameIfReady
        Y1
        receiver (regMessageFrameCapsW SeLe4n.arm64DefaultLayout sTcb.registerContext len
          (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged summary.capInfo) g =
        finishTakeCaps summary.capInfo Y1 s receiver SeLe4n.arm64DefaultLayout len
          (Architecture.badgeWordIf (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 0)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 1)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 2)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 3) := by
      intro g
      unfold writeDeliveredFrameIfReady finishTakeCaps
      cases hZ : Y1.getTcb? receiver with
      | none =>
        exact (mapTcbInPlace_eq_self_of_getTcb?_none _ _ _
          (by rw [hZ])).symm
      | some t =>
        simp only [ready_of_keepsBindings_receiverReady hKY hZ, ↓reduceIte]
        rfl
    rw [hFrame]
    unfold performCallNoLinkTakeCapsDelivered
    have hK := capTransferK_eq
      ((((storePopHead st endpointId false s
        (ThreadId.ofLinkCode sTcb.queueNextCode)).updateTcb s receiverReady).updateTcb s
          (TCB.inactiveAfterCall true)).updateTcb receiver receiverReady)
      endpointId sTcb (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) rt
      (fun i Y => finishTakeCaps i Y s receiver SeLe4n.arm64DefaultLayout len
          (Architecture.badgeWordIf (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 0)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 1)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 2)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext len 3))
    simp only at hK
    rw [hK]
    rw [TCB.ofLinkCode_queueNextCode, hP, hA.frameCapRequestOf,
      hA.capTargetOf]
    rw [hTY]

/-- **The no-link take of a blocked capability-carrying call of more than four
words that transfers, delivered**: as `receiveCallNoLinkTakeCapsTransfer_delivered`,
the caller's overflow slots all reading; the transfer writes no buffer word, so
the overflow words copied after it are the ones the specification held. -/
theorem receiveCallNoLinkTakeCapsTransferLong_delivered (st : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId) (core : Concurrency.CoreId) (s : SeLe4n.ThreadId)
    (sTcb rt : TCB) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendQ.head = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hRT : st.getTcb? receiver = some rt)
    {S0 : SystemState} {d0 : SeLe4n.ThreadId}
    {sgi0 : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hNC : callerLinksNoReply sTcb replyId.isSome = true)
    (hD : endpointReceiveDualOnCore endpointId receiver replyId core st = (S0, .ok (d0, sgi0)))
    {sid : SyscallId}
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext)
      SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
      .transferring sid capAddr mi)
    (hGt : 4 < mi.length)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st s j = .ok w)
    (hF : sTcb.ipcFaultSend = false) :
    ∃ (summary : CapTransferSummary) (st'' : SystemState),
      endpointReceiveDualWithCapsOnCore endpointId receiver replyId core st =
        (st'', .ok (s, summary, none)) ∧
      rendezvousDequeuedCall st'' s = false ∧
      Architecture.stageDeliveredMessage st'' receiver summary.capInfo =
        performCallNoLinkTakeCapsDeliveredLong st endpointId s sTcb.queueNextCode receiver
          mi.length (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 0)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 1)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 2)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 3)
          sTcb.bufferFrame sTcb.bufferRights sTcb.ipcBuffer
          sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
          rt.bufferFrame rt.bufferRights rt.ipcBuffer
          rt.rootNode rt.rootGuard rt.rootGuardSize := by
  obtain ⟨hTake, hDq⟩ := receiveCallNoLinkTake_ok_take st S0 endpointId ep receiver replyId core s
    d0 sTcb sgi0 hE hH hT hNC hD
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE,
      Option.bind_some, hH]
  have hAP := ipcBufferReadsAgree_storePopHead st endpointId false s sTcb.queueNext
  have hReadP : ∀ j, j < mi.length - 4 → ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr
      (storePopHead st endpointId false s sTcb.queueNext) s j = .ok w := fun j hj => by
    rw [hAP.ipcBufferReadMr]; exact hRead j hj
  have hMsg := (blockedSender_of_routedLongTransferring _ s sTcb capAddr mi sid hR hGt hReadP
    hF).2
  have hA := ipcBufferReadsAgree_callNoLinkTakeReady st endpointId s sTcb.queueNext receiver
  generalize hP : storePopHead st endpointId false s sTcb.queueNext = P at hTake hDq hMsg hAP hA
  have hS4 : receiveCallNoLinkTakeState st endpointId s sTcb receiver =
      ((((P.updateTcb s receiverReady).updateTcb s (TCB.inactiveAfterCall true))).updateTcb receiver
        receiverReady).mapTcbInPlace receiver (holdMessage (blockedSenderMessage P s sTcb)) := by
    unfold receiveCallNoLinkTakeState
    rw [hP, SystemState.updateTcb_eq_mapTcbInPlace
        ((P.updateTcb s receiverReady).updateTcb s (TCB.inactiveAfterCall true)) receiver _,
      SystemState.updateTcb_eq_mapTcbInPlace
        ((P.updateTcb s receiverReady).updateTcb s (TCB.inactiveAfterCall true)) receiver _,
      SystemState.mapTcbInPlace_mapTcbInPlace, holdMessage_receiverReady]
  rw [hS4] at hTake hDq
  have hReq : receiveCapRequest st endpointId =
      frameCapRequestOf st sTcb
        (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) := by
    simp only [receiveCapRequest, hSnd, (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT]
    exact (blockedSender_of_routedLongTransferring st s sTcb capAddr mi sid hR hGt hRead hF).1
  obtain ⟨summary, Y1, hTY⟩ := receiveTransferCaps_ok
    (frameCapRequestOf st sTcb (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0))
    (some endpointId) (capTargetOf st rt)
    ((((P.updateTcb s receiverReady).updateTcb s (TCB.inactiveAfterCall true))).updateTcb receiver receiverReady)
  have hTr : receiveTransferCaps (receiveCapRequest st endpointId) (some endpointId)
      (receiverCapTarget? st receiver)
        (((((P.updateTcb s receiverReady).updateTcb s (TCB.inactiveAfterCall true))).updateTcb receiver
          receiverReady).mapTcbInPlace receiver (holdMessage (blockedSenderMessage P s sTcb))) =
        .ok (summary, Y1.mapTcbInPlace receiver (holdMessage (blockedSenderMessage P s sTcb))) := by
    rw [hReq, receiverCapTarget?_eq_capTargetOf hRT,
      receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) receiver _ _ _ _, hTY]
    rfl
  refine ⟨summary, Y1.mapTcbInPlace receiver (holdMessage (blockedSenderMessage P s sTcb)), ?_, ?_, ?_⟩
  · unfold endpointReceiveDualWithCapsOnCore
    rw [hTake]
    simp only [hSnd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hTr]
  · have hK0 := KeepsBindings.refl (((((P.updateTcb s receiverReady).updateTcb s
        (TCB.inactiveAfterCall true))).updateTcb receiver receiverReady).mapTcbInPlace receiver
          (holdMessage (blockedSenderMessage P s sTcb)))
    have hK := receiveTransferCaps_keepsBindings _ _ _ hK0 hTr
    exact rendezvousDequeuedCall_of_keepsBindings hK s hDq
  · have hKY : KeepsBindings ((((P.updateTcb s receiverReady).updateTcb s (TCB.inactiveAfterCall true))).updateTcb
        receiver receiverReady) Y1 :=
      receiveTransferCaps_keepsBindings _ _ _ (KeepsBindings.refl _) hTY
    have hAY : ipcBufferReadsAgree ((((P.updateTcb s receiverReady).updateTcb s
        (TCB.inactiveAfterCall true))).updateTcb receiver receiverReady) P :=
      (ipcBufferReadsAgree_updateTcb _ receiver receiverReady (fun _ => ⟨rfl, rfl⟩)).trans
        ((ipcBufferReadsAgree_updateTcb _ s (TCB.inactiveAfterCall true) (fun _ => ⟨rfl, rfl⟩)).trans
          (ipcBufferReadsAgree_updateTcb _ s receiverReady (fun _ => ⟨rfl, rfl⟩)))
    have hAZ : ipcWordReadsAgree Y1 P :=
      (ipcWordReadsAgree_receiveTransferCaps _ _ _ hTY).trans hAY.words
    have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
    have hFin : finishTakeCapsLong summary.capInfo Y1 s receiver mi.length
        (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 0)
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 1)
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 2)
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 3) =
        deliverLongCapsFrame summary.capInfo Y1
          receiver SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length s
          (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged := by
      unfold finishTakeCapsLong deliverLongCapsFrame
      cases hZ : Y1.getTcb? receiver with
      | none =>
        unfold deliverLongSendFrameWords deliverLongSendFrame
        rw [hZ]
      | some t =>
        have hZ' := hZ
        exact deliverLongSendFrameWords_eq _ receiver SeLe4n.arm64DefaultLayout
          sTcb.registerContext _ s _ _ _ t hZ (ready_of_keepsBindings_receiverReady hKY hZ')
    rw [hMsg, TCB.ipcBadgeView_eq_opt,
      ← deliverLongCapsFrame_eq _ P receiver s SeLe4n.arm64DefaultLayout sTcb.registerContext
        mi.length _ _ summary.capInfo hAZ hSz (by omega), ← hFin]
    unfold performCallNoLinkTakeCapsDeliveredLong
    have hK := capTransferK_eq
      ((((storePopHead st endpointId false s
        (ThreadId.ofLinkCode sTcb.queueNextCode)).updateTcb s receiverReady).updateTcb s
          (TCB.inactiveAfterCall true)).updateTcb receiver receiverReady)
      endpointId sTcb (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0) rt
      (fun i Y => finishTakeCapsLong i Y s receiver mi.length
          (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 0)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 1)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 2)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 3))
    simp only at hK
    rw [hK]
    rw [TCB.ofLinkCode_queueNextCode, hP, hA.frameCapRequestOf,
      hA.capTargetOf]
    rw [hTY]

/-- WS-ZA ZA4.7: **the staged send rendezvous is the delivered one** for a
message of at most four words read in the sender's registers. -/
theorem sendRendezvous_eq_delivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (hSz : Architecture.regMessageLength layout len ≤ 4)
    (hNext : next ≠ some ⟨0⟩) :
    Architecture.stageWokenDelivery
        (clearWokenReceiverStashPure (some r)
          (wakeThread (storeSendRendezvous st endpointId r next
            { registers := Architecture.regMessageBody layout rf len,
              badge := SeLe4n.Badge.opt badgeWord badged }) r core).1)
        (some r) 0 =
      performSendDelivered st endpointId r (ThreadId.linkCode next) layout rf len badgeWord badged
        core := by
  unfold performSendDelivered storeSendRendezvousReady
  rw [Architecture.regMessageFrameW_eq, SeLe4n.ThreadId.ofLinkCode_linkCode _ hNext]
  rw [storeSendRendezvous_eq_with, receiveCompleteTcb_eq_slots, receiveReadyTcb_eq_slots,
    storeSendRendezvousWith_comp _ _ _ _ _ _, storeSendRendezvousWith_comp _ _ _ _ _ _]
  simp only [receiveCompleteSlots, clearMessageSlots]
  rw [wakeThread_msg _ _ _ _ _ _ _, wakeThread_msg _ _ _ _ _ _ _]
  dsimp only
  have hD : ∀ M : IpcMessage,
      TCB.withMessageSlots id (fun _ => some M) (fun _ : UInt64 => 0) =
        holdMessage M ∘ TCB.withMessageSlots id (fun _ => none) (fun _ => 0) := fun _ => rfl
  rw [clearWokenReceiverStashPure_mapTcbInPlace _ _ _ (fun _ => rfl),
    hD, ← SystemState.mapTcbInPlace_mapTcbInPlace,
    Architecture.stageWokenDelivery_some,
    stageDeliveredMessage_holdMessage _ _ _
      (by rw [Architecture.regMessageBody_size]; exact hSz),
    Architecture.returnFrameOfMessage_regMessageBody]
  rfl

/-- WS-ZA ZA6.35: **the staged send rendezvous is the delivered one** for a
message of more than four words, its inline words read in the sender's
registers and the rest in its IPC buffer. -/
theorem sendRendezvous_eq_deliveredLong (st : SystemState) (endpointId : SeLe4n.ObjId)
    (r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (sender : SeLe4n.ThreadId) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : Concurrency.CoreId)
    (hSize : layout.msgRegs.size = 4) (hLen : 4 ≤ len)
    (hNext : next ≠ some ⟨0⟩) :
    Architecture.stageWokenDelivery
        (clearWokenReceiverStashPure (some r)
          (wakeThread (storeSendRendezvous st endpointId r next
            (longSendMessage layout rf st sender len (SeLe4n.Badge.opt badgeWord badged))) r
            core).1)
        (some r) 0 =
      performSendDeliveredLong st endpointId r (ThreadId.linkCode next) layout rf len sender
        badgeWord badged core := by
  unfold performSendDeliveredLong
  rw [deliverLongSendFrame_eq _ st r sender layout rf len badgeWord badged 0
    (ipcBufferReadsAgree_sendWoken st endpointId r _ core).words hSize hLen]
  unfold storeSendRendezvousReady
  rw [SeLe4n.ThreadId.ofLinkCode_linkCode _ hNext]
  rw [storeSendRendezvous_eq_with, receiveCompleteTcb_eq_slots, receiveReadyTcb_eq_slots,
    storeSendRendezvousWith_comp _ _ _ _ _ _, storeSendRendezvousWith_comp _ _ _ _ _ _]
  simp only [receiveCompleteSlots, clearMessageSlots]
  rw [wakeThread_msg _ _ _ _ _ _ _, wakeThread_msg _ _ _ _ _ _ _]
  dsimp only
  have hD : ∀ M : IpcMessage,
      TCB.withMessageSlots id (fun _ => some M) (fun _ : UInt64 => 0) =
        holdMessage M ∘ TCB.withMessageSlots id (fun _ => none) (fun _ => 0) := fun _ => rfl
  rw [clearWokenReceiverStashPure_mapTcbInPlace _ _ _ (fun _ => rfl),
    hD, ← SystemState.mapTcbInPlace_mapTcbInPlace, Architecture.stageWokenDelivery_some]

/-- WS-ZA ZA4.7: a send blocks, and writes only its slots: the sender may be
enqueued (`enqueueAdmits`) and every write stays in place
(`enqueuesInPlace`), the send queue's tail read as its code. -/
@[inline] def sendBlocksFast (st : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (tailCode : UInt64) : Bool :=
  match st.getTcb? sender with
  | some t => enqueueAdmits t && enqueuesInPlaceCode st endpointId sender tailCode
  | none => false

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- WS-ZA ZA4.7: the checked send arm (`dispatchWithCapChecked`'s `.send` case)
for a sender whose saved registers `rf` hold a message of `len` words and no
capability addresses, refusing in the state it was handed
(`endpointSendCheckedArmR_eq`).  It runs no part of the specification's send:
it reads first whether the send's writes can be made, and answers the
specification's refusal with the state it was handed where they cannot
(`endpointSendDualOnCore_rendezvous_refused`,
`endpointSendDualOnCore_block_refused`).  A send to a waiting receiver wakes
the receiver in place and writes the words into its saved registers
(`performSendDelivered`, `sendRendezvous_eq_delivered`); WS-ZA ZA6.35: a send
of more than four words also copies the words past the fourth from the
sender's IPC buffer into the receiver's, word by word
(`performSendDeliveredLong`, `sendRendezvous_eq_deliveredLong`), as seL4's
`copyMRs` does; a send with no receiver waiting blocks in place, its words
left in its registers (`sendBlock_writable_eq`). -/
@[inline] def endpointSendCheckedArmR (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability) :
    RefusalCarrying Unit :=
  fun st =>
    match cap.target with
    | .object epId =>
        if sendDropsMessage ctx (Syscall.wordSendBlocks (callerSyscallWord st tid)) st tid epId then
          .ok ((), st)
        else
        if endpointFlowGate ctx epId (ctx.threadLabelOf tid) (ctx.endpointLabelOf epId) then
        match st.getEndpoint? epId with
        | some ep =>
            match ep.receiveQ.head with
            | some r =>
                match st.getTcb? r with
                | some rt =>
                    if (st.getTcb? tid).isSome && !r.isReserved &&
                        sendNextWritableCode st rt.queueNextCode then
                      if len ≤ 4 then
                        .ok ((), performSendDelivered st epId r rt.queueNextCode layout rf len
                          cap.badgeWord cap.badged executingCore)
                      else
                        .ok ((), performSendDeliveredLong st epId r rt.queueNextCode layout rf len
                          tid cap.badgeWord cap.badged executingCore)
                    else .error (.objectNotFound, st)
                | none => .error (.objectNotFound, st)
            | none =>
                if !tid.isReserved then
                  match st.getTcb? tid with
                  | some t =>
                      if enqueueAdmits t then
                        if sendTailWritableCode st ep.sendTailCode then
                          .ok ((), recordSendCapWords (removeRunnableOnCore
                            (storeSendBlock st epId tid ep.sendTailCode) tid executingCore) tid
                            cap.badgeWord cap.badged (cap.rights.mem .grant)
                            (cap.rights.mem .grantReply))
                        else .error (.objectNotFound, st)
                      else if decide (t.ipcState = .ready) then .error (.illegalState, st)
                      else .error (.alreadyWaiting, st)
                  | none => .error (.objectNotFound, st)
                else .error (.objectNotFound, st)
        | none =>
            if (st.getObject? epId).isSome then .error (.invalidCapability 0, st)
            else .error (.objectNotFound, st)
        else .error (.flowDenied, st)
    | _ => .error (.invalidCapability 0, st)

/-- WS-ZA ZA6.35: **what a send's frame routes as**, read for the sender `tid`
whose saved registers `rf` are: a capability-free send of at most four words,
or a capability-free long send whose overflow slots all read in `st`. -/
def SendFrameRouted (st : SystemState) (tid : SeLe4n.ThreadId) (rf : SeLe4n.RegisterFile)
    (capAddr : SeLe4n.CPtr) (mi : MessageInfo) : Prop :=
  registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .send capAddr mi ∨
    (registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .sendLong capAddr mi ∧
      ∀ j, j < mi.length - 4 →
        ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w) ∨
    ∃ mi0, registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .sendLong capAddr mi0 ∧
      mi = { mi0 with length := 4 } ∧ ∃ j e, j < mi0.length - 4 ∧
        Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .error e

/-- **What a call's frame routes as**, read for the caller `tid` whose saved
registers `rf` are: a capability-free call of at most four words, or a long one
an overflow slot of which does not read in `st`, which the decode clamps to the
registers (`routedClampedSenderFrame`); `mi` is the message info the decode
reads to. -/
def CallFrameRouted (st : SystemState) (tid : SeLe4n.ThreadId) (rf : SeLe4n.RegisterFile)
    (capAddr : SeLe4n.CPtr) (mi : MessageInfo) : Prop :=
  registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .call capAddr mi ∨
    ∃ mi0, registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .callLong capAddr mi0 ∧
      mi = { mi0 with length := 4 } ∧ ∃ j e, j < mi0.length - 4 ∧
        Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .error e

/-- A routed call's frame is its inline words. -/
theorem CallFrameRouted.frame {st : SystemState} {tid : SeLe4n.ThreadId}
    {rf : SeLe4n.RegisterFile} {capAddr : SeLe4n.CPtr} {mi : MessageInfo}
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : CallFrameRouted st tid rf capAddr mi) :
    (∀ endpointId badge grant grantReply, sendCapRequest st endpointId tid (.frame badge grant grantReply) = none) ∧
      ∀ badge grant grantReply, (st.getTcb? tid).isSome = true →
        sendPayloadMessage st tid (.frame badge grant grantReply) =
          { registers := Architecture.regMessageBody SeLe4n.arm64DefaultLayout rf mi.length,
            badge := badge } := by
  rcases hR with hR | ⟨mi0, hR, rfl, hUn⟩
  · exact routedSenderFrame st tid rf capAddr mi hFrame (.inr hR)
  · exact routedClampedSenderFrame st tid rf capAddr mi0 hFrame (.inr hR) hUn

/-- A routed frame asks to transfer no capability. -/
theorem SendFrameRouted.capRequest {st : SystemState} {tid : SeLe4n.ThreadId}
    {rf : SeLe4n.RegisterFile} {capAddr : SeLe4n.CPtr} {mi : MessageInfo}
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : SendFrameRouted st tid rf capAddr mi) :
    ∀ endpointId badge grant grantReply, sendCapRequest st endpointId tid (.frame badge grant grantReply) = none := by
  rcases hR with hR | ⟨hR, hRead⟩ | ⟨mi0, hR, -, hUn⟩
  · exact (routedSenderFrame st tid rf capAddr mi hFrame (.inl hR)).1
  · exact (routedLongSenderFrame st tid rf capAddr mi hFrame hR hRead).1
  · exact (routedClampedSenderFrame st tid rf capAddr mi0 hFrame (.inl hR) hUn).1

/-- The fast send arm is the general one for a sender whose saved registers
`rf` route as a capability-free send (`SendFrameRouted`): the words it writes
in place are the words the specification's send reads from that frame
(`routedSenderFrame`, `routedLongSenderFrame`). -/
theorem endpointSendCheckedArmR_eq_general (ctx : LabelingContext)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability)
    (st : SystemState)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : SendFrameRouted st tid rf capAddr mi) :
    endpointSendCheckedArmR ctx SeLe4n.arm64DefaultLayout rf mi.length tid executingCore cap st =
      endpointSendCheckedArmGeneralR ctx tid executingCore cap st := by
  have hReq := SendFrameRouted.capRequest hFrame hR
  unfold endpointSendCheckedArmR endpointSendCheckedArmGeneralR
  split
  · next epId hTgt =>
    simp only
    by_cases hD : sendDropsMessage ctx (Syscall.wordSendBlocks (callerSyscallWord st tid)) st tid
        epId = true
    · simp only [hD, ↓reduceIte]
    rw [if_neg hD, if_neg hD]
    unfold endpointSendCrossCoreDispatchChecked
    cases hFlow : endpointFlowGate ctx epId (ctx.threadLabelOf tid)
        (ctx.endpointLabelOf epId) with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
    simp only [↓reduceIte]
    rw [endpointSendDualWithCapsOnCore_no_caps _ _ _ _ _ (hReq _ _ _ _)]
    cases hE : st.getEndpoint? epId with
    | none =>
      unfold endpointSendDualOnCore
      simp only [hE]
      split <;> rfl
    | some ep =>
      simp only [Option.bind_some]
      cases hH : ep.receiveQ.head with
      | some r =>
        simp only
        cases hT : st.getTcb? r with
        | none =>
          rw [endpointSendDualOnCore_rendezvous_refused st epId ep tid r _ executingCore hE hH
            (by simp [sendRendezvousWritable, hT])]
          rfl
        | some rt =>
          simp only
          cases hW : ((st.getTcb? tid).isSome && !r.isReserved &&
              sendNextWritableCode st rt.queueNextCode) with
          | false =>
            rw [endpointSendDualOnCore_rendezvous_refused st epId ep tid r _ executingCore
              hE hH (by
                simpa [sendRendezvousWritable, hT, sendNextWritableCode_eq,
                  TCB.ofLinkCode_queueNextCode] using hW)]
            rfl
          | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW
          obtain ⟨⟨hS, hRes⟩, hNx⟩ := hW
          rw [sendNextWritableCode_eq, TCB.ofLinkCode_queueNextCode] at hNx
          rw [endpointSendDualOnCore_rendezvous_writable st epId ep tid r rt _ executingCore
            hE hH hT hS hRes hNx]
          simp only [Except.map]
          split
          · next hShort =>
            rcases hR with hR | ⟨hR, _⟩ | ⟨mi0, hR, hMi, hUn⟩
            · have hMsg := (routedSenderFrame st tid rf capAddr mi hFrame (.inl hR)).2
              have hSz : Architecture.regMessageLength SeLe4n.arm64DefaultLayout mi.length ≤ 4 := by
                unfold Architecture.regMessageLength; omega
              rw [hMsg _ _ _ hS, ← TCB.linkCode_queueNext,
                ← sendRendezvous_eq_delivered (hNext := TCB.queueNext_ne_reserved _) _ _ _ _ _ _ _ _ _ _ hSz]
              rfl
            · have hGt := (decodeSyscallArgsFromState_of_routedSendLong st tid _ rf 32 capAddr
                mi hR).1
              have hSz4 : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
              rw [hSz4] at hGt
              exact absurd hShort (by omega)
            · subst hMi
              have hMsg := (routedClampedSenderFrame st tid rf capAddr mi0 hFrame (.inl hR) hUn).2
              have hSz : Architecture.regMessageLength SeLe4n.arm64DefaultLayout 4 ≤ 4 := by
                unfold Architecture.regMessageLength; omega
              rw [hMsg _ _ _ hS, ← TCB.linkCode_queueNext,
                ← sendRendezvous_eq_delivered (hNext := TCB.queueNext_ne_reserved _) _ _ _ _ _ _ _ _ _ _ hSz]
              rfl
          · next hLong =>
            rcases hR with hR | ⟨hR, hRead⟩ | ⟨mi0, -, hMi, -⟩
            · exact absurd (Nat.le_trans
                (registerRoutedSyscall_send_length _ rf 32 capAddr mi hR) (by decide)) hLong
            · have hMsg := (routedLongSenderFrame st tid rf capAddr mi hFrame hR hRead).2
              rw [hMsg _ _ _ hS, ← TCB.linkCode_queueNext,
                ← sendRendezvous_eq_deliveredLong (hNext := TCB.queueNext_ne_reserved _) _ _ _ _ _ _ _ _ _ _ _ rfl (by omega)]
              rfl
            · subst hMi; exact absurd (Nat.le_refl 4) hLong
      | none =>
        simp only
        have hTl : SeLe4n.ThreadId.ofLinkCode ep.sendTailCode = ep.sendQ.tail := rfl
        by_cases hW : sendBlockWritable st tid ep.sendQ.tail = true
        · unfold sendBlockWritable at hW
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW
          obtain ⟨hRes, hW⟩ := hW
          cases hT : st.getTcb? tid with
          | none => rw [hT] at hW; cases hW
          | some t =>
            rw [hT] at hW
            simp only [Bool.and_eq_true] at hW
            obtain ⟨hA, hTlW⟩ := hW
            rw [← hTl, ← sendTailWritableCode_eq] at hTlW
            simp only [hRes, Bool.not_false, ↓reduceIte, hA, hTlW]
            rw [sendBlock_writable_eq _ _ _ _ _ ep t
                ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE) hH
                ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hA hRes
                (by rw [← hTl, ← sendTailWritableCode_eq]; exact hTlW),
              recordSendCapWords_eq]
            rfl
        · rw [endpointSendDualOnCore_block_refused st epId ep tid _ executingCore hE hH
            (by simpa using hW)]
          simp only [Bool.not_eq_true] at hW
          unfold sendBlockWritable at hW
          unfold sendBlockRefusal
          cases hRes : tid.isReserved with
          | true => rfl
          | false =>
            simp only [hRes, Bool.not_false, Bool.true_and] at hW
            simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
            cases hT : st.getTcb? tid with
            | none => rfl
            | some t =>
              rw [hT] at hW
              simp only
              cases hA : enqueueAdmits t with
              | true =>
                simp only [hA, Bool.true_and] at hW
                rw [← hTl, ← sendTailWritableCode_eq] at hW
                have hRdy : decide (t.ipcState = .ready) = true := by
                  simp only [enqueueAdmits, Bool.and_eq_true] at hA; exact hA.1.1.1
                simp only [hW, hRdy, ↓reduceIte, Bool.false_eq_true]
                rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                split <;> rfl
  · rfl

/-- The fast send arm is the specification's for a sender whose saved
registers `rf` route as a capability-free send of `mi.length` words. -/
theorem endpointSendCheckedArmR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) (st : SystemState)
    (hSend : decoded.syscallId = .send)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : SendFrameRouted st tid rf capAddr mi) :
    endpointSendCheckedArmR ctx SeLe4n.arm64DefaultLayout rf mi.length tid executingCore cap st =
      RefusalCarrying.ofKernel (dispatchWithCapChecked ctx decoded tid executingCore gate cap)
        st := by
  rw [endpointSendCheckedArmR_eq_general ctx rf capAddr mi tid executingCore cap st hFrame hR]
  exact endpointSendCheckedArmGeneralR_eq ctx decoded tid executingCore gate cap st hSend
    (SendFrameRouted.capRequest hFrame hR)

/-- The receiver a send's content reaches, read from the pre-state before the
arm: the head of the receive queue of the endpoint its capability names
(`senderTaintEdges`), as its code (`SeLe4n.ThreadId.optCode`), so the value
held across the arm is a word, not an `Option` cell. -/
@[inline] def sendTaintHeadCode (st : SystemState) (cap : Capability) : UInt64 :=
  match cap.target with
  | .object epId =>
      match st.getEndpoint? epId with
      | some ep => ep.recvHeadCode
      | none => 0
  | _ => 0

theorem sendTaintStep_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult)
    (hSend : decoded.syscallId = .send ∨ decoded.syscallId = .call)
    (preEpoch : Nat) (preLength : Nat) (wT : TaintWords)
    (hT : wT.decode = st.declassificationTaint tid.toObjId) (post : SystemState) :
    applySyscallTaintAfter (syscallTaintPlan st tid decoded) preEpoch preLength
        st.declassificationTaint post =
      (match syscallOperandCap? st tid decoded.capAddr with
        | some cap => sendTaintStep (sendTaintHeadCode st cap) tid wT post
        | none => post) := by
  rcases hSend with hSend | hSend <;>
  simp only [syscallTaintPlan, contentFlowClass, hSend, contentFlowEdges, replyRecvOperandFreeEdges, reduceCtorEq, ↓reduceIte, contentFlowClears,
    contentFlowBypassed] <;>
  rcases syscallOperandCap? st tid decoded.capAddr with _ | cap <;>
  first
  | simp [applySyscallTaintAfter, syscallRecordsDeclassification,
      applyOrigination, applyTaintStep]; done
  | cases hTgt : cap.target with
    | object epId =>
      simp only [sendTaintHeadCode, senderTaintEdges, hTgt]
      cases st.getEndpoint? epId with
      | none =>
        simp [sendTaintStep, applySyscallTaintAfter, syscallRecordsDeclassification,
          applyOrigination, applyTaintStep]
      | some ep =>
        simp only [Option.bind_some, ← Endpoint.ofLinkCode_recvHeadCode]
        generalize ep.recvHeadCode = k
        by_cases hk : k = 0 <;>
          simp [sendTaintStep, SeLe4n.ThreadId.ofLinkCode, applySyscallTaintAfter,
            syscallRecordsDeclassification, applyOrigination, applyTaintStep,
            joinTaintAt_toWords_of_decode _ _ hT, hk]
    | _ =>
      simp [hTgt, sendTaintHeadCode, sendTaintStep, applySyscallTaintAfter,
        syscallRecordsDeclassification, applyOrigination, applyTaintStep]

/-- The send's slot check, gate, arm and taint step on the capability its
operand resolved to, every refusal carrying the state it was handed
(`sendOperandArmThenTaintR_eq`). -/
@[inline] def sendOperandArmThenTaintR (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (requiredRight : Option AccessRight)
    (operand : Option Capability) : RefusalCarrying Unit :=
  fun st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
        if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
        else if !syscallTargetAccepted .send st cap then .error (.invalidCapability 0, st)
        else if cap.admitsRight requiredRight then
          let headCode := sendTaintHeadCode st cap
          withTaintWordsAt st tid.toObjId fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
          match endpointSendCheckedArmR ctx layout rf len tid executingCore cap st with
          | .error refusal => .error refusal
          | .ok ((), stPost) => .ok ((), sendTaintStep headCode tid ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ stPost)
        else .error (syscallMissingRightError .send, st)

theorem sendOperandArmThenTaintR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate)
    (preEpoch : Nat) (preLength : Nat)
    (st : SystemState) (ref : CSpaceAddr)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hSend : decoded.syscallId = .send)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : SendFrameRouted st tid rf capAddr mi)
    (hRef : gate.lookupSlot st = .ok ref)
    (hOperand : syscallOperandCap? st tid decoded.capAddr = SystemState.lookupSlotCap st ref) :
    sendOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout rf mi.length tid executingCore
        gate.requiredRight
        (SystemState.lookupSlotCap st ref) st =
      RefusalCarrying.ofKernel (dispatchCheckedArmThenTaint ctx decoded tid executingCore gate none
        (syscallTaintPlan st tid decoded) preEpoch preLength st.declassificationTaint) st := by
  simp only [dispatchCheckedArmThenTaint_of_ne (decoded := decoded) (by rw [hSend]; decide), RefusalCarrying.ofKernel,
    hSend, syscallInvokeTyped, syscallResolveCap, hRef]
  simp only [sendTaintStep_eq st tid decoded (.inl hSend) (wT := st.taintWordsAt tid.toObjId)
    (hT := decode_taintWordsAt st _), hOperand]
  generalize SystemState.lookupSlotCap st ref = operand
  rcases operand with _ | cap
  · rfl
  · simp only [sendOperandArmThenTaintR]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    · by_cases hType : syscallTargetAccepted .send st cap = false
      · simp only [hIdle, hType, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      replace hType : syscallTargetAccepted .send st cap = true := by simpa using hType
      by_cases hRight : cap.admitsRight gate.requiredRight = true
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true, withTaintWordsAt_eq,
          TaintWords.mk_fields]
        rw [endpointSendCheckedArmR_eq ctx decoded tid executingCore gate cap rf capAddr mi st
          hSend hFrame hR]
        simp only [RefusalCarrying.ofKernel]
        rcases dispatchWithCapChecked ctx decoded tid executingCore gate cap st with
          _ | ⟨⟨⟩, stPost⟩ <;> rfl
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]

/-- The send's dispatch for a sender whose saved registers hold its message and
no capability addresses: `dispatchOperandCheckedR` with the send's arm
(`dispatchSendCheckedR_eq`).

A specification: the compiled entry runs the arm out of line
(`syscallEntryRoutedK`), so no code is generated for it. -/
noncomputable def dispatchSendCheckedR (ctx : LabelingContext) (capAddr : SeLe4n.CPtr)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (xc : Nat) : RefusalCarrying Unit :=
  dispatchOperandCheckedR capAddr tid executingCore xc
    (sendOperandArmThenTaintR ctx layout rf len tid executingCore (syscallRequiredRight .send))

theorem dispatchSendCheckedR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (st : SystemState)
    (hSend : decoded.syscallId = .send)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : SendFrameRouted st tid rf capAddr mi) :
    dispatchSendCheckedR ctx decoded.capAddr SeLe4n.arm64DefaultLayout rf mi.length tid
        executingCore (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) st =
      RefusalCarrying.ofKernel (dispatchSyscallChecked ctx decoded tid executingCore) st := by
  apply dispatchOperandCheckedR_eq_at ctx decoded tid executingCore _ (by rw [hSend]; decide) st
    (hNR := by rw [hSend]; decide)
  intro tcb ref hTcb hRef
  have hArm := sendOperandArmThenTaintR_eq ctx decoded tid executingCore
    { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
    st.declassificationAuditEpoch st.declassificationAudit.length
    st ref rf capAddr mi hSend hFrame hR hRef
    (syscallOperandCap?_of_resolved st tid _ tcb ref hTcb hRef)
  simp only [hSend] at hArm ⊢
  exact hArm

/-- The checked call arm (`dispatchWithCapChecked`'s `.call` case) through the
specification's dispatch, refusing in the state it was handed
(`endpointCallCheckedArmGeneralR_eq`).  As the specification's, it is handed
only the capability's badge and grant right: the words are read from the
caller's frame.

A specification: every compiled call arm writes each shape in place and never
reaches it (`endpointCallCheckedArmR`, `endpointCallLongCheckedArmR`,
`endpointCallCapsCheckedArmR`), so no code is generated for it. -/
noncomputable def endpointCallCheckedArmGeneralR (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (cap : Capability) : RefusalCarrying Unit :=
  fun st =>
    match cap.target with
    | .object epId =>
        let woken? := (st.getEndpoint? epId).bind (·.receiveQ.head)
        match endpointCallCrossCoreDispatchChecked ctx epId tid
            (.frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply))
            executingCore st with
        | (st', .ok (summary, _)) =>
            .ok ((), Architecture.stageWokenDelivery st' woken? summary.capInfo)
        | (_, .error e) => .error (e, st)
    | _ => .error (.invalidCapability 0, st)

theorem endpointCallCheckedArmGeneralR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (hCall : decoded.syscallId = .call) :
    endpointCallCheckedArmGeneralR ctx tid executingCore cap =
      RefusalCarrying.ofKernel (dispatchWithCapChecked ctx decoded tid executingCore gate cap) := by
  funext st
  simp only [endpointCallCheckedArmGeneralR, RefusalCarrying.ofKernel, dispatchWithCapChecked,
    dispatchCapabilityOnly, hCall]
  cases cap.target with
  | object epId =>
    simp only
    rcases endpointCallCrossCoreDispatchChecked ctx epId tid
        (.frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply)) executingCore st with
      ⟨st', _ | ⟨summary, sgi⟩⟩ <;> rfl
  | _ => rfl

/-- The checked call arm (`dispatchWithCapChecked`'s `.call` case) for a
caller whose saved registers `rf` hold a message of `len` words, at most the
four message registers, and no capability addresses, refusing in the state it
was handed (`endpointCallCheckedArmR_eq`).  The flow gate is asked first, as
the specification's checked dispatch asks it; then every shape is written in
place, its refusal read off the entry state before any write (the seL4
decode/perform split), and no shape falls back to the specification:

* a rendezvous that links no reply: the caller a thread and the receive
  queue's pop writable (`endpointCallOnCore_noLink_refused`), then the send
  rendezvous, the wake, the caller's `Inactive` deschedule and the receiver's
  frame (`performCallNoReplyDelivered`, for every queue shape:
  `endpointCallCrossCoreDispatch_noLink_writable`);
* a rendezvous that links the receiver's stashed reply: the link's and the
  donation's refusal read off the entry state (`callDispatchLinkRefusal?`),
  then the rendezvous and the in-place donation (`callLinkDelivered`);
* no receiver waiting: the block's refusal (`sendBlockRefusal`), then the
  enqueue and block, the words left in the caller's registers
  (`callBlock_writable_eq`);
* no endpoint: `invalidCapability` for an object of another kind, else
  `objectNotFound` (`endpointCallOnCore_noEndpoint`). -/
@[inline] def endpointCallCheckedArmR (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability) :
    RefusalCarrying Unit :=
  fun st =>
    match cap.target with
    | .object epId =>
        if endpointFlowGate ctx epId (ctx.threadLabelOf tid) (ctx.endpointLabelOf epId) then
        match st.getEndpoint? epId with
        | some ep =>
            match ep.receiveQ.head with
            | some r =>
                match st.getTcb? r with
                | some rt =>
                    if callLinksNoReply cap.canLinkReply rt then
                      if (lookupTcb st tid).isSome && !r.isReserved &&
                          sendNextWritableCode st rt.queueNextCode then
                        let f := Architecture.regMessageFrameW layout rf len cap.badgeWord
                          cap.badged
                        .ok ((), performCallNoReplyDelivered st epId tid r rt.queueNextCode
                          executingCore f.x0 f.x1 f.x2 f.x3 f.x4 f.x5)
                      else .error (.objectNotFound, st)
                    else
                      match callDispatchLinkRefusal? st tid r rt ⟨rt.pendingReceiveReplyCode⟩ with
                      | some e => .error (e, st)
                      | none =>
                          .ok ((), callLinkDelivered st epId tid r rt ⟨rt.pendingReceiveReplyCode⟩
                            layout rf len cap.badgeWord cap.badged executingCore)
                | none => .error (.objectNotFound, st)
            | none =>
                if !tid.isReserved then
                  match st.getTcb? tid with
                  | some t =>
                      if enqueueAdmits t then
                        if sendTailWritableCode st ep.sendTailCode then
                          .ok ((), recordSendCapWords (removeRunnableOnCore
                            (storeCallBlock st epId tid ep.sendTailCode) tid executingCore) tid
                            cap.badgeWord cap.badged (cap.rights.mem .grant)
                            (cap.rights.mem .grantReply))
                        else .error (.objectNotFound, st)
                      else if decide (t.ipcState = .ready) then .error (.illegalState, st)
                      else .error (.alreadyWaiting, st)
                  | none => .error (.objectNotFound, st)
                else .error (.objectNotFound, st)
        | none =>
            if (st.getObject? epId).isSome then .error (.invalidCapability 0, st)
            else .error (.objectNotFound, st)
        else .error (.flowDenied, st)
    | _ => .error (.invalidCapability 0, st)

/-- The fast call arm is the general one for a caller whose saved registers
`rf` route as a capability-free call: the words it writes in place are the
words the specification's call reads from that frame (`routedSenderFrame`). -/
theorem endpointCallCheckedArmR_eq_general (ctx : LabelingContext)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability)
    (st : SystemState)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : CallFrameRouted st tid rf capAddr mi) :
    endpointCallCheckedArmR ctx SeLe4n.arm64DefaultLayout rf mi.length tid executingCore cap st =
      endpointCallCheckedArmGeneralR ctx tid executingCore cap st := by
  obtain ⟨hReq, hMsg⟩ := CallFrameRouted.frame hFrame hR
  have hSz : Architecture.regMessageLength SeLe4n.arm64DefaultLayout mi.length ≤ 4 := by
    have h4 : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
    unfold Architecture.regMessageLength; rw [h4]; omega
  unfold endpointCallCheckedArmR endpointCallCheckedArmGeneralR
  split
  · next epId hTgt =>
    simp only
    unfold endpointCallCrossCoreDispatchChecked
    cases hFlow : endpointFlowGate ctx epId (ctx.threadLabelOf tid)
        (ctx.endpointLabelOf epId) with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
    simp only [↓reduceIte]
    have hReq' := hReq epId cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply)
    cases hE : st.getEndpoint? epId with
    | none =>
      rw [endpointCallCrossCoreDispatch_of_error
        (endpointCallOnCore_noEndpoint st epId tid _ executingCore hE)]
      dsimp only
      split <;> rfl
    | some ep =>
      dsimp only
      simp only [Option.bind_some]
      cases hH : ep.receiveQ.head with
      | some r =>
        simp only
        cases hT : st.getTcb? r with
        | none =>
          rw [endpointCallCrossCoreDispatch_of_error
            (endpointCallOnCore_noLink_refused st epId ep tid r _ executingCore hE hH
              (by simp [callRendezvousLinks, hT]) (by simp [hT]))]
        | some rt =>
          simp only
          by_cases hNL : callLinksNoReply cap.canLinkReply rt = true
          · rw [if_pos hNL]
            have hLinks := callRendezvousLinks_false_of
              (payload := .frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply))
              hT hNL
            cases hW : ((lookupTcb st tid).isSome && !r.isReserved &&
                sendNextWritableCode st rt.queueNextCode) with
            | false =>
              rw [endpointCallCrossCoreDispatch_of_error
                (endpointCallOnCore_noLink_refused st epId ep tid r _ executingCore hE hH hLinks
                  (by simpa [hT, sendNextWritableCode_eq, TCB.ofLinkCode_queueNextCode] using hW))]
              rfl
            | true =>
              simp only [↓reduceIte]
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW
              obtain ⟨⟨hS, hRes⟩, hNx⟩ := hW
              rw [sendNextWritableCode_eq, TCB.ofLinkCode_queueNextCode] at hNx
              rw [endpointCallCrossCoreDispatch_noLink_writable st epId ep tid r rt _ executingCore
                hReq' hE hH hT hLinks hRes hNx hS]
              simp only
              rw [hMsg cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply)
                (getTcb?_isSome_of_lookupTcb hS)]
              have hRdy := storeCallNoReplyReady_ready_of_tcb st epId tid r rt true executingCore hT
              rw [← TCB.linkCode_queueNext] at hRdy ⊢
              rw [← stageWokenDelivery_callNoReply (hNext := TCB.queueNext_ne_reserved _) _ _ _ _ _ _ _ _ _ _ _ hSz hRdy]
              rfl
          · rw [if_neg hNL]
            have hLR : cap.canLinkReply = true ∧ rt.pendingReceiveReplyCode ≠ 0 := by
              unfold callLinksNoReply at hNL
              simp only [Bool.not_eq_true', ne_eq, Bool.and_eq_false_iff] at hNL ⊢
              revert hNL; cases cap.canLinkReply <;> simp
            obtain ⟨hGr, hNz⟩ := hLR
            have hRid : rt.pendingReceiveReply = some ⟨rt.pendingReceiveReplyCode⟩ :=
              (SeLe4n.ReplyId.ofLinkCode_eq_some_iff _ _).mpr ⟨hNz, rfl⟩
            have hLk : callRendezvousLinks st r
                (.frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply)) = true := by
              rw [callRendezvousLinks_of_stash _ hT hRid]; exact hGr
            have hRef := endpointCallCrossCoreDispatch_link_refusal (core := executingCore) hE hH hT
              hRid hLk hReq'
            cases hD : endpointCallCrossCoreDispatch epId tid
                (.frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply))
                executingCore st with
            | mk S res =>
            rw [hD] at hRef
            cases res with
            | error e =>
              simp only [refusalOf] at hRef
              rw [← hRef]
            | ok p =>
              obtain ⟨summary, sgi⟩ := p
              simp only [refusalOf] at hRef
              rw [← hRef]
              obtain ⟨hNe, hRR, hCR, hS⟩ := callDispatchLinkRefusal?_none hRef.symm
              obtain ⟨rfl, rfl, -⟩ := endpointCallCrossCoreDispatch_link_ok hE hH hT hRid hLk hReq' hD
              rw [hMsg cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply) hS,
                callLinkDelivered_eq _ _ _ _ _ _ _ _ _ _ _ _ hT hRR hCR hNe]
              rfl
      | none =>
        simp only
        have hNoRecv : (match st.getEndpoint? epId with
            | some ep => ep.receiveQ.head | none => none) = none := by
          rw [hE]; exact hH
        rw [endpointCallCrossCoreDispatch_no_receiver _ _ _ _ _ hNoRecv,
          endpointCallWithCapsOnCore_no_caps _ _ _ _ _ hReq']
        have hTl : SeLe4n.ThreadId.ofLinkCode ep.sendTailCode = ep.sendQ.tail := rfl
        by_cases hW : sendBlockWritable st tid ep.sendQ.tail = true
        · unfold sendBlockWritable at hW
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW
          obtain ⟨hRes, hW⟩ := hW
          cases hT : st.getTcb? tid with
          | none => rw [hT] at hW; cases hW
          | some t =>
            rw [hT] at hW
            simp only [Bool.and_eq_true] at hW
            obtain ⟨hA, hTlW⟩ := hW
            rw [← hTl, ← sendTailWritableCode_eq] at hTlW
            simp only [hRes, Bool.not_false, ↓reduceIte, hA, hTlW]
            rw [callBlock_writable_eq _ _ _ _ _ ep t
                ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE) hH
                ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hA hRes
                (by rw [← hTl, ← sendTailWritableCode_eq]; exact hTlW),
              recordSendCapWords_eq]
            rfl
        · rw [endpointCallOnCore_block_refused st epId ep tid _ executingCore hE hH
            (by simpa using hW)]
          simp only [Bool.not_eq_true] at hW
          unfold sendBlockWritable at hW
          unfold sendBlockRefusal
          cases hRes : tid.isReserved with
          | true => rfl
          | false =>
            simp only [hRes, Bool.not_false, Bool.true_and] at hW
            simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
            cases hT : st.getTcb? tid with
            | none => rfl
            | some t =>
              rw [hT] at hW
              simp only
              cases hA : enqueueAdmits t with
              | true =>
                simp only [hA, Bool.true_and] at hW
                rw [← hTl, ← sendTailWritableCode_eq] at hW
                have hRdy : decide (t.ipcState = .ready) = true := by
                  simp only [enqueueAdmits, Bool.and_eq_true] at hA; exact hA.1.1.1
                simp only [hW, hRdy, ↓reduceIte, Bool.false_eq_true]
                rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                split <;> rfl
  · next hTgt =>
    rfl

/-- The fast call arm is the specification's for a caller whose saved
registers `rf` route as a capability-free call of `mi.length` words. -/
theorem endpointCallCheckedArmR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) (st : SystemState)
    (hCall : decoded.syscallId = .call)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : CallFrameRouted st tid rf capAddr mi) :
    endpointCallCheckedArmR ctx SeLe4n.arm64DefaultLayout rf mi.length tid executingCore cap st =
      RefusalCarrying.ofKernel (dispatchWithCapChecked ctx decoded tid executingCore gate cap)
        st := by
  rw [endpointCallCheckedArmR_eq_general ctx rf capAddr mi tid executingCore cap st hFrame hR,
    endpointCallCheckedArmGeneralR_eq ctx decoded tid executingCore gate cap hCall]

/-- The call's slot check, gate, arm and taint step on the capability its
operand resolved to; a call moves content as a send does (`sendTaintStep`).
Every refusal carries the state it was handed (`callOperandArmThenTaintR_eq`). -/
@[inline] def callOperandArmThenTaintR (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (requiredRight : Option AccessRight)
    (operand : Option Capability) : RefusalCarrying Unit :=
  fun st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
        if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
        else if !syscallTargetAccepted .call st cap then .error (.invalidCapability 0, st)
        else if cap.admitsRight requiredRight then
          let headCode := sendTaintHeadCode st cap
          withTaintWordsAt st tid.toObjId fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
          match endpointCallCheckedArmR ctx layout rf len tid executingCore cap st with
          | .error refusal => .error refusal
          | .ok ((), stPost) => .ok ((), sendTaintStep headCode tid ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ stPost)
        else .error (syscallMissingRightError .call, st)

theorem callOperandArmThenTaintR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate)
    (preEpoch : Nat) (preLength : Nat)
    (st : SystemState) (ref : CSpaceAddr)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hCall : decoded.syscallId = .call)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : CallFrameRouted st tid rf capAddr mi)
    (hRef : gate.lookupSlot st = .ok ref)
    (hOperand : syscallOperandCap? st tid decoded.capAddr = SystemState.lookupSlotCap st ref) :
    callOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout rf mi.length tid executingCore
        gate.requiredRight
        (SystemState.lookupSlotCap st ref) st =
      RefusalCarrying.ofKernel (dispatchCheckedArmThenTaint ctx decoded tid executingCore gate none
        (syscallTaintPlan st tid decoded) preEpoch preLength st.declassificationTaint) st := by
  simp only [dispatchCheckedArmThenTaint_of_ne (decoded := decoded) (by rw [hCall]; decide), RefusalCarrying.ofKernel,
    hCall, syscallInvokeTyped, syscallResolveCap, hRef]
  simp only [sendTaintStep_eq st tid decoded (.inr hCall) (wT := st.taintWordsAt tid.toObjId)
    (hT := decode_taintWordsAt st _), hOperand]
  generalize SystemState.lookupSlotCap st ref = operand
  rcases operand with _ | cap
  · rfl
  · simp only [callOperandArmThenTaintR]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    · by_cases hType : syscallTargetAccepted .call st cap = false
      · simp only [hIdle, hType, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      replace hType : syscallTargetAccepted .call st cap = true := by simpa using hType
      by_cases hRight : cap.admitsRight gate.requiredRight = true
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true, withTaintWordsAt_eq,
          TaintWords.mk_fields]
        rw [endpointCallCheckedArmR_eq ctx decoded tid executingCore gate cap rf capAddr mi st
          hCall hFrame hR]
        simp only [RefusalCarrying.ofKernel]
        rcases dispatchWithCapChecked ctx decoded tid executingCore gate cap st with
          _ | ⟨⟨⟩, stPost⟩ <;> rfl
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]

/-- The call's dispatch for a caller whose saved registers hold its message
and no capability addresses: `dispatchOperandCheckedR` with the call's arm
(`dispatchCallCheckedR_eq`).

A specification: the compiled entry runs the arm out of line
(`syscallEntryRoutedK`), so no code is generated for it. -/
noncomputable def dispatchCallCheckedR (ctx : LabelingContext) (capAddr : SeLe4n.CPtr)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (xc : Nat) : RefusalCarrying Unit :=
  dispatchOperandCheckedR capAddr tid executingCore xc
    (callOperandArmThenTaintR ctx layout rf len tid executingCore (syscallRequiredRight .call))

theorem dispatchCallCheckedR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (st : SystemState)
    (hCall : decoded.syscallId = .call)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : CallFrameRouted st tid rf capAddr mi) :
    dispatchCallCheckedR ctx decoded.capAddr SeLe4n.arm64DefaultLayout rf mi.length tid
        executingCore (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) st =
      RefusalCarrying.ofKernel (dispatchSyscallChecked ctx decoded tid executingCore) st := by
  apply dispatchOperandCheckedR_eq_at ctx decoded tid executingCore _ (by rw [hCall]; decide) st
    (hNR := by rw [hCall]; decide)
  intro tcb ref hTcb hRef
  have hArm := callOperandArmThenTaintR_eq ctx decoded tid executingCore
    { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
    st.declassificationAuditEpoch st.declassificationAudit.length
    st ref rf capAddr mi hCall hFrame hR hRef
    (syscallOperandCap?_of_resolved st tid _ tcb ref hTcb hRef)
  simp only [hCall] at hArm ⊢
  exact hArm

/-! ### The long call -/

/-- The checked call arm for a caller whose saved registers `rf` hold a message
of `len` words, more than four, and no capability addresses, refusing in the
state it was handed (`endpointCallLongCheckedArmR_eq`).  Every shape is the
short arm's (`endpointCallCheckedArmR`), flow gate first and no fallback to the
specification; a rendezvous writes the inline words into the receiver's saved
registers and copies the rest from the caller's IPC buffer into the receiver's,
word by word (`performCallNoReplyDeliveredLong`, `callLinkDeliveredLong`), as
seL4's `copyMRs` does. -/
@[inline] def endpointCallLongCheckedArmR (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability) :
    RefusalCarrying Unit :=
  fun st =>
    match cap.target with
    | .object epId =>
        if endpointFlowGate ctx epId (ctx.threadLabelOf tid) (ctx.endpointLabelOf epId) then
        match st.getEndpoint? epId with
        | some ep =>
            match ep.receiveQ.head with
            | some r =>
                match st.getTcb? r with
                | some rt =>
                    if callLinksNoReply cap.canLinkReply rt then
                      if (lookupTcb st tid).isSome && !r.isReserved &&
                          sendNextWritableCode st rt.queueNextCode then
                        .ok ((), performCallNoReplyDeliveredLong st epId tid r rt.queueNextCode
                          len cap.badgeWord cap.badged executingCore
                          (Architecture.regMessageWord layout rf len 0)
                          (Architecture.regMessageWord layout rf len 1)
                          (Architecture.regMessageWord layout rf len 2)
                          (Architecture.regMessageWord layout rf len 3))
                      else .error (.objectNotFound, st)
                    else
                      match callDispatchLinkRefusal? st tid r rt ⟨rt.pendingReceiveReplyCode⟩ with
                      | some e => .error (e, st)
                      | none =>
                          .ok ((), callLinkDeliveredLong st epId tid r rt
                            ⟨rt.pendingReceiveReplyCode⟩ layout rf len cap.badgeWord cap.badged
                            executingCore)
                | none => .error (.objectNotFound, st)
            | none =>
                if !tid.isReserved then
                  match st.getTcb? tid with
                  | some t =>
                      if enqueueAdmits t then
                        if sendTailWritableCode st ep.sendTailCode then
                          .ok ((), recordSendCapWords (removeRunnableOnCore
                            (storeCallBlock st epId tid ep.sendTailCode) tid executingCore) tid
                            cap.badgeWord cap.badged (cap.rights.mem .grant)
                            (cap.rights.mem .grantReply))
                        else .error (.objectNotFound, st)
                      else if decide (t.ipcState = .ready) then .error (.illegalState, st)
                      else .error (.alreadyWaiting, st)
                  | none => .error (.objectNotFound, st)
                else .error (.objectNotFound, st)
        | none =>
            if (st.getObject? epId).isSome then .error (.invalidCapability 0, st)
            else .error (.objectNotFound, st)
        else .error (.flowDenied, st)
    | _ => .error (.invalidCapability 0, st)

/-- The long call arm is the general one for a caller whose saved registers
`rf` route as a capability-free long call whose overflow slots all read: the
words it writes in place are the words the specification's call reads from
that frame (`routedLongCallerFrame`). -/
theorem endpointCallLongCheckedArmR_eq_general (ctx : LabelingContext)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability)
    (st : SystemState)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .callLong capAddr mi)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w) :
    endpointCallLongCheckedArmR ctx SeLe4n.arm64DefaultLayout rf mi.length tid executingCore cap
        st =
      endpointCallCheckedArmGeneralR ctx tid executingCore cap st := by
  obtain ⟨hGt, -, -, -⟩ :=
    Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedCallLong st tid _ rf 32
      capAddr mi hR
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  rw [hSz] at hGt
  obtain ⟨hReq, hMsg⟩ := routedLongCallerFrame st tid rf capAddr mi hFrame hR hRead
  unfold endpointCallLongCheckedArmR endpointCallCheckedArmGeneralR
  split
  · next epId hTgt =>
    simp only
    unfold endpointCallCrossCoreDispatchChecked
    cases hFlow : endpointFlowGate ctx epId (ctx.threadLabelOf tid)
        (ctx.endpointLabelOf epId) with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
    simp only [↓reduceIte]
    have hReq' := hReq epId cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply)
    cases hE : st.getEndpoint? epId with
    | none =>
      rw [endpointCallCrossCoreDispatch_of_error
        (endpointCallOnCore_noEndpoint st epId tid _ executingCore hE)]
      dsimp only
      split <;> rfl
    | some ep =>
      dsimp only
      simp only [Option.bind_some]
      cases hH : ep.receiveQ.head with
      | some r =>
        simp only
        cases hT : st.getTcb? r with
        | none =>
          rw [endpointCallCrossCoreDispatch_of_error
            (endpointCallOnCore_noLink_refused st epId ep tid r _ executingCore hE hH
              (by simp [callRendezvousLinks, hT]) (by simp [hT]))]
        | some rt =>
          simp only
          by_cases hNL : callLinksNoReply cap.canLinkReply rt = true
          · rw [if_pos hNL]
            have hLinks := callRendezvousLinks_false_of
              (payload := .frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply))
              hT hNL
            cases hW : ((lookupTcb st tid).isSome && !r.isReserved &&
                sendNextWritableCode st rt.queueNextCode) with
            | false =>
              rw [endpointCallCrossCoreDispatch_of_error
                (endpointCallOnCore_noLink_refused st epId ep tid r _ executingCore hE hH hLinks
                  (by simpa [hT, sendNextWritableCode_eq, TCB.ofLinkCode_queueNextCode] using hW))]
              rfl
            | true =>
              simp only [↓reduceIte]
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW
              obtain ⟨⟨hS, hRes⟩, hNx⟩ := hW
              rw [sendNextWritableCode_eq, TCB.ofLinkCode_queueNextCode] at hNx
              rw [endpointCallCrossCoreDispatch_noLink_writable st epId ep tid r rt _ executingCore
                hReq' hE hH hT hLinks hRes hNx hS]
              simp only
              rw [hMsg cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply)
                (getTcb?_isSome_of_lookupTcb hS)]
              have hRdy := storeCallNoReplyReady_ready_of_tcb st epId tid r rt true executingCore hT
              rw [← TCB.linkCode_queueNext] at hRdy ⊢
              rw [← stageWokenDelivery_callNoReply_long (hNext := TCB.queueNext_ne_reserved _) st epId
                tid r rt.queueNext SeLe4n.arm64DefaultLayout rf mi.length cap.badgeWord cap.badged
                executingCore hSz (by omega) hRdy]
              rfl
          · rw [if_neg hNL]
            have hLR : cap.canLinkReply = true ∧ rt.pendingReceiveReplyCode ≠ 0 := by
              unfold callLinksNoReply at hNL
              simp only [Bool.not_eq_true', ne_eq, Bool.and_eq_false_iff] at hNL ⊢
              revert hNL; cases cap.canLinkReply <;> simp
            obtain ⟨hGr, hNz⟩ := hLR
            have hRid : rt.pendingReceiveReply = some ⟨rt.pendingReceiveReplyCode⟩ :=
              (SeLe4n.ReplyId.ofLinkCode_eq_some_iff _ _).mpr ⟨hNz, rfl⟩
            have hLk : callRendezvousLinks st r
                (.frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply)) = true := by
              rw [callRendezvousLinks_of_stash _ hT hRid]; exact hGr
            have hRef := endpointCallCrossCoreDispatch_link_refusal (core := executingCore) hE hH hT
              hRid hLk hReq'
            cases hD : endpointCallCrossCoreDispatch epId tid
                (.frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply))
                executingCore st with
            | mk S res =>
            rw [hD] at hRef
            cases res with
            | error e =>
              simp only [refusalOf] at hRef
              rw [← hRef]
            | ok p =>
              obtain ⟨summary, sgi⟩ := p
              simp only [refusalOf] at hRef
              rw [← hRef]
              obtain ⟨hNe, hRR, hCR, hS⟩ := callDispatchLinkRefusal?_none hRef.symm
              obtain ⟨rfl, rfl, -⟩ := endpointCallCrossCoreDispatch_link_ok hE hH hT hRid hLk hReq' hD
              rw [hMsg cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply) hS,
                callLinkDeliveredLong_eq _ _ _ _ _ _ _ _ _ _ _ _ hT hRR hCR hNe hSz (by omega)]
              rfl
      | none =>
        simp only
        have hNoRecv : (match st.getEndpoint? epId with
            | some ep => ep.receiveQ.head | none => none) = none := by
          rw [hE]; exact hH
        rw [endpointCallCrossCoreDispatch_no_receiver _ _ _ _ _ hNoRecv,
          endpointCallWithCapsOnCore_no_caps _ _ _ _ _ hReq']
        have hTl : SeLe4n.ThreadId.ofLinkCode ep.sendTailCode = ep.sendQ.tail := rfl
        by_cases hW : sendBlockWritable st tid ep.sendQ.tail = true
        · unfold sendBlockWritable at hW
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW
          obtain ⟨hRes, hW⟩ := hW
          cases hT : st.getTcb? tid with
          | none => rw [hT] at hW; cases hW
          | some t =>
            rw [hT] at hW
            simp only [Bool.and_eq_true] at hW
            obtain ⟨hA, hTlW⟩ := hW
            rw [← hTl, ← sendTailWritableCode_eq] at hTlW
            simp only [hRes, Bool.not_false, ↓reduceIte, hA, hTlW]
            rw [callBlock_writable_eq _ _ _ _ _ ep t
                ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE) hH
                ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hA hRes
                (by rw [← hTl, ← sendTailWritableCode_eq]; exact hTlW),
              recordSendCapWords_eq]
            rfl
        · rw [endpointCallOnCore_block_refused st epId ep tid _ executingCore hE hH
            (by simpa using hW)]
          simp only [Bool.not_eq_true] at hW
          unfold sendBlockWritable at hW
          unfold sendBlockRefusal
          cases hRes : tid.isReserved with
          | true => rfl
          | false =>
            simp only [hRes, Bool.not_false, Bool.true_and] at hW
            simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
            cases hT : st.getTcb? tid with
            | none => rfl
            | some t =>
              rw [hT] at hW
              simp only
              cases hA : enqueueAdmits t with
              | true =>
                simp only [hA, Bool.true_and] at hW
                rw [← hTl, ← sendTailWritableCode_eq] at hW
                have hRdy : decide (t.ipcState = .ready) = true := by
                  simp only [enqueueAdmits, Bool.and_eq_true] at hA; exact hA.1.1.1
                simp only [hW, hRdy, ↓reduceIte, Bool.false_eq_true]
                rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                split <;> rfl
  · next hTgt =>
    rfl

/-- The long call arm is the specification's. -/
theorem endpointCallLongCheckedArmR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) (st : SystemState)
    (hCall : decoded.syscallId = .call)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .callLong capAddr mi)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w) :
    endpointCallLongCheckedArmR ctx SeLe4n.arm64DefaultLayout rf mi.length tid executingCore cap
        st =
      RefusalCarrying.ofKernel (dispatchWithCapChecked ctx decoded tid executingCore gate cap)
        st := by
  rw [endpointCallLongCheckedArmR_eq_general ctx rf capAddr mi tid executingCore cap st hFrame hR
      hRead,
    endpointCallCheckedArmGeneralR_eq ctx decoded tid executingCore gate cap hCall]

/-- The long call's slot check, gate, arm and taint step on the capability its
operand resolved to (`endpointCallLongCheckedArmR`); a call moves content as a send does (`sendTaintStep`).
Every refusal carries the state it was handed (`callLongOperandArmThenTaintR_eq`). -/
@[inline] def callLongOperandArmThenTaintR (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (requiredRight : Option AccessRight)
    (operand : Option Capability) : RefusalCarrying Unit :=
  fun st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
        if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
        else if !syscallTargetAccepted .call st cap then .error (.invalidCapability 0, st)
        else if cap.admitsRight requiredRight then
          let headCode := sendTaintHeadCode st cap
          withTaintWordsAt st tid.toObjId fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
          match endpointCallLongCheckedArmR ctx layout rf len tid executingCore cap st with
          | .error refusal => .error refusal
          | .ok ((), stPost) => .ok ((), sendTaintStep headCode tid ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ stPost)
        else .error (syscallMissingRightError .call, st)

theorem callLongOperandArmThenTaintR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate)
    (preEpoch : Nat) (preLength : Nat)
    (st : SystemState) (ref : CSpaceAddr)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hCall : decoded.syscallId = .call)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .callLong capAddr mi)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w)
    (hRef : gate.lookupSlot st = .ok ref)
    (hOperand : syscallOperandCap? st tid decoded.capAddr = SystemState.lookupSlotCap st ref) :
    callLongOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout rf mi.length tid executingCore
        gate.requiredRight
        (SystemState.lookupSlotCap st ref) st =
      RefusalCarrying.ofKernel (dispatchCheckedArmThenTaint ctx decoded tid executingCore gate none
        (syscallTaintPlan st tid decoded) preEpoch preLength st.declassificationTaint) st := by
  simp only [dispatchCheckedArmThenTaint_of_ne (decoded := decoded) (by rw [hCall]; decide), RefusalCarrying.ofKernel,
    hCall, syscallInvokeTyped, syscallResolveCap, hRef]
  simp only [sendTaintStep_eq st tid decoded (.inr hCall) (wT := st.taintWordsAt tid.toObjId)
    (hT := decode_taintWordsAt st _), hOperand]
  generalize SystemState.lookupSlotCap st ref = operand
  rcases operand with _ | cap
  · rfl
  · simp only [callLongOperandArmThenTaintR]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    · by_cases hType : syscallTargetAccepted .call st cap = false
      · simp only [hIdle, hType, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      replace hType : syscallTargetAccepted .call st cap = true := by simpa using hType
      by_cases hRight : cap.admitsRight gate.requiredRight = true
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true, withTaintWordsAt_eq,
          TaintWords.mk_fields]
        rw [endpointCallLongCheckedArmR_eq ctx decoded tid executingCore gate cap rf capAddr mi st
          hCall hFrame hR hRead]
        simp only [RefusalCarrying.ofKernel]
        rcases dispatchWithCapChecked ctx decoded tid executingCore gate cap st with
          _ | ⟨⟨⟩, stPost⟩ <;> rfl
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]

/-- The long call's dispatch for a caller whose saved registers and IPC buffer
hold its message and no capability addresses: `dispatchOperandCheckedR` with the call's arm
(`dispatchCallLongCheckedR_eq`).

A specification: the compiled entry runs the arm out of line
(`syscallEntryRoutedK`), so no code is generated for it. -/
noncomputable def dispatchCallLongCheckedR (ctx : LabelingContext) (capAddr : SeLe4n.CPtr)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (xc : Nat) : RefusalCarrying Unit :=
  dispatchOperandCheckedR capAddr tid executingCore xc
    (callLongOperandArmThenTaintR ctx layout rf len tid executingCore (syscallRequiredRight .call))

theorem dispatchCallLongCheckedR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (st : SystemState)
    (hCall : decoded.syscallId = .call)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf) SeLe4n.arm64DefaultLayout rf 32 = .callLong capAddr mi)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w) :
    dispatchCallLongCheckedR ctx decoded.capAddr SeLe4n.arm64DefaultLayout rf mi.length tid
        executingCore (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) st =
      RefusalCarrying.ofKernel (dispatchSyscallChecked ctx decoded tid executingCore) st := by
  apply dispatchOperandCheckedR_eq_at ctx decoded tid executingCore _ (by rw [hCall]; decide) st
    (hNR := by rw [hCall]; decide)
  intro tcb ref hTcb hRef
  have hArm := callLongOperandArmThenTaintR_eq ctx decoded tid executingCore
    { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
    st.declassificationAuditEpoch st.declassificationAudit.length
    st ref rf capAddr mi hCall hFrame hR hRead hRef
    (syscallOperandCap?_of_resolved st tid _ tcb ref hTcb hRef)
  simp only [hCall] at hArm ⊢
  exact hArm

/-- WS-ZA ZA4.7: the caller a reply's content reaches, read from the pre-state
before the arm: the caller the reply object its capability names records
(`replyTaintEdges`). -/
@[inline] def replyTaintCaller? (st : SystemState) (cap : Capability) :
    Option SeLe4n.ThreadId :=
  match cap.target with
  | .replyCap rid => (st.getReply? rid).bind (·.caller)
  | _ => none

/-- The reply's taint step is the send's, toward the answered caller. -/
theorem replyTaintStep_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (hReply : decoded.syscallId = .reply)
    (preEpoch : Nat) (preLength : Nat) (wT : TaintWords)
    (hT : wT.decode = st.declassificationTaint tid.toObjId) (post : SystemState) :
    applySyscallTaintAfter (syscallTaintPlan st tid decoded) preEpoch preLength
        st.declassificationTaint post =
      (match syscallOperandCap? st tid decoded.capAddr with
        | some cap => sendTaintStep (ThreadId.linkCode (replyTaintCaller? st cap)) tid wT post
        | none => post) := by
  simp only [syscallTaintPlan, contentFlowClass, hReply, contentFlowEdges, replyRecvOperandFreeEdges, reduceCtorEq, ↓reduceIte, contentFlowClears,
    contentFlowBypassed]
  rcases syscallOperandCap? st tid decoded.capAddr with _ | cap
  · simp [applySyscallTaintAfter, syscallRecordsDeclassification,
      applyOrigination, applyTaintStep]
  · cases hTgt : cap.target with
    | replyCap rid =>
      simp only [replyTaintCaller?, replyTaintEdges, hTgt]
      cases st.getReply? rid with
      | none =>
        simp [sendTaintStep, ThreadId.linkCode, applySyscallTaintAfter,
          syscallRecordsDeclassification, applyOrigination, applyTaintStep]
      | some r =>
        simp only [Option.bind_some, Reply.caller]
        generalize r.callerCode = k
        by_cases hk : k = 0 <;>
          simp [sendTaintStep, SeLe4n.ThreadId.ofLinkCode, ThreadId.linkCode, applySyscallTaintAfter,
            syscallRecordsDeclassification, applyOrigination, applyTaintStep,
            joinTaintAt_toWords_of_decode _ _ hT, hk]
    | _ =>
      simp [hTgt, replyTaintCaller?, sendTaintStep, applySyscallTaintAfter,
        syscallRecordsDeclassification, applyOrigination, applyTaintStep]

/-- **A reply to a caller that is not waiting for it refuses on the entry
state**: a caller that is no thread is `objectNotFound`, one that is not blocked
on the reply is `replyCapInvalid` (a reserved id `objectNotFound`), whether or
not it carries a fault; the message is never too long
(`extractMessageRegisters_length`). -/
theorem replyTransferOnCoreChecked_notWaiting (ctx : LabelingContext)
    (tid c : SeLe4n.ThreadId) (mi : MessageInfo) (regs : Array SeLe4n.RegValue)
    (badge : Option SeLe4n.Badge) (grant : Bool) (core : Concurrency.CoreId)
    (st : SystemState) (keep : Bool)
    (hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true)
    (hW : ∀ ct, st.getTcb? c = some ct → ∀ e s, ct.ipcState ≠ .blockedOnReply e s) :
    replyTransferOnCoreChecked ctx tid c mi regs
      { registers := extractMessageRegisters regs mi, badge := badge } grant core st keep =
      .error (match st.getTcb? c with
        | none => .objectNotFound
        | some _ => if c.isReserved then .objectNotFound else .replyCapInvalid) := by
  cases hT : st.getTcb? c with
  | none =>
    simp [replyTransferOnCoreChecked, threadHasPendingFault, hT,
      endpointReplyCrossCoreDispatchChecked, hFlow, endpointReplyCrossCoreDispatch,
      endpointReplyOnCore, Nat.not_lt.mpr (extractMessageRegisters_length regs mi), lookupTcb]
  | some ct =>
    have hNB := hW ct hT
    cases hF : ct.pendingFault <;> cases hI : ct.ipcState <;> by_cases hR : c.isReserved <;>
      simp_all [replyTransferOnCoreChecked, threadHasPendingFault, faultReplyOnCore,
        endpointReplyCrossCoreDispatchChecked, endpointReplyCrossCoreDispatch,
        endpointReplyOnCore, lookupTcb, IpcMessage.empty,
        Nat.not_lt.mpr (extractMessageRegisters_length regs mi)]

/-- The cross-core reply refuses a caller whose recorded server is reserved. -/
theorem endpointReplyCrossCoreDispatch_serverReserved (replier c : SeLe4n.ThreadId)
    (msg : IpcMessage) (core : Concurrency.CoreId) (st : SystemState) (keep : Bool) (ct : TCB)
    (e : SeLe4n.ObjId) (s : SeLe4n.ThreadId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.getTcb? c = some ct) (hIpc : ct.ipcState = .blockedOnReply e (some s))
    (hS : s.isReserved = true) (hRO : ct.replyObject.isSome) :
    (endpointReplyCrossCoreDispatch replier c msg core st keep).2 =
      .error (if c.isReserved then .objectNotFound else .invalidArgument 0) := by
  have hS0 : s = SeLe4n.ThreadId.sentinel := by
    cases s; simp only [SeLe4n.ThreadId.isReserved, beq_iff_eq] at hS; subst hS; rfl
  have hRec : recordedReplyServer? st c = some s := by
    simp only [recordedReplyServer?, hT, hIpc]
  unfold endpointReplyCrossCoreDispatch
  rw [endpointReplyOnCore_eq_checked]
  by_cases hR : c.isReserved = true
  · simp [endpointReplyOnCoreChecked, hSz, lookupTcb, hR]
  · simp only [Bool.not_eq_true] at hR
    simp only [endpointReplyOnCoreChecked, hSz, lookupTcb, hR, hT, hIpc, if_false, hRec,
      Bool.false_eq_true]
    cases hR0 : ct.replyObject with
    | none => rw [hR0] at hRO; cases hRO
    | some _ => simp [SeLe4n.ThreadId.toValid?, hS0]

/-- The cross-core reply refuses a caller blocked on a reply that holds no reply
object (`illegalState`; the reserved caller, which no lookup finds, as
`objectNotFound`). -/
theorem endpointReplyCrossCoreDispatch_noReplyObject (replier c : SeLe4n.ThreadId)
    (msg : IpcMessage) (core : Concurrency.CoreId) (st : SystemState) (keep : Bool) (ct : TCB)
    (e : SeLe4n.ObjId) (s? : Option SeLe4n.ThreadId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.getTcb? c = some ct) (hIpc : ct.ipcState = .blockedOnReply e s?)
    (hRO : ct.replyObject = none) :
    (endpointReplyCrossCoreDispatch replier c msg core st keep).2 =
      .error (if c.isReserved then .objectNotFound else .illegalState) := by
  unfold endpointReplyCrossCoreDispatch
  rw [endpointReplyOnCore_eq_checked]
  by_cases hR : c.isReserved = true
  · simp [endpointReplyOnCoreChecked, hSz, lookupTcb, hR]
  · simp only [Bool.not_eq_true] at hR
    simp only [endpointReplyOnCoreChecked, hSz, lookupTcb, hR, hT, hIpc, if_false, hRO,
      Bool.false_eq_true]

/-- **A reply to a caller recording the reserved thread as its server is
refused** on its entry state, whether or not the caller carries a fault: the
reply leg finds the caller waiting and the dispatch then refuses the recorded
server (`ThreadId.toValid?`), returning the state it was handed. -/
theorem replyTransferOnCoreChecked_serverReserved (ctx : LabelingContext)
    (tid c : SeLe4n.ThreadId) (mi : MessageInfo) (regs : Array SeLe4n.RegValue)
    (badge : Option SeLe4n.Badge) (grant : Bool) (core : Concurrency.CoreId)
    (st : SystemState) (keep : Bool) (ct : TCB) (e : SeLe4n.ObjId) (s : SeLe4n.ThreadId)
    (hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true)
    (hT : st.getTcb? c = some ct) (hIpc : ct.ipcState = .blockedOnReply e (some s))
    (hS : s.isReserved = true) (hRO : ct.replyObject.isSome) :
    replyTransferOnCoreChecked ctx tid c mi regs
      { registers := extractMessageRegisters regs mi, badge := badge } grant core st keep =
      .error (if c.isReserved then .objectNotFound else .invalidArgument 0) := by
  unfold replyTransferOnCoreChecked
  split
  · unfold faultReplyOnCore
    rw [hT]
    cases hF : ct.pendingFault with
    | none => simp [threadHasPendingFault, hT, hF] at *
    | some tf =>
      dsimp only
      have h := endpointReplyCrossCoreDispatch_serverReserved tid c IpcMessage.empty core st keep
        ct e s (by simp [IpcMessage.empty, maxMessageRegisters]) hT hIpc hS hRO
      revert h
      rcases endpointReplyCrossCoreDispatch tid c IpcMessage.empty core st keep with ⟨s1, r⟩
      intro h; dsimp only at h; subst h; simp only [hF]
  · unfold endpointReplyCrossCoreDispatchChecked
    rw [if_pos hFlow]
    have h := endpointReplyCrossCoreDispatch_serverReserved tid c
      { registers := extractMessageRegisters regs mi, badge := badge } core st keep ct e s
      (Nat.not_lt.mpr (extractMessageRegisters_length regs mi)) hT hIpc hS hRO
    revert h
    rcases endpointReplyCrossCoreDispatch tid c
      { registers := extractMessageRegisters regs mi, badge := badge } core st keep with ⟨s1, r⟩
    intro h; dsimp only at h; subst h; rfl

/-- **A reply to a caller holding no reply object is refused** on its entry
state (`illegalState`), whether or not the caller carries a fault. -/
theorem replyTransferOnCoreChecked_noReplyObject (ctx : LabelingContext)
    (tid c : SeLe4n.ThreadId) (mi : MessageInfo) (regs : Array SeLe4n.RegValue)
    (badge : Option SeLe4n.Badge) (grant : Bool) (core : Concurrency.CoreId)
    (st : SystemState) (keep : Bool) (ct : TCB) (e : SeLe4n.ObjId) (s : Option SeLe4n.ThreadId)
    (hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true)
    (hT : st.getTcb? c = some ct) (hIpc : ct.ipcState = .blockedOnReply e s)
    (hRO : ct.replyObject = none) :
    replyTransferOnCoreChecked ctx tid c mi regs
      { registers := extractMessageRegisters regs mi, badge := badge } grant core st keep =
      .error (if c.isReserved then .objectNotFound else .illegalState) := by
  unfold replyTransferOnCoreChecked
  split
  · unfold faultReplyOnCore
    rw [hT]
    cases hF : ct.pendingFault with
    | none => simp [threadHasPendingFault, hT, hF] at *
    | some tf =>
      dsimp only
      have h := endpointReplyCrossCoreDispatch_noReplyObject tid c IpcMessage.empty core st keep
        ct e s (by simp [IpcMessage.empty, maxMessageRegisters]) hT hIpc hRO
      revert h
      rcases endpointReplyCrossCoreDispatch tid c IpcMessage.empty core st keep with ⟨s1, r⟩
      intro h; dsimp only at h; subst h; simp only [hF]
  · unfold endpointReplyCrossCoreDispatchChecked
    rw [if_pos hFlow]
    have h := endpointReplyCrossCoreDispatch_noReplyObject tid c
      { registers := extractMessageRegisters regs mi, badge := badge } core st keep ct e s
      (Nat.not_lt.mpr (extractMessageRegisters_length regs mi)) hT hIpc hRO
    revert h
    rcases endpointReplyCrossCoreDispatch tid c
      { registers := extractMessageRegisters regs mi, badge := badge } core st keep with ⟨s1, r⟩
    intro h; dsimp only at h; subst h; rfl

/-- WS-ZA ZA4.7: the checked reply arm (`dispatchWithCapChecked`'s `.reply`
case), through the specification's transfer, refusing in the state it was
handed (`endpointReplyCheckedArmGeneralR_eq`). -/
noncomputable def endpointReplyCheckedArmGeneralR (ctx : LabelingContext) (mi : MessageInfo)
    (regs : Array SeLe4n.RegValue) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (cap : Capability) (keep : Bool := false) : RefusalCarrying Unit :=
  fun st =>
    match cap.target with
    | .replyCap rid =>
        match replyAnsweredCaller? st rid with
        | none => .error (.replyCapInvalid, st)
        | some callerTid =>
            if securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf callerTid) then
              match replyTransferOnCoreChecked ctx tid callerTid mi regs
                  { registers := extractMessageRegisters regs mi,
                    badge := none } (cap.rights.mem .grant) executingCore st keep with
              | .ok ((), st') => .ok ((), st')
              | .error e => .error (e, st)
            else .error (.replyCapInvalid, st)
    | _ => .error (.invalidCapability 0, st)

theorem endpointReplyCheckedArmGeneralR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (hReply : decoded.syscallId = .reply) :
    endpointReplyCheckedArmGeneralR ctx decoded.msgInfo decoded.msgRegs tid executingCore cap false =
      RefusalCarrying.ofKernel (dispatchWithCapChecked ctx decoded tid executingCore gate cap) := by
  funext st
  simp only [endpointReplyCheckedArmGeneralR, RefusalCarrying.ofKernel, dispatchWithCapChecked,
    dispatchCapabilityOnly, hReply]
  cases cap.target with
  | replyCap rid =>
    simp only
    cases replyAnsweredCaller? st rid with
    | none => rfl
    | some callerTid =>
      simp only
      split
      · rcases replyTransferOnCoreChecked ctx tid callerTid decoded.msgInfo decoded.msgRegs
          { registers := extractMessageRegisters decoded.msgRegs decoded.msgInfo,
            badge := none } (cap.rights.mem .grant) executingCore st with
          _ | ⟨⟨⟩, st'⟩ <;> rfl
      · rfl
  | _ => rfl

/-- A layout of at most four message registers reads at most four words. -/
theorem regMessageLength_le_four {layout : SeLe4n.SyscallRegisterLayout}
    (hL : layout.msgRegs.size ≤ 4) (len : Nat) : Architecture.regMessageLength layout len ≤ 4 := by
  unfold Architecture.regMessageLength; omega

/-- A reply that transfers capabilities holds the grant right. -/
theorem grant_of_replyTransferring {st : SystemState} {tid : SeLe4n.ThreadId} {ct : TCB}
    {grant : Bool} (hNI : replyTransferInertW st tid ct grant = false) : grant = true := by
  unfold replyTransferInertW at hNI
  revert hNI
  cases grant <;> simp

/-- A reply that transfers capabilities has a replier with a TCB: the frame of a
replier with none names no capability (`replyFrameNamesNoCapsW`). -/
theorem replierTcb_of_replyTransferring {st : SystemState} {tid : SeLe4n.ThreadId} {ct : TCB}
    {grant : Bool} (hNI : replyTransferInertW st tid ct grant = false) :
    ∃ stcb, st.getTcb? tid = some stcb := by
  unfold replyTransferInertW replyFrameNamesNoCapsW at hNI
  cases h : st.getTcb? tid with
  | none => rw [h] at hNI; simp at hNI
  | some t => exact ⟨t, rfl⟩

/-- **A capability-transferring reply, the replier read where it runs**: the
replier's words the transfer reads (its CNode, buffer and root capabilities and
the count its message-info word names) are read on the entry state and handed
to `performReplyCapsDelivered`; a replier with no TCB names no capability
(`replierTcb_of_replyTransferring`), and its reply is the message alone.  Out of
line, so the arm makes one call whichever the replier is, and nothing the
reply writes is held across it. -/
@[noinline] def performReplyCapsOfReplier (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (replier : SeLe4n.ThreadId) (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8) : SystemState :=
  match st.getTcb? replier with
  | some stcb =>
      performReplyCapsDelivered st c server rid layout rf len badgeWord badged core
        stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
        stcb.rootNode stcb.rootGuard stcb.rootGuardSize
        (routedExtraCaps stcb.registerContext) rvf rvr rb rrn rrg rrz
  | none => replyRendezvousDelivered st c server rid layout rf len badgeWord badged core

/-- As `performReplyCapsOfReplier`, on every reply-stack shape of a caller
whose server is recorded (`performReplyPopCapsDelivered`). -/
@[noinline] def performReplyPopCapsOfReplier (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (replier : SeLe4n.ThreadId) (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8) (keep : Bool) (recv : Bool := false) : SystemState :=
  match st.getTcb? replier with
  | some stcb =>
      performReplyPopCapsDelivered st c server rid layout rf len badgeWord badged core
        stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
        stcb.rootNode stcb.rootGuard stcb.rootGuardSize
        (routedExtraCaps stcb.registerContext) rvf rvr rb rrn rrg rrz keep recv
  | none => performReplyPopDelivered st c server rid layout rf len badgeWord badged core keep recv

/-- As `performReplyCapsOfReplier`, on every reply-stack shape of a caller
recording no server (`performReplyPopUnheldCapsDelivered`). -/
@[noinline] def performReplyPopUnheldCapsOfReplier (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (replier : SeLe4n.ThreadId) (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8) (keep : Bool) (recv : Bool := false) : SystemState :=
  match st.getTcb? replier with
  | some stcb =>
      performReplyPopUnheldCapsDelivered st c rid layout rf len badgeWord badged core
        stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
        stcb.rootNode stcb.rootGuard stcb.rootGuardSize
        (routedExtraCaps stcb.registerContext) rvf rvr rb rrn rrg rrz keep recv
  | none => performReplyPopUnheldDelivered st c rid layout rf len badgeWord badged core keep recv

/-- **The checked reply arm on a reply that transfers capabilities**, its
caller woken in place (`replyWakesAnyInPlace`) and unfaulted: the transfer and
the frame in place (`performReplyCapsDelivered`,
`replyTransferChecked_caps_inPlace`), the replier's words read before any
write and the caller entering as the words its transfer reads (its buffer's
frame, rights and address, its CSpace root's node, guard and guard size).  A replier with no TCB names no capability
(`replierTcb_of_replyTransferring`), and its reply is the message alone. -/
theorem performReplyCapsOfReplier_eq_general (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len extraCaps label : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability)
    (c server : SeLe4n.ThreadId) (rid rid0 : SeLe4n.ReplyId) (ct : TCB) (ep : SeLe4n.ObjId)
    (st : SystemState)
    (hTgt : cap.target = .replyCap rid0) (hAns : replyAnsweredCaller? st rid0 = some c)
    (hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true)
    (hT : st.getTcb? c = some ct)
    (hIpc : ct.ipcState = .blockedOnReply ep (some server))
    (hRO : ct.replyObject = some rid)
    (hSRes : server.isReserved = false)
    (hW : replyWakesAnyInPlace st c rid = true)
    (hNoF : ct.faultWords.isFault = false)
    (hNI : replyTransferInertW st tid ct (cap.rights.mem .grant) = false)
    (hSz4 : Architecture.regMessageLength layout len ≤ 4)
    (hRq : ReplyFrameCounted st tid)
    (keep : Bool := false) :
    (.ok ((), performReplyCapsOfReplier st c server rid layout rf len SeLe4n.Badge.zero false
        executingCore tid ct.bufferFrame ct.bufferRights ct.ipcBuffer
          ct.rootNode ct.rootGuard ct.rootGuardSize) :
        Except (KernelError × SystemState) (Unit × SystemState)) =
      endpointReplyCheckedArmGeneralR ctx
        { length := len, extraCaps := extraCaps, label := label }
        (Architecture.regMessageRegs layout rf) tid executingCore cap keep st := by
  have hGr := grant_of_replyTransferring hNI
  obtain ⟨stcb, hS⟩ := replierTcb_of_replyTransferring hNI
  simp only [performReplyCapsOfReplier, hS, endpointReplyCheckedArmGeneralR, hTgt, hAns, hFlow,
    ↓reduceIte, hGr]
  have hMsg : ({ registers := extractMessageRegisters (Architecture.regMessageRegs layout rf) { length := len, extraCaps := extraCaps, label := label }, badge := none } : IpcMessage) =
      { registers := Architecture.regMessageBody layout rf len, badge := SeLe4n.Badge.opt SeLe4n.Badge.zero false } := rfl
  rw [hMsg]
  rw [replyTransferChecked_caps_inPlace ctx st tid c server ct stcb ep rid
    { length := len, extraCaps := extraCaps, label := label }
    (Architecture.regMessageRegs layout rf) layout rf len SeLe4n.Badge.zero false
    executingCore hSz4 ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hIpc hRO
    hSRes hW hNoF hFlow hS hRq keep]

/-- **The reply arm on a reply that transfers capabilities, its caller's server
recorded, on every reply-stack shape**: the reply leg, the written pop, the
server's priority walk, the transfer and the frame in place
(`performReplyPopCapsDelivered`, `replyTransferChecked_popCapsWritten`).  A
replier with no TCB names no capability, and its reply is the message alone. -/
theorem performReplyPopCapsOfReplier_eq_general (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len extraCaps label : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability)
    (c server : SeLe4n.ThreadId) (rid rid0 : SeLe4n.ReplyId) (ct : TCB) (ep : SeLe4n.ObjId)
    (st : SystemState)
    (hTgt : cap.target = .replyCap rid0) (hAns : replyAnsweredCaller? st rid0 = some c)
    (hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true)
    (hT : st.getTcb? c = some ct)
    (hIpc : ct.ipcState = .blockedOnReply ep (some server))
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false) (hSRes : server.isReserved = false)
    (hK : replyPopRefusalCode st rid c = 0)
    (hNoF : ct.faultWords.isFault = false)
    (hNI : replyTransferInertW st tid ct (cap.rights.mem .grant) = false)
    (hSz4 : Architecture.regMessageLength layout len ≤ 4)
    (hRq : ReplyFrameCounted st tid)
    (keep : Bool) :
    (.ok ((), performReplyPopCapsOfReplier st c server rid layout rf len SeLe4n.Badge.zero
        false executingCore tid ct.bufferFrame ct.bufferRights ct.ipcBuffer
        ct.rootNode ct.rootGuard ct.rootGuardSize keep) :
        Except (KernelError × SystemState) (Unit × SystemState)) =
      endpointReplyCheckedArmGeneralR ctx
        { length := len, extraCaps := extraCaps, label := label }
        (Architecture.regMessageRegs layout rf) tid executingCore cap keep st := by
  have hGr := grant_of_replyTransferring hNI
  obtain ⟨stcb, hS⟩ := replierTcb_of_replyTransferring hNI
  simp only [performReplyPopCapsOfReplier, hS, endpointReplyCheckedArmGeneralR, hTgt, hAns, hFlow,
    ↓reduceIte, hGr]
  rw [replyTransferChecked_popCapsWritten ctx st tid c server ct stcb ep rid
    { length := len, extraCaps := extraCaps, label := label }
    (Architecture.regMessageRegs layout rf) layout rf len SeLe4n.Badge.zero false
    executingCore
    { registers := extractMessageRegisters (Architecture.regMessageRegs layout rf)
        { length := len, extraCaps := extraCaps, label := label }, badge := none }
    rfl hSz4 ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hIpc hRO hCRes hSRes hK hNoF
    hFlow hS hRq keep]

/-- **The reply arm on a reply that transfers capabilities, its caller
recording no server, on every reply-stack shape**: the reply leg, the written
pop, the transfer and the frame in place (`performReplyPopUnheldCapsDelivered`,
`replyTransferChecked_popUnheldCapsWritten`). -/
theorem performReplyPopUnheldCapsOfReplier_eq_general (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len extraCaps label : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability)
    (c : SeLe4n.ThreadId) (rid rid0 : SeLe4n.ReplyId) (ct : TCB) (ep : SeLe4n.ObjId)
    (st : SystemState)
    (hTgt : cap.target = .replyCap rid0) (hAns : replyAnsweredCaller? st rid0 = some c)
    (hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true)
    (hT : st.getTcb? c = some ct)
    (hIpc : ct.ipcState = .blockedOnReply ep none)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false)
    (hK : replyPopRefusalCode st rid c = 0)
    (hNoF : ct.faultWords.isFault = false)
    (hNI : replyTransferInertW st tid ct (cap.rights.mem .grant) = false)
    (hSz4 : Architecture.regMessageLength layout len ≤ 4)
    (hRq : ReplyFrameCounted st tid)
    (keep : Bool) :
    (.ok ((), performReplyPopUnheldCapsOfReplier st c rid layout rf len SeLe4n.Badge.zero
        false executingCore tid ct.bufferFrame ct.bufferRights ct.ipcBuffer
        ct.rootNode ct.rootGuard ct.rootGuardSize keep) :
        Except (KernelError × SystemState) (Unit × SystemState)) =
      endpointReplyCheckedArmGeneralR ctx
        { length := len, extraCaps := extraCaps, label := label }
        (Architecture.regMessageRegs layout rf) tid executingCore cap keep st := by
  have hGr := grant_of_replyTransferring hNI
  obtain ⟨stcb, hS⟩ := replierTcb_of_replyTransferring hNI
  simp only [performReplyPopUnheldCapsOfReplier, hS, endpointReplyCheckedArmGeneralR, hTgt, hAns,
    hFlow, ↓reduceIte, hGr]
  rw [replyTransferChecked_popUnheldCapsWritten ctx st tid c ct stcb ep rid
    { length := len, extraCaps := extraCaps, label := label }
    (Architecture.regMessageRegs layout rf) layout rf len SeLe4n.Badge.zero false
    executingCore
    { registers := extractMessageRegisters (Architecture.regMessageRegs layout rf)
        { length := len, extraCaps := extraCaps, label := label }, badge := none }
    rfl hSz4 ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hIpc hRO hCRes hK hNoF
    hFlow hS hRq keep]

/-- **The reply arm's in-place writes** on a caller woken in place: the fault
answer, the message alone, or the capability transfer and the message, as the
caller's fault and the transfer's inertness say (`performFaultReplyAnswer`,
`replyRendezvousDelivered`, `performReplyCapsOfReplier`).  Out of line, so the
arm's refusal code (`replyArmRefusalCode`) reads none of what only chooses
between writes. -/
@[noinline] def replyHeldInPlaceWrite (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (len label : Nat) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (badgeWord : SeLe4n.Badge) (badged grant : Bool)
    (c server : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (st : SystemState) :
    SystemState :=
  match st.getTcb? c with
  | some ct =>
      if !ct.faultWords.isFault then
        if replyRecvCallTakeReplyInert st tid c grant then
          replyRendezvousDelivered st c server rid layout rf len badgeWord badged executingCore
        else performReplyCapsOfReplier st c server rid layout rf len badgeWord badged executingCore
          tid ct.bufferFrame ct.bufferRights ct.ipcBuffer ct.rootNode ct.rootGuard ct.rootGuardSize
      else
        performFaultReplyAnswer st c server rid executingCore ct.faultKind label ct.faultIp
          ct.faultSp ct.faultLr ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5
          ct.faultX6 ct.faultX7 layout rf (min len layout.msgRegs.size)
  | none => st

/-- **The reply arm's writes on a popped reply, its caller's server recorded**:
the fault answer, the message alone, or the transfer and the message
(`performFaultReplyPopAnswer`, `performReplyPopDelivered`,
`performReplyPopCapsOfReplier`).  Out of line, as `replyHeldInPlaceWrite`. -/
@[noinline] def replyHeldPopWrite (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (len label : Nat) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (badgeWord : SeLe4n.Badge) (badged grant : Bool)
    (c server : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (keep : Bool)
    (st : SystemState) : SystemState :=
  match st.getTcb? c with
  | some ct =>
      if ct.faultWords.isFault then
        performFaultReplyPopAnswer st c server rid executingCore ct.faultKind label ct.faultIp
          ct.faultSp ct.faultLr ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5
          ct.faultX6 ct.faultX7 layout rf (min len layout.msgRegs.size) keep
      else if replyRecvCallTakeReplyInert st tid c grant then
        performReplyPopDelivered st c server rid layout rf len badgeWord badged executingCore keep
      else performReplyPopCapsOfReplier st c server rid layout rf len badgeWord badged executingCore
        tid ct.bufferFrame ct.bufferRights ct.ipcBuffer
          ct.rootNode ct.rootGuard ct.rootGuardSize keep
  | none => st

/-- **The reply arm's writes on a popped reply, its caller recording no
server** (`performFaultReplyPopUnheldAnswer`, `performReplyPopUnheldDelivered`,
`performReplyPopUnheldCapsOfReplier`).  Out of line, as `replyHeldInPlaceWrite`. -/
@[noinline] def replyUnheldPopWrite (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (len label : Nat) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (badgeWord : SeLe4n.Badge) (badged grant : Bool)
    (c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (keep : Bool) (st : SystemState) :
    SystemState :=
  match st.getTcb? c with
  | some ct =>
      if ct.faultWords.isFault then
        performFaultReplyPopUnheldAnswer st c rid executingCore ct.faultKind label ct.faultIp
          ct.faultSp ct.faultLr ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5
          ct.faultX6 ct.faultX7 layout rf (min len layout.msgRegs.size) keep
      else if replyRecvCallTakeReplyInert st tid c grant then
        performReplyPopUnheldDelivered st c rid layout rf len badgeWord badged executingCore keep
      else performReplyPopUnheldCapsOfReplier st c rid layout rf len badgeWord badged executingCore
        tid ct.bufferFrame ct.bufferRights ct.ipcBuffer
          ct.rootNode ct.rootGuard ct.rootGuardSize keep
  | none => st

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- WS-ZA ZA4.7: the checked reply arm (`dispatchWithCapChecked`'s `.reply`
case), refusing in the state it was handed (`endpointReplyCheckedArmR_eq`).  A
reply to an unfaulted caller blocked on it whose checks all pass before any
write (`replyWakesInPlace`) writes in place on a state nothing else holds
(`performReplyRendezvous`, `replyTransferChecked_inPlace`), and one to a
faulted caller under the same checks answers its fault in place
(`performFaultReplyAnswer`, `faultReplyTransferChecked_inPlace`), as one on a
donated reply or to a caller recording no server does
(`performFaultReplyPopAnswer`, `performFaultReplyPopUnheldAnswer`), the answer the
`.replyRecv` arm shares (`performFaultAnswer`).  An unfaulted caller is
answered by the message alone when the reply transfers no capability
(`replyTransferInertW`: the reply capability lacks the grant right, or the
caller has no IPC buffer or names no receive slot); any other reply takes the
in-place arm that runs seL4's `doReplyTransfer` capability transfer after the
reply's writes (`replyHeldInPlaceWrite`, `replyHeldPopWrite`,
`replyUnheldPopWrite`), the reply capability read as its words: the reply
object, its badge and whether it grants. -/
@[inline] def endpointReplyArmOnR (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len label : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (rid0 : SeLe4n.ReplyId)
    (badgeWord : SeLe4n.Badge) (badged grant : Bool) (keep : Bool) : RefusalCarrying Unit :=
  fun st =>
    match st.getReply? rid0 with
    | some rp0 =>
        match rp0.caller with
        | some c =>
            if !securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) then
              .error (.replyCapInvalid, st) else
            match st.getTcb? c with
            | some ct =>
                match ct.ipcState with
                | .blockedOnReply _ (some server) =>
                    match ct.replyObject with
                    | some rid =>
                        if server.isReserved then
                          .error ((if c.isReserved then .objectNotFound
                            else .invalidArgument 0), st) else
                        if !decide (Architecture.regMessageLength layout len >
                              maxMessageRegisters) &&
                            securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) &&
                            !server.isReserved && replyWakesAnyInPlace st c rid then
                          .ok ((), replyHeldInPlaceWrite layout rf len label tid executingCore
                            badgeWord badged grant c server rid st)
                        else if replyPopRefusalCode st rid c != 0 then
                          .error (popRefusalError (replyPopRefusalCode st rid c), st)
                        else
                          .ok ((), replyHeldPopWrite layout rf len label tid executingCore
                            badgeWord badged grant c server rid keep st)
                    | none =>
                        .error ((if c.isReserved then .objectNotFound else .illegalState), st)
                | .blockedOnReply _ none =>
                    match ct.replyObject with
                    | some rid =>
                        if replyPopRefusalCode st rid c != 0 then
                          .error (popRefusalError (replyPopRefusalCode st rid c), st)
                        else
                          .ok ((), replyUnheldPopWrite layout rf len label tid executingCore
                            badgeWord badged grant c rid keep st)
                    | none =>
                        .error ((if c.isReserved then .objectNotFound else .illegalState), st)
                | _ =>
                    .error ((if securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) then
                      (if c.isReserved then .objectNotFound else .replyCapInvalid)
                      else .replyCapInvalid), st)
            | none =>
                .error ((if securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) then
                  .objectNotFound else .replyCapInvalid), st)
        | none => .error (.replyCapInvalid, st)
    | none => .error (.replyCapInvalid, st)

/-- The code of a refusal the checked reply arm makes (`replyArmErrorOf` reads
it back): `0` for none, and for an error outside the arm's five, so no cell is
built for the refusal. -/
@[inline] def replyArmCodeOf : KernelError → Nat
  | .replyCapInvalid => 1
  | .objectNotFound => 2
  | .invalidArgument n => if n == 0 then 3 else 0
  | .illegalState => 4
  | .invalidCapability n => if n == 0 then 5 else 0
  | _ => 0

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- The refusal a checked reply arm's code names (`replyArmCodeOf`). -/
@[inline] def replyArmErrorOf : Nat → KernelError
  | 1 => .replyCapInvalid
  | 2 => .objectNotFound
  | 3 => .invalidArgument 0
  | 4 => .illegalState
  | _ => .invalidCapability 0

/-- **The checked reply arm's refusal, checks first**: the code of the refusal
the arm makes on a reply object, on the entry state (`endpointReplyArmOnR`),
`0` where it writes.  Every write is dead here and dropped.  Out of line, the
state borrowed, so the reply's checks are compiled once for every arm that
answers a reply. -/
@[noinline] def replyArmRefusalCode (ctx : @& LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : @& SeLe4n.RegisterFile) (len label : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (rid0 : SeLe4n.ReplyId)
    (badgeWord : SeLe4n.Badge) (badged grant : Bool) (keep : Bool) (st : @& SystemState) : Nat :=
  match endpointReplyArmOnR ctx layout rf len label tid executingCore rid0 badgeWord badged grant
      keep st with
  | .error (e, _) => replyArmCodeOf e
  | .ok _ => 0

/-- **The checked reply arm's writes**: the state the arm commits on a reply
object where it refuses nothing (`endpointReplyArmOnR`), the entry state where
it refuses.  Out of line, so every arm that answers a reply shares one copy,
and no result is built. -/
@[noinline] def replyArmWritten (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len label : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (rid0 : SeLe4n.ReplyId)
    (badgeWord : SeLe4n.Badge) (badged grant : Bool) (keep : Bool) (st : SystemState) :
    SystemState :=
  match endpointReplyArmOnR ctx layout rf len label tid executingCore rid0 badgeWord badged grant
      keep st with
  | .ok ((), s) => s
  | .error _ => st

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The checked reply arm on a reply object, checks first**: the refusal's
code on the entry state (`replyArmRefusalCode`), then the writes
(`replyArmWritten`).  It is `endpointReplyArmOnR`
(`endpointReplyArmCheckedR_eq_onR`). -/
@[inline] def endpointReplyArmCheckedR (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len label : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (rid0 : SeLe4n.ReplyId)
    (badgeWord : SeLe4n.Badge) (badged grant : Bool) (keep : Bool) : RefusalCarrying Unit :=
  fun st =>
    let code := replyArmRefusalCode ctx layout rf len label tid executingCore rid0 badgeWord badged
      grant keep st
    if code != 0 then .error (replyArmErrorOf code, st)
    else .ok ((), replyArmWritten ctx layout rf len label tid executingCore rid0 badgeWord badged
      grant keep st)

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- WS-ZA ZA4.7, WS-SX SX53.3: the checked reply arm (`dispatchWithCapChecked`'s
`.reply` case), checks first on the reply object the capability names
(`endpointReplyArmCheckedR`).  It is the arm's branches
(`endpointReplyCheckedArmR_eq_branches`). -/
@[inline] def endpointReplyCheckedArmR (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len _extraCaps label : Nat)
    (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (cap : Capability) (keep : Bool := false) : RefusalCarrying Unit :=
  fun st =>
    match cap.target with
    | .replyCap rid0 =>
        endpointReplyArmCheckedR ctx layout rf len label tid executingCore rid0 SeLe4n.Badge.zero
          false (cap.rights.mem .grant) keep st
    | _ => .error (.invalidCapability 0, st)

/-- Every refusal of the checked reply arm on a reply object carries its entry
state and names one of the arm's errors. -/
theorem endpointReplyArmOnR_error {ctx : LabelingContext}
    {layout : SeLe4n.SyscallRegisterLayout} {rf : SeLe4n.RegisterFile} {len label : Nat}
    {tid : SeLe4n.ThreadId} {executingCore : Concurrency.CoreId} {rid0 : SeLe4n.ReplyId}
    {badgeWord : SeLe4n.Badge} {badged grant keep : Bool}
    {st s : SystemState} {e : KernelError}
    (h : endpointReplyArmOnR ctx layout rf len label tid executingCore rid0 badgeWord badged grant
      keep st = .error (e, s)) :
    s = st ∧ replyArmErrorOf (replyArmCodeOf e) = e ∧ replyArmCodeOf e ≠ 0 := by
  unfold endpointReplyArmOnR at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨rfl, rfl, by decide⟩)
    | (cases h; refine ⟨rfl, ?_, ?_⟩ <;> unfold popRefusalError <;> split <;> decide)

/-- **The checked reply arm on a reply object is its branches**: the refusal's
code read first, then the writes, with no assumption. -/
theorem endpointReplyArmCheckedR_eq_onR (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len label : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (rid0 : SeLe4n.ReplyId)
    (badgeWord : SeLe4n.Badge) (badged grant keep : Bool) (st : SystemState) :
    endpointReplyArmCheckedR ctx layout rf len label tid executingCore rid0 badgeWord badged grant
        keep st =
      endpointReplyArmOnR ctx layout rf len label tid executingCore rid0 badgeWord badged grant
        keep st := by
  unfold endpointReplyArmCheckedR replyArmRefusalCode replyArmWritten
  dsimp only
  cases hB : endpointReplyArmOnR ctx layout rf len label tid executingCore rid0 badgeWord badged
      grant keep st with
  | error es =>
    obtain ⟨e, s⟩ := es
    obtain ⟨rfl, hE, hN⟩ := endpointReplyArmOnR_error hB
    simp only [bne_iff_ne, ne_eq, hN, not_false_eq_true, ↓reduceIte, hE]
  | ok us =>
    obtain ⟨⟨⟩, s⟩ := us
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

/-- **The checked reply arm is its branches**, with no assumption. -/
theorem endpointReplyCheckedArmR_eq_branches (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len extraCaps label : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability) (keep : Bool)
    (st : SystemState) :
    endpointReplyCheckedArmR ctx layout rf len extraCaps label tid executingCore cap keep st =
      match cap.target with
      | .replyCap rid0 =>
          endpointReplyArmOnR ctx layout rf len label tid executingCore rid0 SeLe4n.Badge.zero
            false (cap.rights.mem .grant) keep st
      | _ => .error (.invalidCapability 0, st) := by
  unfold endpointReplyCheckedArmR
  split
  · exact endpointReplyArmCheckedR_eq_onR ..
  · rfl

theorem endpointReplyCheckedArmR_eq_general (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len extraCaps label : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability)
    (keep : Bool) (hL : layout.msgRegs.size ≤ 4) (st : SystemState)
    (hRq : ReplyFrameCounted st tid) :
    endpointReplyCheckedArmR ctx layout rf len extraCaps label tid executingCore cap keep st =
      endpointReplyCheckedArmGeneralR ctx
      { length := len, extraCaps := extraCaps, label := label }
      (Architecture.regMessageRegs layout rf) tid
        executingCore cap keep st := by
  rw [endpointReplyCheckedArmR_eq_branches]
  unfold endpointReplyArmOnR replyHeldInPlaceWrite
    replyHeldPopWrite replyUnheldPopWrite
  split
  · next rid0 hTgt =>
    split
    · next rp0 hR0 =>
      split
      · next c hC =>
        split
        · next hNF =>
          have hAns : replyAnsweredCaller? st rid0 = some c := by
            rw [replyAnsweredCaller?_of_getReply st rid0 rp0 hR0, hC]
          simp only [Bool.not_eq_true'] at hNF
          simp only [endpointReplyCheckedArmGeneralR, hTgt, hAns, hNF, Bool.false_eq_true,
            ↓reduceIte]
        split
        · next ct hT =>
          simp only [replyRecvCallTakeReplyInert_of_tcb (tid := tid) (grant := cap.rights.mem .grant)
            hT]
          split
          · next ep server hIpc =>
            split
            · next rid hRO =>
              split
              · next hSR =>
                have hAns : replyAnsweredCaller? st rid0 = some c := by
                  rw [replyAnsweredCaller?_of_getReply st rid0 rp0 hR0, hC]
                simp only [endpointReplyCheckedArmGeneralR, hTgt, hAns]
                by_cases hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true
                · rw [if_pos hFlow, replyTransferOnCoreChecked_serverReserved ctx tid c _ _ _ _ _ st
                    keep ct ep server hFlow hT hIpc hSR (by rw [hRO]; rfl)]
                · exfalso; simp_all
              split
              · next hG =>
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hG
                obtain ⟨⟨⟨hSz, hFlow⟩, hSRes⟩, hW⟩ := hG
                have hAns : replyAnsweredCaller? st rid0 = some c := by
                  rw [replyAnsweredCaller?_of_getReply st rid0 rp0 hR0, hC]
                simp only [endpointReplyCheckedArmGeneralR, hTgt, hAns, hFlow, ↓reduceIte]
                split
                · next hNoF =>
                  simp only [Bool.not_eq_true'] at hNoF
                  split
                  · next hI =>
                    rw [replyRendezvousDelivered_eq _ _ _ _ _ _ _ _ _ _]
                    rw [replyTransferChecked_inPlace ctx st tid c server ct ep rid
                      { length := len, extraCaps := extraCaps, label := label }
                      (Architecture.regMessageRegs layout rf) _ _ executingCore
                      (by rw [← Architecture.regMessageBody_size layout rf len] at hSz; exact hSz)
                      ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hIpc hRO hSRes hW hNoF
                      (replyTransferInert_of_W hI) hFlow keep]
                    rfl
                  · next hI =>
                    simp only [Bool.not_eq_true] at hI
                    refine (performReplyCapsOfReplier_eq_general ctx layout rf len extraCaps label tid
                      executingCore cap c server rid rid0 ct ep st hTgt hAns hFlow hT hIpc hRO hSRes
                      hW hNoF hI (regMessageLength_le_four hL len) hRq keep).trans ?_
                    simp only [endpointReplyCheckedArmGeneralR, hTgt, hAns, hFlow, ↓reduceIte]
                · next hF =>
                  simp only [Bool.not_eq_true', Bool.not_eq_false] at hF
                  rw [faultReplyTransferChecked_inPlace ctx st tid c server ct ep rid
                    { length := len, extraCaps := extraCaps, label := label } layout rf _ _
                    executingCore ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hIpc hRO hSRes
                    hW hF keep]
              · split
                · next hK =>
                  have hAns : replyAnsweredCaller? st rid0 = some c := by
                    rw [replyAnsweredCaller?_of_getReply st rid0 rp0 hR0, hC]
                  have hCRes : c.isReserved = false := by
                    have := SeLe4n.ThreadId.ofLinkCode_ne_reserved rp0.callerCode
                    simp only [Reply.caller] at hC
                    rw [hC] at this
                    cases c; simp_all [SeLe4n.ThreadId.isReserved]
                  by_cases hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true
                  · simp only [endpointReplyCheckedArmGeneralR, hTgt, hAns, hFlow, ↓reduceIte]
                    rw [replyTransferOnCoreChecked_popRefused ctx tid c _ _ _ _ executingCore st keep
                      ct ep _ rid hT hIpc hRO hCRes (fun x hx => by cases hx; simp_all) hFlow
                      (Nat.not_lt.mpr (extractMessageRegisters_length _ _)) (by simpa using hK)]
                  · exfalso; simp_all
                split
                · next hF =>
                  rename_i hSRn _ hKn
                  have hAns : replyAnsweredCaller? st rid0 = some c := by
                    rw [replyAnsweredCaller?_of_getReply st rid0 rp0 hR0, hC]
                  have hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true := by
                    simpa using ‹¬(!securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c)) = true›
                  have hCRes : c.isReserved = false := by
                    have := SeLe4n.ThreadId.ofLinkCode_ne_reserved rp0.callerCode
                    simp only [Reply.caller] at hC
                    rw [hC] at this
                    cases c; simp_all [SeLe4n.ThreadId.isReserved]
                  simp only [endpointReplyCheckedArmGeneralR, hTgt, hAns, hFlow, ↓reduceIte]
                  rw [faultReplyTransferChecked_popWritten ctx st tid c (some server) ct ep rid
                    { length := len, extraCaps := extraCaps, label := label } layout rf _ _
                    executingCore ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hIpc hRO hCRes
                    (fun x hx => by cases hx; simpa using hSRn) (by simpa using hKn) hF keep,
                    performFaultReplyPopAnswer_eq]
                split
                rotate_left
                · rename_i hSRn _ hKn hFn hI
                  simp only [Bool.not_eq_true] at hI
                  have hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true := by
                    simpa using ‹¬(!securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c)) = true›
                  have hCRes : c.isReserved = false := by
                    have := SeLe4n.ThreadId.ofLinkCode_ne_reserved rp0.callerCode
                    simp only [Reply.caller] at hC
                    rw [hC] at this
                    cases c; simp_all [SeLe4n.ThreadId.isReserved]
                  exact performReplyPopCapsOfReplier_eq_general ctx layout rf len extraCaps label tid
                    executingCore cap c server rid rid0 ct ep st hTgt
                    (by rw [replyAnsweredCaller?_of_getReply st rid0 rp0 hR0, hC]) hFlow hT hIpc hRO
                    hCRes (by simpa using hSRn) (by simpa using hKn) (by simpa using hFn) hI
                    (regMessageLength_le_four hL len) hRq keep
                rename_i hSRn _ hKn hFn hI
                have hSz4 := regMessageLength_le_four hL len
                have hAns : replyAnsweredCaller? st rid0 = some c := by
                  rw [replyAnsweredCaller?_of_getReply st rid0 rp0 hR0, hC]
                have hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true := by
                  simpa using ‹¬(!securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c)) = true›
                have hCRes : c.isReserved = false := by
                  have := SeLe4n.ThreadId.ofLinkCode_ne_reserved rp0.callerCode
                  simp only [Reply.caller] at hC
                  rw [hC] at this
                  cases c; simp_all [SeLe4n.ThreadId.isReserved]
                simp only [endpointReplyCheckedArmGeneralR, hTgt, hAns, hFlow, ↓reduceIte]
                rw [replyTransferChecked_popWritten ctx st tid c server ct ep rid
                  { length := len, extraCaps := extraCaps, label := label }
                  (Architecture.regMessageRegs layout rf) layout rf len SeLe4n.Badge.zero false
                  executingCore
                  { registers := extractMessageRegisters (Architecture.regMessageRegs layout rf) { length := len, extraCaps := extraCaps, label := label }, badge := none }
                  _ rfl hSz4 ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hIpc hRO hCRes
                  (by simpa using hSRn) (by simpa using hKn) (by simpa using hFn)
                  (replyTransferInert_of_W hI) hFlow keep]
            · next hRO =>
              have hAns : replyAnsweredCaller? st rid0 = some c := by
                rw [replyAnsweredCaller?_of_getReply st rid0 rp0 hR0, hC]
              simp only [endpointReplyCheckedArmGeneralR, hTgt, hAns]
              by_cases hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true
              · rw [if_pos hFlow, replyTransferOnCoreChecked_noReplyObject ctx tid c _ _ _ _ _ st
                  keep ct ep _ hFlow hT hIpc hRO]
              · exfalso; simp_all
          · next ep hIpc =>
            split
            · next rid hRO =>
              split
              · next hK =>
                have hAns : replyAnsweredCaller? st rid0 = some c := by
                  rw [replyAnsweredCaller?_of_getReply st rid0 rp0 hR0, hC]
                have hCRes : c.isReserved = false := by
                  have := SeLe4n.ThreadId.ofLinkCode_ne_reserved rp0.callerCode
                  simp only [Reply.caller] at hC
                  rw [hC] at this
                  cases c; simp_all [SeLe4n.ThreadId.isReserved]
                by_cases hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true
                · simp only [endpointReplyCheckedArmGeneralR, hTgt, hAns, hFlow, ↓reduceIte]
                  rw [replyTransferOnCoreChecked_popRefused ctx tid c _ _ _ _ executingCore st keep
                    ct ep _ rid hT hIpc hRO hCRes (fun x hx => by cases hx) hFlow
                    (Nat.not_lt.mpr (extractMessageRegisters_length _ _)) (by simpa using hK)]
                · exfalso; simp_all
              split
              · next hF =>
                rename_i hKn
                have hAns : replyAnsweredCaller? st rid0 = some c := by
                  rw [replyAnsweredCaller?_of_getReply st rid0 rp0 hR0, hC]
                have hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true := by
                  simpa using ‹¬(!securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c)) = true›
                have hCRes : c.isReserved = false := by
                  have := SeLe4n.ThreadId.ofLinkCode_ne_reserved rp0.callerCode
                  simp only [Reply.caller] at hC
                  rw [hC] at this
                  cases c; simp_all [SeLe4n.ThreadId.isReserved]
                simp only [endpointReplyCheckedArmGeneralR, hTgt, hAns, hFlow, ↓reduceIte]
                rw [faultReplyTransferChecked_popWritten ctx st tid c none ct ep rid
                  { length := len, extraCaps := extraCaps, label := label } layout rf _ _
                  executingCore ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hIpc hRO hCRes
                  (fun x hx => by cases hx) (by simpa using hKn) hF keep,
                  performFaultReplyPopUnheldAnswer_eq]
              split
              rotate_left
              · rename_i hKn hFn hI
                simp only [Bool.not_eq_true] at hI
                have hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true := by
                  simpa using ‹¬(!securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c)) = true›
                have hCRes : c.isReserved = false := by
                  have := SeLe4n.ThreadId.ofLinkCode_ne_reserved rp0.callerCode
                  simp only [Reply.caller] at hC
                  rw [hC] at this
                  cases c; simp_all [SeLe4n.ThreadId.isReserved]
                exact performReplyPopUnheldCapsOfReplier_eq_general ctx layout rf len extraCaps label tid
                  executingCore cap c rid rid0 ct ep st hTgt
                  (by rw [replyAnsweredCaller?_of_getReply st rid0 rp0 hR0, hC]) hFlow hT hIpc hRO
                  hCRes (by simpa using hKn) (by simpa using hFn) hI
                  (regMessageLength_le_four hL len) hRq keep
              rename_i hKn hFn hI
              have hSz4 := regMessageLength_le_four hL len
              have hAns : replyAnsweredCaller? st rid0 = some c := by
                rw [replyAnsweredCaller?_of_getReply st rid0 rp0 hR0, hC]
              have hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true := by
                simpa using ‹¬(!securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c)) = true›
              have hCRes : c.isReserved = false := by
                have := SeLe4n.ThreadId.ofLinkCode_ne_reserved rp0.callerCode
                simp only [Reply.caller] at hC
                rw [hC] at this
                cases c; simp_all [SeLe4n.ThreadId.isReserved]
              simp only [endpointReplyCheckedArmGeneralR, hTgt, hAns, hFlow, ↓reduceIte]
              rw [replyTransferChecked_popUnheldWritten ctx st tid c ct ep rid
                { length := len, extraCaps := extraCaps, label := label }
                (Architecture.regMessageRegs layout rf) layout rf len SeLe4n.Badge.zero false
                executingCore
                { registers := extractMessageRegisters (Architecture.regMessageRegs layout rf) { length := len, extraCaps := extraCaps, label := label }, badge := none }
                _ rfl hSz4 ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hIpc hRO hCRes
                (by simpa using hKn) (by simpa using hFn)
                (replyTransferInert_of_W hI) hFlow keep]
            · next hRO =>
              have hAns : replyAnsweredCaller? st rid0 = some c := by
                rw [replyAnsweredCaller?_of_getReply st rid0 rp0 hR0, hC]
              simp only [endpointReplyCheckedArmGeneralR, hTgt, hAns]
              by_cases hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true
              · rw [if_pos hFlow, replyTransferOnCoreChecked_noReplyObject ctx tid c _ _ _ _ _ st
                  keep ct ep _ hFlow hT hIpc hRO]
              · exfalso; simp_all
          · next hIpcS hIpcO =>
            have hAns : replyAnsweredCaller? st rid0 = some c := by
              rw [replyAnsweredCaller?_of_getReply st rid0 rp0 hR0, hC]
            simp only [endpointReplyCheckedArmGeneralR, hTgt, hAns]
            by_cases hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true
            · rw [if_pos hFlow, replyTransferOnCoreChecked_notWaiting ctx tid c _ _ _ _ _ st keep hFlow
                (fun ct' hT' e s hB => by
                  rw [hT] at hT'; cases hT'
                  cases s with
                  | none => exact hIpcO e hB
                  | some srv => exact hIpcS e srv hB)]
              simp only [hT, hFlow, ↓reduceIte]
            · simp only [hFlow, Bool.false_eq_true, ↓reduceIte]
        · next hT =>
          have hAns : replyAnsweredCaller? st rid0 = some c := by
            rw [replyAnsweredCaller?_of_getReply st rid0 rp0 hR0, hC]
          simp only [endpointReplyCheckedArmGeneralR, hTgt, hAns]
          by_cases hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true
          · rw [if_pos hFlow, replyTransferOnCoreChecked_notWaiting ctx tid c _ _ _ _ _ st keep hFlow
              (fun ct' hT' => by rw [hT] at hT'; cases hT')]
            simp only [hT, hFlow, ↓reduceIte]
          · simp only [hFlow, Bool.false_eq_true, ↓reduceIte]
      · next hC =>
        simp only [endpointReplyCheckedArmGeneralR, hTgt, replyAnsweredCaller?, hR0,
          Option.bind_some, hC]
    · next hR0 =>
      simp only [endpointReplyCheckedArmGeneralR, hTgt, replyAnsweredCaller?, hR0,
        Option.bind_none]
  · next hTgt =>
    unfold endpointReplyCheckedArmGeneralR
    split
    · next rid h => exact absurd h (hTgt rid)
    · rfl

theorem endpointReplyCheckedArmR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (hReply : decoded.syscallId = .reply)
    (hRegs : Architecture.regMessageRegs layout rf = decoded.msgRegs)
    (hL : layout.msgRegs.size ≤ 4) (st : SystemState) (hRq : ReplyFrameCounted st tid) :
    endpointReplyCheckedArmR ctx layout rf decoded.msgInfo.length decoded.msgInfo.extraCaps
        decoded.msgInfo.label tid executingCore cap false st =
      RefusalCarrying.ofKernel (dispatchWithCapChecked ctx decoded tid executingCore gate cap) st := by
  rw [endpointReplyCheckedArmR_eq_general (hL := hL) (hRq := hRq), hRegs]
  exact congrFun (endpointReplyCheckedArmGeneralR_eq ctx decoded tid executingCore gate cap hReply) st

/-- WS-ZA ZA4.7: the reply's slot check, gate, arm and taint step on the
capability its operand resolved to; a reply moves content to the answered
caller (`replyTaintCaller?`).  Every refusal carries the state it was handed
(`replyOperandArmThenTaintR_eq`). -/
@[inline] def replyOperandArmThenTaintR (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len extraCaps label : Nat)
    (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (requiredRight : Option AccessRight)
    (operand : Option Capability) : RefusalCarrying Unit :=
  fun st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
        if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
        else if !syscallTargetAccepted .reply st cap then .error (.invalidCapability 0, st)
        else if cap.admitsRight requiredRight then
          let callerCode := ThreadId.linkCode (replyTaintCaller? st cap)
          withTaintWordsAt st tid.toObjId fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
          match endpointReplyCheckedArmR ctx layout rf len extraCaps label tid executingCore cap false
              st with
          | .error refusal => .error refusal
          | .ok ((), stPost) => .ok ((), sendTaintStep callerCode tid ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ stPost)
        else .error (syscallMissingRightError .reply, st)

theorem replyOperandArmThenTaintR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate)
    (preEpoch : Nat) (preLength : Nat)
    (st : SystemState) (ref : CSpaceAddr)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (hReply : decoded.syscallId = .reply)
    (hRegs : Architecture.regMessageRegs layout rf = decoded.msgRegs)
    (hL : layout.msgRegs.size ≤ 4) (hRq : ReplyFrameCounted st tid)
    (hRef : gate.lookupSlot st = .ok ref)
    (hOperand : syscallOperandCap? st tid decoded.capAddr = SystemState.lookupSlotCap st ref) :
    replyOperandArmThenTaintR ctx layout rf decoded.msgInfo.length decoded.msgInfo.extraCaps
        decoded.msgInfo.label tid executingCore
        gate.requiredRight (SystemState.lookupSlotCap st ref) st =
      RefusalCarrying.ofKernel (dispatchCheckedArmThenTaint ctx decoded tid executingCore gate none
        (syscallTaintPlan st tid decoded) preEpoch preLength st.declassificationTaint) st := by
  simp only [dispatchCheckedArmThenTaint_of_ne (decoded := decoded) (by rw [hReply]; decide), RefusalCarrying.ofKernel,
    hReply, syscallInvokeTyped, syscallResolveCap, hRef]
  simp only [replyTaintStep_eq st tid decoded hReply (wT := st.taintWordsAt tid.toObjId)
    (hT := decode_taintWordsAt st _), hOperand]
  generalize SystemState.lookupSlotCap st ref = operand
  rcases operand with _ | cap
  · rfl
  · simp only [replyOperandArmThenTaintR]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    · by_cases hType : syscallTargetAccepted .reply st cap = false
      · simp only [hIdle, hType, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      replace hType : syscallTargetAccepted .reply st cap = true := by simpa using hType
      by_cases hRight : cap.admitsRight gate.requiredRight = true
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true, withTaintWordsAt_eq,
          TaintWords.mk_fields]
        rw [endpointReplyCheckedArmR_eq ctx decoded tid executingCore gate cap layout rf hReply
          hRegs hL st hRq]
        simp only [RefusalCarrying.ofKernel]
        rcases dispatchWithCapChecked ctx decoded tid executingCore gate cap st with
          _ | ⟨⟨⟩, stPost⟩ <;> rfl
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]

/-- WS-ZA ZA4.7: the reply's dispatch: `dispatchOperandCheckedR` with the
reply's arm (`dispatchReplyCheckedR_eq`).

A specification: the compiled entry runs the arm out of line
(`syscallEntryRoutedK`), so no code is generated for it. -/
noncomputable def dispatchReplyCheckedR (ctx : LabelingContext) (capAddr : SeLe4n.CPtr)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len extraCaps label : Nat)
    (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat) : RefusalCarrying Unit :=
  dispatchOperandCheckedR capAddr tid executingCore xc
    (replyOperandArmThenTaintR ctx layout rf len extraCaps label tid executingCore
      (syscallRequiredRight .reply))

theorem dispatchReplyCheckedR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (hReply : decoded.syscallId = .reply)
    (hRegs : Architecture.regMessageRegs layout rf = decoded.msgRegs)
    (hL : layout.msgRegs.size ≤ 4) (st : SystemState) (hRq : ReplyFrameCounted st tid) :
    dispatchReplyCheckedR ctx decoded.capAddr layout rf decoded.msgInfo.length
        decoded.msgInfo.extraCaps
        decoded.msgInfo.label tid executingCore (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) st =
      RefusalCarrying.ofKernel (dispatchSyscallChecked ctx decoded tid executingCore) st := by
  apply dispatchOperandCheckedR_eq_at ctx decoded tid executingCore _ (by rw [hReply]; decide) st
    (hNR := by rw [hReply]; decide)
  intro tcb ref hTcb hRef
  have hArm := replyOperandArmThenTaintR_eq ctx decoded tid executingCore
    { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
    st.declassificationAuditEpoch st.declassificationAudit.length
    st ref layout rf hReply hRegs hL hRq hRef
    (syscallOperandCap?_of_resolved st tid _ tcb ref hTcb hRef)
  simp only [hReply] at hArm ⊢
  exact hArm

/-! ### The capability-carrying send and call -/

/-- The checked send arm for a sender whose frame asks to transfer
capabilities, through the specification's send.  Every refusal carries the
state the arm was handed, as the specification's refusal does
(`endpointSendCapsGeneralR_eq`); the transfer itself never refuses
(`receiveTransferCaps_ok`).

A specification: the compiled arm writes each shape in place and never reaches
it (`endpointSendCapsCheckedArmR`), so no code is generated for it. -/
noncomputable def endpointSendCapsGeneralR (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (cap : Capability) : RefusalCarrying Unit :=
  fun st =>
    match cap.target with
    | .object epId =>
        if sendDropsMessage ctx (Syscall.wordSendBlocks (callerSyscallWord st tid)) st tid epId then
          .ok ((), st)
        else
        let woken? := (st.getEndpoint? epId).bind (·.receiveQ.head)
        match endpointSendCrossCoreDispatchChecked ctx epId tid
            (.frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply))
            executingCore st with
        | (st', .ok (summary, _)) =>
            .ok ((), Architecture.stageWokenDelivery (clearWokenReceiverStashPure woken? st')
              woken? summary.capInfo)
        | (_, .error e) => .error (e, st)
    | _ => .error (.invalidCapability 0, st)

theorem endpointSendCapsGeneralR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (hSend : decoded.syscallId = .send) :
    endpointSendCapsGeneralR ctx tid executingCore cap =
      RefusalCarrying.ofKernel (dispatchWithCapChecked ctx decoded tid executingCore gate cap) := by
  funext st
  simp only [endpointSendCapsGeneralR, RefusalCarrying.ofKernel, dispatchWithCapChecked,
    dispatchCapabilityOnly, hSend]
  cases cap.target with
  | object epId =>
    simp only
    by_cases hD : sendDropsMessage ctx (Syscall.wordSendBlocks (callerSyscallWord st tid)) st tid
        epId = true
    · simp only [hD, ↓reduceIte]
    simp only [Bool.not_eq_true] at hD
    simp only [hD, Bool.false_eq_true, ↓reduceIte]
    rcases endpointSendCrossCoreDispatchChecked ctx epId tid
        (.frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply)) executingCore st with
      ⟨st', _ | ⟨summary, sgi⟩⟩
    · rfl
    · simp only [clearWokenReceiverStash_eq_pure]
  | _ => rfl

/-- The number of extra capabilities a frame names (`routedExtraCaps`), or none
without the grant right, computed without a branch: a branch here would join
the sender's words read from the state across the state's last use. -/
@[inline] def grantedExtraCaps (grant : Bool) (rf : SeLe4n.RegisterFile) : Nat :=
  (((SeLe4n.readRegWord rf SeLe4n.arm64DefaultLayout.msgInfoReg >>> 7) &&& 3) *
    grant.toUInt64).toNat

theorem grantedExtraCaps_eq (grant : Bool) (rf : SeLe4n.RegisterFile) :
    grantedExtraCaps grant rf = if grant then routedExtraCaps rf else 0 := by
  unfold grantedExtraCaps routedExtraCaps
  cases grant
  · show (_ * (0 : UInt64)).toNat = 0
    rw [UInt64.mul_zero]; rfl
  · show (_ * (1 : UInt64)).toNat = _
    rw [UInt64.mul_one]; rfl

/-- The send-with-capabilities rendezvous, written, for a transfer of `count`
extra capabilities. -/
@[inline] def sendCapsRendezvousW (st : SystemState) (epId : SeLe4n.ObjId)
    (r : SeLe4n.ThreadId) (rt : TCB) (rf : SeLe4n.RegisterFile) (len : Nat)
    (tid : SeLe4n.ThreadId) (cap : Capability) (executingCore : Concurrency.CoreId)
    (count : Nat) : Except (KernelError × SystemState) (Unit × SystemState) :=
  if decide (len ≤ 4) then
    match st.getTcb? tid with
    | some stcb =>
      .ok ((), performSendCapsDelivered st epId r rt.queueNextCode
        SeLe4n.arm64DefaultLayout rf len cap.badgeWord cap.badged executingCore
        stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
        stcb.rootNode stcb.rootGuard stcb.rootGuardSize
        count
        rt.bufferFrame rt.bufferRights rt.ipcBuffer rt.rootNode rt.rootGuard rt.rootGuardSize)
    | none => .error (.objectNotFound, st)
  else
    match st.getTcb? tid with
    | some stcb =>
      .ok ((), performSendCapsDeliveredLong st epId r rt.queueNextCode
        SeLe4n.arm64DefaultLayout rf len tid cap.badgeWord cap.badged
        executingCore stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
          stcb.rootNode stcb.rootGuard stcb.rootGuardSize
        count
        rt.bufferFrame rt.bufferRights rt.ipcBuffer rt.rootNode rt.rootGuard rt.rootGuardSize)
    | none => .error (.objectNotFound, st)

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- The checked send arm for a sender whose frame asks to transfer
capabilities, refusing in the state it was handed
(`endpointSendCapsCheckedArmR_eq`).  The flow gate is asked first, as the
specification's checked dispatch asks it; then every shape is the
capability-free send arm's (`endpointSendCheckedArmR`), its refusal read off
the entry state before any write, and no shape falls back to the
specification.  A rendezvous writes the rendezvous and the wake in place, then
resolves the capabilities in the sender's CSpace and installs or unwraps them
in the receiver's in place, which never refuses (`receiveTransferCaps_ok`), and
writes the frame with the transfer's report (`performSendCapsDelivered`, for
every queue shape: `endpointSendDualWithCapsOnCore_rendezvous_transfer`); a
longer one then copies the overflow words from the sender's IPC buffer into the
receiver's (`performSendCapsDeliveredLong`).  With no receiver waiting a send
resolves no capability (seL4's `sendIPC` blocks the sender with its message and
capability addresses where they are; the receive that takes it resolves them,
`sendCapRequest_of_no_receiver`), so it blocks in place
(`sendBlock_writable_eq`). -/
@[inline] def endpointSendCapsCheckedArmR (ctx : LabelingContext) (rf : SeLe4n.RegisterFile)
    (len : Nat) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability) :
    RefusalCarrying Unit :=
  fun st =>
    match cap.target with
    | .object epId =>
        if sendDropsMessage ctx (Syscall.wordSendBlocks (callerSyscallWord st tid)) st tid epId then
          .ok ((), st)
        else
        if endpointFlowGate ctx epId (ctx.threadLabelOf tid) (ctx.endpointLabelOf epId) then
        match st.getEndpoint? epId with
        | some ep =>
            match ep.receiveQ.head with
            | some r =>
                match st.getTcb? r with
                | some rt =>
                    if (st.getTcb? tid).isSome && !r.isReserved &&
                        sendNextWritableCode st rt.queueNextCode then
                      sendCapsRendezvousW st epId r rt rf len tid cap executingCore
                        (grantedExtraCaps (cap.rights.mem .grant) rf)
                    else .error (.objectNotFound, st)
                | none => .error (.objectNotFound, st)
            | none =>
                if !tid.isReserved then
                  match st.getTcb? tid with
                  | some t =>
                      if enqueueAdmits t then
                        if sendTailWritableCode st ep.sendTailCode then
                          .ok ((), recordSendCapWords (removeRunnableOnCore
                            (storeSendBlock st epId tid ep.sendTailCode) tid executingCore) tid
                            cap.badgeWord cap.badged (cap.rights.mem .grant)
                            (cap.rights.mem .grantReply))
                        else .error (.objectNotFound, st)
                      else if decide (t.ipcState = .ready) then .error (.illegalState, st)
                      else .error (.alreadyWaiting, st)
                  | none => .error (.objectNotFound, st)
                else .error (.objectNotFound, st)
        | none =>
            if (st.getObject? epId).isSome then .error (.invalidCapability 0, st)
            else .error (.objectNotFound, st)
        else .error (.flowDenied, st)
    | _ => .error (.invalidCapability 0, st)

theorem endpointSendCapsCheckedArmR_eq_general (ctx : LabelingContext)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) (sid : SyscallId)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability)
    (st : SystemState)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hTr : TransferringFrameRouted st tid rf capAddr mi sid) :
    endpointSendCapsCheckedArmR ctx rf mi.length tid executingCore cap st =
      endpointSendCapsGeneralR ctx tid executingCore cap st := by
  have hb : cap.badge = SeLe4n.Badge.opt cap.badgeWord cap.badged := rfl
  unfold endpointSendCapsCheckedArmR endpointSendCapsGeneralR
  split
  · next epId hTgt =>
    simp only
    by_cases hD : sendDropsMessage ctx (Syscall.wordSendBlocks (callerSyscallWord st tid)) st tid
        epId = true
    · simp only [hD, ↓reduceIte]
    rw [if_neg hD, if_neg hD]
    unfold endpointSendCrossCoreDispatchChecked
    cases hFlow : endpointFlowGate ctx epId (ctx.threadLabelOf tid)
        (ctx.endpointLabelOf epId) with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
    simp only [↓reduceIte]
    cases hE : st.getEndpoint? epId with
    | none =>
      rw [endpointSendDualWithCapsOnCore_no_caps _ _ _ _ _
        (sendCapRequest_of_no_receiver st epId tid _ (by simp only [hE, Option.bind_none]))]
      unfold endpointSendDualOnCore
      simp only [hE]
      split <;> rfl
    | some ep =>
      simp only [Option.bind_some]
      cases hH : ep.receiveQ.head with
      | some r =>
        simp only
        have hRecv : (st.getEndpoint? epId).bind (·.receiveQ.head) = some r := by
          simp only [hE, Option.bind_some, hH]
        cases hT : st.getTcb? r with
        | none =>
          rw [endpointSendDualWithCapsOnCore_of_error
            (endpointSendDualOnCore_rendezvous_refused st epId ep tid r _ executingCore hE hH
              (by simp [sendRendezvousWritable, hT]))]
        | some rt =>
          simp only
          cases hW : ((st.getTcb? tid).isSome && !r.isReserved &&
              sendNextWritableCode st rt.queueNextCode) with
          | false =>
            rw [endpointSendDualWithCapsOnCore_of_error
              (endpointSendDualOnCore_rendezvous_refused st epId ep tid r _ executingCore
              hE hH (by
                simpa [sendRendezvousWritable, hT, sendNextWritableCode_eq,
                  TCB.ofLinkCode_queueNextCode] using hW))]
            rfl
          | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW
          obtain ⟨⟨hSome, hRes⟩, hNx⟩ := hW
          rw [sendNextWritableCode_eq, TCB.ofLinkCode_queueNextCode] at hNx
          rw [grantedExtraCaps_eq]
          unfold sendCapsRendezvousW
          rw [endpointSendDualWithCapsOnCore_rendezvous_transfer st epId ep tid r rt _ executingCore
            hE hH hT hSome hRes hNx]
          obtain ⟨stcb, hC⟩ := Option.isSome_iff_exists.mp hSome
          simp only [hC]
          split
          · next hShort =>
            simp only [decide_eq_true_eq] at hShort
            have hSz : Architecture.regMessageLength SeLe4n.arm64DefaultLayout mi.length ≤ 4 := by
              have h4 : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
              unfold Architecture.regMessageLength; rw [h4]; omega
            rw [TransferringFrameRouted.message hFrame hTr hShort cap.badge
                (cap.rights.mem .grant) (cap.rights.mem .grantReply) hSome,
              TransferringFrameRouted.sendCapRequest (epId := epId) (r := r) cap.badge
                (cap.rights.mem .grant) (cap.rights.mem .grantReply) hRecv hC (hFrame stcb hC)
                hTr hShort,
              receiverCapTarget?_eq_capTargetOf hT, hb]
            have hEq := sendRendezvousCaps_eq_delivered (hNext := TCB.queueNext_ne_reserved _) st
              epId r rt.queueNext SeLe4n.arm64DefaultLayout rf mi.length cap.badgeWord
              cap.badged executingCore stcb rt
              (if cap.rights.mem .grant then routedExtraCaps rf else 0) hSz
            rw [TCB.linkCode_queueNext] at hEq
            obtain ⟨s, st'', hOk⟩ := receiveTransferCaps_ok
              (frameCapRequestOf st stcb
                (if cap.rights.mem .grant then routedExtraCaps rf else 0))
              (some epId) (capTargetOf st rt)
              (wakeThread (storeSendRendezvous st epId r rt.queueNext
                { registers := Architecture.regMessageBody SeLe4n.arm64DefaultLayout rf
                    mi.length,
                  badge := SeLe4n.Badge.opt cap.badgeWord cap.badged }) r executingCore).1
            rw [hOk] at hEq
            rw [receiveTransferCapsDone_of_ok hOk]
            dsimp only at hEq ⊢
            rw [hEq]
          · next hLong =>
            have hGt : 4 < mi.length := by simp only [decide_eq_true_eq] at hLong; omega
            obtain ⟨hR, hRead⟩ := hTr.long hGt
            rw [routedLongTransferringMessage st tid rf capAddr mi sid hFrame hR hGt
                (hRead hGt) cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply) hSome,
              sendCapRequest_routedLong st epId tid r stcb rf capAddr mi sid cap.badge
                (cap.rights.mem .grant) (cap.rights.mem .grantReply) hRecv hC (hFrame stcb hC)
                hR hGt (hRead hGt),
              receiverCapTarget?_eq_capTargetOf hT, hb]
            have hEq := sendRendezvousCaps_eq_deliveredLong (hNext := TCB.queueNext_ne_reserved _)
              st epId r rt.queueNext SeLe4n.arm64DefaultLayout rf mi.length tid cap.badgeWord
              cap.badged executingCore stcb rt
              (if cap.rights.mem .grant then routedExtraCaps rf else 0) rfl (by omega)
            rw [TCB.linkCode_queueNext] at hEq
            obtain ⟨s, st'', hOk⟩ := receiveTransferCaps_ok
              (frameCapRequestOf st stcb
                (if cap.rights.mem .grant then routedExtraCaps rf else 0))
              (some epId) (capTargetOf st rt)
              (wakeThread (storeSendRendezvous st epId r rt.queueNext
                (longSendMessage SeLe4n.arm64DefaultLayout rf st tid mi.length
                  (SeLe4n.Badge.opt cap.badgeWord cap.badged))) r executingCore).1
            rw [hOk] at hEq
            rw [receiveTransferCapsDone_of_ok hOk]
            dsimp only at hEq ⊢
            rw [hEq]
      | none =>
        simp only
        rw [endpointSendDualWithCapsOnCore_no_caps _ _ _ _ _
          (sendCapRequest_of_no_receiver st epId tid _ (by simp only [hE, Option.bind_some, hH]))]
        have hTl : SeLe4n.ThreadId.ofLinkCode ep.sendTailCode = ep.sendQ.tail := rfl
        by_cases hW : sendBlockWritable st tid ep.sendQ.tail = true
        · unfold sendBlockWritable at hW
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW
          obtain ⟨hRes, hW⟩ := hW
          cases hT : st.getTcb? tid with
          | none => rw [hT] at hW; cases hW
          | some t =>
            rw [hT] at hW
            simp only [Bool.and_eq_true] at hW
            obtain ⟨hA, hTlW⟩ := hW
            rw [← hTl, ← sendTailWritableCode_eq] at hTlW
            simp only [hRes, Bool.not_false, ↓reduceIte, hA, hTlW]
            rw [sendBlock_writable_eq _ _ _ _ _ ep t
                ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE) hH
                ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hA hRes
                (by rw [← hTl, ← sendTailWritableCode_eq]; exact hTlW),
              recordSendCapWords_eq]
            rfl
        · rw [endpointSendDualOnCore_block_refused st epId ep tid _ executingCore hE hH
            (by simpa using hW)]
          simp only [Bool.not_eq_true] at hW
          unfold sendBlockWritable at hW
          unfold sendBlockRefusal
          cases hRes : tid.isReserved with
          | true => rfl
          | false =>
            simp only [hRes, Bool.not_false, Bool.true_and] at hW
            simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
            cases hT : st.getTcb? tid with
            | none => rfl
            | some t =>
              rw [hT] at hW
              simp only
              cases hA : enqueueAdmits t with
              | true =>
                simp only [hA, Bool.true_and] at hW
                rw [← hTl, ← sendTailWritableCode_eq] at hW
                have hRdy : decide (t.ipcState = .ready) = true := by
                  simp only [enqueueAdmits, Bool.and_eq_true] at hA; exact hA.1.1.1
                simp only [hW, hRdy, ↓reduceIte, Bool.false_eq_true]
                rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                split <;> rfl
  · rfl

theorem endpointSendCapsCheckedArmR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (st : SystemState) (hSend : decoded.syscallId = .send)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) (sid : SyscallId)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hTr : TransferringFrameRouted st tid rf capAddr mi sid) :
    endpointSendCapsCheckedArmR ctx rf mi.length tid executingCore cap st =
      RefusalCarrying.ofKernel (dispatchWithCapChecked ctx decoded tid executingCore gate cap)
        st := by
  rw [endpointSendCapsCheckedArmR_eq_general ctx rf capAddr mi sid tid executingCore cap st
      hFrame hTr,
    endpointSendCapsGeneralR_eq ctx decoded tid executingCore gate cap hSend]

/-- The checked call arm for a caller whose frame asks to transfer
capabilities, refusing in the state it was handed
(`endpointCallCapsCheckedArmR_eq`).  The flow gate is asked first, as the
specification's checked dispatch asks it; then every shape is the
capability-free call arm's (`endpointCallCheckedArmR`), its refusal read off
the entry state before any write, and no shape falls back to the
specification.  A rendezvous resolves and installs or unwraps the capabilities
in place after it is written, which never refuses (`receiveTransferCaps_ok`)
and keeps every binding the donation reads: the no-reply rendezvous
(`performCallNoReplyCapsDelivered`, for every queue shape:
`endpointCallCrossCoreDispatch_noLink_transfer`) and the linking one, the
donation included (`callLinkCapsDelivered`,
`endpointCallCrossCoreDispatch_linkCaps_ok`), each of at most four words or
longer.  With no receiver waiting the caller blocks and nothing is resolved
(`sendCapRequest_of_no_receiver`). -/
@[inline] def endpointCallCapsCheckedArmR (ctx : LabelingContext) (rf : SeLe4n.RegisterFile)
    (len : Nat) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability) :
    RefusalCarrying Unit :=
  fun st =>
    match cap.target with
    | .object epId =>
        if endpointFlowGate ctx epId (ctx.threadLabelOf tid) (ctx.endpointLabelOf epId) then
        match st.getEndpoint? epId with
        | some ep =>
            match ep.receiveQ.head with
            | some r =>
                match st.getTcb? r with
                | some rt =>
                    if callLinksNoReply cap.canLinkReply rt then
                      if (lookupTcb st tid).isSome && !r.isReserved &&
                          sendNextWritableCode st rt.queueNextCode then
                        match st.getTcb? tid with
                        | some ctcb =>
                          if decide (len ≤ 4) then
                            .ok ((), performCallNoReplyCapsDelivered st epId tid r
                              rt.queueNextCode SeLe4n.arm64DefaultLayout len cap.badgeWord
                              cap.badged executingCore ctcb.bufferFrame ctcb.bufferRights ctcb.ipcBuffer
                              ctcb.rootNode ctcb.rootGuard ctcb.rootGuardSize
                              (if cap.rights.mem .grant then routedExtraCaps rf else 0)
                              rt.bufferFrame rt.bufferRights rt.ipcBuffer
                              rt.rootNode rt.rootGuard rt.rootGuardSize
                              (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 0)
                              (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 1)
                              (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 2)
                              (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 3))
                          else
                            .ok ((), performCallNoReplyCapsDeliveredLong st epId tid r
                              rt.queueNextCode len cap.badgeWord
                              cap.badged executingCore ctcb.bufferFrame ctcb.bufferRights ctcb.ipcBuffer
                              ctcb.rootNode ctcb.rootGuard ctcb.rootGuardSize
                              (if cap.rights.mem .grant then routedExtraCaps rf else 0)
                              rt.bufferFrame rt.bufferRights rt.ipcBuffer
                              rt.rootNode rt.rootGuard rt.rootGuardSize
                              (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 0)
                              (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 1)
                              (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 2)
                              (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 3))
                        | none => .error (.objectNotFound, st)
                      else .error (.objectNotFound, st)
                    else
                      match callDispatchLinkRefusal? st tid r rt ⟨rt.pendingReceiveReplyCode⟩ with
                      | some e => .error (e, st)
                      | none =>
                        match st.getTcb? tid with
                        | some ctcb =>
                          if decide (len ≤ 4) then
                            .ok ((), callLinkCapsDelivered st epId tid r rt
                              ⟨rt.pendingReceiveReplyCode⟩ SeLe4n.arm64DefaultLayout rf len
                              cap.badgeWord cap.badged executingCore ctcb.bufferFrame ctcb.bufferRights
                              ctcb.ipcBuffer ctcb.rootNode ctcb.rootGuard ctcb.rootGuardSize
                              (if cap.rights.mem .grant then routedExtraCaps rf else 0)
                              rt.bufferFrame rt.bufferRights rt.ipcBuffer
                              rt.rootNode rt.rootGuard rt.rootGuardSize)
                          else
                            .ok ((), callLinkCapsDeliveredLong st epId tid r rt
                              ⟨rt.pendingReceiveReplyCode⟩ SeLe4n.arm64DefaultLayout rf len
                              cap.badgeWord cap.badged executingCore ctcb.bufferFrame ctcb.bufferRights
                              ctcb.ipcBuffer ctcb.rootNode ctcb.rootGuard ctcb.rootGuardSize
                              (if cap.rights.mem .grant then routedExtraCaps rf else 0)
                              rt.bufferFrame rt.bufferRights rt.ipcBuffer
                              rt.rootNode rt.rootGuard rt.rootGuardSize)
                        | none => .error (.objectNotFound, st)
                | none => .error (.objectNotFound, st)
            | none =>
                if !tid.isReserved then
                  match st.getTcb? tid with
                  | some t =>
                      if enqueueAdmits t then
                        if sendTailWritableCode st ep.sendTailCode then
                          .ok ((), recordSendCapWords (removeRunnableOnCore
                            (storeCallBlock st epId tid ep.sendTailCode) tid executingCore) tid
                            cap.badgeWord cap.badged (cap.rights.mem .grant)
                            (cap.rights.mem .grantReply))
                        else .error (.objectNotFound, st)
                      else if decide (t.ipcState = .ready) then .error (.illegalState, st)
                      else .error (.alreadyWaiting, st)
                  | none => .error (.objectNotFound, st)
                else .error (.objectNotFound, st)
        | none =>
            if (st.getObject? epId).isSome then .error (.invalidCapability 0, st)
            else .error (.objectNotFound, st)
        else .error (.flowDenied, st)
    | _ => .error (.invalidCapability 0, st)

theorem endpointCallCapsCheckedArmR_eq_general (ctx : LabelingContext)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) (sid : SyscallId)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability)
    (st : SystemState)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hTr : TransferringFrameRouted st tid rf capAddr mi sid) :
    endpointCallCapsCheckedArmR ctx rf mi.length tid executingCore cap st =
      endpointCallCheckedArmGeneralR ctx tid executingCore cap st := by
  have hb : cap.badge = SeLe4n.Badge.opt cap.badgeWord cap.badged := rfl
  unfold endpointCallCapsCheckedArmR endpointCallCheckedArmGeneralR
  split
  · next epId hTgt =>
    simp only
    unfold endpointCallCrossCoreDispatchChecked
    cases hFlow : endpointFlowGate ctx epId (ctx.threadLabelOf tid)
        (ctx.endpointLabelOf epId) with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
    simp only [↓reduceIte]
    cases hE : st.getEndpoint? epId with
    | none =>
      rw [endpointCallCrossCoreDispatch_of_error
        (endpointCallOnCore_noEndpoint st epId tid _ executingCore hE)]
      dsimp only
      split <;> rfl
    | some ep =>
      dsimp only
      simp only [Option.bind_some]
      cases hH : ep.receiveQ.head with
      | some r =>
        simp only
        have hRecv : (st.getEndpoint? epId).bind (·.receiveQ.head) = some r := by
          simp only [hE, Option.bind_some, hH]
        cases hT : st.getTcb? r with
        | none =>
          rw [endpointCallCrossCoreDispatch_of_error
            (endpointCallOnCore_noLink_refused st epId ep tid r _ executingCore hE hH
              (by simp [callRendezvousLinks, hT]) (by simp [hT]))]
        | some rt =>
          simp only
          by_cases hNL : callLinksNoReply cap.canLinkReply rt = true
          · rw [if_pos hNL]
            have hLinks := callRendezvousLinks_false_of
              (payload := .frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply))
              hT hNL
            cases hW : ((lookupTcb st tid).isSome && !r.isReserved &&
                sendNextWritableCode st rt.queueNextCode) with
            | false =>
              rw [endpointCallCrossCoreDispatch_of_error
                (endpointCallOnCore_noLink_refused st epId ep tid r _ executingCore hE hH hLinks
                  (by simpa [hT, sendNextWritableCode_eq, TCB.ofLinkCode_queueNextCode] using hW))]
              rfl
            | true =>
              simp only [↓reduceIte]
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW
              obtain ⟨⟨hS, hRes⟩, hNx⟩ := hW
              rw [sendNextWritableCode_eq, TCB.ofLinkCode_queueNextCode] at hNx
              rw [endpointCallCrossCoreDispatch_noLink_transfer st epId ep tid r rt _ executingCore
                hE hH hT hLinks hRes hNx hS]
              have hSome := getTcb?_isSome_of_lookupTcb hS
              obtain ⟨ctcb, hC⟩ := Option.isSome_iff_exists.mp hSome
              simp only [hC]
              have hRdy := storeCallNoReplyReady_ready_of_tcb st epId tid r rt true executingCore hT
              rw [← TCB.linkCode_queueNext] at hRdy
              dsimp only [SendPayload.rewindsCaller]
              split
              · next hShort =>
                simp only [decide_eq_true_eq] at hShort
                have hSz : Architecture.regMessageLength SeLe4n.arm64DefaultLayout mi.length ≤ 4 := by
                  have h4 : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
                  unfold Architecture.regMessageLength; rw [h4]; omega
                rw [TransferringFrameRouted.message hFrame hTr hShort cap.badge
                    (cap.rights.mem .grant) (cap.rights.mem .grantReply) hSome,
                  TransferringFrameRouted.sendCapRequest (epId := epId) (r := r) cap.badge
                    (cap.rights.mem .grant) (cap.rights.mem .grantReply) hRecv hC (hFrame ctcb hC)
                    hTr hShort,
                  receiverCapTarget?_eq_capTargetOf hT, hb]
                have hEq := callNoReplyCaps_eq_delivered (hNext := TCB.queueNext_ne_reserved _) st
                  epId tid r rt.queueNext SeLe4n.arm64DefaultLayout rf mi.length cap.badgeWord
                  cap.badged executingCore ctcb rt
                  (if cap.rights.mem .grant then routedExtraCaps rf else 0) hSz hRdy
                rw [TCB.linkCode_queueNext] at hEq
                obtain ⟨s, st'', hOk⟩ := receiveTransferCaps_ok
                  (frameCapRequestOf st ctcb
                    (if cap.rights.mem .grant then routedExtraCaps rf else 0))
                  (some epId) (capTargetOf st rt)
                  (descheduleInactive (wakeThread (storeSendRendezvous st epId r rt.queueNext
                    { registers := Architecture.regMessageBody SeLe4n.arm64DefaultLayout rf
                        mi.length,
                      badge := SeLe4n.Badge.opt cap.badgeWord cap.badged }) r
                    executingCore).1 tid true executingCore)
                rw [hOk] at hEq
                rw [receiveTransferCapsDone_of_ok hOk]
                dsimp only at hEq ⊢
                rw [hEq]
              · next hLong =>
                have hGt : 4 < mi.length := by simp only [decide_eq_true_eq] at hLong; omega
                obtain ⟨hR, hRead⟩ := hTr.long hGt
                rw [routedLongTransferringMessage st tid rf capAddr mi sid hFrame hR hGt
                    (hRead hGt) cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply)
                    hSome,
                  sendCapRequest_routedLong st epId tid r ctcb rf capAddr mi sid cap.badge
                    (cap.rights.mem .grant) (cap.rights.mem .grantReply) hRecv hC (hFrame ctcb hC)
                    hR hGt (hRead hGt),
                  receiverCapTarget?_eq_capTargetOf hT, hb]
                have hEq := callNoReplyCaps_eq_deliveredLong (hNext := TCB.queueNext_ne_reserved _)
                  st epId tid r rt.queueNext SeLe4n.arm64DefaultLayout rf mi.length cap.badgeWord
                  cap.badged executingCore ctcb rt
                  (if cap.rights.mem .grant then routedExtraCaps rf else 0) rfl (by omega) hRdy
                rw [TCB.linkCode_queueNext] at hEq
                obtain ⟨s, st'', hOk⟩ := receiveTransferCaps_ok
                  (frameCapRequestOf st ctcb
                    (if cap.rights.mem .grant then routedExtraCaps rf else 0))
                  (some epId) (capTargetOf st rt)
                  (descheduleInactive (wakeThread (storeSendRendezvous st epId r rt.queueNext
                    (longSendMessage SeLe4n.arm64DefaultLayout rf st tid mi.length
                      (SeLe4n.Badge.opt cap.badgeWord cap.badged))) r executingCore).1 tid true
                    executingCore)
                rw [hOk] at hEq
                rw [receiveTransferCapsDone_of_ok hOk]
                dsimp only at hEq ⊢
                rw [hEq]
          · rw [if_neg hNL]
            have hLR : cap.canLinkReply = true ∧ rt.pendingReceiveReplyCode ≠ 0 := by
              unfold callLinksNoReply at hNL
              simp only [Bool.not_eq_true', ne_eq, Bool.and_eq_false_iff] at hNL ⊢
              revert hNL; cases cap.canLinkReply <;> simp
            obtain ⟨hGr, hNz⟩ := hLR
            have hRid : rt.pendingReceiveReply = some ⟨rt.pendingReceiveReplyCode⟩ :=
              (SeLe4n.ReplyId.ofLinkCode_eq_some_iff _ _).mpr ⟨hNz, rfl⟩
            have hLk : callRendezvousLinks st r
                (.frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply)) = true := by
              rw [callRendezvousLinks_of_stash _ hT hRid]; exact hGr
            have hRef := endpointCallCrossCoreDispatch_linkCaps_refusal (core := executingCore)
              (caller := tid) hE hH hT hRid hLk
            cases hD : endpointCallCrossCoreDispatch epId tid
                (.frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply))
                executingCore st with
            | mk S res =>
            rw [hD] at hRef
            cases res with
            | error e =>
              simp only [refusalOf] at hRef
              rw [← hRef]
            | ok p =>
              obtain ⟨summary, sgi⟩ := p
              simp only [refusalOf] at hRef
              rw [← hRef]
              obtain ⟨hNe, hRR, hCR, hSome⟩ := callDispatchLinkRefusal?_none hRef.symm
              obtain ⟨ctcb, hC⟩ := Option.isSome_iff_exists.mp hSome
              obtain ⟨rfl, rfl, -⟩ := endpointCallCrossCoreDispatch_linkCaps_ok hE hH hT hRid hLk hD
              simp only [hC]
              unfold callLinkTransfer
              split
              · next hShort =>
                simp only [decide_eq_true_eq] at hShort
                have hSz : Architecture.regMessageLength SeLe4n.arm64DefaultLayout mi.length ≤ 4 := by
                  have h4 : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
                  unfold Architecture.regMessageLength; rw [h4]; omega
                rw [TransferringFrameRouted.message hFrame hTr hShort cap.badge
                    (cap.rights.mem .grant) (cap.rights.mem .grantReply) hSome,
                  TransferringFrameRouted.sendCapRequest (epId := epId) (r := r) cap.badge
                    (cap.rights.mem .grant) (cap.rights.mem .grantReply) hRecv hC (hFrame ctcb hC)
                    hTr hShort,
                  receiverCapTarget?_eq_capTargetOf hT, hb,
                  callLinkCapsDelivered_eq _ _ _ _ _ _ _ _ _ _ _ _ ctcb _ hT hRR hCR hNe hSz]
              · next hLong =>
                have hGt : 4 < mi.length := by simp only [decide_eq_true_eq] at hLong; omega
                obtain ⟨hR, hRead⟩ := hTr.long hGt
                rw [routedLongTransferringMessage st tid rf capAddr mi sid hFrame hR hGt
                    (hRead hGt) cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply)
                    hSome,
                  sendCapRequest_routedLong st epId tid r ctcb rf capAddr mi sid cap.badge
                    (cap.rights.mem .grant) (cap.rights.mem .grantReply) hRecv hC (hFrame ctcb hC)
                    hR hGt (hRead hGt),
                  receiverCapTarget?_eq_capTargetOf hT, hb,
                  callLinkCapsDeliveredLong_eq _ _ _ _ _ _ _ _ _ _ _ _ ctcb _ hT hRR hCR hNe rfl
                    (by omega)]
      | none =>
        simp only
        have hNoRecv : (match st.getEndpoint? epId with
            | some ep => ep.receiveQ.head | none => none) = none := by
          rw [hE]; exact hH
        rw [endpointCallCrossCoreDispatch_no_receiver _ _ _ _ _ hNoRecv,
          endpointCallWithCapsOnCore_no_caps _ _ _ _ _
            (sendCapRequest_of_no_receiver st epId tid _ (by simp only [hE, Option.bind_some, hH]))]
        have hTl : SeLe4n.ThreadId.ofLinkCode ep.sendTailCode = ep.sendQ.tail := rfl
        by_cases hW : sendBlockWritable st tid ep.sendQ.tail = true
        · unfold sendBlockWritable at hW
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW
          obtain ⟨hRes, hW⟩ := hW
          cases hT : st.getTcb? tid with
          | none => rw [hT] at hW; cases hW
          | some t =>
            rw [hT] at hW
            simp only [Bool.and_eq_true] at hW
            obtain ⟨hA, hTlW⟩ := hW
            rw [← hTl, ← sendTailWritableCode_eq] at hTlW
            simp only [hRes, Bool.not_false, ↓reduceIte, hA, hTlW]
            rw [callBlock_writable_eq _ _ _ _ _ ep t
                ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE) hH
                ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hA hRes
                (by rw [← hTl, ← sendTailWritableCode_eq]; exact hTlW),
              recordSendCapWords_eq]
            rfl
        · rw [endpointCallOnCore_block_refused st epId ep tid _ executingCore hE hH
            (by simpa using hW)]
          simp only [Bool.not_eq_true] at hW
          unfold sendBlockWritable at hW
          unfold sendBlockRefusal
          cases hRes : tid.isReserved with
          | true => rfl
          | false =>
            simp only [hRes, Bool.not_false, Bool.true_and] at hW
            simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
            cases hT : st.getTcb? tid with
            | none => rfl
            | some t =>
              rw [hT] at hW
              simp only
              cases hA : enqueueAdmits t with
              | true =>
                simp only [hA, Bool.true_and] at hW
                rw [← hTl, ← sendTailWritableCode_eq] at hW
                have hRdy : decide (t.ipcState = .ready) = true := by
                  simp only [enqueueAdmits, Bool.and_eq_true] at hA; exact hA.1.1.1
                simp only [hW, hRdy, ↓reduceIte, Bool.false_eq_true]
                rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                split <;> rfl
  · next hTgt =>
    rfl

theorem endpointCallCapsCheckedArmR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (st : SystemState) (hCall : decoded.syscallId = .call)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) (sid : SyscallId)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hTr : TransferringFrameRouted st tid rf capAddr mi sid) :
    endpointCallCapsCheckedArmR ctx rf mi.length tid executingCore cap st =
      RefusalCarrying.ofKernel (dispatchWithCapChecked ctx decoded tid executingCore gate cap)
        st := by
  rw [endpointCallCapsCheckedArmR_eq_general ctx rf capAddr mi sid tid executingCore cap st
      hFrame hTr,
    endpointCallCheckedArmGeneralR_eq ctx decoded tid executingCore gate cap hCall]

/-- The arm of a send or a call that transfers capabilities. -/
@[inline] def transferringCheckedArmR (ctx : LabelingContext) (sid : SyscallId)
    (rf : SeLe4n.RegisterFile) (len : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability) :
    RefusalCarrying Unit :=
  match sid with
  | .call => endpointCallCapsCheckedArmR ctx rf len tid executingCore cap
  | _ => endpointSendCapsCheckedArmR ctx rf len tid executingCore cap

theorem transferringCheckedArmR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (sid : SyscallId) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (st : SystemState) (hSid : decoded.syscallId = sid) (hSC : sid = .send ∨ sid = .call)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hTr : TransferringFrameRouted st tid rf capAddr mi sid) :
    transferringCheckedArmR ctx sid rf mi.length tid executingCore cap st =
      RefusalCarrying.ofKernel (dispatchWithCapChecked ctx decoded tid executingCore gate cap)
        st := by
  rcases hSC with rfl | rfl
  · exact endpointSendCapsCheckedArmR_eq ctx decoded tid executingCore gate cap st hSid
      rf capAddr mi _ hFrame hTr
  · exact endpointCallCapsCheckedArmR_eq ctx decoded tid executingCore gate cap st hSid
      rf capAddr mi _ hFrame hTr

/-- The capability-carrying send's or call's slot check, gate, arm and taint
step on the capability its operand resolved to; it moves content as a send
does (`sendTaintStep`).  Every refusal carries the state it was handed
(`transferringOperandArmThenTaintR_eq`). -/
@[inline] def transferringOperandArmThenTaintR (ctx : LabelingContext) (sid : SyscallId)
    (rf : SeLe4n.RegisterFile) (len : Nat) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (requiredRight : Option AccessRight)
    (operand : Option Capability) : RefusalCarrying Unit :=
  fun st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
        if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
        else if !syscallTargetAccepted sid st cap then .error (.invalidCapability 0, st)
        else if cap.admitsRight requiredRight then
          let headCode := sendTaintHeadCode st cap
          withTaintWordsAt st tid.toObjId fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
          match transferringCheckedArmR ctx sid rf len tid executingCore cap st with
          | .error refusal => .error refusal
          | .ok ((), stPost) =>
              .ok ((), sendTaintStep headCode tid ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ stPost)
        else .error (syscallMissingRightError sid, st)

theorem transferringOperandArmThenTaintR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (sid : SyscallId) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate)
    (preEpoch : Nat) (preLength : Nat)
    (st : SystemState) (ref : CSpaceAddr)
    (hSid : decoded.syscallId = sid) (hSC : sid = .send ∨ sid = .call)
    (hRef : gate.lookupSlot st = .ok ref)
    (hOperand : syscallOperandCap? st tid decoded.capAddr = SystemState.lookupSlotCap st ref)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hTr : TransferringFrameRouted st tid rf capAddr mi sid) :
    transferringOperandArmThenTaintR ctx sid rf mi.length tid executingCore gate.requiredRight
        (SystemState.lookupSlotCap st ref) st =
      RefusalCarrying.ofKernel (dispatchCheckedArmThenTaint ctx decoded tid executingCore gate none
        (syscallTaintPlan st tid decoded) preEpoch preLength st.declassificationTaint) st := by
  simp only [dispatchCheckedArmThenTaint_of_ne (decoded := decoded)
      (by rw [hSid]; rcases hSC with h | h <;> rw [h] <;> decide), RefusalCarrying.ofKernel,
    hSid, syscallInvokeTyped, syscallResolveCap, hRef]
  simp only [sendTaintStep_eq st tid decoded (by rcases hSC with rfl | rfl <;> simp [hSid])
    (wT := st.taintWordsAt tid.toObjId) (hT := decode_taintWordsAt st _), hOperand]
  generalize SystemState.lookupSlotCap st ref = operand
  rcases operand with _ | cap
  · rfl
  · simp only [transferringOperandArmThenTaintR]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    · by_cases hType : syscallTargetAccepted sid st cap = false
      · simp only [hIdle, hType, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      replace hType : syscallTargetAccepted sid st cap = true := by simpa using hType
      by_cases hRight : cap.admitsRight gate.requiredRight = true
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true, withTaintWordsAt_eq,
          TaintWords.mk_fields]
        rw [transferringCheckedArmR_eq ctx decoded sid tid executingCore gate cap st hSid hSC
          rf capAddr mi hFrame hTr]
        simp only [RefusalCarrying.ofKernel]
        rcases dispatchWithCapChecked ctx decoded tid executingCore gate cap st with
          _ | ⟨⟨⟩, stPost⟩ <;> rfl
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]

/-- The capability-carrying send's or call's operand dispatch
(`dispatchTransferringCheckedR_eq`).  A specification: the compiled entry runs
the arm out of line. -/
noncomputable def dispatchTransferringCheckedR (ctx : LabelingContext) (sid : SyscallId)
    (capAddr : SeLe4n.CPtr) (rf : SeLe4n.RegisterFile) (len : Nat) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat) : RefusalCarrying Unit :=
  dispatchOperandCheckedR capAddr tid executingCore xc
    (transferringOperandArmThenTaintR ctx sid rf len tid executingCore (syscallRequiredRight sid))

theorem dispatchTransferringCheckedR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (sid : SyscallId) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (hSid : decoded.syscallId = sid) (hSC : sid = .send ∨ sid = .call)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hTr : TransferringFrameRouted st tid rf capAddr mi sid) :
    dispatchTransferringCheckedR ctx sid decoded.capAddr rf mi.length tid executingCore (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) st =
      RefusalCarrying.ofKernel (dispatchSyscallChecked ctx decoded tid executingCore) st := by
  subst hSid
  apply dispatchOperandCheckedR_eq_at ctx decoded tid executingCore _
    (by rcases hSC with h | h <;> rw [h] <;> decide) st
    (hNR := by rcases hSC with h | h <;> rw [h] <;> decide)
  intro tcb ref hTcb hRef
  exact transferringOperandArmThenTaintR_eq ctx decoded _ tid executingCore
    { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
    st.declassificationAuditEpoch st.declassificationAudit.length
    st ref rfl hSC hRef
    (syscallOperandCap?_of_resolved st tid _ tcb ref hTcb hRef) rf capAddr mi
    hFrame hTr

/-! ### The long reply -/

/-- The words a long reply's general arm reads: the inline words in `rf`, then
the replier's overflow slots in `st` (`longMessageDecode`'s). -/
@[inline] def longReplyRegs (st : SystemState) (tid : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (len : Nat) : Array SeLe4n.RegValue :=
  Architecture.regMessageRegs SeLe4n.arm64DefaultLayout rf ++
    (overflowRegsFrom st tid 0 (len - 4)).toArray

/-- The long reply's general arm, its words read where it runs: the
specification's dispatch the long arm is proven equal to
(`endpointReplyLongCheckedArmR_eq_general`).  No compiled path takes it. -/
noncomputable def endpointReplyLongGeneralR (ctx : LabelingContext) (rf : SeLe4n.RegisterFile)
    (len extraCaps label : Nat) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (cap : Capability) (keep : Bool := false) : RefusalCarrying Unit :=
  fun st => endpointReplyCheckedArmGeneralR ctx
    { length := len, extraCaps := extraCaps, label := label } (longReplyRegs st tid rf len) tid
    executingCore cap keep st

/-- **A long capability-transferring reply, the replier read where it runs**:
as `performReplyCapsOfReplier`, for a reply of more than four words
(`performReplyCapsDeliveredLong`).  The long arm reads the replier's overflow
words, so a replier reaching it has a TCB (`ipcBufferReadMr_ok_implies_tcb`);
one with none would name no capability, and its reply is the message alone. -/
@[noinline] def performReplyCapsLongOfReplier (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (rf : SeLe4n.RegisterFile) (len : Nat) (replier : SeLe4n.ThreadId)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8) : SystemState :=
  match st.getTcb? replier with
  | some stcb =>
      performReplyCapsDeliveredLong st c server rid rf len replier badgeWord badged core
        stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
        stcb.rootNode stcb.rootGuard stcb.rootGuardSize (routedExtraCaps rf) rvf rvr rb rrn rrg rrz
  | none => performReplyDeliveredLong st c server rid rf len replier badgeWord badged core

/-- As `performReplyCapsLongOfReplier`, on every reply-stack shape of a caller
whose server is recorded (`performReplyPopCapsDeliveredLong`), under either
grant right: without it the transfer counts none and moves nothing. -/
@[noinline] def performReplyPopCapsLongOfReplier (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (rf : SeLe4n.RegisterFile) (len : Nat) (replier : SeLe4n.ThreadId)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8) (grant keep : Bool)
    (recv : Bool := false) : SystemState :=
  match st.getTcb? replier with
  | some stcb =>
      performReplyPopCapsDeliveredLong st c server rid rf len replier badgeWord badged core
        stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
        stcb.rootNode stcb.rootGuard stcb.rootGuardSize
        (if grant then routedExtraCaps rf else 0) rvf rvr rb rrn rrg rrz keep recv
  | none =>
      performReplyPopCapsDeliveredLong st c server rid rf len replier badgeWord badged core
        ⟨0⟩ .empty default ⟨0⟩ 0 255 0 rvf rvr rb rrn rrg rrz keep recv

/-- As `performReplyPopCapsLongOfReplier`, on every reply-stack shape of a
caller recording no server (`performReplyPopUnheldCapsDeliveredLong`). -/
@[noinline] def performReplyPopUnheldCapsLongOfReplier (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (rf : SeLe4n.RegisterFile) (len : Nat) (replier : SeLe4n.ThreadId)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8) (grant keep : Bool)
    (recv : Bool := false) : SystemState :=
  match st.getTcb? replier with
  | some stcb =>
      performReplyPopUnheldCapsDeliveredLong st c rid rf len replier badgeWord badged core
        stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
        stcb.rootNode stcb.rootGuard stcb.rootGuardSize
        (if grant then routedExtraCaps rf else 0) rvf rvr rb rrn rrg rrz keep recv
  | none =>
      performReplyPopUnheldCapsDeliveredLong st c rid rf len replier badgeWord badged core
        ⟨0⟩ .empty default ⟨0⟩ 0 255 0 rvf rvr rb rrn rrg rrz keep recv

/-- **The long reply arm's in-place writes** on a caller woken in place
(`performFaultReplyAnswerLong`, `performReplyDeliveredLong`,
`performReplyCapsLongOfReplier`).  Out of line, so the arm's refusal code
(`replyArmLongRefusalCode`) reads none of what only chooses between writes. -/
@[noinline] def replyHeldInPlaceWriteLong (rf : SeLe4n.RegisterFile) (len label : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (badgeWord : SeLe4n.Badge)
    (badged grant : Bool) (c server : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (st : SystemState) : SystemState :=
  match st.getTcb? c with
  | some ct =>
      if ct.faultWords.isFault then
        performFaultReplyAnswerLong st c server rid executingCore ct.faultKind label ct.faultIp
          ct.faultSp ct.faultLr ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5
          ct.faultX6 ct.faultX7 tid rf len
      else if replyRecvCallTakeReplyInert st tid c grant then
        performReplyDeliveredLong st c server rid rf len tid badgeWord badged executingCore
      else
        performReplyCapsLongOfReplier st c server rid rf len tid badgeWord badged executingCore
          ct.bufferFrame ct.bufferRights ct.ipcBuffer ct.rootNode ct.rootGuard ct.rootGuardSize
  | none => st

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- The checked reply arm for a reply of `len` words, more than four, refusing
in the state it was handed (`endpointReplyLongCheckedArmR_eq`).  A reply to a
caller blocked on it whose checks all pass before any write
(`replyWakesAnyInPlace`) wakes the caller without the message, runs the
server's priority walk, then answers a fault (`performFaultReplyAnswerLong`,
seL4's `handleFaultReply`, its restart words past the fourth read from the
replier's IPC buffer) or writes the inline words into the caller's saved
registers and copies the rest from the replier's IPC buffer into the caller's
(`performReplyDeliveredLong`), as seL4's `doReplyTransfer` does, running the
capability transfer in place first when the reply transfers one
(`performReplyCapsLongOfReplier`).  Any other reply refuses where the pop's
refusal code, read on the entry state, says so, and otherwise runs the reply
leg and the written pop (`replyPopWritten`) on every reply-stack shape, then
the fault answer or the transfer and the long frame
(`performFaultReplyPopAnswerLong`, `performFaultReplyPopUnheldAnswerLong`,
`performReplyPopCapsLongOfReplier`, `performReplyPopUnheldCapsLongOfReplier`).
No reply takes the specification's dispatch.  The reply capability is read as
its words. -/
@[inline] def endpointReplyLongArmOnR (ctx : LabelingContext) (rf : SeLe4n.RegisterFile)
    (len label : Nat) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (rid0 : SeLe4n.ReplyId) (badgeWord : SeLe4n.Badge) (badged grant : Bool) (keep : Bool) :
    RefusalCarrying Unit :=
  fun st =>
    match st.getReply? rid0 with
    | some rp0 =>
        match rp0.caller with
        | some c =>
            if !securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) then
              .error (.replyCapInvalid, st) else
            match st.getTcb? c with
            | some ct =>
                match ct.ipcState with
                | .blockedOnReply _ (some server) =>
                    match ct.replyObject with
                    | some rid =>
                        if server.isReserved then
                          .error ((if c.isReserved then .objectNotFound
                            else .invalidArgument 0), st) else
                        if replyWakesAnyInPlace st c rid then
                          .ok ((), replyHeldInPlaceWriteLong rf len label tid executingCore
                            badgeWord badged grant c server rid st)
                        else if replyPopRefusalCode st rid c != 0 then
                          .error (popRefusalError (replyPopRefusalCode st rid c), st)
                        else if ct.faultWords.isFault then
                          .ok ((), performFaultReplyPopAnswerLong st c server rid executingCore
                            ct.faultKind label ct.faultIp ct.faultSp ct.faultLr ct.faultX0
                            ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5
                            ct.faultX6 ct.faultX7 tid rf len keep)
                        else
                          .ok ((), performReplyPopCapsLongOfReplier st c server rid rf len tid
                            badgeWord badged executingCore ct.bufferFrame ct.bufferRights
                            ct.ipcBuffer ct.rootNode ct.rootGuard ct.rootGuardSize grant keep)
                    | none =>
                        .error ((if c.isReserved then .objectNotFound else .illegalState), st)
                | .blockedOnReply _ none =>
                    match ct.replyObject with
                    | some rid =>
                        if replyPopRefusalCode st rid c != 0 then
                          .error (popRefusalError (replyPopRefusalCode st rid c), st)
                        else if ct.faultWords.isFault then
                          .ok ((), performFaultReplyPopUnheldAnswerLong st c rid executingCore
                            ct.faultKind label ct.faultIp ct.faultSp ct.faultLr ct.faultX0
                            ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5
                            ct.faultX6 ct.faultX7 tid rf len keep)
                        else
                          .ok ((), performReplyPopUnheldCapsLongOfReplier st c rid rf len tid
                            badgeWord badged executingCore ct.bufferFrame ct.bufferRights
                            ct.ipcBuffer ct.rootNode ct.rootGuard ct.rootGuardSize grant keep)
                    | none =>
                        .error ((if c.isReserved then .objectNotFound else .illegalState), st)
                | _ =>
                    .error ((if c.isReserved then .objectNotFound else .replyCapInvalid), st)
            | none => .error (.objectNotFound, st)
        | none => .error (.replyCapInvalid, st)
    | none => .error (.replyCapInvalid, st)

/-- **The long reply arm's refusal, checks first**: the code of the refusal the
arm makes on a reply object, on the entry state (`endpointReplyLongArmOnR`),
`0` where it writes.  Every write is dead here and dropped. -/
@[noinline] def replyArmLongRefusalCode (ctx : @& LabelingContext) (rf : @& SeLe4n.RegisterFile)
    (len label : Nat) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (rid0 : SeLe4n.ReplyId) (badgeWord : SeLe4n.Badge) (badged grant : Bool) (keep : Bool)
    (st : @& SystemState) : Nat :=
  match endpointReplyLongArmOnR ctx rf len label tid executingCore rid0 badgeWord badged grant keep
      st with
  | .error (e, _) => replyArmCodeOf e
  | .ok _ => 0

/-- **The long reply arm's writes**: the state the arm commits on a reply object
where it refuses nothing (`endpointReplyLongArmOnR`), the entry state where it
refuses. -/
@[noinline] def replyArmLongWritten (ctx : LabelingContext) (rf : SeLe4n.RegisterFile)
    (len label : Nat) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (rid0 : SeLe4n.ReplyId) (badgeWord : SeLe4n.Badge) (badged grant : Bool) (keep : Bool)
    (st : SystemState) : SystemState :=
  match endpointReplyLongArmOnR ctx rf len label tid executingCore rid0 badgeWord badged grant keep
      st with
  | .ok ((), s) => s
  | .error _ => st

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The checked long reply arm on a reply object, checks first**: the
refusal's code on the entry state (`replyArmLongRefusalCode`), then the writes
(`replyArmLongWritten`).  It is `endpointReplyLongArmOnR`
(`endpointReplyLongArmCheckedR_eq_onR`). -/
@[inline] def endpointReplyLongArmCheckedR (ctx : LabelingContext) (rf : SeLe4n.RegisterFile)
    (len label : Nat) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (rid0 : SeLe4n.ReplyId) (badgeWord : SeLe4n.Badge) (badged grant : Bool) (keep : Bool) :
    RefusalCarrying Unit :=
  fun st =>
    let code := replyArmLongRefusalCode ctx rf len label tid executingCore rid0 badgeWord badged
      grant keep st
    if code != 0 then .error (replyArmErrorOf code, st)
    else .ok ((), replyArmLongWritten ctx rf len label tid executingCore rid0 badgeWord badged grant
      keep st)

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- The checked long reply arm, checks first on the reply object the capability
names (`endpointReplyLongArmCheckedR`).  It is the arm's branches
(`endpointReplyLongCheckedArmR_eq_branches`). -/
@[inline] def endpointReplyLongCheckedArmR (ctx : LabelingContext) (rf : SeLe4n.RegisterFile)
    (len _extraCaps label : Nat) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (cap : Capability) (keep : Bool := false) : RefusalCarrying Unit :=
  fun st =>
    match cap.target with
    | .replyCap rid0 =>
        endpointReplyLongArmCheckedR ctx rf len label tid executingCore rid0 SeLe4n.Badge.zero
          false (cap.rights.mem .grant) keep st
    | _ => .error (.invalidCapability 0, st)

/-- Every refusal of the checked long reply arm on a reply object carries its
entry state and names one of the arm's errors. -/
theorem endpointReplyLongArmOnR_error {ctx : LabelingContext}
    {rf : SeLe4n.RegisterFile} {len label : Nat}
    {tid : SeLe4n.ThreadId} {executingCore : Concurrency.CoreId} {rid0 : SeLe4n.ReplyId}
    {badgeWord : SeLe4n.Badge} {badged grant keep : Bool}
    {st s : SystemState} {e : KernelError}
    (h : endpointReplyLongArmOnR ctx rf len label tid executingCore rid0 badgeWord badged grant
      keep st = .error (e, s)) :
    s = st ∧ replyArmErrorOf (replyArmCodeOf e) = e ∧ replyArmCodeOf e ≠ 0 := by
  unfold endpointReplyLongArmOnR at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨rfl, rfl, by decide⟩)
    | (cases h; refine ⟨rfl, ?_, ?_⟩ <;> unfold popRefusalError <;> split <;> decide)

/-- **The checked long reply arm on a reply object is its branches**, with no
assumption. -/
theorem endpointReplyLongArmCheckedR_eq_onR (ctx : LabelingContext)
    (rf : SeLe4n.RegisterFile) (len label : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (rid0 : SeLe4n.ReplyId)
    (badgeWord : SeLe4n.Badge) (badged grant keep : Bool) (st : SystemState) :
    endpointReplyLongArmCheckedR ctx rf len label tid executingCore rid0 badgeWord badged grant
        keep st =
      endpointReplyLongArmOnR ctx rf len label tid executingCore rid0 badgeWord badged grant
        keep st := by
  unfold endpointReplyLongArmCheckedR replyArmLongRefusalCode replyArmLongWritten
  dsimp only
  cases hB : endpointReplyLongArmOnR ctx rf len label tid executingCore rid0 badgeWord badged
      grant keep st with
  | error es =>
    obtain ⟨e, s⟩ := es
    obtain ⟨rfl, hE, hN⟩ := endpointReplyLongArmOnR_error hB
    simp only [bne_iff_ne, ne_eq, hN, not_false_eq_true, ↓reduceIte, hE]
  | ok us =>
    obtain ⟨⟨⟩, s⟩ := us
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

/-- **The checked long reply arm is its branches**, with no assumption. -/
theorem endpointReplyLongCheckedArmR_eq_branches (ctx : LabelingContext)
    (rf : SeLe4n.RegisterFile) (len extraCaps label : Nat)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability) (keep : Bool)
    (st : SystemState) :
    endpointReplyLongCheckedArmR ctx rf len extraCaps label tid executingCore cap keep st =
      match cap.target with
      | .replyCap rid0 =>
          endpointReplyLongArmOnR ctx rf len label tid executingCore rid0 SeLe4n.Badge.zero false
            (cap.rights.mem .grant) keep st
      | _ => .error (.invalidCapability 0, st) := by
  unfold endpointReplyLongCheckedArmR
  split
  · exact endpointReplyLongArmCheckedR_eq_onR ..
  · rfl

theorem endpointReplyLongCheckedArmR_eq_general (ctx : LabelingContext)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability)
    (st : SystemState) (sid : SyscallId)
    (hRL : (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyLong capAddr mi ∧
        sid = .reply) ∨
      (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyRecvLong capAddr mi ∧
        sid = .replyRecv))
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w)
    (hRf : ∀ stcb, st.getTcb? tid = some stcb → stcb.registerContext = rf)
    (keep : Bool := false) :
    endpointReplyLongCheckedArmR ctx rf mi.length mi.extraCaps mi.label tid executingCore cap keep st =
      endpointReplyLongGeneralR ctx rf mi.length mi.extraCaps mi.label tid executingCore cap keep st := by
  obtain ⟨hGt, hMax⟩ : SeLe4n.arm64DefaultLayout.msgRegs.size < mi.length ∧
      mi.length ≤ maxMessageRegisters := by
    rcases hRL with ⟨hR, -⟩ | ⟨hR, -⟩
    · obtain ⟨hGt, hMax, -⟩ :=
        Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReplyLong st tid _ rf 32
          capAddr mi hR
      exact ⟨hGt, hMax⟩
    · obtain ⟨hGt, hMax, -⟩ :=
        Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReplyRecvLong st tid _ rf
          32 capAddr mi hR
      exact ⟨hGt, hMax⟩
  have hSz4 : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  rw [hSz4] at hGt
  have hMsg := longMessageDecode_message .reply st tid rf capAddr mi none (by omega) hMax
  simp only [longMessageDecode] at hMsg
  have hX : ∀ regs, Architecture.RegisterDecode.extractMessageRegisters regs
      { length := mi.length, extraCaps := mi.extraCaps, label := mi.label } =
      Architecture.RegisterDecode.extractMessageRegisters regs mi := fun _ => rfl
  obtain ⟨stcb, hS⟩ : ∃ stcb, st.getTcb? tid = some stcb := by
    obtain ⟨w, hw⟩ := hRead 0 (by omega)
    obtain ⟨t, ht⟩ := Architecture.IpcBufferRead.ipcBufferReadMr_ok_implies_tcb st tid 0 w hw
    exact ⟨t, (SystemState.getTcb?_eq_some_iff _ _ _).mpr ht⟩
  have hBadge : none = SeLe4n.Badge.opt SeLe4n.Badge.zero false := rfl
  have hSzL : ¬ (longSendMessage SeLe4n.arm64DefaultLayout rf st tid mi.length
      none).registers.size > maxMessageRegisters := by
    rw [longSendMessage_size _ _ _ _ _ _ hSz4 (by omega)]; omega
  rw [endpointReplyLongCheckedArmR_eq_branches]
  unfold endpointReplyLongArmOnR replyHeldInPlaceWriteLong
  split
  · next rid0 hTgt =>
    split
    · next rp0 hR0 =>
      split
      · next c hC =>
        have hAns : replyAnsweredCaller? st rid0 = some c := by
          rw [replyAnsweredCaller?_of_getReply st rid0 rp0 hR0, hC]
        have hCRes : c.isReserved = false := by
          have := SeLe4n.ThreadId.ofLinkCode_ne_reserved rp0.callerCode
          simp only [Reply.caller] at hC
          rw [hC] at this
          cases c; simp_all [SeLe4n.ThreadId.isReserved]
        split
        · next hNF =>
          simp only [Bool.not_eq_true'] at hNF
          simp only [endpointReplyLongGeneralR, endpointReplyCheckedArmGeneralR, hTgt, hAns, hNF,
            Bool.false_eq_true, ↓reduceIte]
        rename_i hNF
        have hFlowT : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true := by
          simpa using hNF
        split
        · next ct hT =>
          have hT' := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
          simp only [replyRecvCallTakeReplyInert_of_tcb (tid := tid) (grant := cap.rights.mem .grant)
            hT]
          split
          · next ep server hIpc =>
            split
            · next rid hRO =>
              split
              · next hSR =>
                simp only [endpointReplyLongGeneralR, endpointReplyCheckedArmGeneralR, hTgt, hAns,
                  hFlowT, ↓reduceIte]
                rw [replyTransferOnCoreChecked_serverReserved ctx tid c _ _ _ _ _ st keep ct ep
                  server hFlowT hT hIpc hSR (by rw [hRO]; rfl)]
              rename_i hSR
              have hSRes : server.isReserved = false := by simpa using hSR
              simp only [endpointReplyLongGeneralR, endpointReplyCheckedArmGeneralR, hTgt, hAns,
                hFlowT, ↓reduceIte, longReplyRegs, hX, hMsg]
              split
              · next hW =>
                split
                · next hF =>
                  rw [faultReplyTransferChecked_inPlaceLong ctx st tid c server ct ep rid mi.length
                    mi.extraCaps mi.label rf _ _ executingCore (by omega) hT' hIpc hRO hSRes hW hF keep]
                · next hF =>
                  have hNoF : ct.faultWords.isFault = false := Bool.eq_false_iff.mpr hF
                  split
                  · next hI =>
                    rw [replyTransferChecked_inPlace ctx st tid c server ct ep rid
                      { length := mi.length, extraCaps := mi.extraCaps, label := mi.label }
                      _ (longSendMessage SeLe4n.arm64DefaultLayout rf st tid mi.length none)
                      _ executingCore hSzL
                      hT' hIpc hRO hSRes hW hNoF (replyTransferInert_of_W hI) hFlowT keep]
                    exact congrArg (fun x => Except.ok ((), x))
                      (performReplyRendezvous_eq_deliveredLong st c server rid rf mi.length tid
                        SeLe4n.Badge.zero false executingCore
                        (by omega)).symm
                  · next hI =>
                    simp only [Bool.not_eq_true] at hI
                    have hGr := grant_of_replyTransferring hI
                    simp only [performReplyCapsLongOfReplier, hS]
                    rw [hBadge, replyTransferChecked_capsLong_inPlace ctx st tid c server ct stcb
                      ep rid { length := mi.length, extraCaps := mi.extraCaps, label := mi.label }
                      _ rf SeLe4n.Badge.zero false
                      executingCore capAddr mi sid (cap.rights.mem .grant) hT' hIpc hRO hSRes
                      hW hNoF hFlowT hS (hRf stcb hS) hRL hRead keep]
                    simp only [hGr, ↓reduceIte]
              · next hW =>
                split
                · next hK =>
                  rw [replyTransferOnCoreChecked_popRefused ctx tid c _ _
                    (longSendMessage SeLe4n.arm64DefaultLayout rf st tid mi.length none) _
                    executingCore st keep ct ep (some server) rid hT hIpc hRO hCRes
                    (fun x hx => by cases hx; exact hSRes) hFlowT hSzL (by simpa using hK)]
                rename_i hKn
                split
                · next hF =>
                  rw [faultReplyTransferChecked_popWrittenLong ctx st tid c (some server) ct ep rid
                    mi.length mi.extraCaps mi.label rf _ _ executingCore (by omega) hT' hIpc hRO
                    hCRes (fun x hx => by cases hx; exact hSRes) (by simpa using hKn) hF keep,
                    performFaultReplyPopAnswerLong_eq]
                · next hF =>
                  have hNoF : ct.faultWords.isFault = false := Bool.eq_false_iff.mpr hF
                  simp only [performReplyPopCapsLongOfReplier, hS]
                  rw [hBadge, replyTransferChecked_popCapsWrittenLong ctx st tid c server ct stcb
                    ep rid { length := mi.length, extraCaps := mi.extraCaps, label := mi.label }
                    _ rf SeLe4n.Badge.zero false executingCore capAddr mi sid
                    (cap.rights.mem .grant) hT' hIpc hRO hCRes hSRes (by simpa using hKn) hNoF
                    hFlowT hS (hRf stcb hS) hRL hRead keep]
            · next hRO =>
              simp only [endpointReplyLongGeneralR, endpointReplyCheckedArmGeneralR, hTgt, hAns,
                hFlowT, ↓reduceIte]
              rw [replyTransferOnCoreChecked_noReplyObject ctx tid c _ _ _ _ _ st keep ct ep _
                hFlowT hT hIpc hRO]
          · next ep hIpc =>
            split
            · next rid hRO =>
              simp only [endpointReplyLongGeneralR, endpointReplyCheckedArmGeneralR, hTgt, hAns,
                hFlowT, ↓reduceIte, longReplyRegs, hX, hMsg]
              split
              · next hK =>
                rw [replyTransferOnCoreChecked_popRefused ctx tid c _ _
                  (longSendMessage SeLe4n.arm64DefaultLayout rf st tid mi.length none) _
                  executingCore st keep ct ep none rid hT hIpc hRO hCRes
                  (fun x hx => by cases hx) hFlowT hSzL (by simpa using hK)]
              rename_i hKn
              split
              · next hF =>
                rw [faultReplyTransferChecked_popWrittenLong ctx st tid c none ct ep rid
                  mi.length mi.extraCaps mi.label rf _ _ executingCore (by omega) hT' hIpc hRO
                  hCRes (fun x hx => by cases hx) (by simpa using hKn) hF keep,
                  performFaultReplyPopUnheldAnswerLong_eq]
              · next hF =>
                have hNoF : ct.faultWords.isFault = false := Bool.eq_false_iff.mpr hF
                simp only [performReplyPopUnheldCapsLongOfReplier, hS]
                rw [hBadge, replyTransferChecked_popUnheldCapsWrittenLong ctx st tid c ct stcb
                  ep rid { length := mi.length, extraCaps := mi.extraCaps, label := mi.label }
                  _ rf SeLe4n.Badge.zero false executingCore capAddr mi sid
                  (cap.rights.mem .grant) hT' hIpc hRO hCRes (by simpa using hKn) hNoF
                  hFlowT hS (hRf stcb hS) hRL hRead keep]
            · next hRO =>
              simp only [endpointReplyLongGeneralR, endpointReplyCheckedArmGeneralR, hTgt, hAns,
                hFlowT, ↓reduceIte]
              rw [replyTransferOnCoreChecked_noReplyObject ctx tid c _ _ _ _ _ st keep ct ep _
                hFlowT hT hIpc hRO]
          · next hIpcS hIpcO =>
            simp only [endpointReplyLongGeneralR, endpointReplyCheckedArmGeneralR, hTgt, hAns,
              hFlowT, ↓reduceIte]
            rw [replyTransferOnCoreChecked_notWaiting ctx tid c _ _ _ _ _ st keep hFlowT
              (fun ct' hT' e s hB => by
                rw [hT] at hT'; cases hT'
                cases s with
                | none => exact hIpcO e hB
                | some srv => exact hIpcS e srv hB)]
            simp only [hT]
        · next hT =>
          simp only [endpointReplyLongGeneralR, endpointReplyCheckedArmGeneralR, hTgt, hAns,
            hFlowT, ↓reduceIte]
          rw [replyTransferOnCoreChecked_notWaiting ctx tid c _ _ _ _ _ st keep hFlowT
            (fun ct' hT' => by rw [hT] at hT'; cases hT')]
          simp only [hT]
      · next hC =>
        simp only [endpointReplyLongGeneralR, endpointReplyCheckedArmGeneralR, hTgt,
          replyAnsweredCaller?, hR0, Option.bind_some, hC]
    · next hR0 =>
      simp only [endpointReplyLongGeneralR, endpointReplyCheckedArmGeneralR, hTgt,
        replyAnsweredCaller?, hR0, Option.bind_none]
  · next hTgt =>
    unfold endpointReplyLongGeneralR endpointReplyCheckedArmGeneralR
    split
    · next rid h => exact absurd h (hTgt rid)
    · rfl

/-- The long reply arm is the specification's. -/
theorem endpointReplyLongCheckedArmR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (st : SystemState)
    (hReply : decoded.syscallId = .reply)
    (hR : registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyLong capAddr decoded.msgInfo)
    (hRegs : longReplyRegs st tid rf decoded.msgInfo.length = decoded.msgRegs)
    (hRead : ∀ j, j < decoded.msgInfo.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w)
    (hRf : ∀ stcb, st.getTcb? tid = some stcb → stcb.registerContext = rf) :
    endpointReplyLongCheckedArmR ctx rf decoded.msgInfo.length decoded.msgInfo.extraCaps
        decoded.msgInfo.label tid executingCore cap false st =
      RefusalCarrying.ofKernel (dispatchWithCapChecked ctx decoded tid executingCore gate cap)
        st := by
  rw [endpointReplyLongCheckedArmR_eq_general ctx rf capAddr decoded.msgInfo tid executingCore cap
    st .reply (.inl ⟨hR, rfl⟩) hRead hRf]
  unfold endpointReplyLongGeneralR
  rw [hRegs]
  exact congrFun (endpointReplyCheckedArmGeneralR_eq ctx decoded tid executingCore gate cap hReply) st

/-- The long reply's slot check, gate, arm and taint step on the capability its
operand resolved to (`endpointReplyLongCheckedArmR`); its content reaches the
answered caller (`replyTaintCaller?`) as the short reply's does.  Every refusal
carries the state it was handed (`replyLongOperandArmThenTaintR_eq`). -/
@[inline] def replyLongOperandArmThenTaintR (ctx : LabelingContext) (rf : SeLe4n.RegisterFile)
    (len extraCaps label : Nat) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (requiredRight : Option AccessRight)
    (operand : Option Capability) : RefusalCarrying Unit :=
  fun st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
        if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
        else if !syscallTargetAccepted .reply st cap then .error (.invalidCapability 0, st)
        else if cap.admitsRight requiredRight then
          let callerCode := ThreadId.linkCode (replyTaintCaller? st cap)
          withTaintWordsAt st tid.toObjId fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
          match endpointReplyLongCheckedArmR ctx rf len extraCaps label tid executingCore cap false st with
          | .error refusal => .error refusal
          | .ok ((), stPost) => .ok ((), sendTaintStep callerCode tid ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ stPost)
        else .error (syscallMissingRightError .reply, st)

theorem replyLongOperandArmThenTaintR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate)
    (preEpoch : Nat) (preLength : Nat)
    (st : SystemState) (ref : CSpaceAddr)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr)
    (hReply : decoded.syscallId = .reply)
    (hR : registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyLong capAddr decoded.msgInfo)
    (hRegs : longReplyRegs st tid rf decoded.msgInfo.length = decoded.msgRegs)
    (hRead : ∀ j, j < decoded.msgInfo.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w)
    (hRf : ∀ stcb, st.getTcb? tid = some stcb → stcb.registerContext = rf)
    (hRef : gate.lookupSlot st = .ok ref)
    (hOperand : syscallOperandCap? st tid decoded.capAddr = SystemState.lookupSlotCap st ref) :
    replyLongOperandArmThenTaintR ctx rf decoded.msgInfo.length decoded.msgInfo.extraCaps
        decoded.msgInfo.label tid executingCore
        gate.requiredRight (SystemState.lookupSlotCap st ref) st =
      RefusalCarrying.ofKernel (dispatchCheckedArmThenTaint ctx decoded tid executingCore gate none
        (syscallTaintPlan st tid decoded) preEpoch preLength st.declassificationTaint) st := by
  simp only [dispatchCheckedArmThenTaint_of_ne (decoded := decoded) (by rw [hReply]; decide), RefusalCarrying.ofKernel,
    hReply, syscallInvokeTyped, syscallResolveCap, hRef]
  simp only [replyTaintStep_eq st tid decoded hReply (wT := st.taintWordsAt tid.toObjId)
    (hT := decode_taintWordsAt st _), hOperand]
  generalize SystemState.lookupSlotCap st ref = operand
  rcases operand with _ | cap
  · rfl
  · simp only [replyLongOperandArmThenTaintR]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    · by_cases hType : syscallTargetAccepted .reply st cap = false
      · simp only [hIdle, hType, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      replace hType : syscallTargetAccepted .reply st cap = true := by simpa using hType
      by_cases hRight : cap.admitsRight gate.requiredRight = true
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true, withTaintWordsAt_eq,
          TaintWords.mk_fields]
        rw [endpointReplyLongCheckedArmR_eq ctx decoded tid executingCore gate cap rf capAddr st
          hReply hR hRegs hRead hRf]
        simp only [RefusalCarrying.ofKernel]
        rcases dispatchWithCapChecked ctx decoded tid executingCore gate cap st with
          _ | ⟨⟨⟩, stPost⟩ <;> rfl
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]

/-- The long reply's operand dispatch. -/
noncomputable def dispatchReplyLongCheckedR (ctx : LabelingContext) (capAddr : SeLe4n.CPtr)
    (rf : SeLe4n.RegisterFile) (len extraCaps label : Nat) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat) : RefusalCarrying Unit :=
  dispatchOperandCheckedR capAddr tid executingCore xc
    (replyLongOperandArmThenTaintR ctx rf len extraCaps label tid executingCore
      (syscallRequiredRight .reply))

theorem dispatchReplyLongCheckedR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (st : SystemState)
    (hReply : decoded.syscallId = .reply)
    (hR : registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyLong capAddr decoded.msgInfo)
    (hRegs : longReplyRegs st tid rf decoded.msgInfo.length = decoded.msgRegs)
    (hRead : ∀ j, j < decoded.msgInfo.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w)
    (hRf : ∀ stcb, st.getTcb? tid = some stcb → stcb.registerContext = rf) :
    dispatchReplyLongCheckedR ctx decoded.capAddr rf decoded.msgInfo.length
        decoded.msgInfo.extraCaps decoded.msgInfo.label tid executingCore (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) st =
      RefusalCarrying.ofKernel (dispatchSyscallChecked ctx decoded tid executingCore) st := by
  apply dispatchOperandCheckedR_eq_at ctx decoded tid executingCore _ (by rw [hReply]; decide) st
    (hNR := by rw [hReply]; decide)
  intro tcb ref hTcb hRef
  have hArm := replyLongOperandArmThenTaintR_eq ctx decoded tid executingCore
    { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
    st.declassificationAuditEpoch st.declassificationAudit.length
    st ref rf capAddr hReply hR hRegs hRead hRf hRef
    (syscallOperandCap?_of_resolved st tid _ tcb ref hTcb hRef)
  simp only [hReply] at hArm ⊢
  exact hArm

/-- WS-ZA ZA4.7: the tail of an endpoint's receive queue, as its code
(`SeLe4n.ThreadId.optCode`): read without building an `Option`. -/
@[inline] def receiveQueueTailCode (st : SystemState) (endpointId : SeLe4n.ObjId) : UInt64 :=
  match st.getEndpoint? endpointId with
  | some ep => ep.recvTailCode
  | none => 0

/-- WS-ZA ZA4.7: a receive blocks, and writes only its slots: no sender is
waiting, the receiver may block (`receiveBlockAdmits`) and every write stays
in place (`receiveBlocksInPlace`). -/
@[inline] def receiveBlocksFast (st : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (replyCode : UInt64) : Bool :=
  match st.getEndpoint? endpointId with
  | some ep =>
      ep.sendQ.head.isNone &&
      (match st.getTcb? receiver with
       | some rt => receiveBlockAdmits rt &&
           receiveBlocksInPlaceCode st endpointId receiver ep.recvTailCode replyCode
       | none => false)
  | none => false

/-- **The blocking receive, written**: the receiver's loaned scheduling context
returned first where it holds one (`cleanupPreReceiveDonationMigrated`), then
the block's writes, each in its slot (`storeReceiveBlock`), and the receiver
removed from its core.  Whatever the in-place guard reads, a block that
succeeds is this (`receiveBlock_ok_eq`), and so is the clean-up, written in
place (`cleanupPreReceiveDonationMigratedW`): the receive's refusal rules out
a clean-up that refuses, so no state is kept for one. -/
@[inline] def receiveBlockW (st : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (replyCode : UInt64) (core : Concurrency.CoreId) : SystemState :=
  let stC := cleanupPreReceiveDonationMigratedW st receiver
  removeRunnableOnCore
    (storeReceiveBlock stC endpointId receiver (receiveQueueTailCode stC endpointId) replyCode)
    receiver core

/-- `resolveRecvReplyId` on `handleRecv`'s `canReply` and the reply register
alone, with the gate the caller's own CSpace gives
(`resolveRecvReplyIdR_eq`), so the entry builds no decode record for it. -/
@[inline] def resolveRecvReplyIdRootR (st : SystemState) (tid : SeLe4n.ThreadId)
    (root? : Option Capability) (canReply : Bool) (replyAddr : SeLe4n.CPtr) :
    Except KernelError (Option SeLe4n.ReplyId) :=
  if !canReply then .ok none else
  let gate : SyscallGate :=
    { callerId := tid
      cspaceRootCap := root?
      capAddr := replyAddr
      requiredRight := some .write }
  match lookupReplyCap gate st with
  | .error lf => .error (.failedLookup false lf)
  | .ok (_, rid) =>
      match st.getReply? rid with
      | some r =>
          if r.caller.isNone && !st.replyStashedAt rid r then .ok (some rid)
          else .error .replyCapInvalid
      | none => .error .replyCapInvalid

/-- **A gate resolves its address at the root's words as at the root.** -/
theorem SyscallGate.lookupSlot_rootOfWords (tid : SeLe4n.ThreadId) (r : Option Capability)
    (a : SeLe4n.CPtr) (rr : Option AccessRight) (st : SystemState) :
    SyscallGate.lookupSlot
        { callerId := tid,
          cspaceRootCap :=
            rootOfWords (rootHeldOf r) (rootNodeOf r) (rootGuardOf r) (rootGuardSizeOf r),
          capAddr := a, requiredRight := rr } st =
      SyscallGate.lookupSlot
        { callerId := tid, cspaceRootCap := r, capAddr := a, requiredRight := rr } st := by
  have h := lookupSlotFrom_rootOfWords st r a
  unfold SyscallGate.lookupSlot
  dsimp only
  generalize rootOfWords (rootHeldOf r) (rootNodeOf r) (rootGuardOf r) (rootGuardSizeOf r) = q at h ⊢
  cases q <;> cases r <;> exact h

/-- The reply capability resolves at the root's words as at the root. -/
theorem resolveRecvReplyIdRootR_rootOfWords (st : SystemState) (tid : SeLe4n.ThreadId)
    (r : Option Capability) (canReply : Bool) (replyAddr : SeLe4n.CPtr) :
    resolveRecvReplyIdRootR st tid
        (rootOfWords (rootHeldOf r) (rootNodeOf r) (rootGuardOf r) (rootGuardSizeOf r))
        canReply replyAddr =
      resolveRecvReplyIdRootR st tid r canReply replyAddr := by
  unfold resolveRecvReplyIdRootR lookupReplyCap syscallLookupCap syscallResolveCap
  simp only [SyscallGate.lookupSlot_rootOfWords]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- `resolveRecvReplyIdRootR` at the caller's own CSpace root. -/
@[inline] def resolveRecvReplyIdR (st : SystemState) (tid : SeLe4n.ThreadId)
    (canReply : Bool) (replyAddr : SeLe4n.CPtr) : Except KernelError (Option SeLe4n.ReplyId) :=
  resolveRecvReplyIdRootR st tid (callerCspaceRoot st tid) canReply replyAddr

theorem resolveRecvReplyIdRootR_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (root? : Option Capability)
    (gate : SyscallGate) (decoded : SyscallDecodeResult) (canReply : Bool) (replyAddr : SeLe4n.CPtr)
    (hCaller : gate.callerId = tid)
    (hRoot : gate.cspaceRootCap = root?)
    (hNames : receiveReplyAddr? decoded = if canReply then some replyAddr else none) :
    resolveRecvReplyIdRootR st tid root? canReply replyAddr = resolveRecvReplyId gate decoded st := by
  unfold resolveRecvReplyIdRootR resolveRecvReplyId
  rw [hNames]
  cases canReply
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases gate with ⟨c, r, a, rr⟩
    simp only at hCaller hRoot
    subst hCaller hRoot
    rfl

theorem resolveRecvReplyIdR_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (gate : SyscallGate) (decoded : SyscallDecodeResult) (canReply : Bool) (replyAddr : SeLe4n.CPtr)
    (hCaller : gate.callerId = tid)
    (hRoot : gate.cspaceRootCap = callerCspaceRoot st tid)
    (hNames : receiveReplyAddr? decoded = if canReply then some replyAddr else none) :
    resolveRecvReplyIdR st tid canReply replyAddr = resolveRecvReplyId gate decoded st :=
  resolveRecvReplyIdRootR_eq st tid _ gate decoded canReply replyAddr hCaller hRoot hNames

/-- The reply capability a receive names, checked as `resolveRecvReplyIdR`
checks it once its slot is found: present, not the idle thread's, carrying the
write right, naming a reply object that is free of callers and not already
stashed.  The reply object goes to `onOk` as its code (`SeLe4n.ReplyId.linkCode`),
a refusal to `onErr`, so no `Except` or `some` cell is built. -/
@[inline] def recvReplyCapK {α : Type} (st : SystemState) (cap? : Option Capability)
    (onErr : KernelError → α) (onOk : UInt64 → α) : α :=
  match cap? with
  | none => onErr (.failedLookup false (.missingCapability 0))
  | some cap =>
      if SeLe4n.Kernel.capTargetsReservedKernelObject cap then
        onErr (.failedLookup false (.missingCapability 0))
      else if !cap.hasRight .write then onErr (.failedLookup false (.missingCapability 0))
      else
        match cap.target with
        | .replyCap rid =>
            if rid.word = 0 then onErr (.failedLookup false (.missingCapability 0)) else
            match st.getReply? rid with
            | some r =>
                if r.caller.isNone && !st.replyStashedAt rid r then onOk rid.word
                else onErr .replyCapInvalid
            | none => onErr .replyCapInvalid
        | _ => onErr (.failedLookup false (.missingCapability 0))

/-- `resolveRecvReplyIdR` in continuation form, the reply object as its code
(`resolveRecvReplyK_eq`): the slot is resolved through
`lookupSlotFromK`, as the operand is, so the entry builds no gate,
slot reference or result cell for the receive's reply capability.  WS-ZA ZA4.7. -/
@[inline] def resolveRecvReplyRootK {α : Type} (st : SystemState) (root? : Option Capability)
    (canReply : Bool) (replyAddr : SeLe4n.CPtr) (onErr : KernelError → α) (onOk : UInt64 → α) : α :=
  if !canReply then onOk 0 else
  match root? with
  | none => onErr (.failedLookup false .invalidRoot)
  | some root =>
    lookupSlotFromK root replyAddr st
      (fun t a b c => onErr (.lookupRefused t a b c))
      (fun cnode slot =>
        recvReplyCapK st (SystemState.lookupSlotCap st { cnode := cnode, slot := slot })
          onErr onOk)

/-- `resolveRecvReplyRootK` at the caller's own CSpace root, read from the state
it resolves in. -/
@[inline] def resolveRecvReplyK {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (canReply : Bool) (replyAddr : SeLe4n.CPtr) (onErr : KernelError → α) (onOk : UInt64 → α) : α :=
  resolveRecvReplyRootK st (callerCspaceRoot st tid) canReply replyAddr onErr onOk

theorem resolveRecvReplyRootK_eq {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (root? : Option Capability)
    (canReply : Bool) (replyAddr : SeLe4n.CPtr) (onErr : KernelError → α) (onOk : UInt64 → α) :
    resolveRecvReplyRootK st root? canReply replyAddr onErr onOk =
      match resolveRecvReplyIdRootR st tid root? canReply replyAddr with
      | .error e => onErr e
      | .ok r => onOk (SeLe4n.ReplyId.linkCode r) := by
  unfold resolveRecvReplyRootK resolveRecvReplyIdRootR
  cases h0 : canReply
  · simp only [Bool.not_false, ↓reduceIte, SeLe4n.ReplyId.linkCode_none]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, lookupReplyCap, syscallLookupCap,
      syscallResolveCap]
    simp only [SyscallGate.lookupSlot]
    cases root? with
    | none => rfl
    | some root =>
    simp only [lookupSlotFromK_eq]
    cases lookupSlotFrom root replyAddr st with
    | error e => simp only [KernelError.lookupRefused_word, KernelError.capFaultLookup]
    | ok ref =>
      simp only [recvReplyCapK]
      cases SystemState.lookupSlotCap st ref with
      | none => rfl
      | some cap =>
        simp only
        by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
        · simp only [hIdle, ↓reduceIte] <;> rfl
        · by_cases hRight : cap.hasRight .write = true
          · simp only [hIdle, hRight, ↓reduceIte, Bool.false_eq_true, Bool.not_true]
            cases cap.target <;> try rfl
            rename_i rid
            simp only
            by_cases hR0 : rid.word = 0
            · simp only [hR0, ↓reduceIte]
            simp only [hR0, ↓reduceIte]
            cases st.getReply? rid with
            | none => rfl
            | some r =>
              simp only
              split <;> rfl
          · simp only [hIdle, hRight, ↓reduceIte, Bool.false_eq_true, Bool.not_false] <;> rfl

theorem resolveRecvReplyK_eq {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (canReply : Bool) (replyAddr : SeLe4n.CPtr) (onErr : KernelError → α) (onOk : UInt64 → α) :
    resolveRecvReplyK st tid canReply replyAddr onErr onOk =
      match resolveRecvReplyIdR st tid canReply replyAddr with
      | .error e => onErr e
      | .ok r => onOk (SeLe4n.ReplyId.linkCode r) :=
  resolveRecvReplyRootK_eq st tid _ canReply replyAddr onErr onOk

/-- The WithCaps receive on the reply object's link code (`0` = none), the
specification the rendezvous is stated over.  No kernel entry runs it: every
take is written in place (`endpointReceiveTakePerform`, proven equal where it
succeeds by `endpointReceiveTakeR_of_ok`). -/
noncomputable def endpointReceiveDualWithCapsOnCoreCode (epId : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (replyCode : UInt64) (executingCore : Concurrency.CoreId)
    (st : SystemState) :
    SystemState × Except KernelError
      (SeLe4n.ThreadId × CapTransferSummary × Option (Concurrency.CoreId × Concurrency.SgiKind)) :=
  endpointReceiveDualWithCapsOnCore epId tid (SeLe4n.ReplyId.ofLinkCode replyCode) executingCore st

/-- The checked receive arm's rendezvous through the specification: the
WithCaps receive, the rendezvous hand-off, then the receiver's message staged
(the woken plain sender is only made ready: seL4 writes none of its
registers). -/
noncomputable def endpointReceiveRendezvousR (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (replyCode : UInt64) (executingCore : Concurrency.CoreId) : RefusalCarrying Unit :=
  fun st =>
      match endpointReceiveDualWithCapsOnCoreCode epId tid replyCode
      executingCore st with
      | (st', .ok (dequeued, summary, _sgi)) =>
          match applyReceiveRendezvousHandoff st' tid dequeued executingCore with
          | .error e => .error (e, st)
          | .ok stDon =>
              .ok ((), Architecture.stageDeliveredMessage
                stDon tid
                summary.capInfo)
      | (_, .error e) => .error (e, st)

/-- **The rendezvous of a receive or of a reply-receive's receive leg**: as
`endpointReceiveRendezvousR`, with the specification's hand-off generalised over
the leg's words (`receiveRendezvousHandoffG`): on a reply-receive's leg (`rr`)
the holder of the context the reply's pop returned (`dn`) is taken off its core
and the chain walks from the reply's recorded server `rs`. -/
noncomputable def endpointReceiveRendezvousGR (rr dn : Bool) (holder rs : SeLe4n.ThreadId)
    (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (replyCode : UInt64)
    (executingCore : Concurrency.CoreId) : RefusalCarrying Unit :=
  fun st =>
      match endpointReceiveDualWithCapsOnCoreCode epId tid replyCode
      executingCore st with
      | (st', .ok (dequeued, summary, _sgi)) =>
          match receiveRendezvousHandoffG rr dn holder rs st' tid dequeued executingCore with
          | .error e => .error (e, st)
          | .ok stDon =>
              .ok ((), Architecture.stageDeliveredMessage
                stDon tid
                summary.capInfo)
      | (_, .error e) => .error (e, st)

/-- On a plain receive the general rendezvous is the receive's. -/
theorem endpointReceiveRendezvousGR_false (dn : Bool) (holder rs : SeLe4n.ThreadId)
    (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (replyCode : UInt64)
    (executingCore : Concurrency.CoreId) :
    endpointReceiveRendezvousGR false dn holder rs epId tid replyCode executingCore =
      endpointReceiveRendezvousR epId tid replyCode executingCore := rfl

/-- **A caller is linked to the reply or to none**: a sender blocked by a call
(`senderNotCaller` false) whose receive does not link it is linked to no
reply. -/
theorem callerLinksNoReply_of_caller {sTcb : TCB} {b : Bool}
    (hC : senderNotCaller sTcb = false) (hL : callerLinksReply sTcb b = false) :
    callerLinksNoReply sTcb b = true := by
  unfold senderNotCaller at hC
  unfold callerLinksReply at hL
  unfold callerLinksNoReply
  split at hC
  · next h =>
    rw [h] at hL
    cases hg : sTcb.ipcCanGrant <;> cases hr : sTcb.ipcCanGrantReply <;> cases b <;>
      simp_all
  · cases hC

/-- A caller taken by a receive that supplies no reply object is linked to
none. -/
theorem callerLinksNoReply_false_of_caller {sTcb : TCB}
    (hC : senderNotCaller sTcb = false) : callerLinksNoReply sTcb false = true :=
  callerLinksNoReply_of_caller hC (by
    unfold senderNotCaller at hC; unfold callerLinksReply
    split at hC
    · next h => simp
    · cases hC)

/-- **The take of a blocked sender holding a short frame** of `len` inline
words (`BlockedSenderShort`): a capability-free send or call within the inline
registers, or a sender blocked delivering a fault whose words carry none (the
empty frame).  The frame decides only the words; how the sender is handled is
decided by its state, as the specification decides it: a plain sender is made
ready (`performReceiveDelivered`), a caller linked to the reply object is
blocked on it (`performReceiveCallLending`, whose `donating` flag is set where its
call lends its SchedContext to the receiver, `callLendsNothing`), and a caller linked to no reply is left
`Inactive` (`performReceiveCallNoLinkDelivered`). -/
@[inline] def endpointReceiveTakeShortG {β : Type} (done : SystemState → β)
    (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (replyCode : UInt64) (executingCore : Concurrency.CoreId) (rr dn : Bool) (holder rs : SeLe4n.ThreadId)
    (st : SystemState) (s : SeLe4n.ThreadId) (sTcb : TCB) (len : Nat) : β :=
  if senderNotCaller sTcb then
    let f := Architecture.regMessageFrameW SeLe4n.arm64DefaultLayout sTcb.registerContext
      len (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
    done (receiveOtherPostW rr dn holder rs executingCore
        (performReceiveDelivered st epId s sTcb.queueNextCode tid executingCore
      f.x0 f.x1 f.x2 f.x3 f.x4 f.x5))
  else
    match SeLe4n.ReplyId.ofLinkCode replyCode with
    | some rid =>
      if callerLinksReply sTcb true then
        if callLendsNothing st tid sTcb then
          done (performReceiveCallLending st epId s sTcb.queueNextCode tid rid ⟨0⟩
            executingCore executingCore executingCore sTcb.registerContext len
            (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged false rr dn holder rs)
        else
          done (performReceiveCallLending st epId s sTcb.queueNextCode tid rid
            ⟨sTcb.scBindingScCode⟩ (determineTargetCore st s)
            (determineTargetCore st tid) executingCore sTcb.registerContext len
            (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged true rr dn holder rs)
      else
        let f := Architecture.regMessageFrameW SeLe4n.arm64DefaultLayout sTcb.registerContext
          len (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
        done (receiveOtherPostW rr dn holder rs executingCore
        (performReceiveCallNoLinkDelivered st epId s sTcb.queueNextCode tid
          f.x0 f.x1 f.x2 f.x3 f.x4 f.x5))
    | none =>
      let f := Architecture.regMessageFrameW SeLe4n.arm64DefaultLayout sTcb.registerContext
        len (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
      done (receiveOtherPostW rr dn holder rs executingCore
        (performReceiveCallNoLinkDelivered st epId s sTcb.queueNextCode tid
        f.x0 f.x1 f.x2 f.x3 f.x4 f.x5))

/-- **The take of a blocked sender holding a long frame** of `len` words, a
capability-free send or call past the inline registers whose overflow slots all
read: as `endpointReceiveTakeShortG`, the frame decides only the words and the
sender's state decides its handling -- made ready
(`performReceiveDeliveredLong`), blocked on the linked reply
(`performReceiveCallLendingLong`, lending or not) or left `Inactive`
(`performReceiveCallNoLinkDeliveredLong`), the overflow words copied between
the IPC buffers. -/
@[inline] def endpointReceiveTakeLongG {β : Type} (done : SystemState → β)
    (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (replyCode : UInt64) (executingCore : Concurrency.CoreId) (rr dn : Bool) (holder rs : SeLe4n.ThreadId)
    (st : SystemState) (s : SeLe4n.ThreadId) (sTcb : TCB) (len : Nat) : β :=
  let rf := sTcb.registerContext
  if senderNotCaller sTcb then
    done (receiveOtherPostW rr dn holder rs executingCore
        (performReceiveDeliveredLong st epId s sTcb.queueNextCode tid executingCore
      len (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
      (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 0)
      (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 1)
      (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 2)
      (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 3)))
  else
    match SeLe4n.ReplyId.ofLinkCode replyCode with
    | some rid =>
      if callerLinksReply sTcb true then
        if callLendsNothing st tid sTcb then
          done (performReceiveCallLendingLong st epId s sTcb.queueNextCode tid rid ⟨0⟩
            executingCore executingCore executingCore rf len
            (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged false rr dn holder rs)
        else
          done (performReceiveCallLendingLong st epId s sTcb.queueNextCode tid rid
            ⟨sTcb.scBindingScCode⟩ (determineTargetCore st s) (determineTargetCore st tid)
            executingCore rf len (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged true rr dn holder rs)
      else
        done (receiveOtherPostW rr dn holder rs executingCore
        (performReceiveCallNoLinkDeliveredLong st epId s sTcb.queueNextCode tid
          len (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 0)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 1)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 2)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 3)))
    | none =>
      done (receiveOtherPostW rr dn holder rs executingCore
        (performReceiveCallNoLinkDeliveredLong st epId s sTcb.queueNextCode tid
        len (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 0)
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 1)
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 2)
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 3)))

/-- **A receive's take of a blocked capability-carrying frame**, dispatched on
the sender's state as `endpointReceiveTakeShortG`: a sender that is no caller
is woken, a caller linked to the reply is linked, one linked to none is left
`Inactive`; within four words the transfer's frame is written from the
sender's registers, past four words its overflow words are copied. -/
@[inline] def endpointReceiveTakeCapsG {β : Type} (done : SystemState → β)
    (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (replyCode : UInt64) (executingCore : Concurrency.CoreId) (rr dn : Bool) (holder rs : SeLe4n.ThreadId)
    (st : SystemState) (s : SeLe4n.ThreadId) (sTcb : TCB) (len : Nat) : β :=
  if senderNotCaller sTcb then
    if decide (len ≤ 4) || !overflowWordsRead st s then
      if receiverTransferInertW st epId tid sTcb then
        let f := Architecture.regMessageFrameW SeLe4n.arm64DefaultLayout
          sTcb.registerContext (min len 4) (SeLe4n.Badge.ofWord sTcb.ipcBadge)
          sTcb.ipcBadged
        done (receiveOtherPostW rr dn holder rs executingCore
        (performReceiveDelivered st epId s sTcb.queueNextCode tid executingCore
          f.x0 f.x1 f.x2 f.x3 f.x4 f.x5))
      else
        match st.getTcb? tid with
        | some rt =>
          let rf := sTcb.registerContext
          done (receiveOtherPostW rr dn holder rs executingCore
        (performTakeCapsDelivered st epId s sTcb.queueNextCode tid executingCore
            SeLe4n.arm64DefaultLayout (min len 4)
            (Architecture.badgeWordIf (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged)
            (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf (min len 4) 0)
            (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf (min len 4) 1)
            (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf (min len 4) 2)
            (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf (min len 4) 3)
            sTcb.bufferFrame sTcb.bufferRights sTcb.ipcBuffer
            sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize
            (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
            rt.bufferFrame rt.bufferRights rt.ipcBuffer rt.rootNode rt.rootGuard rt.rootGuardSize))
        | none => done st
    else
      match st.getTcb? tid with
      | some rt =>
        let rf := sTcb.registerContext
        done (receiveOtherPostW rr dn holder rs executingCore
        (performTakeCapsDeliveredLong st epId s sTcb.queueNextCode tid
          executingCore len (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 0)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 1)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 2)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 3)
          sTcb.bufferFrame sTcb.bufferRights sTcb.ipcBuffer
          sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize
          (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
          rt.bufferFrame rt.bufferRights rt.ipcBuffer rt.rootNode rt.rootGuard rt.rootGuardSize))
      | none => done st
  else
  match SeLe4n.ReplyId.ofLinkCode replyCode with
  | some rid =>
    if callerLinksReply sTcb true then
      match st.getTcb? tid with
      | some rt =>
        if decide (len ≤ 4) || !overflowWordsRead st s then
          if callLendsNothing st tid sTcb then
            done (performCallTakeCapsLending st epId s sTcb.queueNextCode tid rid
              ⟨0⟩ executingCore executingCore
              executingCore SeLe4n.arm64DefaultLayout sTcb.registerContext (min len 4)
              (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.bufferFrame sTcb.bufferRights
              sTcb.ipcBuffer sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize
              (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
              rt.bufferFrame rt.bufferRights rt.ipcBuffer
              rt.rootNode rt.rootGuard rt.rootGuardSize false rr dn holder rs)
          else
            done (performCallTakeCapsLending st epId s sTcb.queueNextCode tid rid
              ⟨sTcb.scBindingScCode⟩ (determineTargetCore st s) (determineTargetCore st tid)
              executingCore SeLe4n.arm64DefaultLayout sTcb.registerContext (min len 4)
              (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.bufferFrame sTcb.bufferRights
              sTcb.ipcBuffer sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize
              (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
              rt.bufferFrame rt.bufferRights rt.ipcBuffer
              rt.rootNode rt.rootGuard rt.rootGuardSize true rr dn holder rs)
        else if callLendsNothing st tid sTcb then
          done (performCallTakeCapsLendingLong st epId s sTcb.queueNextCode tid rid
            ⟨0⟩ executingCore executingCore
            executingCore SeLe4n.arm64DefaultLayout sTcb.registerContext len
            (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.bufferFrame sTcb.bufferRights
            sTcb.ipcBuffer sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize
            (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
            rt.bufferFrame rt.bufferRights rt.ipcBuffer
            rt.rootNode rt.rootGuard rt.rootGuardSize false rr dn holder rs)
        else
          done (performCallTakeCapsLendingLong st epId s sTcb.queueNextCode tid rid
            ⟨sTcb.scBindingScCode⟩ (determineTargetCore st s) (determineTargetCore st tid)
            executingCore SeLe4n.arm64DefaultLayout sTcb.registerContext len
            (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.bufferFrame sTcb.bufferRights
            sTcb.ipcBuffer sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize
            (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
            rt.bufferFrame rt.bufferRights rt.ipcBuffer
            rt.rootNode rt.rootGuard rt.rootGuardSize true rr dn holder rs)
      | none => done st
    else
      match st.getTcb? tid with
      | some rt =>
        if decide (len ≤ 4) || !overflowWordsRead st s then
          let rf := sTcb.registerContext
          done (receiveOtherPostW rr dn holder rs executingCore
        (performCallNoLinkTakeCapsDelivered st epId s sTcb.queueNextCode tid
            SeLe4n.arm64DefaultLayout (min len 4)
            (Architecture.badgeWordIf (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged)
            (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf (min len 4) 0)
            (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf (min len 4) 1)
            (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf (min len 4) 2)
            (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf (min len 4) 3)
            sTcb.bufferFrame sTcb.bufferRights sTcb.ipcBuffer
            sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize
            (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
            rt.bufferFrame rt.bufferRights rt.ipcBuffer rt.rootNode rt.rootGuard rt.rootGuardSize))
        else
          let rf := sTcb.registerContext
          done (receiveOtherPostW rr dn holder rs executingCore
        (performCallNoLinkTakeCapsDeliveredLong st epId s sTcb.queueNextCode tid
            len (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
            (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 0)
            (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 1)
            (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 2)
            (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 3)
            sTcb.bufferFrame sTcb.bufferRights sTcb.ipcBuffer
            sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize
            (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
            rt.bufferFrame rt.bufferRights rt.ipcBuffer rt.rootNode rt.rootGuard rt.rootGuardSize))
      | none => done st
  | none =>
    match st.getTcb? tid with
    | some rt =>
      if decide (len ≤ 4) || !overflowWordsRead st s then
        let rf := sTcb.registerContext
        done (receiveOtherPostW rr dn holder rs executingCore
        (performCallNoLinkTakeCapsDelivered st epId s sTcb.queueNextCode tid
          SeLe4n.arm64DefaultLayout (min len 4)
          (Architecture.badgeWordIf (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf (min len 4) 0)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf (min len 4) 1)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf (min len 4) 2)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf (min len 4) 3)
          sTcb.bufferFrame sTcb.bufferRights sTcb.ipcBuffer
          sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize
          (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
          rt.bufferFrame rt.bufferRights rt.ipcBuffer rt.rootNode rt.rootGuard rt.rootGuardSize))
      else
        let rf := sTcb.registerContext
        done (receiveOtherPostW rr dn holder rs executingCore
        (performCallNoLinkTakeCapsDeliveredLong st epId s sTcb.queueNextCode tid
          len (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 0)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 1)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 2)
          (Architecture.regMessageWord SeLe4n.arm64DefaultLayout rf len 3)
          sTcb.bufferFrame sTcb.bufferRights sTcb.ipcBuffer
          sTcb.rootNode sTcb.rootGuard sTcb.rootGuardSize
          (if sTcb.ipcCanGrant then routedExtraCaps sTcb.registerContext else 0)
          rt.bufferFrame rt.bufferRights rt.ipcBuffer rt.rootNode rt.rootGuard rt.rootGuardSize))
    | none => done st

/-- WS-ZA ZA4.7: the checked receive arm's rendezvous.  A receive that takes a
sender blocked by a capability-free send (`registerRoutedSyscall` of its saved
frame), not delivering a fault and not a caller, takes it in place: the six
words of the delivered frame are read from the sender's saved registers before
any write and written into the receiver's (`performReceiveDelivered`,
`receiveTake_delivered_ok`).  That arm asks no in-place guard: the take runs
only once the leg's refusal reads `none`, so the specification succeeds and
each of its writes is the written one.  A
caller blocked by a capability-free call whose SchedContext the take donates to
a passive receiver (`receiveCallDonatesInPlace`) is taken, donated and
delivered in place, both home cores read off the pre-state
(`performReceiveCallLending` lending, `receiveCallDonatingTake_delivered`).  A
caller the receive links to no reply -- its cap grants neither `Grant` nor
`GrantReply`, or the receive supplies no reply object -- is delivered and left
`Inactive` in place, as seL4's `receiveIPC` (`callerLinksNoReply`,
`performReceiveCallNoLinkDelivered`, `receiveCallNoLinkTake_delivered_ok`).  A
long send or call whose overflow slots all read is delivered the same way, its
overflow words copied between the IPC buffers (`receiveTakeLong_delivered_ok`,
`receiveCallLongTake_delivered_ok`, `receiveCallNoLinkTakeLong_delivered_ok`).
Any other rendezvous goes through the specification
(`endpointReceiveTakeR_of_ok`). -/
@[inline] def endpointReceiveTakeG {β : Type} (done : SystemState → β)
    (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (replyCode : UInt64)
    (executingCore : Concurrency.CoreId) (rr dn : Bool) (holder rs : SeLe4n.ThreadId) (st : SystemState) : β :=
    match st.getEndpoint? epId with
    | some ep =>
      match ep.sendQ.head with
      | some s =>
        match st.getTcb? s with
        | some sTcb =>
          if sTcb.ipcFaultSend then
            if sTcb.faultWords.isFault then
              if senderNotCaller sTcb then
                done (receiveOtherPostW rr dn holder rs executingCore
        (performFaultReceiveSenderDelivered st epId s sTcb.queueNextCode tid
                  executingCore (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.faultKind
                  sTcb.faultFlag sTcb.faultWord0 sTcb.faultWord1 sTcb.faultLookup sTcb.faultIp
                  sTcb.faultSp sTcb.faultLr sTcb.faultSpsr sTcb.faultX0 sTcb.faultX1 sTcb.faultX2
                  sTcb.faultX3 sTcb.faultX4 sTcb.faultX5 sTcb.faultX6 sTcb.faultX7))
              else
              match SeLe4n.ReplyId.ofLinkCode replyCode with
              | some rid =>
                if callerLinksReply sTcb true then
                  if callLendsNothing st tid sTcb then
                    done (performFaultReceiveLending st epId s sTcb.queueNextCode tid rid ⟨0⟩
                      executingCore executingCore executingCore
                      (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
                      sTcb.faultKind sTcb.faultFlag sTcb.faultWord0 sTcb.faultWord1
                      sTcb.faultLookup sTcb.faultIp sTcb.faultSp sTcb.faultLr sTcb.faultSpsr
                      sTcb.faultX0 sTcb.faultX1 sTcb.faultX2 sTcb.faultX3 sTcb.faultX4
                      sTcb.faultX5 sTcb.faultX6 sTcb.faultX7 false rr dn holder rs)
                  else
                    done (performFaultReceiveLending st epId s sTcb.queueNextCode tid
                      rid ⟨sTcb.scBindingScCode⟩ (determineTargetCore st s)
                      (determineTargetCore st tid) executingCore
                      (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
                      sTcb.faultKind sTcb.faultFlag sTcb.faultWord0 sTcb.faultWord1
                      sTcb.faultLookup sTcb.faultIp sTcb.faultSp sTcb.faultLr sTcb.faultSpsr
                      sTcb.faultX0 sTcb.faultX1 sTcb.faultX2 sTcb.faultX3 sTcb.faultX4
                      sTcb.faultX5 sTcb.faultX6 sTcb.faultX7 true rr dn holder rs)
                else
                  done (receiveOtherPostW rr dn holder rs executingCore
        (performFaultReceiveNoLinkDelivered st epId s sTcb.queueNextCode tid
                    (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.faultKind
                    sTcb.faultFlag sTcb.faultWord0 sTcb.faultWord1 sTcb.faultLookup sTcb.faultIp
                    sTcb.faultSp sTcb.faultLr sTcb.faultSpsr sTcb.faultX0 sTcb.faultX1 sTcb.faultX2
                    sTcb.faultX3 sTcb.faultX4 sTcb.faultX5 sTcb.faultX6 sTcb.faultX7))
              | none =>
                done (receiveOtherPostW rr dn holder rs executingCore
        (performFaultReceiveNoLinkDelivered st epId s sTcb.queueNextCode tid
                  (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.faultKind
                  sTcb.faultFlag sTcb.faultWord0 sTcb.faultWord1 sTcb.faultLookup sTcb.faultIp
                  sTcb.faultSp sTcb.faultLr sTcb.faultSpsr sTcb.faultX0 sTcb.faultX1 sTcb.faultX2
                  sTcb.faultX3 sTcb.faultX4 sTcb.faultX5 sTcb.faultX6 sTcb.faultX7))
            else
              endpointReceiveTakeShortG done epId tid replyCode executingCore rr dn holder rs st s sTcb 0
          else
          match Architecture.RegisterDecode.registerRoutedSyscallOf
              (blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext)
              SeLe4n.arm64DefaultLayout sTcb.registerContext with
          | .send _ mi =>
            endpointReceiveTakeShortG done epId tid replyCode executingCore rr dn holder rs st s sTcb
              mi.length
          | .sendLong _ _ | .callLong _ _ =>
            if overflowWordsRead st s then
              endpointReceiveTakeLongG done epId tid replyCode executingCore rr dn holder rs st s sTcb
                (routedLengthW sTcb.registerContext)
            else
              endpointReceiveTakeShortG done epId tid replyCode executingCore rr dn holder rs st s sTcb 4
          | .call _ mi =>
            endpointReceiveTakeShortG done epId tid replyCode executingCore rr dn holder rs st s sTcb
              mi.length
          | .transferring _ _ _ =>
            endpointReceiveTakeCapsG done epId tid replyCode executingCore rr dn holder rs st s sTcb
              (routedLengthW sTcb.registerContext)
          | _ => done st
        | none => done st
      | none => done (receiveOtherPostW rr dn holder rs executingCore
        (receiveBlockW st epId tid replyCode executingCore))
    | none => done st

/-- Any relation the in-place results keep, the take keeps: each arm of
`endpointReceiveTakeG` is `done` of a written state. -/
theorem endpointReceiveTakeG_rel {β₁ β₂ : Type} (R : β₁ → β₂ → Prop)
    (d₁ : SystemState → β₁) (d₂ : SystemState → β₂)
    (hd : ∀ s, R (d₁ s) (d₂ s))
    (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (replyCode : UInt64)
    (executingCore : Concurrency.CoreId) (rr dn : Bool) (holder rs : SeLe4n.ThreadId)
    (st : SystemState) :
    R (endpointReceiveTakeG d₁ epId tid replyCode executingCore rr dn holder rs st)
      (endpointReceiveTakeG d₂ epId tid replyCode executingCore rr dn holder rs st) := by
  unfold endpointReceiveTakeG endpointReceiveTakeShortG endpointReceiveTakeLongG
    endpointReceiveTakeCapsG
  dsimp only
  repeat' (first | split | dsimp only)
  all_goals exact hd _

/-- **A rendezvous that succeeds ran a receive that succeeded**: the
specification's WithCaps receive succeeds only where its bare receive did. -/
theorem endpointReceiveRendezvousR_ok_dual {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {replyCode : UInt64} {executingCore : Concurrency.CoreId} {st S : SystemState} {u : Unit}
    {rr dn : Bool} {holder rs : SeLe4n.ThreadId}
    (h : endpointReceiveRendezvousGR rr dn holder rs epId tid replyCode executingCore st = .ok (u, S)) :
    ∃ S0 d0 sgi0, endpointReceiveDualOnCore epId tid (SeLe4n.ReplyId.ofLinkCode replyCode)
      executingCore st = (S0, .ok (d0, sgi0)) := by
  unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode
    endpointReceiveDualWithCapsOnCore at h
  dsimp only at h
  split at h
  · rename_i hD
    revert h hD
    generalize endpointReceiveDualOnCore epId tid (SeLe4n.ReplyId.ofLinkCode replyCode)
      executingCore st = r
    intro hD h
    match r, hD with
    | (S0, .ok (d0, sgi0)), _ => exact ⟨S0, d0, sgi0, rfl⟩
    | (_, .error _), hD => simp at hD
  · cases h

/-- **A receive that succeeds on a waiting sender found the receiver a
thread**: its refusal (`dualReceiveRefusal?`) asks the receiver's TCB on every
rendezvous arm, so a receive that succeeded read one. -/
theorem receiveDual_ok_receiverTcb {st S : SystemState} {endpointId : SeLe4n.ObjId}
    {ep : Endpoint} {receiver : SeLe4n.ThreadId} {replyId : Option SeLe4n.ReplyId}
    {core : Concurrency.CoreId} {s d : SeLe4n.ThreadId}
    {sgi : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.sendQ.head = some s)
    (h : endpointReceiveDualOnCore endpointId receiver replyId core st = (S, .ok (d, sgi))) :
    ∃ rt, st.getTcb? receiver = some rt := by
  obtain ⟨t, ht, hRs⟩ := receiveDual_ok_senderTcb hE hH h
  have hLs : lookupTcb st s = some t := by
    simp only [lookupTcb, hRs, Bool.false_eq_true, ↓reduceIte, ht]
  have hr := endpointReceiveDualOnCore_refusal endpointId receiver replyId core st
  rw [h] at hr
  simp only [refusalOf] at hr
  unfold dualReceiveRefusal? at hr
  simp only [hE, hH, hLs] at hr
  have hRv : (lookupTcb st receiver).isSome = true := by
    cases hN : (lookupTcb st receiver).isSome
    case true => rfl
    exfalso
    revert hr
    simp only [hN, Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals simp
  obtain ⟨rt, hrt⟩ := Option.isSome_iff_exists.mp hRv
  exact ⟨rt, getTcb?_of_lookupTcb _ _ _ hrt⟩

/-- **A blocking receive through the specification that succeeds is the
written block** (`receiveBlockW`): the WithCaps receive installs nothing, the
hand-off finds no caller dequeued and the receiver's frame is not written,
since it is left blocked. -/
theorem receiveBlockW_of_ok {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId} {replyCode : UInt64}
    {core : Concurrency.CoreId} {st s : SystemState} {u : Unit} {ep : Endpoint}
    (hEp : st.getEndpoint? epId = some ep) (hH : ep.sendQ.head = none)
    {rr dn : Bool} {holder rs : SeLe4n.ThreadId}
    (h : endpointReceiveRendezvousGR rr dn holder rs epId tid replyCode core st = .ok (u, s)) :
    s = receiveOtherPostW rr dn holder rs core (receiveBlockW st epId tid replyCode core) := by
  unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
  split at h
  · rename_i S1 d summary sgi h1
    split at h
    · cases h
    · rename_i S2 h2
      cases h
      unfold endpointReceiveDualWithCapsOnCore at h1
      have hSnd : receiveRendezvousSender? st epId = none := by
        simp only [receiveRendezvousSender?, hEp, Option.bind_some, hH]
      simp only [hSnd, Option.isNone_none, ↓reduceIte] at h1
      split at h1
      · cases h1
      · rename_i S0 d0 sgi0 hD
        simp only [Prod.mk.injEq, Except.ok.injEq] at h1
        obtain ⟨e1, e2, e3, e4⟩ := h1
        subst S1 d summary sgi
        obtain ⟨stC, ep', hC, hE', hd, hsg, hS0, hRes, t, hT, hB⟩ := receiveBlock_ok_eq hEp hH hD
        rw [hd] at h2
        have hNoCall : rendezvousDequeuedCall S0 tid = false := by
          unfold rendezvousDequeuedCall
          rw [show lookupTcb S0 tid = some t from by
            simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte]; exact hT]
          simp only [hB]
        rw [receiveRendezvousHandoffG_of_no_call _ _ _ _ _ _ _ _ hNoCall] at h2
        have e5 := Except.ok.inj h2
        subst S2
        have hStage : Architecture.stageDeliveredMessage S0 tid
            ({ results := #[] } : CapTransferSummary).capInfo = S0 := by
          unfold Architecture.stageDeliveredMessage
          simp only [hT, hB, reduceCtorEq, ↓reduceIte]
        rw [← stageDeliveredMessage_receiveOtherPostW, hStage, hS0,
          SeLe4n.ReplyId.linkCode_ofLinkCode]
        have hTail : receiveQueueTailCode stC epId = ep'.recvTailCode := by
          simp only [receiveQueueTailCode, hE']
        unfold receiveBlockW
        rw [← cleanupPreReceiveDonationMigrated_ok_written hC]
        simp only [hTail]
  · cases h

/-- The take as a refusal-carrying step: every arm answers its written state. -/
noncomputable def endpointReceiveTakeR (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (replyCode : UInt64) (executingCore : Concurrency.CoreId) : RefusalCarrying Unit :=
  fun st => endpointReceiveTakeG (fun s => .ok ((), s)) epId tid replyCode executingCore false false
    tid tid st

/-- **The short take of a rendezvous that succeeds is the specification's**:
whatever handling the sender's state selects, each written arm of
`endpointReceiveTakeShortG` writes the state the specification's rendezvous
does, for any sender holding a short frame (`BlockedSenderShort`). -/
theorem endpointReceiveTakeShortG_of_ok {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {replyCode : UInt64} {executingCore : Concurrency.CoreId} {st : SystemState} {ep : Endpoint}
    {s : SeLe4n.ThreadId} {sTcb : TCB} {len : Nat} {u : Unit} {S : SystemState}
    (hEp : st.getEndpoint? epId = some ep) (hH : ep.sendQ.head = some s)
    (hT : st.getTcb? s = some sTcb) (hS : BlockedSenderShort st epId s sTcb len)
    {rr dn : Bool} {holder rs : SeLe4n.ThreadId}
    (h : endpointReceiveRendezvousGR rr dn holder rs epId tid replyCode executingCore st = .ok (u, S)) :
    endpointReceiveTakeShortG (β := Except (KernelError × SystemState) (Unit × SystemState)) (fun s => .ok ((), s)) epId tid replyCode
        executingCore rr dn holder rs st s sTcb len = .ok (u, S) := by
  have hRx : ∃ rt, st.getTcb? tid = some rt := by
    obtain ⟨S0, d0, sgi0, hD⟩ := endpointReceiveRendezvousR_ok_dual h
    exact receiveDual_ok_receiverTcb hEp hH hD
  rw [← h]
  have hE := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp
  have hT' := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  unfold endpointReceiveTakeShortG
  split
  · next hNC =>
    rw [h]
    unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
    split at h
    · rename_i S1 d summary sgi h1
      split at h
      · cases h
      · rename_i S2 h2
        cases h
        obtain ⟨hDQ, hEq⟩ := receiveTake_delivered_ok st S1 epId ep tid _ executingCore s d sTcb len
            summary sgi hE hH hT' hNC hS h1
        rw [Architecture.regMessageFrameW_eq, ← TCB.ipcBadgeView_eq_opt,
          stage_handoffG_of_no_call _ hDQ h2, hEq]
    · cases h
  · split
    · next rid hRid =>
      split
      · next hG =>
        have hNC := hG
        split
        · next hDN =>
          rw [h]
          unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
          rw [hRid] at h
          split at h
          · rename_i S1 d summary sgi h1
            split at h
            · cases h
            · rename_i S2 h2
              cases h
              rw [performReceiveCallLending_false, receiveCallTake_delivered_ok st S1 S2 epId ep tid rid executingCore s d sTcb
                len summary sgi hE hH hT' hNC hDN hS h1 h2]
          · cases h
        · next hDL =>
          rw [h]
          unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
          rw [hRid] at h
          split at h
          · rename_i S1 d summary sgi h1
            split at h
            · cases h
            · rename_i S2 h2
              cases h
              rw [performReceiveCallLending_true, receiveCallDonatingTake_delivered_ok st S1 S2 epId ep tid rid executingCore s d
                sTcb len summary sgi hE hH hT' hNC (by simpa using hDL) hRx hS h1 h2]
          · cases h
      · next hG =>
        rw [h]
        unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
        split at h
        · rename_i S1 d summary sgi h1
          split at h
          · cases h
          · rename_i S2 h2
            cases h
            obtain ⟨hDQ, hEq⟩ := receiveCallNoLinkTake_delivered_ok st S1 epId ep tid _ executingCore s d
                sTcb len summary sgi hE hH hT' (by rw [hRid]; exact callerLinksNoReply_of_caller (by simpa using ‹¬senderNotCaller sTcb = true›) (by simpa using hG)) hS h1
            rw [Architecture.regMessageFrameW_eq, ← TCB.ipcBadgeView_eq_opt,
              stage_handoffG_of_no_call _ hDQ h2, hEq]
        · cases h
    · next hRid =>
      rw [h]
      unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
      split at h
      · rename_i S1 d summary sgi h1
        split at h
        · cases h
        · rename_i S2 h2
          cases h
          obtain ⟨hDQ, hEq⟩ := receiveCallNoLinkTake_delivered_ok st S1 epId ep tid _ executingCore s d
              sTcb len summary sgi hE hH hT' (by rw [hRid]; exact callerLinksNoReply_false_of_caller (by simpa using ‹¬senderNotCaller sTcb = true›)) hS h1
          rw [Architecture.regMessageFrameW_eq, ← TCB.ipcBadgeView_eq_opt,
            stage_handoffG_of_no_call _ hDQ h2, hEq]
      · cases h

/-- **The long take of a rendezvous that succeeds is the specification's**:
as `endpointReceiveTakeShortG_of_ok`, for a sender whose frame routes as a long
send or call and whose overflow slots all read. -/
theorem endpointReceiveTakeLongG_of_ok {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {replyCode : UInt64} {executingCore : Concurrency.CoreId} {st : SystemState} {ep : Endpoint}
    {s : SeLe4n.ThreadId} {sTcb : TCB} {capAddr : SeLe4n.CPtr} {mi : MessageInfo} {u : Unit}
    {S : SystemState}
    (hEp : st.getEndpoint? epId = some ep) (hH : ep.sendQ.head = some s)
    (hT : st.getTcb? s = some sTcb)
    (hR : Architecture.RegisterDecode.registerRoutedSyscall
      (blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext)
        SeLe4n.arm64DefaultLayout sTcb.registerContext 32 = .sendLong capAddr mi ∨
      Architecture.RegisterDecode.registerRoutedSyscall
      (blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext)
        SeLe4n.arm64DefaultLayout sTcb.registerContext 32 = .callLong capAddr mi)
    (hF : sTcb.ipcFaultSend = false) (hOk : overflowWordsRead st s = true)
    {rr dn : Bool} {holder rs : SeLe4n.ThreadId}
    (h : endpointReceiveRendezvousGR rr dn holder rs epId tid replyCode executingCore st = .ok (u, S)) :
    endpointReceiveTakeLongG (β := Except (KernelError × SystemState) (Unit × SystemState)) (fun s => .ok ((), s)) epId tid replyCode
        executingCore rr dn holder rs st s sTcb mi.length = .ok (u, S) := by
  have hMax := (routedLong_length hR).2
  have hn : mi.length - 4 ≤ Architecture.IpcBufferRead.maxOverflowSlots := by
    have h116 : Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
    have h120 : maxMessageRegisters = 120 := rfl
    rw [h116]; rw [h120] at hMax; omega
  have hRead := overflowWordsRead_spec hn hOk
  have hRx : ∃ rt, st.getTcb? tid = some rt := by
    obtain ⟨S0, d0, sgi0, hD⟩ := endpointReceiveRendezvousR_ok_dual h
    exact receiveDual_ok_receiverTcb hEp hH hD
  rw [← h]
  have hE := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp
  have hT' := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  unfold endpointReceiveTakeLongG
  split
  · next hNC =>
    rw [h]
    unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
    split at h
    · rename_i S1 d summary sgi h1
      split at h
      · cases h
      · rename_i S2 h2
        cases h
        obtain ⟨hDQ, hEq⟩ := receiveTakeLong_delivered_ok st S1 epId ep tid _ executingCore s d sTcb
          capAddr mi summary sgi hE hH hT' hNC hR hRead hF h1
        rw [stage_handoffG_of_no_call _ hDQ h2, hEq]
    · cases h
  · split
    · next rid hRid =>
      split
      · next hG =>
        have hNC := hG
        split
        · next hDN =>
          rw [h]
          unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
          rw [hRid] at h
          split at h
          · rename_i S1 d summary sgi h1
            split at h
            · cases h
            · rename_i S2 h2
              cases h
              simp only [performReceiveCallLendingLong_false]; rw [receiveCallLongTake_delivered_ok st S1 S2 epId ep tid rid executingCore s d
                sTcb capAddr mi summary sgi hE hH hT' hNC hDN hF hR hRead h1 h2]
          · cases h
        · next hDL =>
          rw [h]
          unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
          rw [hRid] at h
          split at h
          · rename_i S1 d summary sgi h1
            split at h
            · cases h
            · rename_i S2 h2
              cases h
              simp only [performReceiveCallLendingLong_true]; rw [receiveCallDonatingLongTake_delivered_ok st S1 S2 epId ep tid rid
                executingCore s d sTcb capAddr mi summary sgi hE hH hT' hNC
                (by simpa using hDL) hRx hF hR hRead h1 h2]
          · cases h
      · next hG =>
        rw [h]
        unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
        split at h
        · rename_i S1 d summary sgi h1
          split at h
          · cases h
          · rename_i S2 h2
            cases h
            obtain ⟨hDQ, hEq⟩ := receiveCallNoLinkTakeLong_delivered_ok st S1 epId ep tid _ executingCore
              s d sTcb capAddr mi summary sgi hE hH hT' (by rw [hRid]; exact callerLinksNoReply_of_caller (by simpa using ‹¬senderNotCaller sTcb = true›) (by simpa using hG)) hF hR hRead h1
            rw [stage_handoffG_of_no_call _ hDQ h2, hEq]
        · cases h
    · next hRid =>
      rw [h]
      unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
      split at h
      · rename_i S1 d summary sgi h1
        split at h
        · cases h
        · rename_i S2 h2
          cases h
          obtain ⟨hDQ, hEq⟩ := receiveCallNoLinkTakeLong_delivered_ok st S1 epId ep tid _ executingCore
            s d sTcb capAddr mi summary sgi hE hH hT' (by rw [hRid]; exact callerLinksNoReply_false_of_caller (by simpa using ‹¬senderNotCaller sTcb = true›)) hF hR hRead h1
          rw [stage_handoffG_of_no_call _ hDQ h2, hEq]
      · cases h

/-- **A rendezvous on a receiver that is no thread never succeeds**
(`receiveDual_ok_receiverTcb`): the take's arms that find none answer anything. -/
theorem receiveTake_noReceiver {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId} {replyCode : UInt64}
    {core : Concurrency.CoreId} {st S : SystemState} {u : Unit} {ep : Endpoint}
    {s : SeLe4n.ThreadId}
    (hEp : st.getEndpoint? epId = some ep) (hH : ep.sendQ.head = some s)
    {rr dn : Bool} {holder rs : SeLe4n.ThreadId}
    (h : endpointReceiveRendezvousGR rr dn holder rs epId tid replyCode core st = .ok (u, S))
    (hN : st.getTcb? tid = none) : False := by
  obtain ⟨S0, d0, sgi0, hD⟩ := endpointReceiveRendezvousR_ok_dual h
  obtain ⟨rt, hrt⟩ := receiveDual_ok_receiverTcb hEp hH hD
  rw [hrt] at hN
  cases hN

/-- **The capability take agrees with the specification wherever the
specification succeeds**: for a sender whose frame routes as a
capability-carrying send or call of either kind (`sid`), not delivering a
fault. -/
theorem endpointReceiveTakeCapsG_of_ok {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {replyCode : UInt64} {executingCore : Concurrency.CoreId} {st : SystemState} {ep : Endpoint}
    {s : SeLe4n.ThreadId} {sTcb : TCB} {sid : SyscallId} {capAddr : SeLe4n.CPtr}
    {mi : MessageInfo} {u : Unit} {S : SystemState}
    (hEp : st.getEndpoint? epId = some ep) (hH : ep.sendQ.head = some s)
    (hT : st.getTcb? s = some sTcb)
    (hR : Architecture.RegisterDecode.registerRoutedSyscall
      (blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext)
        SeLe4n.arm64DefaultLayout sTcb.registerContext 32 = .transferring sid capAddr mi)
    (hF : sTcb.ipcFaultSend = false)
    {rr dn : Bool} {holder rs : SeLe4n.ThreadId}
    (h : endpointReceiveRendezvousGR rr dn holder rs epId tid replyCode executingCore st = .ok (u, S)) :
    endpointReceiveTakeCapsG (β := Except (KernelError × SystemState) (Unit × SystemState)) (fun s => .ok ((), s)) epId tid replyCode
        executingCore rr dn holder rs st s sTcb mi.length = .ok (u, S) := by
  rw [← h]
  unfold endpointReceiveTakeCapsG
  split
  · next hNC =>
    obtain ⟨S0, d0, sgi0, hD⟩ := endpointReceiveRendezvousR_ok_dual h
    split
    · next hLen =>
      split
      · next hRI =>
        have hInert := capTransferInert_receiveCapRequest_of_W st epId ep tid s sTcb
          hEp hH hT hRI
        obtain ⟨⟨summary, hC, h1⟩, h2, h3⟩ := receiveTakeCaps_delivered st epId ep tid
          (SeLe4n.ReplyId.ofLinkCode replyCode) executingCore s sTcb
          _ ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp)
          hH ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hNC hD (BlockedSenderCaps.of_short hR hF hLen) hInert
        rw [Architecture.regMessageFrameW_eq, ← TCB.ipcBadgeView_eq_opt]
        unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode
        simp only [h1, receiveRendezvousHandoffG_of_no_call _ _ _ _ _ _ _ _ h2, hC]
        rw [← stageDeliveredMessage_receiveOtherPostW, h3]
      · split
        · next rt hRT =>
          obtain ⟨summary, st'', h1, h2, h3⟩ := receiveTakeCapsTransfer_delivered st epId
            ep tid (SeLe4n.ReplyId.ofLinkCode replyCode) executingCore s sTcb rt _
            ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp) hH
            ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hRT hNC hD (BlockedSenderCaps.of_short hR hF hLen)
          unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode
          simp only [h1, receiveRendezvousHandoffG_of_no_call _ _ _ _ _ _ _ _ h2]
          rw [← stageDeliveredMessage_receiveOtherPostW, h3]
        · exact (receiveTake_noReceiver hEp hH h (by assumption)).elim
    · next hLong =>
      obtain ⟨hGt, hOk⟩ := longCapsFrame_of_not hLong
      have hTs : st.getTcb? s = some sTcb := hT
      obtain ⟨-, -, hMax, -, -⟩ :=
        decodeSyscallArgsFromState_of_routedTransferring st s _ _ 32 _ capAddr mi hR
      have hn : mi.length - 4 ≤ Architecture.IpcBufferRead.maxOverflowSlots := by
        have h116 : Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
        have h120 : maxMessageRegisters = 120 := rfl
        rw [h116]; rw [h120] at hMax; omega
      split
      · next rt hRT =>
        obtain ⟨summary, st'', h1, h2, h3⟩ := receiveTakeCapsTransferLong_delivered st
          epId ep tid (SeLe4n.ReplyId.ofLinkCode replyCode) executingCore s sTcb rt capAddr
          mi ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp) hH
          ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hRT hNC hD hR hGt
          (overflowWordsRead_spec hn hOk) hF
        unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode
        simp only [h1, receiveRendezvousHandoffG_of_no_call _ _ _ _ _ _ _ _ h2]
        rw [← stageDeliveredMessage_receiveOtherPostW, h3]
      · exact (receiveTake_noReceiver hEp hH h (by assumption)).elim
  · split
    · next rid hRid =>
      split
      · next hG =>
        have hNC := hG
        obtain ⟨S0, d0, sgi0, hD⟩ := endpointReceiveRendezvousR_ok_dual h
        rw [hRid] at hD
        split
        · next rt hRT =>
          split
          · next hLen =>
            split
            · next hDN =>
                obtain ⟨summary, st'', h1, h2, h3⟩ := receiveCallTakeCapsTransfer_delivered (rr := rr) (dn := dn) (holder := holder) (rs := rs)
                  (scId := ⟨0⟩) (donorHome := executingCore) (doneeHome := executingCore) st
                  epId ep tid rid executingCore s sTcb rt _
                  ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp) hH
                  ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hRT hNC hDN hD (BlockedSenderCaps.of_short hR hF hLen)
                unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode
                simp only [hRid, h1, h2]
                rw [h3]
            · next hDL =>
                rw [h]
                unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
                rw [hRid] at h
                split at h
                · rename_i S1 d summary sgi h1
                  split at h
                  · cases h
                  · rename_i S2 h2
                    cases h
                    rw [receiveCallTakeCapsDonating_delivered_ok st S1 S2 epId ep tid rid executingCore s d
                      sTcb rt _ summary sgi ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp) hH
                      ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hRT hNC (by simpa using hDL) hD
                      (BlockedSenderCaps.of_short hR hF hLen) h1 h2]
                · cases h
          · next hLong =>
            obtain ⟨hGt, hOk⟩ := longCapsFrame_of_not hLong
            have hTs : st.getTcb? s = some sTcb := hT
            obtain ⟨-, -, hMax, -, -⟩ :=
              decodeSyscallArgsFromState_of_routedTransferring st s _ _ 32 _ capAddr mi hR
            have hn : mi.length - 4 ≤ Architecture.IpcBufferRead.maxOverflowSlots := by
              have h116 : Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
              have h120 : maxMessageRegisters = 120 := rfl
              rw [h116]; rw [h120] at hMax; omega
            split
            · next hDN =>
                obtain ⟨summary, st'', h1, h2, h3⟩ := receiveCallTakeCapsTransferLong_delivered (rr := rr) (dn := dn) (holder := holder) (rs := rs)
                  (scId := ⟨0⟩) (donorHome := executingCore) (doneeHome := executingCore)
                  st epId ep tid rid executingCore s sTcb rt capAddr mi
                  ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp) hH
                  ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hRT hNC hDN hD hR hGt
                  (overflowWordsRead_spec hn hOk) hF
                unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode
                simp only [hRid, h1, h2]
                rw [h3]
            · next hDL =>
                rw [h]
                unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
                rw [hRid] at h
                split at h
                · rename_i S1 d summary sgi h1
                  split at h
                  · cases h
                  · rename_i S2 h2
                    cases h
                    rw [receiveCallTakeCapsDonatingLong_delivered_ok st S1 S2 epId ep tid rid executingCore
                      s d sTcb rt capAddr mi summary sgi ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp)
                      hH ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hRT hNC (by simpa using hDL) hD
                      hR hGt (overflowWordsRead_spec hn hOk) hF h1 h2]
                · cases h
        · exact (receiveTake_noReceiver hEp hH h (by assumption)).elim
      · next hG =>
          obtain ⟨S0, d0, sgi0, hD⟩ := endpointReceiveRendezvousR_ok_dual h
          split
          · next rt hRT =>
            split
            · next hLen =>
              obtain ⟨summary, st'', h1, h2, h3⟩ := receiveCallNoLinkTakeCapsTransfer_delivered st
                epId ep tid (SeLe4n.ReplyId.ofLinkCode replyCode) executingCore s sTcb rt _
                ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp) hH
                ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hRT (by rw [hRid]; exact callerLinksNoReply_of_caller (by simpa using ‹¬senderNotCaller sTcb = true›) (by simpa using hG)) hD (BlockedSenderCaps.of_short hR hF hLen)
              unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode
              simp only [h1, receiveRendezvousHandoffG_of_no_call _ _ _ _ _ _ _ _ h2]
              rw [← stageDeliveredMessage_receiveOtherPostW, h3]
            · next hLong =>
              obtain ⟨hGt, hOk⟩ := longCapsFrame_of_not hLong
              obtain ⟨-, -, hMax, -, -⟩ :=
                decodeSyscallArgsFromState_of_routedTransferring st s _ _ 32 _ capAddr mi hR
              have hn : mi.length - 4 ≤ Architecture.IpcBufferRead.maxOverflowSlots := by
                have h116 : Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
                have h120 : maxMessageRegisters = 120 := rfl
                rw [h116]; rw [h120] at hMax; omega
              obtain ⟨summary, st'', h1, h2, h3⟩ := receiveCallNoLinkTakeCapsTransferLong_delivered
                st epId ep tid (SeLe4n.ReplyId.ofLinkCode replyCode) executingCore s sTcb rt capAddr mi
                ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp) hH
                ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hRT (by rw [hRid]; exact callerLinksNoReply_of_caller (by simpa using ‹¬senderNotCaller sTcb = true›) (by simpa using hG)) hD hR hGt
                (overflowWordsRead_spec hn hOk) hF
              unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode
              simp only [h1, receiveRendezvousHandoffG_of_no_call _ _ _ _ _ _ _ _ h2]
              rw [← stageDeliveredMessage_receiveOtherPostW, h3]
          · exact (receiveTake_noReceiver hEp hH h (by assumption)).elim
    · next hRid =>
        obtain ⟨S0, d0, sgi0, hD⟩ := endpointReceiveRendezvousR_ok_dual h
        split
        · next rt hRT =>
          split
          · next hLen =>
            obtain ⟨summary, st'', h1, h2, h3⟩ := receiveCallNoLinkTakeCapsTransfer_delivered st
              epId ep tid (SeLe4n.ReplyId.ofLinkCode replyCode) executingCore s sTcb rt _
              ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp) hH
              ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hRT (by rw [hRid]; exact callerLinksNoReply_false_of_caller (by simpa using ‹¬senderNotCaller sTcb = true›)) hD (BlockedSenderCaps.of_short hR hF hLen)
            unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode
            simp only [h1, receiveRendezvousHandoffG_of_no_call _ _ _ _ _ _ _ _ h2]
            rw [← stageDeliveredMessage_receiveOtherPostW, h3]
          · next hLong =>
            obtain ⟨hGt, hOk⟩ := longCapsFrame_of_not hLong
            obtain ⟨-, -, hMax, -, -⟩ :=
              decodeSyscallArgsFromState_of_routedTransferring st s _ _ 32 _ capAddr mi hR
            have hn : mi.length - 4 ≤ Architecture.IpcBufferRead.maxOverflowSlots := by
              have h116 : Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
              have h120 : maxMessageRegisters = 120 := rfl
              rw [h116]; rw [h120] at hMax; omega
            obtain ⟨summary, st'', h1, h2, h3⟩ := receiveCallNoLinkTakeCapsTransferLong_delivered
              st epId ep tid (SeLe4n.ReplyId.ofLinkCode replyCode) executingCore s sTcb rt capAddr mi
              ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp) hH
              ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hRT (by rw [hRid]; exact callerLinksNoReply_false_of_caller (by simpa using ‹¬senderNotCaller sTcb = true›)) hD hR hGt
              (overflowWordsRead_spec hn hOk) hF
            unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode
            simp only [h1, receiveRendezvousHandoffG_of_no_call _ _ _ _ _ _ _ _ h2]
            rw [← stageDeliveredMessage_receiveOtherPostW, h3]
        · exact (receiveTake_noReceiver hEp hH h (by assumption)).elim

/-- **The generalized take answers the generalized rendezvous**: for any
words `rr dn holder rs`, a rendezvous that succeeds is the take's written
state. -/
theorem endpointReceiveTakeG_of_ok (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (replyCode : UInt64) (executingCore : Concurrency.CoreId) (st : SystemState) (u : Unit)
    (s : SystemState) (rr dn : Bool) (holder rs : SeLe4n.ThreadId)
    (h : endpointReceiveRendezvousGR rr dn holder rs epId tid replyCode executingCore st = .ok (u, s)) :
    endpointReceiveTakeG (fun s => (Except.ok ((), s) : Except (KernelError × SystemState)
      (Unit × SystemState))) epId tid replyCode executingCore rr dn holder rs st
      = Except.ok (u, s) := by
  rw [← h]
  unfold endpointReceiveTakeG
  simp only [← Architecture.RegisterDecode.registerRoutedSyscall_default]
  split
  · next ep hEp =>
    split
    · next s hH =>
      split
      · next sTcb hT =>
        split
        · next hF =>
          split
          · next hIF =>
            obtain ⟨f, hf⟩ : ∃ f, sTcb.faultWords.fault? = some f := by
              cases h : sTcb.faultWords.fault? with
              | some f => exact ⟨f, rfl⟩
              | none =>
                have h0 := (ThreadFaultWords.decode_eq_none_iff _).mpr h
                have h1 := ThreadFaultWords.decode_isSome sTcb.faultWords
                rw [h0, hIF] at h1
                cases h1
            have hRx : ∃ rt, st.getTcb? tid = some rt := by
              obtain ⟨S0, d0, sgi0, hD⟩ := endpointReceiveRendezvousR_ok_dual h
              exact receiveDual_ok_receiverTcb hEp hH hD
            split
            · next hNC =>
              rw [h]
              unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
              split at h
              · rename_i S1 d summary sgi h1
                split at h
                · cases h
                · rename_i S2 h2
                  cases h
                  obtain ⟨hDQ, hEq⟩ := receiveFaultSenderTake_delivered_ok st S1 epId ep tid _ executingCore s d
                    sTcb f summary sgi ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp) hH
                    ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hNC hF hf h1
                  rw [stage_handoffG_of_no_call _ hDQ h2, hEq]
              · cases h
            split
            · next rid hRid =>
              split
              · next hG =>
                have hNC := hG
                split
                · next hDN =>
                  rw [h]
                  unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
                  rw [hRid] at h
                  split at h
                  · rename_i S1 d summary sgi h1
                    split at h
                    · cases h
                    · rename_i S2 h2
                      cases h
                      rw [performFaultReceiveLending_false, receiveFaultTake_delivered_ok st S1 S2 epId ep tid rid executingCore s d
                        sTcb f summary sgi ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp) hH
                        ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hNC hDN hF hf h1 h2]
                  · cases h
                · next hDL =>
                  rw [h]
                  unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
                  rw [hRid] at h
                  split at h
                  · rename_i S1 d summary sgi h1
                    split at h
                    · cases h
                    · rename_i S2 h2
                      cases h
                      rw [performFaultReceiveLending_true, receiveFaultDonatingTake_delivered_ok st S1 S2 epId ep tid rid
                        executingCore s d sTcb f summary sgi
                        ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp) hH
                        ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hNC
                        (by simpa using hDL) hRx hF hf h1 h2]
                  · cases h
              · next hG =>
                  rw [h]
                  unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
                  split at h
                  · rename_i S1 d summary sgi h1
                    split at h
                    · cases h
                    · rename_i S2 h2
                      cases h
                      obtain ⟨hDQ, hEq⟩ := receiveFaultNoLinkTake_delivered_ok st S1 epId ep tid _ executingCore
                        s d sTcb f summary sgi ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp)
                        hH ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) (by rw [hRid]; exact callerLinksNoReply_of_caller (by simpa using ‹¬senderNotCaller sTcb = true›) (by simpa using hG))
                        hF hf h1
                      rw [stage_handoffG_of_no_call _ hDQ h2, hEq]
                  · cases h
            · next hRid =>
                rw [h]
                unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode at h
                split at h
                · rename_i S1 d summary sgi h1
                  split at h
                  · cases h
                  · rename_i S2 h2
                    cases h
                    obtain ⟨hDQ, hEq⟩ := receiveFaultNoLinkTake_delivered_ok st S1 epId ep tid _ executingCore
                      s d sTcb f summary sgi ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp)
                      hH ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) (by rw [hRid]; exact callerLinksNoReply_false_of_caller (by simpa using ‹¬senderNotCaller sTcb = true›))
                      hF hf h1
                    rw [stage_handoffG_of_no_call _ hDQ h2, hEq]
                · cases h
          · next hIF =>
            exact (endpointReceiveTakeShortG_of_ok hEp hH hT
              (BlockedSenderShort.of_faultless hF (by simpa using hIF)) h).trans h.symm
        rename_i hNF
        have hF0 : sTcb.ipcFaultSend = false := by simpa using hNF
        split
        · next capAddr mi hR =>
          exact (endpointReceiveTakeShortG_of_ok hEp hH hT (BlockedSenderShort.of_routedSend hR hF0) h).trans
            h.symm
        · next capAddr mi hR =>
          split
          · next hOk =>
            rw [show routedLengthW sTcb.registerContext = _ from routedLength_eq_long (.inl hR)]
            exact (endpointReceiveTakeLongG_of_ok hEp hH hT (.inl hR) hF0 hOk h).trans h.symm
          · next hUn =>
            exact (endpointReceiveTakeShortG_of_ok hEp hH hT
              (BlockedSenderShort.of_clamped (.inl hR) hF0 (by simpa using hUn)) h).trans h.symm
        · next capAddr mi hR =>
          split
          · next hOk =>
            rw [show routedLengthW sTcb.registerContext = _ from routedLength_eq_long (.inr hR)]
            exact (endpointReceiveTakeLongG_of_ok hEp hH hT (.inr hR) hF0 hOk h).trans h.symm
          · next hUn =>
            exact (endpointReceiveTakeShortG_of_ok hEp hH hT
              (BlockedSenderShort.of_clamped (.inr hR) hF0 (by simpa using hUn)) h).trans h.symm
        · next capAddr mi hR =>
          exact (endpointReceiveTakeShortG_of_ok hEp hH hT (BlockedSenderShort.of_routedCall hR hF0) h).trans
            h.symm
        · next sid capAddr mi hR =>
          rw [show routedLengthW sTcb.registerContext = _ from routedLength_eq hR]
          exact (endpointReceiveTakeCapsG_of_ok hEp hH hT hR hF0 h).trans h.symm
        all_goals first
          | rfl
          | (exfalso
             obtain ⟨c, mi, hm⟩ := Architecture.RegisterDecode.blockedSenderRouted_shape
               sTcb.registerContext
             rw [← Architecture.RegisterDecode.registerRoutedSyscall_default] at hm
             simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
             rcases hm with hm | hm | hm | hm | hm | hm <;> simp_all)
      · next hT =>
        exfalso
        obtain ⟨S0, d0, sgi0, hD⟩ := endpointReceiveRendezvousR_ok_dual h
        obtain ⟨t, ht, -⟩ := receiveDual_ok_senderTcb hEp hH hD
        rw [ht] at hT
        simp at hT
    · next hH =>
      rw [h, receiveBlockW_of_ok hEp hH h]
  · next hEp =>
    exfalso
    obtain ⟨S0, d0, sgi0, hD⟩ := endpointReceiveRendezvousR_ok_dual h
    obtain ⟨ep, he⟩ := receiveDual_ok_endpoint hD
    rw [he] at hEp
    cases hEp

/-- The plain receive's take answers its rendezvous (`endpointReceiveTakeG_of_ok`
at the plain receive's words). -/
theorem endpointReceiveTakeR_of_ok (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (replyCode : UInt64) (executingCore : Concurrency.CoreId) (st : SystemState) (u : Unit)
    (s : SystemState)
    (h : endpointReceiveRendezvousR epId tid replyCode executingCore st = .ok (u, s)) :
    endpointReceiveTakeR epId tid replyCode executingCore st = .ok (u, s) :=
  endpointReceiveTakeG_of_ok epId tid replyCode executingCore st u s false false tid tid
    (by rw [endpointReceiveRendezvousGR_false]; exact h)

/-- **The receive's endpoint leg**: the blocking receive written in place when
it may be (`receiveBlocksFast`), the rendezvous otherwise
(`endpointReceiveRendezvousR`), every refusal carrying the state it was handed.  A
specification form: the arms run `endpointReceiveLegC`, its refusal read first
(`endpointReceiveLegC_eq`). -/
noncomputable def endpointReceiveLegR (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (replyCode : UInt64)
    (executingCore : Concurrency.CoreId) : RefusalCarrying Unit :=
  fun st =>
    if receiveBlocksFast st epId tid replyCode then
      .ok ((), removeRunnableOnCore
        (storeReceiveBlock st epId tid (receiveQueueTailCode st epId) replyCode) tid executingCore)
    else endpointReceiveRendezvousR epId tid replyCode executingCore st

/-- **The compiled leg is the leg**: the endpoint receive and its hand-off, on
any state. -/
theorem endpointReceiveLegR_eq (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (rid : Option SeLe4n.ReplyId) (executingCore : Concurrency.CoreId)
    (st : SystemState) (hRid0 : rid ≠ some ⟨0⟩) :
    endpointReceiveLegR epId tid (SeLe4n.ReplyId.linkCode rid) executingCore st =
      RefusalCarrying.ofKernel (fun s =>
        match endpointReceiveDualWithCapsOnCore epId tid rid executingCore s with
        | (st', .ok (dequeued, summary, _sgi)) =>
            match applyReceiveRendezvousHandoff st' tid dequeued executingCore with
            | .error e => .error e
            | .ok stDon => .ok ((), Architecture.stageDeliveredMessage stDon tid summary.capInfo)
        | (_, .error e) => .error e) st := by
  simp only [endpointReceiveLegR, RefusalCarrying.ofKernel]
  by_cases hF : receiveBlocksFast st epId tid (SeLe4n.ReplyId.linkCode rid) = true
  · rw [if_pos hF]
    unfold receiveBlocksFast at hF
    cases hEp : st.getEndpoint? epId with
    | none => rw [hEp] at hF; cases hF
    | some ep =>
      rw [hEp] at hF
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hF
      obtain ⟨hS, hO⟩ := hF
      cases hR : st.objects[tid.toObjId]? with
      | none => simp only [SystemState.getTcb?, hR] at hO; cases hO
      | some o =>
        cases o with
        | tcb rt =>
          simp only [SystemState.getTcb?, hR] at hO
          simp only [Bool.and_eq_true] at hO
          obtain ⟨hA, hG⟩ := hO
          rw [receiveBlocksInPlaceCode_eq, Endpoint.ofLinkCode_recvTailCode,
            SeLe4n.ReplyId.ofLinkCode_linkCode _ hRid0] at hG
          have hE := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp
          have hTail : receiveQueueTailCode st epId = ep.recvTailCode := by
            simp only [receiveQueueTailCode, hEp]
          obtain ⟨t, hT, hB⟩ := receiveBlock_receiver_blocked st epId ep tid rt rid
            executingCore hE hR hA hG
          unfold endpointReceiveDualWithCapsOnCore
          rw [receiveBlock_inPlace_eq st epId ep tid rt rid executingCore hE hS hR hA hG]
          have hSnd : (receiveRendezvousSender? st epId).isNone = true := by
            simp [receiveRendezvousSender?, hEp, hS]
          simp only [hSnd, ↓reduceIte, hTail]
          have hNoCall : rendezvousDequeuedCall (removeRunnableOnCore
              (storeReceiveBlock st epId tid ep.recvTailCode (SeLe4n.ReplyId.linkCode rid))
              tid executingCore) tid =
              false := by
            unfold rendezvousDequeuedCall
            rw [show lookupTcb _ tid = some t from by
              simp only [lookupTcb]
              split
              · next hRes =>
                simp only [receiveBlocksInPlace, enqueuesInPlace, Bool.and_eq_true, Bool.not_eq_true'] at hG
                rw [hG.1.1.1.1.1.1.1] at hRes; cases hRes
              · exact hT]
            simp only [hB]
          rw [applyReceiveRendezvousHandoff_of_no_call _ _ _ _ hNoCall]
          simp only
          unfold Architecture.stageDeliveredMessage
          simp only [hT, hB, reduceCtorEq, ↓reduceIte]
        | _ => simp only [SystemState.getTcb?, hR] at hO; cases hO
  · rw [if_neg hF]
    unfold endpointReceiveRendezvousR endpointReceiveDualWithCapsOnCoreCode
    simp only [SeLe4n.ReplyId.ofLinkCode_linkCode _ hRid0]
    rcases endpointReceiveDualWithCapsOnCore epId tid rid
        executingCore st with ⟨st', _ | ⟨dq, summary, sgi⟩⟩
    · rfl
    · simp only
      cases applyReceiveRendezvousHandoff st' tid dq executingCore <;> rfl

/-- **The take, written**: `endpointReceiveTakeG` answering written states.
Out of line, so the whole take is
compiled once for every receive arm and the returned leg. -/
@[noinline] def endpointReceiveTakePerform (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (replyCode : UInt64) (executingCore : Concurrency.CoreId) (rr dn : Bool)
    (holder rs : SeLe4n.ThreadId) (st : SystemState) : SystemState :=
  endpointReceiveTakeG (fun s => s) epId tid replyCode executingCore rr dn holder rs st

/-- **The leg, written**: the block in place where it may be, else the take. -/
@[inline] def endpointReceiveLegW (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (replyCode : UInt64) (executingCore : Concurrency.CoreId) (st : SystemState) : SystemState :=
  if receiveBlocksFast st epId tid replyCode then
    removeRunnableOnCore
      (storeReceiveBlock st epId tid (receiveQueueTailCode st epId) replyCode) tid executingCore
  else endpointReceiveTakePerform epId tid replyCode executingCore false false tid tid st

/-- Where the leg succeeds, the state it answers is the written leg's. -/
theorem endpointReceiveLegR_ok_state (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (replyCode : UInt64) (executingCore : Concurrency.CoreId) (st : SystemState) :
    ∀ u s, endpointReceiveLegR epId tid replyCode executingCore st = .ok (u, s) →
      s = endpointReceiveLegW epId tid replyCode executingCore st := by
  unfold endpointReceiveLegR endpointReceiveLegW
  split
  · intro u s h; cases h; rfl
  · intro u s h
    have hT := endpointReceiveTakeR_of_ok epId tid replyCode executingCore st u s h
    revert hT
    unfold endpointReceiveTakeR endpointReceiveTakePerform
    exact endpointReceiveTakeG_rel
      (fun (r : Except (KernelError × SystemState) (Unit × SystemState)) (w : SystemState) =>
        ∀ u s, r = Except.ok (u, s) → s = w)
      (fun s => Except.ok ((), s))
      (fun s => s)
      (fun s u s' h => by cases h; rfl)
      epId tid replyCode executingCore false false tid tid st u s

/-- **The leg, checks first**: it refuses as `receiveLegRefusal?` reads on the
state it is handed, carrying that state, and otherwise answers the written leg,
on any state. -/
theorem endpointReceiveLegR_checked (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (replyCode : UInt64) (executingCore : Concurrency.CoreId) (st : SystemState) :
    endpointReceiveLegR epId tid replyCode executingCore st =
      match receiveLegRefusal? epId tid (SeLe4n.ReplyId.ofLinkCode replyCode) st with
      | none => .ok ((), endpointReceiveLegW epId tid replyCode executingCore st)
      | some e => .error (e, st) := by
  have hS := endpointReceiveLegR_ok_state epId tid replyCode executingCore st
  have hRef := receiveLeg_refusal epId tid (SeLe4n.ReplyId.ofLinkCode replyCode) executingCore st
  have hL := endpointReceiveLegR_eq epId tid (SeLe4n.ReplyId.ofLinkCode replyCode) executingCore st
    (SeLe4n.ReplyId.ofLinkCode_ne_reserved replyCode)
  rw [SeLe4n.ReplyId.linkCode_ofLinkCode] at hL
  rw [hL] at hS ⊢
  rw [← hRef]
  dsimp only [RefusalCarrying.ofKernel] at hS ⊢
  generalize endpointReceiveDualWithCapsOnCore epId tid (SeLe4n.ReplyId.ofLinkCode replyCode)
    executingCore st = r at hS ⊢
  rcases r with ⟨st', e | ⟨dq, summary, sgi⟩⟩
  · rfl
  · dsimp only at hS ⊢
    generalize applyReceiveRendezvousHandoff st' tid dq executingCore = a at hS ⊢
    cases a with
    | error e => rfl
    | ok stDon => exact congrArg (fun s => Except.ok ((), s)) (hS () _ rfl)

/-- The leg's refusal, read on the state it is handed, the reply object given
as its code.  Out of line with words: a query. -/
@[noinline] def receiveLegRefusalCode? (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (replyCode : UInt64) (st : SystemState) (unbound : Bool := false) : Option KernelError :=
  match dualReceiveRefusalW? epId tid replyCode st unbound with
  | some e => some e
  | none => handoffRefusalW? epId tid replyCode st unbound

/-- The code-taking reader is the leg's refusal at the reply the code links. -/
theorem receiveLegRefusalCode?_eq (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (replyCode : UInt64) (st : SystemState) (unbound : Bool) :
    receiveLegRefusalCode? epId tid replyCode st unbound =
      receiveLegRefusal? epId tid (SeLe4n.ReplyId.ofLinkCode replyCode) st unbound := by
  unfold receiveLegRefusalCode? receiveLegRefusal?
  rw [dualReceiveRefusalW?_eq, handoffRefusalW?_eq]
  rfl

/-- **The compiled leg, checks first**: the block written in place where it may
be (it never refuses); otherwise the leg's refusal read first
(`receiveLegRefusalCode?`), then the take written, which answers the state alone
(`endpointReceiveTakePerform`), so no arm holds the state it was handed across
the write (`endpointReceiveLegC_eq`). -/
@[inline] def endpointReceiveLegC (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (replyCode : UInt64)
    (executingCore : Concurrency.CoreId) : RefusalCarrying Unit :=
  fun st =>
    if receiveBlocksFast st epId tid replyCode then
      .ok ((), removeRunnableOnCore
        (storeReceiveBlock st epId tid (receiveQueueTailCode st epId) replyCode) tid executingCore)
    else
      match receiveLegRefusalCode? epId tid replyCode st with
      | none => .ok ((), endpointReceiveTakePerform epId tid replyCode executingCore false false
        tid tid st)
      | some e => .error (e, st)

theorem endpointReceiveLegC_eq (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (replyCode : UInt64)
    (executingCore : Concurrency.CoreId) (st : SystemState) :
    endpointReceiveLegC epId tid replyCode executingCore st =
      endpointReceiveLegR epId tid replyCode executingCore st := by
  by_cases hF : receiveBlocksFast st epId tid replyCode = true
  · unfold endpointReceiveLegC endpointReceiveLegR
    rw [if_pos hF, if_pos hF]
  · rw [endpointReceiveLegR_checked]
    unfold endpointReceiveLegC endpointReceiveLegW
    rw [receiveLegRefusalCode?_eq]
    simp only [hF, Bool.false_eq_true, ↓reduceIte]

/-- **A receive that blocks in place still does after the return**: seL4-MCS's
`maybeReturnSchedContext` writes the receiver's binding and its context, which
the in-place block reads neither of, and keeps the endpoint, so the guard and
the receive queue's tail read on the state the arm is handed are the ones the
block reads after the return. -/
theorem receiveReturnSchedContext_receiveBlocksFast (blocks : Bool) (st : SystemState)
    (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (replyCode : UInt64)
    (h : receiveBlocksFast st epId tid replyCode = true) :
    receiveBlocksFast (receiveReturnSchedContext blocks st tid) epId tid replyCode = true ∧
      receiveQueueTailCode (receiveReturnSchedContext blocks st tid) epId =
        receiveQueueTailCode st epId := by
  unfold receiveBlocksFast at h
  cases hEp : st.getEndpoint? epId with
  | none => rw [hEp] at h; cases h
  | some ep =>
    rw [hEp] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hS, hO⟩ := h
    cases hR : st.getTcb? tid with
    | none => rw [hR] at hO; cases hO
    | some rt =>
      rw [hR] at hO
      simp only [Bool.and_eq_true] at hO
      obtain ⟨hA, hG⟩ := hO
      rw [receiveBlocksInPlaceCode_eq] at hG
      have hE := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp
      have hRraw := (SystemState.getTcb?_eq_some_iff _ _ _).mp hR
      obtain ⟨hE', ⟨rt', hR', hA'⟩, hG'⟩ :=
        receiveReturnSchedContext_receiveGuard blocks st tid hE hRraw hA hG
      have hEp' := (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE'
      have hR'' := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hR'
      refine ⟨?_, ?_⟩
      · unfold receiveBlocksFast
        rw [hEp', hR'']
        simp only [receiveBlocksInPlaceCode_eq, hS, hA', hG', Bool.and_self]
      · unfold receiveQueueTailCode
        rw [hEp', hEp]

/-- The in-place block after the return, the receive queue's tail read before
it: out of line, so its two arguments are evaluated in order and the state is
handed to the return alone. -/
@[noinline] def receiveBlockAfterReturn (tailCode : UInt64) (st : SystemState)
    (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (replyCode : UInt64)
    (executingCore : Concurrency.CoreId) : SystemState :=
  removeRunnableOnCore (storeReceiveBlock st epId tid tailCode replyCode) tid executingCore

/-- **The receive leg's refusal after seL4's return, read before it**: the
leg's refusal on the state the return leaves is the one read off the state the
arm is handed, the receiver read as holding no context where the return fires
(`receiveLegRefusal?_returned`).  Out of line: it reads, and writes nothing. -/
@[noinline] def receiveReturnedLegRefusal? (blocks : Bool) (epId : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (replyCode : UInt64) (st : SystemState) : Option KernelError :=
  receiveLegRefusalCode? epId tid replyCode st (receiveReturnFires blocks st tid)

/-- **The return and the receive leg, written**: run only once the leg's
refusal reads `none`, so the state is handed to the return alone.  Out of line:
the leg it runs (`endpointReceiveLegR`, the whole rendezvous of
`endpointReceiveTakeR`) is otherwise compiled a second time at every site that
inlines the receive arm.  It takes words and the state and returns the state. -/
@[noinline] def endpointReceiveReturnedRendezvousPerform (blocks : Bool) (epId : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (replyCode : UInt64) (executingCore : Concurrency.CoreId)
    (st : SystemState) : SystemState :=
  endpointReceiveLegW epId tid replyCode executingCore
    (receiveReturnSchedContextFast blocks st tid.word)

/-- The receive leg on the returned state, checks first: the refusal read on
the state the arm is handed (`receiveReturnedLegRefusal?`), then the return and
the leg written (`endpointReceiveReturnedRendezvousPerform`); a refusal carries
the state the arm was handed, so the return is not committed
(`endpointReceiveReturnedRendezvousR_eq`). -/
@[inline] def endpointReceiveReturnedRendezvousR (blocks : Bool) (epId : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (replyCode : UInt64) (executingCore : Concurrency.CoreId)
    (st : SystemState) : Except (KernelError × SystemState) (Unit × SystemState) :=
  match receiveReturnedLegRefusal? blocks epId tid replyCode st with
  | none => .ok ((), endpointReceiveReturnedRendezvousPerform blocks epId tid replyCode executingCore st)
  | some e => .error (e, st)

/-- **The checked returned leg is the leg on the returned state**, a refusal
carrying the state the arm was handed, on any state. -/
theorem endpointReceiveReturnedRendezvousR_eq (blocks : Bool) (epId : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (replyCode : UInt64) (executingCore : Concurrency.CoreId)
    (st : SystemState) :
    endpointReceiveReturnedRendezvousR blocks epId tid replyCode executingCore st =
      match endpointReceiveLegR epId tid replyCode executingCore
          (receiveReturnSchedContextFast blocks st tid.word) with
      | .error (e, _) => .error (e, st)
      | r => r := by
  rw [endpointReceiveLegR_checked, receiveReturnSchedContextFast_eq, receiveLegRefusal?_returned]
  unfold endpointReceiveReturnedRendezvousR receiveReturnedLegRefusal?
    endpointReceiveReturnedRendezvousPerform
  rw [receiveLegRefusalCode?_eq]
  rw [receiveReturnSchedContextFast_eq]
  cases receiveLegRefusal? epId tid (SeLe4n.ReplyId.ofLinkCode replyCode) st
    (receiveReturnFires blocks st tid) <;> rfl

/-- **The receive leg after seL4's return**: when the receive blocks in place
(read on the state the arm is handed, `receiveReturnSchedContext_receiveBlocksFast`)
the return and the block are written in place, the state handed to them alone;
otherwise the leg runs on the returned state, and a refusal there carries the
state the arm was handed, so the return is not committed
(`endpointReceiveReturnedRendezvousR`, `endpointReceiveReturnedLegR_eq`). -/
@[inline] def endpointReceiveReturnedLegR (blocks : Bool) (epId : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (replyCode : UInt64) (executingCore : Concurrency.CoreId) :
    RefusalCarrying Unit :=
  fun st =>
    if receiveBlocksFast st epId tid replyCode then
      .ok ((), receiveBlockAfterReturn (receiveQueueTailCode st epId)
        (receiveReturnSchedContextFast blocks st tid.word) epId tid replyCode executingCore)
    else endpointReceiveReturnedRendezvousR blocks epId tid replyCode executingCore st

theorem endpointReceiveReturnedLegR_eq (blocks : Bool) (epId : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (replyCode : UInt64) (executingCore : Concurrency.CoreId)
    (st : SystemState) :
    endpointReceiveReturnedLegR blocks epId tid replyCode executingCore st =
      match endpointReceiveLegR epId tid replyCode executingCore
          (receiveReturnSchedContextFast blocks st tid.word) with
      | .error (e, _) => .error (e, st)
      | r => r := by
  unfold endpointReceiveReturnedLegR
  by_cases hF : receiveBlocksFast st epId tid replyCode = true
  · rw [if_pos hF]
    obtain ⟨hF', hT⟩ := receiveReturnSchedContext_receiveBlocksFast blocks st epId tid replyCode hF
    rw [receiveReturnSchedContextFast_eq]
    unfold endpointReceiveLegR receiveBlockAfterReturn
    rw [if_pos hF', hT]
  · rw [if_neg hF]
    exact endpointReceiveReturnedRendezvousR_eq blocks epId tid replyCode executingCore st

/-- **The written take answers the general rendezvous**: where the
rendezvous at the words `rr dn holder rs` succeeds, its state is the one the
take writes. -/
theorem endpointReceiveTakePerform_of_ok (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (replyCode : UInt64) (executingCore : Concurrency.CoreId) (rr dn : Bool)
    (holder rs : SeLe4n.ThreadId) (st : SystemState) (u : Unit) (s : SystemState)
    (h : endpointReceiveRendezvousGR rr dn holder rs epId tid replyCode executingCore st =
      .ok (u, s)) :
    endpointReceiveTakePerform epId tid replyCode executingCore rr dn holder rs st = s := by
  have hT := endpointReceiveTakeG_of_ok epId tid replyCode executingCore st u s rr dn holder rs h
  revert hT
  unfold endpointReceiveTakePerform
  exact fun hT => (endpointReceiveTakeG_rel
    (fun (r : Except (KernelError × SystemState) (Unit × SystemState)) (w : SystemState) =>
      ∀ u s, r = Except.ok (u, s) → s = w)
    (fun s => Except.ok ((), s))
    (fun s => s)
    (fun s u s' h => by cases h; rfl)
    epId tid replyCode executingCore rr dn holder rs st u s hT).symm

/-- The holder of the context a reply's pop returned, the receiver where it
returned none: read off the pop's answer without building anything. -/
@[inline] def replyRecvReturnedHolder (ret? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId))
    (tid : SeLe4n.ThreadId) : SeLe4n.ThreadId :=
  match ret? with
  | some (_, h) => h
  | none => tid

theorem replyRecvReturnedHolder_eq (ret? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId))
    (tid : SeLe4n.ThreadId) : replyRecvReturnedHolder ret? tid = (ret?.map Prod.snd).getD tid := by
  rcases ret? with _ | ⟨_, _⟩ <;> rfl

/-- The nothing-received outcome read over the handed-back context's words. -/
theorem replyRecvNothingReceived_eq_words (recordedServer : SeLe4n.ThreadId)
    (serverCore : Concurrency.CoreId) (ret? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId))
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    replyRecvNothingReceived recordedServer serverCore ret? st =
      replyRecvNothingReceivedW recordedServer serverCore ret?.isSome
        (replyRecvReturnedHolder ret? tid) st := by
  rcases ret? with _ | ⟨_, _⟩ <;> rfl

/-- **The reply-receive's receive leg refusal**, read on the state the leg is
handed, before seL4's `maybeReturnSchedContext` (`receiveLegRefusal?_returned`).
Out of line: it reads, and writes nothing.  It reads the reply by its word
(`receiveLegRefusalCode?`), which builds no `some`; the reserved id `0`, which
a word of `0` would read as no reply, is read as the reserved reply it is
(`replyRecvReceiveLegRefusal?_eq`). -/
@[noinline] def replyRecvReceiveLegRefusal? (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (st : SystemState) : Option KernelError :=
  if rid.word = 0 then
    receiveLegRefusal? epId tid (some ⟨0⟩) st (receiveReturnFires true st tid)
  else receiveLegRefusalCode? epId tid rid.word st (receiveReturnFires true st tid)

/-- The leg's refusal is the specification's at the reply given. -/
theorem replyRecvReceiveLegRefusal?_eq (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (st : SystemState) :
    replyRecvReceiveLegRefusal? epId tid rid st =
      receiveLegRefusal? epId tid (some rid) st (receiveReturnFires true st tid) := by
  unfold replyRecvReceiveLegRefusal?
  by_cases h0 : rid.word = 0
  · rw [if_pos h0]
    obtain ⟨w⟩ := rid
    simp only at h0
    subst h0
    rfl
  · rw [if_neg h0, receiveLegRefusalCode?_eq]
    have hS : SeLe4n.ReplyId.ofLinkCode rid.word = some rid :=
      SeLe4n.ReplyId.ofLinkCode_linkCode (some rid) (by intro e; apply h0; cases e; rfl)
    rw [hS]

/-- **The reply-receive's receive leg, written**: seL4's return of the
receiver's context, then the take, at the reply leg's words (whether the pop
returned a context, its holder, the recorded server).  Out of line: it takes
words and the state and returns the state. -/
@[noinline] def replyRecvReceiveLegPerform (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (replyCode : UInt64) (executingCore : Concurrency.CoreId) (dn : Bool)
    (holder rs : SeLe4n.ThreadId) (stA : SystemState) : SystemState :=
  endpointReceiveTakePerform epId tid replyCode executingCore true dn holder rs
    (receiveReturnSchedContextFast true stA tid.word)

/-- **The reply-receive's receive leg, checks first, staged**: the leg's
refusal read on the state it is handed (`replyRecvReceiveLegRefusal?`), a
refusal reporting the nothing-received outcome on the state the receive was
handed; otherwise the leg written (`replyRecvReceiveLegPerform`).  It runs no
part of the receive's specification (`replyRecvReceiveLegC_eq`). -/
@[inline] def replyRecvReceiveLegC (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (executingCore : Concurrency.CoreId) (recordedServer : SeLe4n.ThreadId)
    (returnedSc? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) : RefusalCarrying Unit :=
  fun stA =>
    match replyRecvReceiveLegRefusal? epId tid rid stA with
    | some e =>
        .error (e, replyRecvNothingReceivedW recordedServer executingCore returnedSc?.isSome
          (replyRecvReturnedHolder returnedSc? tid) (receiveReturnSchedContextFast true stA tid.word))
    | none =>
        .ok ((), replyRecvReceiveLegPerform epId tid rid.word executingCore returnedSc?.isSome
          (replyRecvReturnedHolder returnedSc? tid) recordedServer stA)

/-- `replyRecvReceiveLegC` over the words it reads of the handed-back context:
whether one came back and the thread holding it, so a caller that knows both
builds no `Option` of the pair (`replyRecvReceiveLegC_eq_words`). -/
@[inline] def replyRecvReceiveLegW (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (executingCore : Concurrency.CoreId) (recordedServer : SeLe4n.ThreadId)
    (returned : Bool) (holder : SeLe4n.ThreadId) : RefusalCarrying Unit :=
  fun stA =>
    match replyRecvReceiveLegRefusal? epId tid rid stA with
    | some e =>
        .error (e, replyRecvNothingReceivedW recordedServer executingCore returned holder
          (receiveReturnSchedContextFast true stA tid.word))
    | none =>
        .ok ((), replyRecvReceiveLegPerform epId tid rid.word executingCore returned holder
          recordedServer stA)

theorem replyRecvReceiveLegC_eq_words (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (executingCore : Concurrency.CoreId) (recordedServer : SeLe4n.ThreadId)
    (returnedSc? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) :
    replyRecvReceiveLegC epId tid rid executingCore recordedServer returnedSc? =
      replyRecvReceiveLegW epId tid rid executingCore recordedServer returnedSc?.isSome
        (replyRecvReturnedHolder returnedSc? tid) := rfl

/-- **The compiled reply-receive leg is the specification's leg, staged**, on
any state. -/
theorem replyRecvReceiveLegC_eq (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (executingCore : Concurrency.CoreId) (recordedServer : SeLe4n.ThreadId)
    (returnedSc? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (stA : SystemState) :
    replyRecvReceiveLegC epId tid rid executingCore recordedServer returnedSc? stA =
      match replyRecvAnsweringReceiveLegR epId tid rid executingCore recordedServer returnedSc?
          stA with
      | .ok (summary, s) => .ok ((), Architecture.stageDeliveredMessage s tid summary.capInfo)
      | .error es => .error es := by
  unfold replyRecvReceiveLegC replyRecvReceiveLegPerform replyRecvAnsweringReceiveLegR
  rw [← replyRecvNothingReceived_eq_words _ _ _ _ tid, replyRecvReceiveLegRefusal?_eq]
  rw [receiveReturnSchedContextFast_eq, ← receiveLegRefusal?_returned, replyRecvReturnedHolder_eq]
  have hG := receiveLegG_refusal true returnedSc?.isSome ((returnedSc?.map Prod.snd).getD tid)
    recordedServer epId tid (some rid) executingCore (receiveReturnSchedContext true stA tid)
  generalize receiveReturnSchedContext true stA tid = X at hG ⊢
  cases hD : endpointReceiveDualWithCapsOnCore epId tid (some rid) executingCore X with
  | mk s1 r =>
  rw [hD] at hG
  cases r with
  | error e =>
    obtain rfl := endpointReceiveDualWithCapsOnCore_error_state hD
    simp only [refusalOf] at hG
    rw [← hG]
  | ok v =>
    obtain ⟨d, summary, sgi⟩ := v
    dsimp only at hG ⊢
    cases hP : replyRecvPostReceiveDonationR tid recordedServer d executingCore returnedSc? s1 with
    | error es =>
      obtain ⟨e, s'⟩ := es
      rw [replyRecvPostReceiveDonationR_handoffG_error tid recordedServer d executingCore
        returnedSc? s1 s' e hP] at hG
      simp only [refusalOf] at hG
      rw [← hG]
    | ok p =>
      obtain ⟨u, S3⟩ := p
      have hB := replyRecvPostReceiveDonationR_handoffG tid recordedServer d executingCore
        returnedSc? s1 S3 u hP
      rw [hB] at hG
      simp only [refusalOf] at hG
      rw [← hG]
      dsimp only
      congr 2
      apply endpointReceiveTakePerform_of_ok (u := ())
      unfold endpointReceiveRendezvousGR endpointReceiveDualWithCapsOnCoreCode
      by_cases h0 : rid.word = 0
      · have hN : SeLe4n.ReplyId.ofLinkCode rid.word = none := by
          simp [SeLe4n.ReplyId.ofLinkCode, h0]
        rw [hN, endpointReceiveDualWithCapsOnCore_reserved_ok
          ((SeLe4n.ReplyId.val_eq_zero_iff _).mpr h0) hD]
        dsimp only
        rw [hB]
      · have hS : SeLe4n.ReplyId.ofLinkCode rid.word = some rid :=
          SeLe4n.ReplyId.ofLinkCode_linkCode (some rid) (by
            intro e; apply h0; cases e; rfl)
        rw [hS, hD]
        dsimp only
        rw [hB]

/-- **The compiler runs the written reply-receive leg** in the staged
specification leg's place: the two are equal with no assumption. -/
@[csimp] theorem replyRecvAnsweringReceiveLegS_eq_legC :
    @replyRecvAnsweringReceiveLegS = @replyRecvReceiveLegC := by
  funext epId tid rid executingCore recordedServer returnedSc? stA
  rw [replyRecvReceiveLegC_eq]
  rfl

/-- The checked receive arm once its reply object is resolved, given as its
code: the blocking receive written in place when it may be
(`receiveBlocksFast`), the rendezvous otherwise (`endpointReceiveTakeR`).
Inlined, so its result is matched by the caller rather than built. -/
@[inline] def endpointReceiveResolvedR (ctx : LabelingContext) (epId : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (replyCode : UInt64) (executingCore : Concurrency.CoreId) :
    RefusalCarrying Unit :=
  fun st =>
    -- seL4-MCS `receiveIPC`: an active bound notification is completed, as a
    -- `Wait` on it consumes it (`notificationWaitGatedR`).
    if receiveCompletesSignal ctx st tid then
      notificationWaitGatedR ctx tid (receiverBoundNotification st tid) executingCore st
    else
    if receiveFindsNothing (Syscall.wordReceiveBlocks (callerSyscallWord st tid)) st epId then
      .ok ((), Architecture.nbRecvFailedTransfer st tid)
    else
    -- seL4-MCS `receiveIPC`'s `maybeReturnSchedContext`: where it writes, the
    -- return is written in place (`receiveReturnSchedContextFast`) and the leg
    -- runs on the state it leaves; a refusal there carries the state the arm was
    -- handed, so the return is not committed.
    if receiveReturnFires (Syscall.wordReceiveBlocks (callerSyscallWord st tid)) st tid then
      endpointReceiveReturnedLegR (Syscall.wordReceiveBlocks (callerSyscallWord st tid)) epId tid
        replyCode executingCore st
    else endpointReceiveLegC epId tid replyCode executingCore st

/-- The checked receive arm once its gate has passed and its busy reply is
cancelled (`receiveResolvedArm`): the reply object resolved at the CSpace root
`root?` read before the cancel, handed in as words and put together only where
it is resolved at, the blocking receive written in place when it
may be, the rendezvous otherwise, every refusal carrying the state it was
handed (`endpointReceiveReplyResolvedR_eq`). -/
@[inline] def endpointReceiveReplyResolvedR (ctx : LabelingContext) (tid : SeLe4n.ThreadId) (canReply : Bool)
    (replyAddr : SeLe4n.CPtr) (executingCore : Concurrency.CoreId) (epId : SeLe4n.ObjId)
    (root? : Unit → Option Capability) : RefusalCarrying Unit :=
  fun st =>
    let resolved := fun replyCode => endpointReceiveResolvedR ctx epId tid replyCode executingCore st
    resolveRecvReplyRootK st (root? ()) canReply replyAddr (fun e => .error (e, st)) resolved

theorem endpointReceiveReplyResolvedR_eq (ctx : LabelingContext) (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (epId : SeLe4n.ObjId)
    (st : SystemState) (root? : Option Capability) (canReply : Bool) (replyAddr : SeLe4n.CPtr)
    (hRid : resolveRecvReplyIdRootR st tid root? canReply replyAddr = resolveRecvReplyId gate decoded st) :
    endpointReceiveReplyResolvedR ctx tid canReply replyAddr executingCore epId (fun _ => root?) st =
      RefusalCarrying.ofKernel (receiveResolvedArm ctx decoded gate tid epId executingCore) st := by
  simp only [endpointReceiveReplyResolvedR, RefusalCarrying.ofKernel, receiveResolvedArm]
  rw [resolveRecvReplyRootK_eq st tid, hRid]
  cases hRes : resolveRecvReplyId gate decoded st with
  | error e => rfl
  | ok rid =>
  have hRid0 := resolveRecvReplyId_ne_reserved hRes
  simp only [endpointReceiveResolvedR]
  by_cases hSig : receiveCompletesSignal ctx st tid = true
  · simp only [hSig, ↓reduceIte, notificationWaitGatedR_eq, RefusalCarrying.ofKernel]
  simp only [Bool.not_eq_true] at hSig
  simp only [hSig, Bool.false_eq_true, ↓reduceIte]
  by_cases hN : receiveFindsNothing (Syscall.wordReceiveBlocks (callerSyscallWord st tid)) st
      epId = true
  · simp only [hN, ↓reduceIte]
  simp only [Bool.not_eq_true] at hN
  simp only [hN, Bool.false_eq_true, ↓reduceIte]
  by_cases hRF : receiveReturnFires (Syscall.wordReceiveBlocks (callerSyscallWord st tid)) st tid
      = true
  · simp only [hRF, ↓reduceIte, endpointReceiveReturnedLegR_eq, receiveReturnSchedContextFast_eq,
      endpointReceiveLegR_eq (hRid0 := hRid0),
      RefusalCarrying.ofKernel]
    rcases endpointReceiveDualWithCapsOnCore epId tid rid executingCore
        (receiveReturnSchedContext (Syscall.wordReceiveBlocks (callerSyscallWord st tid)) st tid)
      with ⟨st', _ | ⟨dq, summary, sgi⟩⟩
    · rfl
    · simp only
      cases applyReceiveRendezvousHandoff st' tid dq executingCore
        <;> rfl
  simp only [Bool.not_eq_true] at hRF
  simp only [hRF, Bool.false_eq_true, ↓reduceIte, receiveReturnSchedContext_of_fires_false hRF]
  rw [endpointReceiveLegC_eq]
  exact endpointReceiveLegR_eq epId tid rid executingCore st hRid0

/-- The busy holder of the reply capability in slot `cnode`/`slot`, as
`recvReplyCapK` reads the slot: present, not a reserved object's, carrying the
write right, a reply capability naming a real reply (not the reserved id `0`,
which `lookupReplyCap` refuses) (`busyReplyHolderCode`). -/
@[inline] def replySlotBusyHolderCode (st : SystemState) (tid : SeLe4n.ThreadId)
    (cap? : Option Capability) : UInt64 :=
  match cap? with
  | none => 0
  | some cap =>
    if SeLe4n.Kernel.capTargetsReservedKernelObject cap then 0
    else if !cap.hasRight .write then 0
    else
      match cap.target with
      | .replyCap rid => if rid.word = 0 then 0 else busyReplyHolderCode st tid rid
      | _ => 0

/-- A holder code the receiver may flow to, else `0`. -/
@[inline] def receiveHolderFlowCode (ctx : LabelingContext) (tid : SeLe4n.ThreadId) (h : UInt64) :
    UInt64 :=
  if h = 0 then 0
  else if securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf ⟨h⟩) then h
  else 0

/-- **The thread a receive's busy reply cancels, as its code**, read as the
compiled arm reads it: `recvBusyReplyHolderCode` on `handleRecv`'s `canReply`
and the reply capability's address, the reply slot resolved at the caller's own
CSpace root through `lookupSlotFromK` (`receiveArmHolderCode_eq`).  Out of line with the state
borrowed: a query, it builds nothing. -/
@[noinline] def receiveArmHolderCode (ctx : LabelingContext) (tid : SeLe4n.ThreadId) (canReply : Bool)
    (replyAddr : SeLe4n.CPtr) (st : @& SystemState) : UInt64 :=
  if !canReply then 0 else
  match callerCspaceRoot st tid with
  | none => 0
  | some root =>
    lookupSlotFromK root replyAddr st (fun _ _ _ _ => 0) (fun cnode slot =>
      receiveHolderFlowCode ctx tid
        (replySlotBusyHolderCode st tid (SystemState.lookupSlotCap st { cnode := cnode, slot := slot })))

theorem receiveArmHolderCode_eq (ctx : LabelingContext) (tid : SeLe4n.ThreadId) (gate : SyscallGate) (decoded : SyscallDecodeResult) (canReply : Bool)
    (replyAddr : SeLe4n.CPtr) (st : SystemState)
    (hRoot : gate.cspaceRootCap = callerCspaceRoot st tid)
    (hNames : receiveReplyAddr? decoded = if canReply then some replyAddr else none) :
    receiveArmHolderCode ctx tid canReply replyAddr st =
      recvBusyReplyHolderCode ctx tid gate decoded st := by
  unfold receiveArmHolderCode recvBusyReplyHolderCode
  rw [hNames]
  cases canReply
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, lookupReplyCap, syscallLookupCap,
      syscallResolveCap, SyscallGate.lookupSlot, hRoot]
    cases callerCspaceRoot st tid with
    | none => rfl
    | some root =>
    simp only [lookupSlotFromK_eq]
    cases lookupSlotFrom root replyAddr st with
    | error e => rfl
    | ok ref =>
      simp only [replySlotBusyHolderCode]
      cases SystemState.lookupSlotCap st ref with
      | none => rfl
      | some cap =>
        simp only
        by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
        · simp only [hIdle, ↓reduceIte] <;> rfl
        · by_cases hRight : cap.hasRight .write = true
          · simp only [hIdle, hRight, ↓reduceIte, Bool.false_eq_true, Bool.not_true]
            cases cap.target <;> try rfl
            rename_i r
            by_cases h0 : r.word = 0
            · simp only [h0, ↓reduceIte]; rfl
            · simp only [h0, ↓reduceIte]; rfl
          · simp only [hIdle, hRight, ↓reduceIte, Bool.false_eq_true, Bool.not_false] <;> rfl

/-- **The compiled busy-reply cancel of a receive** (`cancelRecvBusyReply`): the
holder `receiveArmHolderCode` names cancelled in place. -/
@[inline] def cancelReceiveArmBusyReply (ctx : LabelingContext) (tid : SeLe4n.ThreadId) (canReply : Bool)
    (replyAddr : SeLe4n.CPtr) (executingCore : Concurrency.CoreId)
    (st : SystemState) : SystemState :=
  let k := receiveArmHolderCode ctx tid canReply replyAddr st
  if k = 0 then st else cancelReplyHolder st ⟨k⟩ executingCore

/-- **The state a receive arm's refusal reports** (WS-SX SX4): its busy reply's
cancel, once its endpoint and its flow gate pass; the state it was handed
otherwise, since every refusal before the cancel writes nothing. -/
noncomputable def receiveArmReport (ctx : LabelingContext) (tid : SeLe4n.ThreadId) (canReply : Bool)
    (replyAddr : SeLe4n.CPtr) (executingCore : Concurrency.CoreId) (cap : Capability)
    (st : SystemState) : SystemState :=
  match cap.target with
  | .object epId =>
    if !endpointFlowGate ctx epId (ctx.endpointLabelOf epId) (ctx.threadLabelOf tid) then st
    else cancelReceiveArmBusyReply ctx tid canReply replyAddr executingCore st
  | _ => st

/-- The checked receive arm (`dispatchWithCapChecked`'s `.receive` case), on
`handleRecv`'s `canReply` and the reply register (`endpointReceiveCheckedArmR_eq`).
Every check that can refuse it precedes its first write: the endpoint, its flow
gate, then the busy-reply holder read before the cancel (seL4-MCS
`receiveIPC`'s `cancelIPC(replyTCB)`), which is committed in place; a refusal
after it reports the cancelled state (`receiveArmReport`). -/
@[inline] def endpointReceiveCheckedArmR (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (canReply : Bool) (replyAddr : SeLe4n.CPtr) (executingCore : Concurrency.CoreId) (cap : Capability) :
    RefusalCarrying Unit :=
  fun st =>
    match cap.target with
    | .object epId =>
      if !endpointFlowGate ctx epId (ctx.endpointLabelOf epId) (ctx.threadLabelOf tid) then
        .error (.flowDenied, st)
      else
      -- the root is read before the cancel, as words
      let root? := callerCspaceRoot st tid
      let held := rootHeldOf root?
      let node := rootNodeOf root?
      let guard := rootGuardOf root?
      let gsz := rootGuardSizeOf root?
      endpointReceiveReplyResolvedR ctx tid canReply replyAddr executingCore epId
        (fun _ => rootOfWords held node guard gsz)
        (cancelReceiveArmBusyReply ctx tid canReply replyAddr executingCore st)
    | _ => .error (.invalidCapability 0, st)

/-- **The receive arm past its endpoint and flow gate** is the specification's
`receiveResolvedArm` on the state its busy-reply cancel leaves, a refusal
reporting that state.  Stated with no syscall: the `.receive` arm and a
`.replyRecv` whose reply half an extra capability skips both run it. -/
theorem endpointReceiveCheckedArmR_eq_resolved (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (st : SystemState) (epId : SeLe4n.ObjId)
    (canReply : Bool) (replyAddr : SeLe4n.CPtr)
    (hCaller : gate.callerId = tid)
    (hRoot : gate.cspaceRootCap = callerCspaceRoot st tid)
    (hNames : receiveReplyAddr? decoded = if canReply then some replyAddr else none)
    (hTgt : cap.target = .object epId)
    (hFlow : endpointFlowGate ctx epId (ctx.endpointLabelOf epId) (ctx.threadLabelOf tid) = true) :
    endpointReceiveCheckedArmR ctx tid canReply replyAddr executingCore cap st =
      match receiveResolvedArm ctx decoded gate tid epId executingCore
          (cancelRecvBusyReply ctx tid gate decoded executingCore st) with
      | .ok r => .ok r
      | .error e => .error (e, cancelRecvBusyReply ctx tid gate decoded executingCore st) := by
  have hCancel : cancelReceiveArmBusyReply ctx tid canReply replyAddr executingCore st =
      cancelRecvBusyReply ctx tid gate decoded executingCore st := by
    unfold cancelReceiveArmBusyReply cancelRecvBusyReply
    rw [receiveArmHolderCode_eq ctx tid gate decoded canReply replyAddr st hRoot hNames]
  simp only [endpointReceiveCheckedArmR, hTgt, hFlow, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  rw [hCancel]
  have hR := endpointReceiveReplyResolvedR_eq ctx decoded tid executingCore gate epId
    (cancelRecvBusyReply ctx tid gate decoded executingCore st) _ canReply
    replyAddr ((resolveRecvReplyIdRootR_rootOfWords _ tid _ canReply replyAddr).trans
      (resolveRecvReplyIdRootR_eq _ tid _ gate decoded canReply replyAddr hCaller hRoot hNames))
  rw [hR]
  simp only [RefusalCarrying.ofKernel]
  cases receiveResolvedArm ctx decoded gate tid epId executingCore
    (cancelRecvBusyReply ctx tid gate decoded executingCore st) <;> rfl

theorem endpointReceiveCheckedArmR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (st : SystemState)
    (hRecv : decoded.syscallId = .receive)
    (canReply : Bool) (replyAddr : SeLe4n.CPtr)
    (hCaller : gate.callerId = tid)
    (hRoot : gate.cspaceRootCap = callerCspaceRoot st tid)
    (hLen : decoded.canReply = canReply)
    (hArgs : decoded.replyCPtr = replyAddr) :
    endpointReceiveCheckedArmR ctx tid canReply replyAddr executingCore cap st =
      RefusalCarrying.ofKernelReporting (receiveArmReport ctx tid canReply replyAddr executingCore cap)
        (dispatchWithCapChecked ctx decoded tid executingCore gate cap) st := by
  have hNames : receiveReplyAddr? decoded = if canReply then some replyAddr else none := by
    rw [receiveReplyAddr?_of_receive' hRecv, hLen, hArgs]
  have hCancel : cancelReceiveArmBusyReply ctx tid canReply replyAddr executingCore st =
      cancelRecvBusyReply ctx tid gate decoded executingCore st := by
    unfold cancelReceiveArmBusyReply cancelRecvBusyReply
    rw [receiveArmHolderCode_eq ctx tid gate decoded canReply replyAddr st hRoot hNames]
  cases hTgt : cap.target with
  | object epId =>
    by_cases hFlow : endpointFlowGate ctx epId (ctx.endpointLabelOf epId)
        (ctx.threadLabelOf tid) = true
    · rw [endpointReceiveCheckedArmR_eq_resolved ctx decoded tid executingCore gate cap st epId
        canReply replyAddr hCaller hRoot hNames hTgt hFlow]
      simp only [RefusalCarrying.ofKernelReporting, receiveArmReport, dispatchWithCapChecked,
        dispatchCapabilityOnly, hRecv, hTgt, hFlow, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hCancel]
      cases receiveResolvedArm ctx decoded gate tid epId executingCore
        (cancelRecvBusyReply ctx tid gate decoded executingCore st) <;> rfl
    · simp only [endpointReceiveCheckedArmR, RefusalCarrying.ofKernelReporting, receiveArmReport,
        dispatchWithCapChecked, dispatchCapabilityOnly, hRecv, hTgt, hFlow, Bool.not_false,
        ↓reduceIte]
  | _ =>
    simp only [endpointReceiveCheckedArmR, RefusalCarrying.ofKernelReporting, receiveArmReport,
      dispatchWithCapChecked, dispatchCapabilityOnly, hRecv, hTgt]

/-- The sender whose content a receive takes, read from the pre-state before
the arm: the head of the send queue of the endpoint its capability names
(`receiverTaintEdges`), as its code (`SeLe4n.ThreadId.optCode`). -/
@[inline] def receiveTaintSourceCode (st : SystemState) (cap : Capability) : UInt64 :=
  match cap.target with
  | .object epId =>
      match st.getEndpoint? epId with
      | some ep => ep.sendHeadCode
      | none => 0
  | _ => 0

/-- The bound notification whose words a receive through `cap` takes, as its
code: `boundSignalTaintCode` when the capability names an object, whose plan
lists the edge (`receiverTaintEdges`), `0` otherwise. -/
@[inline] def receiveTaintSignalCode (st : SystemState) (tid : SeLe4n.ThreadId)
    (cap : Capability) : UInt64 :=
  match cap.target with
  | .object _ => boundSignalTaintCode st tid
  | _ => 0

theorem receiveTaintStep_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (hRecv : decoded.syscallId = .receive)
    (preEpoch : Nat) (preLength : Nat) (wN wS : Capability → TaintWords)
    (hN : ∀ cap, (wN cap).decode =
      st.declassificationTaint (notifObjOfCode (receiveTaintSignalCode st tid cap)))
    (hS : ∀ cap, (wS cap).decode =
      st.declassificationTaint (threadObjOfCode (receiveTaintSourceCode st cap)))
    (post : SystemState) :
    applySyscallTaintAfter (syscallTaintPlan st tid decoded) preEpoch preLength
        st.declassificationTaint post =
      (match syscallOperandCap? st tid decoded.capAddr with
        | some cap => receiveTaintStep (receiveTaintSignalCode st tid cap)
            (receiveTaintSourceCode st cap) tid (wN cap) (wS cap) post
        | none => post) := by
  simp only [syscallTaintPlan, contentFlowClass, hRecv, contentFlowEdges, replyRecvOperandFreeEdges, reduceCtorEq, ↓reduceIte, contentFlowClears,
    contentFlowBypassed]
  rcases syscallOperandCap? st tid decoded.capAddr with _ | cap
  · simp [applySyscallTaintAfter, syscallRecordsDeclassification,
      applyOrigination, applyTaintStep]
  · have h := hS cap
    have hN := hN cap
    cases hTgt : cap.target with
    | object epId =>
      simp only [receiveTaintSourceCode, receiveTaintSignalCode, receiverTaintEdges,
        boundSignalTaintEdges, hTgt] at h hN ⊢
      revert h hN
      generalize boundSignalTaintCode st tid = sc
      cases st.getEndpoint? epId with
      | none =>
        by_cases hs : sc = 0 <;> intro _ hn <;>
          simp only [notifObjOfCode] at hn <;>
          simp [receiveTaintStep, applySyscallTaintAfter, syscallRecordsDeclassification,
            applyOrigination, applyTaintStep, hs,
            joinTaintAt_toWords_of_decode _ _ hn]
      | some ep =>
        simp only [Option.bind_some, ← Endpoint.ofLinkCode_sendHeadCode]
        generalize ep.sendHeadCode = hc
        by_cases hs : sc = 0 <;> by_cases hh : hc = 0 <;> intro h hn <;>
          simp only [threadObjOfCode, notifObjOfCode] at h hn <;>
          simp [receiveTaintStep, SeLe4n.ThreadId.ofLinkCode, applySyscallTaintAfter,
            syscallRecordsDeclassification, applyOrigination, hs, hh,
            applyTaintStep, joinTaintAt_toWords_of_decode _ _ h,
            joinTaintAt_toWords_of_decode _ _ hn]
    | _ =>
      simp [hTgt, receiveTaintSourceCode, receiveTaintSignalCode, receiveTaintStep, applySyscallTaintAfter,
        syscallRecordsDeclassification, applyOrigination, applyTaintStep]

/-- The receive's slot check, gate, arm and taint step on the capability its
operand resolved to, every refusal carrying the state it was handed
(`receiveOperandArmThenTaintR_eq`). -/
@[inline] def receiveOperandArmThenTaintR (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (canReply : Bool) (replyAddr : SeLe4n.CPtr) (executingCore : Concurrency.CoreId) (requiredRight : Option AccessRight)
    (operand : Option Capability) : RefusalCarrying Unit :=
  fun st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
        if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
        else if !syscallTargetAccepted .receive st cap then .error (.invalidCapability 0, st)
        else if cap.admitsRight requiredRight then
          let signalCode := receiveTaintSignalCode st tid cap
          let sourceCode := receiveTaintSourceCode st cap
          withTaintWordsAt st (notifObjOfCode signalCode) fun n0 n1 n2 n3 n4 n5 n6 n7 nc ns =>
          withTaintWordsAt st (threadObjOfCode sourceCode) fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
          match endpointReceiveCheckedArmR ctx tid canReply replyAddr executingCore cap st with
          | .error refusal => .error refusal
          | .ok ((), stPost) => .ok ((), receiveTaintStep signalCode sourceCode tid
              ⟨n0, n1, n2, n3, n4, n5, n6, n7, nc, ns⟩ ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ stPost)
        else .error (syscallMissingRightError .receive, st)

/-- **The state a refusal of `receiveOperandArmThenTaintR` reports**: its arm's
(`receiveArmReport`) once the operand's slot check and rights pass; the state
it was handed otherwise, since every refusal before the arm writes nothing. -/
noncomputable def receiveOperandReport (ctx : LabelingContext) (tid : SeLe4n.ThreadId) (canReply : Bool)
    (replyAddr : SeLe4n.CPtr) (executingCore : Concurrency.CoreId) (requiredRight : Option AccessRight)
    (operand : Option Capability) (st : SystemState) : SystemState :=
  match operand with
  | none => st
  | some cap =>
    if SeLe4n.Kernel.capTargetsReservedKernelObject cap then st
    else if !syscallTargetAccepted .receive st cap then st
    else if cap.admitsRight requiredRight then
      receiveArmReport ctx tid canReply replyAddr executingCore cap st
    else st

theorem receiveOperandArmThenTaintR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate)
    (preEpoch : Nat) (preLength : Nat)
    (st : SystemState) (ref : CSpaceAddr)
    (hRecv : decoded.syscallId = .receive) (canReply : Bool) (replyAddr : SeLe4n.CPtr)
    (hCaller : gate.callerId = tid)
    (hRoot : gate.cspaceRootCap = callerCspaceRoot st tid)
    (hLen : decoded.canReply = canReply)
    (hArgs : decoded.replyCPtr = replyAddr)
    (hRef : gate.lookupSlot st = .ok ref)
    (hOperand : syscallOperandCap? st tid decoded.capAddr = SystemState.lookupSlotCap st ref) :
    receiveOperandArmThenTaintR ctx tid canReply replyAddr executingCore gate.requiredRight
        (SystemState.lookupSlotCap st ref) st =
      RefusalCarrying.ofKernelReporting
        (receiveOperandReport ctx tid canReply replyAddr executingCore gate.requiredRight
          (SystemState.lookupSlotCap st ref))
        (dispatchCheckedArmThenTaint ctx decoded tid executingCore gate none
        (syscallTaintPlan st tid decoded) preEpoch preLength st.declassificationTaint) st := by
  simp only [dispatchCheckedArmThenTaint_of_ne (decoded := decoded) (by rw [hRecv]; decide), RefusalCarrying.ofKernelReporting,
    hRecv, syscallInvokeTyped, syscallResolveCap, hRef]
  simp only [receiveTaintStep_eq st tid decoded hRecv
    (wN := fun cap => st.taintWordsAt (notifObjOfCode (receiveTaintSignalCode st tid cap)))
    (wS := fun cap => st.taintWordsAt (threadObjOfCode (receiveTaintSourceCode st cap)))
    (hN := fun _ => decode_taintWordsAt st _)
    (hS := fun _ => decode_taintWordsAt st _), hOperand]
  generalize SystemState.lookupSlotCap st ref = operand
  rcases operand with _ | cap
  · rfl
  · simp only [receiveOperandArmThenTaintR, receiveOperandReport]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    · by_cases hType : syscallTargetAccepted .receive st cap = false
      · simp only [hIdle, hType, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      replace hType : syscallTargetAccepted .receive st cap = true := by simpa using hType
      by_cases hRight : cap.admitsRight gate.requiredRight = true
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true, withTaintWordsAt_eq,
          TaintWords.mk_fields]
        rw [endpointReceiveCheckedArmR_eq ctx decoded tid executingCore gate cap st hRecv canReply replyAddr
          hCaller hRoot hLen hArgs]
        simp only [RefusalCarrying.ofKernelReporting]
        rcases dispatchWithCapChecked ctx decoded tid executingCore gate cap st with
          _ | ⟨⟨⟩, stPost⟩ <;> rfl
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]

/-- The receive's dispatch, on `handleRecv`'s `canReply` and the reply register
the entry read: `dispatchOperandCheckedR` with the receive's arm
(`dispatchReceiveCheckedR_eq`).

A specification: the compiled entry runs the arm out of line
(`syscallEntryRoutedK`), so no code is generated for it. -/
noncomputable def dispatchReceiveCheckedR (ctx : LabelingContext) (capAddr : SeLe4n.CPtr)
    (canReply : Bool) (replyAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (xc : Nat) :
    RefusalCarrying Unit :=
  dispatchOperandCheckedR capAddr tid executingCore xc
    (receiveOperandArmThenTaintR ctx tid canReply replyAddr executingCore (syscallRequiredRight .receive))

theorem dispatchReceiveCheckedR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (canReply : Bool) (replyAddr : SeLe4n.CPtr)
    (hRecv : decoded.syscallId = .receive)
    (hLen : decoded.canReply = canReply)
    (hArgs : decoded.replyCPtr = replyAddr) :
    dispatchReceiveCheckedR ctx decoded.capAddr canReply replyAddr tid executingCore (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) =
      RefusalCarrying.ofKernelReporting
        (operandReport decoded.capAddr tid executingCore
          (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps)
          (receiveOperandReport ctx tid canReply replyAddr executingCore (syscallRequiredRight .receive)))
        (dispatchSyscallChecked ctx decoded tid executingCore) := by
  funext st
  apply dispatchOperandCheckedR_eq_reporting_at ctx decoded tid executingCore _ _
    (by rw [hRecv]; decide) st
    (hOrder := fun _ _ => Or.inl (by rw [hRecv]; decide))
  intro tcb ref hTcb hRef
  have hArm := receiveOperandArmThenTaintR_eq ctx decoded tid executingCore
    { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
    st.declassificationAuditEpoch st.declassificationAudit.length
    st ref hRecv canReply replyAddr rfl (by simp only [callerCspaceRoot, hTcb]) hLen hArgs hRef
    (syscallOperandCap?_of_resolved st tid _ tcb ref hTcb hRef)
  simp only [hRecv] at hArm ⊢
  exact hArm

end SeLe4n.Kernel
