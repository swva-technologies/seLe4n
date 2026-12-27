-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.CapTransferInPlace
import SeLe4n.Kernel.IPC.CrossCore.InertCapTransferInPlace
import SeLe4n.Kernel.RefusalCarryingDispatch

/-!
# A capability-carrying rendezvous, delivered in place

A send, call or take that transfers capabilities writes its rendezvous in
place, runs the transfer in place (`capTransferK`) on the state the rendezvous
left, and writes the delivered frame with the transfer's report.  The
specification runs the transfer after the rendezvous too, on the state holding
the message; the transfer commutes with the message write
(`receiveTransferCaps_mapTcbInPlace`), and the rendezvous reads every buffer and
CNode the transfer reads where the syscall found it (`ipcBufferReadsAgree`), so
the request and the receiver's side the transfer reads in place are the ones
the specification reads before the rendezvous.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture.IpcBufferRead

/-! ### The transfer's reads, where the rendezvous left them -/

namespace ipcBufferReadsAgree

variable {X st : SystemState} (h : ipcBufferReadsAgree X st)
include h

theorem bufferWordPAddrOf? (cell : Option Capability) (buf : SeLe4n.VAddr) (idx : Nat)
    (w : Bool) : bufferWordPAddrOf? X cell buf idx w = bufferWordPAddrOf? st cell buf idx w := by
  unfold SeLe4n.Kernel.bufferWordPAddrOf? Architecture.IpcBufferRead.ipcBufferWordPAddrIn?
  rw [Architecture.IpcBufferRead.bufferFrameBase?_congr h.getFrame?]

theorem senderExtraCapAddr? (tcb : TCB) (i : Nat) :
    senderExtraCapAddr? X tcb i = senderExtraCapAddr? st tcb i := by
  unfold SeLe4n.Kernel.senderExtraCapAddr?
  rw [bufferWordPAddrOf?_eq, bufferWordPAddrOf?_eq, h.bufferWordPAddrOf?, h.2]

theorem senderExtraCapAddrs (tcb : TCB) (c : Nat) :
    senderExtraCapAddrs X tcb c = senderExtraCapAddrs st tcb c := by
  unfold SeLe4n.Kernel.senderExtraCapAddrs
  have : SeLe4n.Kernel.senderExtraCapAddr? X tcb = SeLe4n.Kernel.senderExtraCapAddr? st tcb :=
    funext fun i => h.senderExtraCapAddr? tcb i
  rw [this]

theorem frameCapRequestOf (tcb : TCB) (c : Nat) :
    frameCapRequestOf X tcb c = frameCapRequestOf st tcb c := by
  unfold SeLe4n.Kernel.frameCapRequestOf
  rw [h.senderExtraCapAddrs]

theorem receiverHasBuffer (tcb : TCB) :
    receiverHasBuffer X tcb = receiverHasBuffer st tcb := by
  unfold SeLe4n.Kernel.receiverHasBuffer
  rw [bufferWordPAddrOf?_eq, bufferWordPAddrOf?_eq, h.bufferWordPAddrOf?]

theorem receiverBufferWord? (tcb : TCB) (idx : Nat) :
    receiverBufferWord? X tcb idx = receiverBufferWord? st tcb idx := by
  unfold SeLe4n.Kernel.receiverBufferWord?
  rw [bufferWordPAddrOf?_eq, bufferWordPAddrOf?_eq, h.bufferWordPAddrOf?, h.2]

theorem receivePathSlot? (tcb : TCB) (c i d : UInt64) :
    receivePathSlot? X tcb c i d = receivePathSlot? st tcb c i d := by
  have hC : ∀ id, X.getCNode? id = st.getCNode? id := h.getCNode?
  unfold SeLe4n.Kernel.receivePathSlot?
  simp only [lookupSlot_congr_getCNode? X st hC, lookupSlotCap_congr_getCNode? X st hC,
    lookupSlotForCNodeOp_congr_getCNode? X st hC]

theorem receiveSlot? (tcb : TCB) : receiveSlot? X tcb = receiveSlot? st tcb := by
  unfold SeLe4n.Kernel.receiveSlot?
  simp only [h.receiverBufferWord?, h.receivePathSlot?]

theorem capTargetOf (tcb : TCB) : capTargetOf X tcb = capTargetOf st tcb := by
  unfold SeLe4n.Kernel.capTargetOf
  rw [h.receiverHasBuffer, h.receiveSlot?]

end ipcBufferReadsAgree

/-! ### The frame with the transfer's report -/

/-- The message-info word a frame of a register-routed message carries, with
the transfer's report `capInfo` (`returnMessageInfo`).  Out of line, as
`regMessageInfoWord`. -/
noncomputable def regMessageInfoWordCaps (layout : SeLe4n.SyscallRegisterLayout)
    (len capInfo : Nat) : UInt64 :=
  (({ length := min (min (Architecture.regMessageLength layout len) 4) maxMessageRegisters
      extraCaps := capInfo % 4
      label := min 0 (Architecture.errorLabelBase - 1)
      capsUnwrapped := capInfo / 4 % 8 } : MessageInfo).encode).toUInt64

/-- `regMessageInfoWordCaps` as compiled, on words (`regMessageInfoWordCaps_eq_word`):
the length's bounds are comparisons and the report enters as its word. -/
@[noinline] def regMessageInfoWordCapsW (layout : SeLe4n.SyscallRegisterLayout)
    (len capInfo : Nat) : UInt64 :=
  Architecture.deliveredInfoWord
    (UInt64.ofNat (min (min (Architecture.regMessageLength layout len) 4) maxMessageRegisters))
    (UInt64.ofNat capInfo)

@[csimp] theorem regMessageInfoWordCaps_eq_word :
    @regMessageInfoWordCaps = @regMessageInfoWordCapsW := by
  funext layout len capInfo
  exact Architecture.deliveredInfoWord_eq _ _
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _))
      (by decide))

/-- `regMessageFrameW` with the transfer's report in its message-info word. -/
@[inline] def regMessageFrameCapsW (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) (capInfo : Nat) :
    Architecture.SyscallReturnFrame :=
  { x0 := Architecture.badgeWordIf badgeWord badged
    x1 := regMessageInfoWordCaps layout len capInfo
    x2 := Architecture.regMessageWord layout rf len 0
    x3 := Architecture.regMessageWord layout rf len 1
    x4 := Architecture.regMessageWord layout rf len 2
    x5 := Architecture.regMessageWord layout rf len 3 }

theorem returnFrameOfMessage_regMessageBody_caps (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (capInfo : Nat) :
    Architecture.returnFrameOfMessage
        { registers := Architecture.regMessageBody layout rf len,
          badge := SeLe4n.Badge.opt badgeWord badged } capInfo 0 =
      regMessageFrameCapsW layout rf len badgeWord badged capInfo := by
  simp only [Architecture.returnFrameOfMessage, Architecture.returnMessageInfo,
    regMessageFrameCapsW, regMessageInfoWordCaps, Architecture.regMessageBody_size,
    Architecture.regMessageBody_word, Nat.add_zero]
  rw [← Architecture.badgeWordOrZero_opt]
  rfl

/-- **Staging a held message with a report is writing its frame**
(`stageDeliveredMessage_holdMessage` with the transfer's report). -/
theorem stageDeliveredMessage_holdMessage_caps (X : SystemState) (r : SeLe4n.ThreadId)
    (msg : IpcMessage) (capInfo : Nat)
    (hSz : msg.registers.size ≤ 4) :
    Architecture.stageDeliveredMessage (X.mapTcbInPlace r (holdMessage msg)) r capInfo =
      writeDeliveredFrameIfReady X r (Architecture.returnFrameOfMessage msg capInfo 0)
        (fun _ => X.mapTcbInPlace r (holdMessage msg)) := by
  unfold Architecture.stageDeliveredMessage writeDeliveredFrameIfReady
  rw [SystemState.getTcb?_mapTcbInPlace, ite_eq_left rfl]
  cases hT : X.getTcb? r with
  | none => exact mapTcbInPlace_eq_self_of_getTcb?_none X r _ hT
  | some t =>
    simp only [Option.map_some, TCB.withMessageSlots_ipcState, TCB.withMessageSlots_pendingMessage]
    by_cases hR : t.ipcState = ThreadIpcState.ready
    · simp only [hR, ↓reduceIte]
      rw [messageOverflowWrites_of_size_le _ _ _ hSz, Architecture.recordPhysicalWrites_nil]
      unfold Architecture.writeDeliveredFrameToTcb
      rw [SystemState.updateTcb_eq_mapTcbInPlace (X.mapTcbInPlace r (holdMessage msg)) _ _,
        SystemState.mapTcbInPlace_mapTcbInPlace]
      rfl
    · simp only [hR, ↓reduceIte]

/-! ### The send -/

/-- **A delivery's last write, with the transfer's report**: the frame, its
message-info word carrying the report, written into the ready receiver's saved
registers; the message held where the receiver is, unexpectedly, not ready.
The report comes first, so it is read before the state is handed over. -/
@[noinline] def deliverCapsFrame (capInfo : Nat) (Y : SystemState) (r : SeLe4n.ThreadId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) : SystemState :=
  writeDeliveredFrameIfReady Y r (regMessageFrameCapsW layout rf len badgeWord badged capInfo)
    (fun _ => holdDeliveredBody Y r layout rf len badgeWord badged)

/-- **`deliverCapsFrame` from words**: its four message words read before the
call, so a caller whose register file a write before the delivery changes holds
no reference to it across that write.  A receiver that is not ready is left as
it is: the delivery is only called on one made ready
(`deliverCapsFrameWords_eq`). -/
@[noinline] def deliverCapsFrameWords (capInfo : Nat) (Y : SystemState) (r : SeLe4n.ThreadId)
    (layout : SeLe4n.SyscallRegisterLayout) (len : Nat) (badgeWord : SeLe4n.Badge)
    (badged : Bool) (w0 w1 w2 w3 : UInt64) : SystemState :=
  match Y.getTcb? r with
  | some t =>
    if t.ipcState = .ready then
      Y.mapTcbInPlace r (withFrameWords (Architecture.badgeWordIf badgeWord badged)
        (regMessageInfoWordCaps layout len capInfo) w0 w1 w2 w3)
    else Y
  | none => Y

theorem deliverCapsFrameWords_eq (capInfo : Nat) (Y : SystemState) (r : SeLe4n.ThreadId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (t : TCB)
    (hT : Y.getTcb? r = some t) (hR : t.ipcState = .ready) :
    deliverCapsFrameWords capInfo Y r layout len badgeWord badged
        (Architecture.regMessageWord layout rf len 0) (Architecture.regMessageWord layout rf len 1)
        (Architecture.regMessageWord layout rf len 2) (Architecture.regMessageWord layout rf len 3) =
      deliverCapsFrame capInfo Y r layout rf len badgeWord badged := by
  unfold deliverCapsFrameWords deliverCapsFrame writeDeliveredFrameIfReady
  rw [hT]
  simp only [hR, ↓reduceIte]
  rfl

/-- **The send rendezvous that transfers capabilities, delivered**: the
receiver woken without the message, the transfer in place, then the frame
with the transfer's report.  The sender and the receiver enter as the words
the transfer reads of them (`capTransferK`), read before the rendezvous. -/
@[noinline] def performSendCapsDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (r : SeLe4n.ThreadId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (svf : SeLe4n.ObjId) (svr : AccessRightSet) (sb : SeLe4n.VAddr)
    (srn : SeLe4n.ObjId) (srg : UInt64) (srz : UInt8) (count : Nat)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8) : SystemState :=
  let X := (wakeThread (storeSendRendezvousReady st endpointId r) r core).1
  capTransferK X endpointId svf svr sb srn srg srz count rvf rvr rb rrn rrg rrz
    fun free dcn dsl n a0 b0 a1 b1 a2 b2 =>
    deliverCapsFrame (capStepsReport endpointId true a0 b0 a1 b1 a2 b2 dcn dsl X n free)
      (capStepsApply endpointId true rvf rvr rb a0 b0 a1 b1 a2 b2 dcn dsl 0 n free X)
      r layout rf len badgeWord badged

/-- **The staged send rendezvous that transfers capabilities is the delivered
one**, for a message of at most four words read in the sender's registers: the
specification's transfer after the rendezvous, then the woken receiver's stage
with the transfer's report. -/
theorem sendRendezvousCaps_eq_delivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (r : SeLe4n.ThreadId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId) (stcb rt : TCB) (count : Nat)
    (hSz : Architecture.regMessageLength layout len ≤ 4) :
    (match receiveTransferCaps (frameCapRequestOf st stcb count) (some endpointId)
        (capTargetOf st rt)
        (wakeThread (storeSendRendezvous st endpointId r
          { registers := Architecture.regMessageBody layout rf len,
            badge := SeLe4n.Badge.opt badgeWord badged }) r core).1 with
      | .ok (s, st'') =>
        Architecture.stageWokenDelivery (clearWokenReceiverStashPure (some r) st'') (some r)
          s.capInfo
      | .error _ => st) =
      performSendCapsDelivered st endpointId r layout rf len badgeWord badged
        core stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
          stcb.rootNode stcb.rootGuard stcb.rootGuardSize count
          rt.bufferFrame rt.bufferRights rt.ipcBuffer
        rt.rootNode rt.rootGuard rt.rootGuardSize := by
  have hA := ipcBufferReadsAgree_sendWoken st endpointId r core
  unfold performSendCapsDelivered
  have hK := capTransferK_eq
    (wakeThread (storeSendRendezvousReady st endpointId r) r core).1
    endpointId stcb count rt
    (fun i Y => deliverCapsFrame i Y r layout rf len badgeWord badged)
  dsimp -failIfUnchanged only at hK
  rw [hK, hA.frameCapRequestOf, hA.capTargetOf]
  unfold storeSendRendezvousReady
  rw [storeSendRendezvous_eq_with, receiveCompleteTcb_eq_slots, receiveReadyTcb_eq_slots,
    storeSendRendezvousWith_comp _ _ _ _ _, storeSendRendezvousWith_comp _ _ _ _ _]
  simp only [receiveCompleteSlots, clearMessageSlots]
  rw [wakeThread_msg _ _ _ _ _ _ _, wakeThread_msg _ _ _ _ _ _ _]
  dsimp only
  generalize (wakeThread (storeSendRendezvousWith st endpointId r ipcReadyTcb) r core).1 = Y0
  rw [receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) r _ _ _ Y0,
    receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) r _ _ _ Y0]
  obtain ⟨s, Y1, hT⟩ := receiveTransferCaps_ok (frameCapRequestOf st stcb count) (some endpointId)
    (capTargetOf st rt) Y0
  rw [hT]
  simp only [mapStepState]
  have hD : ∀ M : IpcMessage,
      TCB.withMessageSlots id (fun _ => some M) (fun _ : UInt64 => 0) =
        holdMessage M ∘ TCB.withMessageSlots id (fun _ => none) (fun _ => 0) := fun _ => rfl
  rw [clearWokenReceiverStashPure_mapTcbInPlace _ _ _ (fun _ => rfl),
    hD, ← SystemState.mapTcbInPlace_mapTcbInPlace,
    Architecture.stageWokenDelivery_some,
    stageDeliveredMessage_holdMessage_caps _ _ _ _
      (by rw [Architecture.regMessageBody_size]; exact hSz),
    returnFrameOfMessage_regMessageBody_caps]
  rfl

/-! ### The request a routed frame makes -/

/-- The extra-capability count a register-routed frame names: bits 7–8 of its
message-info word (`decodeMsgInfoWord`). -/
@[inline] def routedExtraCaps (rf : SeLe4n.RegisterFile) : Nat :=
  ((SeLe4n.readRegWord rf SeLe4n.arm64DefaultLayout.msgInfoReg >>> 7) &&& 3).toNat

/-- The count read through a byte: two bits never leave the scalar range, and
the byte's `toNat` cannot build a big number where the word's could. -/
@[inline] def routedExtraCapsImpl (rf : SeLe4n.RegisterFile) : Nat :=
  ((SeLe4n.readRegWord rf SeLe4n.arm64DefaultLayout.msgInfoReg >>> 7) &&& 3).toUInt8.toNat

@[csimp] theorem routedExtraCaps_eq_impl : @routedExtraCaps = @routedExtraCapsImpl := by
  funext rf
  unfold routedExtraCaps routedExtraCapsImpl
  rw [UInt64.toNat_toUInt8]
  have : ((SeLe4n.readRegWord rf SeLe4n.arm64DefaultLayout.msgInfoReg >>> 7) &&& 3).toNat < 4 := by
    rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  omega

theorem routedExtraCaps_eq {rf : SeLe4n.RegisterFile} {sid : SyscallId} {capAddr : SeLe4n.CPtr}
    {mi : MessageInfo}
    (hR : Architecture.RegisterDecode.registerRoutedSyscall
      (Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 =
      .transferring sid capAddr mi) :
    routedExtraCaps rf = mi.extraCaps := by
  unfold Architecture.RegisterDecode.registerRoutedSyscall at hR
  split at hR
  · unfold Architecture.RegisterDecode.registerRoutedSyscallOf at hR
    dsimp only at hR
    cases hD : Architecture.RegisterDecode.decodeMsgInfoWord
        (SeLe4n.readRegWord rf SeLe4n.arm64DefaultLayout.msgInfoReg) with
    | error e => rw [hD] at hR; cases hR
    | ok m =>
      rw [hD] at hR
      have hm : m = mi := by
        simp only [Architecture.RegisterDecode.routedShortTail_eq,
          Architecture.RegisterDecode.routedLongTail_eq] at hR
        by_cases hLen : m.length ≤ SeLe4n.arm64DefaultLayout.msgRegs.size ∨
            Architecture.RegisterDecode.syscallNumberReadsOverflow
              (Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout rf) = false <;>
          first | rw [ite_eq_left hLen] at hR | rw [ite_eq_right hLen] at hR
        repeat' split at hR
        all_goals first
          | (cases hR; rfl)
          | (cases hR; done)
          | (rcases Architecture.RegisterDecode.unroutedSyscall_eq hR with h | ⟨h, -⟩ <;> cases h)
          | skip
        all_goals done
      subst hm
      unfold Architecture.RegisterDecode.decodeMsgInfoWord at hD
      cases hD; rfl
  · cases hR

theorem routedLength_eq {rf : SeLe4n.RegisterFile} {sid : SyscallId} {capAddr : SeLe4n.CPtr}
    {mi : MessageInfo}
    (hR : Architecture.RegisterDecode.registerRoutedSyscall
      (Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 =
      .transferring sid capAddr mi) :
    routedLength rf = mi.length := by
  unfold Architecture.RegisterDecode.registerRoutedSyscall at hR
  split at hR
  · unfold Architecture.RegisterDecode.registerRoutedSyscallOf at hR
    dsimp only at hR
    cases hD : Architecture.RegisterDecode.decodeMsgInfoWord
        (SeLe4n.readRegWord rf SeLe4n.arm64DefaultLayout.msgInfoReg) with
    | error e => rw [hD] at hR; cases hR
    | ok m =>
      rw [hD] at hR
      have hm : m = mi := by
        simp only [Architecture.RegisterDecode.routedShortTail_eq,
          Architecture.RegisterDecode.routedLongTail_eq] at hR
        by_cases hLen : m.length ≤ SeLe4n.arm64DefaultLayout.msgRegs.size ∨
            Architecture.RegisterDecode.syscallNumberReadsOverflow
              (Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout rf) = false <;>
          first | rw [ite_eq_left hLen] at hR | rw [ite_eq_right hLen] at hR
        repeat' split at hR
        all_goals first
          | (cases hR; rfl)
          | (cases hR; done)
          | (rcases Architecture.RegisterDecode.unroutedSyscall_eq hR with h | ⟨h, -⟩ <;> cases h)
          | skip
        all_goals done
      subst hm
      exact routedLength_of_decodeWord hD
  · cases hR

/-- The length a long frame's routed decode carries is `routedLength`. -/
theorem routedLength_eq_long {rf : SeLe4n.RegisterFile} {capAddr : SeLe4n.CPtr}
    {mi : MessageInfo}
    (hR : Architecture.RegisterDecode.registerRoutedSyscall
      (Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .sendLong capAddr mi ∨
      Architecture.RegisterDecode.registerRoutedSyscall
      (Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 = .callLong capAddr mi) :
    routedLength rf = mi.length := by
  rcases hR with hR | hR
  all_goals
    unfold Architecture.RegisterDecode.registerRoutedSyscall at hR
    split at hR
    · unfold Architecture.RegisterDecode.registerRoutedSyscallOf at hR
      dsimp only at hR
      cases hD : Architecture.RegisterDecode.decodeMsgInfoWord
          (SeLe4n.readRegWord rf SeLe4n.arm64DefaultLayout.msgInfoReg) with
      | error e => rw [hD] at hR; cases hR
      | ok m =>
        rw [hD] at hR
        have hm : m = mi := by
          simp only [Architecture.RegisterDecode.routedShortTail_eq,
            Architecture.RegisterDecode.routedLongTail_eq] at hR
          by_cases hLen : m.length ≤ SeLe4n.arm64DefaultLayout.msgRegs.size ∨
              Architecture.RegisterDecode.syscallNumberReadsOverflow
                (Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout rf) = false <;>
            first | rw [ite_eq_left hLen] at hR | rw [ite_eq_right hLen] at hR
          repeat' split at hR
          all_goals first
            | (cases hR; rfl)
            | (cases hR; done)
            | (rcases Architecture.RegisterDecode.unroutedSyscall_eq hR with h | ⟨h, -⟩ <;> cases h)
            | skip
          all_goals done
        subst hm
        exact routedLength_of_decodeWord hD
    · cases hR

theorem frameCapRequestOf_zero (st : SystemState) (tcb : TCB) : frameCapRequestOf st tcb 0 = none := by
  unfold frameCapRequestOf
  rw [senderExtraCapAddrs_zero]
  rfl

/-- **The request a routed short frame makes**: what the sender's frame asks
to transfer (`senderFrameCapRequest`) is the request for the count its
message-info word names, under its capability's grant right. -/
theorem senderFrameCapRequest_routed (st : SystemState) (tid : SeLe4n.ThreadId) (stcb : TCB)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) (sid : SyscallId)
    (g : Bool) (hRf : stcb.registerContext = rf)
    (hR : Architecture.RegisterDecode.registerRoutedSyscall
      (Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 =
      .transferring sid capAddr mi)
    (hLen : mi.length ≤ 4) :
    senderFrameCapRequest st tid stcb g =
      frameCapRequestOf st stcb (if g then routedExtraCaps rf else 0) := by
  unfold senderFrameCapRequest
  cases g
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, frameCapRequestOf_zero]
  · obtain ⟨-, -, -, hShort, -⟩ :=
      Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedTransferring st tid _ _ 32
        sid capAddr mi hR
    have hDec := hShort hLen
    rw [← hRf] at hDec
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, blockedSenderDecode, hDec,
      routedExtraCaps_eq hR]
    rfl

theorem sendCapRequest_routed (st : SystemState) (epId : SeLe4n.ObjId) (tid r : SeLe4n.ThreadId)
    (stcb : TCB) (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (sid : SyscallId) (b : Option SeLe4n.Badge) (g gr : Bool)
    (hRecv : (st.getEndpoint? epId).bind (·.recvHead) = some r)
    (hS : st.getTcb? tid = some stcb) (hRf : stcb.registerContext = rf)
    (hR : Architecture.RegisterDecode.registerRoutedSyscall
      (Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout rf)
      SeLe4n.arm64DefaultLayout rf 32 =
      .transferring sid capAddr mi)
    (hLen : mi.length ≤ 4) :
    sendCapRequest st epId tid (.frame b g gr) =
      frameCapRequestOf st stcb (if g then routedExtraCaps rf else 0) := by
  unfold sendCapRequest
  rw [hRecv]
  simp only [hS]
  exact senderFrameCapRequest_routed st tid stcb rf capAddr mi sid g hRf hR hLen

theorem receiverCapTarget?_eq_capTargetOf {st : SystemState} {r : SeLe4n.ThreadId} {rt : TCB}
    (hT : st.getTcb? r = some rt) : receiverCapTarget? st r = capTargetOf st rt := by
  unfold receiverCapTarget? capTargetOf
  rw [hT]

end SeLe4n.Kernel
