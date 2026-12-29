-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.LongCallInPlace
import SeLe4n.Kernel.IPC.CrossCore.FaultReceiveInPlace

/-!
# A receive that takes a blocked sender or caller of more than four words

A send or call of more than four words that finds no receiver blocks with its
words where its frame holds them: the first four in its saved registers, the
rest in its IPC buffer.  seL4's receive that takes it copies them then
(`copyMRs`), and so does the specification's (`blockedSenderMessage`, the
frame decoded at the rendezvous).  When every write of the take stays in its
slot, the receive here writes the inline words into the receiver's saved
registers and copies the overflow words from the sender's IPC buffer into the
receiver's, word by word (`deliverLongSendFrame`), so no message is built.

The decodes of a long frame (`longSendDecode`, `longCallDecode`) live here, so
the send and call that meet a waiting receiver and the receive that takes a
blocked one read the same words through one definition.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.Concurrency
open Architecture.RegisterDecode
open Architecture.SyscallArgDecode

/-- WS-ZA ZA6.35: the decode a long send's frame reads to: the inline words
and then its overflow slots' words, as `.send`. -/
noncomputable def longSendDecode (st : SystemState) (tid : SeLe4n.ThreadId) (rf : SeLe4n.RegisterFile)
    (capAddr : SeLe4n.CPtr) (mi : MessageInfo) : SyscallDecodeResult :=
  { capAddr, msgInfo := mi, syscallId := .send,
    msgRegs := Architecture.regMessageRegs SeLe4n.arm64DefaultLayout rf ++
      (overflowRegsFrom st tid 0 (mi.length - 4)).toArray,
    inlineCount := 4, overflowCount := mi.length - 4 ,
    canReply := Syscall.wordCanReply (readRegWord rf SeLe4n.arm64DefaultLayout.syscallNumReg),
    replyCPtr := SeLe4n.CPtr.ofWord (readRegWord rf SeLe4n.arm64DefaultLayout.replyReg)}

@[simp] theorem longSendDecode_overflowCount (st : SystemState) (tid : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) :
    (longSendDecode st tid rf capAddr mi).overflowCount = mi.length - 4 := rfl

/-- WS-ZA ZA6.35: **a routed long send whose overflow slots all read decodes**
to the inline words and then those slots' words, as `.send`, with no
capabilities (`longSendDecode`). -/
theorem decodeSyscallArgsFromState_of_routedSendLong_ok (st : SystemState)
    (tid : SeLe4n.ThreadId) (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hR : registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .sendLong capAddr mi)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w) :
    decodeSyscallArgsFromState opCode st tid SeLe4n.arm64DefaultLayout rf 32 =
      .ok (longSendDecode st tid rf capAddr mi) := by
  obtain ⟨_, _, _, hDec⟩ :=
    decodeSyscallArgsFromState_of_routedSendLong st tid _ rf 32 capAddr mi hR
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  have hM := mapM_readOverflowWord st tid (mi.length - 4) 0
    (fun j _ h2 => hRead j (by omega))
  rw [hDec]
  unfold mergeOverflowWords
  simp only [syscallReadsOverflow, ↓reduceIte, Array.size_map, hSz, List.range_eq_range', hM, overflowRegsFrom_eq_map, List.map_map,
    pure, Except.pure, longSendDecode]
  rfl

/-- …and one with an overflow slot that does not read is clamped to its inline
words (`clampedFrameDecode`), as seL4 clamps a message with no IPC buffer. -/
theorem decodeSyscallArgsFromState_of_routedSendLong_clamped (st : SystemState)
    (tid : SeLe4n.ThreadId) (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hR : registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .sendLong capAddr mi)
    (j : Nat) (hj : j < mi.length - 4) (e : Architecture.IpcBufferRead.IpcBufferReadError)
    (h0 : Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .error e) :
    decodeSyscallArgsFromState opCode st tid SeLe4n.arm64DefaultLayout rf 32 =
      .ok (clampedFrameDecode .send rf capAddr mi) := by
  obtain ⟨hGt, _, _, hDec⟩ :=
    decodeSyscallArgsFromState_of_routedSendLong st tid _ rf 32 capAddr mi hR
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  rw [hSz] at hGt
  rw [hDec]
  rw [mergeOverflowWords_clamped st tid rf _ capAddr mi rfl
    ⟨_, by rw [List.range_eq_range']
           exact mapM_readOverflowWord_error st tid (mi.length - 4) 0
             ⟨j, e, Nat.zero_le _, by omega, h0⟩⟩]

/-- **A frame that routes as a long send**, read for the sender `tid` whose
saved registers `rf` are and whose overflow slots all read: it asks to
transfer no capability, and a present sender's message is its inline words
and then the words its IPC buffer holds (`longSendMessage`). -/
theorem routedLongSenderFrame (st : SystemState) (tid : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
        SeLe4n.arm64DefaultLayout rf 32 = .sendLong capAddr mi)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w) :
    (∀ endpointId badge grant grantReply, sendCapRequest st endpointId tid (.frame badge grant grantReply) = none) ∧
      ∀ badge grant grantReply, (st.getTcb? tid).isSome = true →
        sendPayloadMessage st tid (.frame badge grant grantReply) =
          longSendMessage SeLe4n.arm64DefaultLayout rf st tid mi.length badge := by
  obtain ⟨hGt, hMax, hX, -⟩ :=
    decodeSyscallArgsFromState_of_routedSendLong st tid _ rf 32 capAddr mi hR
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  rw [hSz] at hGt
  have hD := decodeSyscallArgsFromState_of_routedSendLong_ok st tid rf capAddr mi hR hRead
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
    refine ⟨fun endpointId badge grant grantReply => ?_, fun badge grant grantReply _ => ?_⟩
    · unfold sendCapRequest
      split
      · rfl
      · rw [hT]
        simp only [sendPayloadCapRequest, senderFrameCapRequest, blockedSenderDecode, hD]
        have hE : ∀ s t, (senderExtraCapAddrs s t
            (longSendDecode st tid tcb.registerContext capAddr mi).msgInfo.extraCaps).isEmpty = true := by
          intro s t; unfold longSendDecode; simp only [hX, senderExtraCapAddrs_zero]; rfl
        simp only [hE, ↓reduceIte]
        split <;> rfl
    · simp only [sendPayloadMessage, senderFrameDecode, hT, blockedSenderDecode, hD,
        senderFrameMessage, extractMessageRegisters, longSendMessage, longSendDecode]
      congr 1
      apply Array.extract_eq_self_of_le
      simp only [Array.size_append, Architecture.regMessageRegs, Array.size_map, hSz,
        List.size_toArray, overflowRegsFrom_length]
      omega

/-- The decode a long call's frame reads to: the inline words and
then its overflow slots' words, as `.call`. -/
noncomputable def longCallDecode (st : SystemState) (tid : SeLe4n.ThreadId) (rf : SeLe4n.RegisterFile)
    (capAddr : SeLe4n.CPtr) (mi : MessageInfo) : SyscallDecodeResult :=
  { capAddr, msgInfo := mi, syscallId := .call,
    msgRegs := Architecture.regMessageRegs SeLe4n.arm64DefaultLayout rf ++
      (overflowRegsFrom st tid 0 (mi.length - 4)).toArray,
    inlineCount := 4, overflowCount := mi.length - 4 ,
    canReply := Syscall.wordCanReply (readRegWord rf SeLe4n.arm64DefaultLayout.syscallNumReg),
    replyCPtr := SeLe4n.CPtr.ofWord (readRegWord rf SeLe4n.arm64DefaultLayout.replyReg)}

@[simp] theorem longCallDecode_overflowCount (st : SystemState) (tid : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) :
    (longCallDecode st tid rf capAddr mi).overflowCount = mi.length - 4 := rfl

/-- **a routed long call whose overflow slots all read decodes**
to the inline words and then those slots' words, as `.call`, with no
capabilities (`longCallDecode`). -/
theorem decodeSyscallArgsFromState_of_routedCallLong_ok (st : SystemState)
    (tid : SeLe4n.ThreadId) (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hR : registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .callLong capAddr mi)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w) :
    decodeSyscallArgsFromState opCode st tid SeLe4n.arm64DefaultLayout rf 32 =
      .ok (longCallDecode st tid rf capAddr mi) := by
  obtain ⟨_, _, _, hDec⟩ :=
    decodeSyscallArgsFromState_of_routedCallLong st tid _ rf 32 capAddr mi hR
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  have hM := mapM_readOverflowWord st tid (mi.length - 4) 0
    (fun j _ h2 => hRead j (by omega))
  rw [hDec]
  unfold mergeOverflowWords
  simp only [syscallReadsOverflow, ↓reduceIte, Array.size_map, hSz, List.range_eq_range', hM, overflowRegsFrom_eq_map, List.map_map,
    pure, Except.pure, longCallDecode]
  rfl

/-- …and one with an overflow slot that does not read is clamped to its inline
words (`clampedFrameDecode`), as seL4 clamps a message with no IPC buffer. -/
theorem decodeSyscallArgsFromState_of_routedCallLong_clamped (st : SystemState)
    (tid : SeLe4n.ThreadId) (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hR : registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .callLong capAddr mi)
    (j : Nat) (hj : j < mi.length - 4) (e : Architecture.IpcBufferRead.IpcBufferReadError)
    (h0 : Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .error e) :
    decodeSyscallArgsFromState opCode st tid SeLe4n.arm64DefaultLayout rf 32 =
      .ok (clampedFrameDecode .call rf capAddr mi) := by
  obtain ⟨hGt, _, _, hDec⟩ :=
    decodeSyscallArgsFromState_of_routedCallLong st tid _ rf 32 capAddr mi hR
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  rw [hSz] at hGt
  rw [hDec]
  rw [mergeOverflowWords_clamped st tid rf _ capAddr mi rfl
    ⟨_, by rw [List.range_eq_range']
           exact mapM_readOverflowWord_error st tid (mi.length - 4) 0
             ⟨j, e, Nat.zero_le _, by omega, h0⟩⟩]

/-- **A long send or call whose buffer does not read is its inline words**:
the decode clamps it to the four registers (`clampedFrameDecode`, seL4's
`handleInvocation` and `copyMRs` with no IPC buffer), so it asks to transfer no
capability and a present sender's message is its register words, as a short
send's of length four. -/
theorem routedClampedSenderFrame (st : SystemState) (tid : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi0 : MessageInfo)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
        SeLe4n.arm64DefaultLayout rf 32 = .sendLong capAddr mi0 ∨
      registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
        SeLe4n.arm64DefaultLayout rf 32 = .callLong capAddr mi0)
    (hUn : ∃ j e, j < mi0.length - 4 ∧
      Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .error e) :
    (∀ endpointId badge grant grantReply, sendCapRequest st endpointId tid (.frame badge grant grantReply) = none) ∧
      ∀ badge grant grantReply, (st.getTcb? tid).isSome = true →
        sendPayloadMessage st tid (.frame badge grant grantReply) =
          { registers := Architecture.regMessageBody SeLe4n.arm64DefaultLayout rf 4,
            badge := badge } := by
  obtain ⟨j, e, hj, h0⟩ := hUn
  obtain ⟨sid, hD, hX⟩ : ∃ sid, decodeSyscallArgsFromState (blockedSenderCode SeLe4n.arm64DefaultLayout rf) st tid SeLe4n.arm64DefaultLayout rf 32 =
      .ok (clampedFrameDecode sid rf capAddr mi0) ∧ mi0.extraCaps = 0 := by
    rcases hR with hR | hR
    · exact ⟨.send, decodeSyscallArgsFromState_of_routedSendLong_clamped st tid rf capAddr mi0 hR
        j hj e h0, (decodeSyscallArgsFromState_of_routedSendLong st tid _ rf 32 capAddr mi0 hR).2.2.1⟩
    · exact ⟨.call, decodeSyscallArgsFromState_of_routedCallLong_clamped st tid rf capAddr mi0 hR
        j hj e h0, (decodeSyscallArgsFromState_of_routedCallLong st tid _ rf 32 capAddr mi0 hR).2.2.1⟩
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
    refine ⟨fun endpointId badge grant grantReply => ?_, fun badge grant grantReply _ => ?_⟩
    · unfold sendCapRequest
      split
      · rfl
      · rw [hT]
        simp only [sendPayloadCapRequest, senderFrameCapRequest, blockedSenderDecode, hD]
        have hE : ∀ s t, (senderExtraCapAddrs s t
            (clampedFrameDecode sid tcb.registerContext capAddr mi0).msgInfo.extraCaps).isEmpty =
              true := by
          intro s t; unfold clampedFrameDecode; simp only [hX, senderExtraCapAddrs_zero]; rfl
        simp only [hE, ↓reduceIte]
        split <;> rfl
    · simp only [sendPayloadMessage, senderFrameDecode, hT, blockedSenderDecode, hD,
        senderFrameMessage, clampedFrameDecode]
      rfl

/-- **A frame that routes as a long call**, read for the caller `tid` whose
saved registers `rf` are and whose overflow slots all read: it asks to
transfer no capability, and a present sender's message is its inline words
and then the words its IPC buffer holds (`longSendMessage`). -/
theorem routedLongCallerFrame (st : SystemState) (tid : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hFrame : ∀ tcb, st.getTcb? tid = some tcb → tcb.registerContext = rf)
    (hR : registerRoutedSyscall (blockedSenderCode SeLe4n.arm64DefaultLayout rf)
        SeLe4n.arm64DefaultLayout rf 32 = .callLong capAddr mi)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w) :
    (∀ endpointId badge grant grantReply, sendCapRequest st endpointId tid (.frame badge grant grantReply) = none) ∧
      ∀ badge grant grantReply, (st.getTcb? tid).isSome = true →
        sendPayloadMessage st tid (.frame badge grant grantReply) =
          longSendMessage SeLe4n.arm64DefaultLayout rf st tid mi.length badge := by
  obtain ⟨hGt, hMax, hX, -⟩ :=
    decodeSyscallArgsFromState_of_routedCallLong st tid _ rf 32 capAddr mi hR
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  rw [hSz] at hGt
  have hD := decodeSyscallArgsFromState_of_routedCallLong_ok st tid rf capAddr mi hR hRead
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
    refine ⟨fun endpointId badge grant grantReply => ?_, fun badge grant grantReply _ => ?_⟩
    · unfold sendCapRequest
      split
      · rfl
      · rw [hT]
        simp only [sendPayloadCapRequest, senderFrameCapRequest, blockedSenderDecode, hD]
        have hE : ∀ s t, (senderExtraCapAddrs s t
            (longCallDecode st tid tcb.registerContext capAddr mi).msgInfo.extraCaps).isEmpty = true := by
          intro s t; unfold longCallDecode; simp only [hX, senderExtraCapAddrs_zero]; rfl
        simp only [hE, ↓reduceIte]
        split <;> rfl
    · simp only [sendPayloadMessage, senderFrameDecode, hT, blockedSenderDecode, hD,
        senderFrameMessage, extractMessageRegisters, longSendMessage, longCallDecode]
      congr 1
      apply Array.extract_eq_self_of_le
      simp only [Array.size_append, Architecture.regMessageRegs, Array.size_map, hSz,
        List.size_toArray, overflowRegsFrom_length]
      omega

/-! ## The blocked long frame, read at the rendezvous -/

theorem ipcBufferReadsAgree.symm {a b : SystemState} (h : ipcBufferReadsAgree a b) :
    ipcBufferReadsAgree b a :=
  ⟨fun x => (h.1 x).symm, h.2.symm⟩

/-- **What a thread blocked by a long send or call holds**: a frame that
routes as a capability-free send or call of more than four words, its
overflow slots all reading, asks to transfer no capability, and its message is
its inline words and then the words its IPC buffer holds, under the badge its
capability carried (`longSendMessage`). -/
theorem blockedSender_of_routedLong (st : SystemState) (s : SeLe4n.ThreadId) (sTcb : TCB)
    (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hR : registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
        .sendLong capAddr mi ∨
      registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
        .callLong capAddr mi)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st s j = .ok w)
    (hF : sTcb.ipcFaultSend = false) :
    blockedSenderCapRequest st s sTcb = none ∧
      blockedSenderMessage st s sTcb =
        longSendMessage SeLe4n.arm64DefaultLayout sTcb.registerContext st s mi.length
          sTcb.ipcBadgeView := by
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  obtain ⟨d, hD, hGt, hMax, hX, hMsgRegs, hMi⟩ : ∃ d,
      blockedSenderDecode st s sTcb = .ok d ∧ 4 < mi.length ∧
      mi.length ≤ maxMessageRegisters ∧ mi.extraCaps = 0 ∧
      d.msgRegs = Architecture.regMessageRegs SeLe4n.arm64DefaultLayout sTcb.registerContext ++
        (overflowRegsFrom st s 0 (mi.length - 4)).toArray ∧ d.msgInfo = mi := by
    rcases hR with hR | hR
    · obtain ⟨hGt, hMax, hX, -⟩ :=
        decodeSyscallArgsFromState_of_routedSendLong st s _ _ 32 capAddr mi hR
      rw [hSz] at hGt
      exact ⟨_, decodeSyscallArgsFromState_of_routedSendLong_ok st s _ capAddr mi hR hRead,
        hGt, hMax, hX, rfl, rfl⟩
    · obtain ⟨hGt, hMax, hX, -⟩ :=
        decodeSyscallArgsFromState_of_routedCallLong st s _ _ 32 capAddr mi hR
      rw [hSz] at hGt
      exact ⟨_, decodeSyscallArgsFromState_of_routedCallLong_ok st s _ capAddr mi hR hRead,
        hGt, hMax, hX, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · have hE : ∀ s t, (senderExtraCapAddrs s t d.msgInfo.extraCaps).isEmpty = true := by
      intro s t; rw [hMi, hX, senderExtraCapAddrs_zero]; rfl
    unfold blockedSenderCapRequest senderFrameCapRequest
    rw [hD]
    simp only [hF, Bool.false_eq_true, ↓reduceIte, hE, ite_self]
  · unfold blockedSenderMessage blockedSenderMessageOf
    rw [hD]
    simp only [hF, Bool.false_eq_true, ↓reduceIte, senderFrameMessage, extractMessageRegisters,
      longSendMessage, hMsgRegs, hMi]
    congr 1
    apply Array.extract_eq_self_of_le
    simp only [Array.size_append, Architecture.regMessageRegs, Array.size_map, hSz,
      List.size_toArray, overflowRegsFrom_length]
    omega

/-- A frame that routes as a long send or call runs past the inline words and
is within the message bound. -/
theorem routedLong_length {sTcb : TCB} {capAddr : SeLe4n.CPtr} {mi : MessageInfo}
    (hR : registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
        .sendLong capAddr mi ∨
      registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
        .callLong capAddr mi) :
    SeLe4n.arm64DefaultLayout.msgRegs.size < mi.length ∧ mi.length ≤ maxMessageRegisters := by
  rcases hR with hR | hR
  · obtain ⟨h1, h2, -⟩ := decodeSyscallArgsFromState_of_routedSendLong default ⟨0⟩ _ _ 32 capAddr mi hR
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := decodeSyscallArgsFromState_of_routedCallLong default ⟨0⟩ _ _ 32 capAddr mi hR
    exact ⟨h1, h2⟩

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **Every overflow slot reads**, asked of slot 0: the buffer is in one frame,
so every slot reads where slot 0 does (`ipcBufferOverflowReadable`).  Read as
the entry reads it (`ipcBufferReadMrK`), so the answer builds no `Except` cell
(`overflowWordsRead_spec`). -/
@[inline] def overflowWordsRead (st : SystemState) (tid : SeLe4n.ThreadId) : Bool :=
  Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0 (fun _ => false) (fun _ => true)

theorem overflowWordsRead_spec {st : SystemState} {tid : SeLe4n.ThreadId} {n : Nat}
    (hn : n ≤ Architecture.IpcBufferRead.maxOverflowSlots)
    (h : overflowWordsRead st tid = true) :
    ∀ j, j < n → ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w := by
  unfold overflowWordsRead at h
  rw [Architecture.IpcBufferRead.ipcBufferReadMrK_eq] at h
  cases h0 : Architecture.IpcBufferRead.ipcBufferReadMr st tid 0 with
  | error e => rw [h0] at h; cases h
  | ok w0 => exact Architecture.IpcBufferRead.ipcBufferOverflowReadable hn ⟨w0, h0⟩

/-! ## A receive taking a blocked long caller -/

theorem ipcBufferReadsAgree_storeReceiveCallReady (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId)
    (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) :
    ipcBufferReadsAgree (storeReceiveCallReady st endpointId s receiver rid) st := by
  unfold storeReceiveCallReady
  dsimp only
  generalize hP : storePopHead st endpointId s = P
  have a0 : ipcBufferReadsAgree P st := hP ▸ ipcBufferReadsAgree_storePopHead st endpointId s
  generalize hQ1 : P.updateTcb s (callCallerTcb endpointId) = Q1
  have a1 : ipcBufferReadsAgree Q1 P := hQ1 ▸
    ipcBufferReadsAgree_updateTcb P s (callCallerTcb endpointId) (fun _ => ⟨rfl, rfl⟩)
  generalize hQ2 : Q1.modifyObject rid.toObjId (replyWithCaller s) = Q2
  have a2 : ipcBufferReadsAgree Q2 Q1 := hQ2 ▸
    ipcBufferReadsAgree_modifyObject Q1 rid.toObjId (replyWithCaller s)
      (fun o => by cases o <;> rfl)
  generalize hQ3 : Q2.updateTcb s
    (fun t => { t with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) }) = Q3
  have a3 : ipcBufferReadsAgree Q3 Q2 := hQ3 ▸
    ipcBufferReadsAgree_updateTcb Q2 s _ (fun _ => ⟨rfl, rfl⟩)
  have a4 : ipcBufferReadsAgree (Q3.updateTcb receiver receiverReady) Q3 :=
    ipcBufferReadsAgree_updateTcb Q3 receiver receiverReady (fun _ => ⟨rfl, rfl⟩)
  exact (a4.trans (a3.trans (a2.trans (a1.trans a0))))

/-- **The receive's take of a blocked long caller, delivered**: the caller
popped, blocked on the reply and linked, the receiver made ready holding no
message, then the caller's inline words (read
from its saved registers `rf` before any write) written into the receiver's
saved registers and its overflow words copied from its IPC buffer into the
receiver's (`deliverLongSendFrame`). The proofs'
form: the compiled take runs `performReceiveCallLendingLong`, one body for both values of its
lend flag. -/
noncomputable def performReceiveCallDeliveredLong (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (core : CoreId) (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge)
    (badged : Bool) (rr dn : Bool) (holder : SeLe4n.ThreadId) : SystemState :=
  deliverLongSendFrame (receiveCallMidW rr dn holder (storeReceiveCallReady st endpointId s receiver rid)
        s receiver ⟨0⟩ core core false) receiver
    SeLe4n.arm64DefaultLayout rf len s badgeWord badged 0

/-- A deschedule at the thread's placement keeps every buffer read. -/
theorem ipcBufferReadsAgree_descheduleAtPlacement (s : SystemState) (t : SeLe4n.ThreadId) :
    ipcBufferReadsAgree (descheduleAtPlacement s t) s := by
  unfold descheduleAtPlacement descheduleAt
  split
  · exact ipcBufferReadsAgree_removeRunnableOnCore _ _ _
  · exact .refl _

/-- **The middle of a take that lends nothing reads every buffer alike**: the
holder's deschedule writes no VSpace root, buffer address, frame or machine
word. -/
theorem receiveCallMidW_noLend_bufferReadsAgree (rr dn : Bool) (holder : SeLe4n.ThreadId)
    (X : SystemState) (s receiver : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome : CoreId) :
    ipcBufferReadsAgree (receiveCallMidW rr dn holder X s receiver scId donorHome doneeHome
      false) X := by
  unfold receiveCallMidW
  dsimp only
  have h1 : ipcBufferReadsAgree (if (rr && dn && !decide (holder = receiver)) = true then
      descheduleAtPlacement X holder else X) X := by
    split
    · exact ipcBufferReadsAgree_descheduleAtPlacement _ _
    · exact .refl _
  generalize (if (rr && dn && !decide (holder = receiver)) = true then
    descheduleAtPlacement X holder else X) = X1 at h1 ⊢
  exact h1

/-- **The linked long take that succeeds, delivered**: as
`receiveCallTake_delivered_ok` for a caller blocked by a routed capability-free
call of more than four words whose overflow slots all read; staging the
receiver's message writes `performReceiveCallDeliveredLong`'s state. -/
theorem receiveCallLongTake_delivered_ok (st S1 S2 : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (core : CoreId)
    (s d : SeLe4n.ThreadId) (sTcb : TCB) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (summary : CapTransferSummary) (sgi : Option (CoreId × SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : callerLinksReply sTcb true = true)
    (hLT : sTcb.lendsOnTake = true)
    (hDN : callLendsNothing st receiver sTcb = true)
    (hF : sTcb.ipcFaultSend = false)
    (hR : registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
        .sendLong capAddr mi ∨
      registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
        .callLong capAddr mi)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st s j = .ok w)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
      (S1, .ok (d, summary, sgi)))
    {rr dn : Bool} {holder : SeLe4n.ThreadId}
    (h2 : receiveRendezvousHandoffG rr dn holder S1 receiver d = .ok S2) :
    Architecture.stageDeliveredMessage S2 receiver summary.capInfo =
      performReceiveCallDeliveredLong st endpointId s receiver rid core
        sTcb.registerContext mi.length (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged rr dn holder := by
  have hEp : st.getEndpoint? endpointId = some ep :=
    (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, hEp, Option.bind_some, hH]
  have hReq : receiveCapRequest st endpointId = none := by
    unfold receiveCapRequest
    rw [hSnd]
    simp only [hTs]
    exact (blockedSender_of_routedLong st s sTcb capAddr mi hR hRead hF).1
  unfold endpointReceiveDualWithCapsOnCore at h1
  simp only [hSnd, hReq, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h1
  split at h1
  · cases h1
  · rename_i S0 d0 sgi0 hDual
    have hTC : receiveTransferCaps none endpointId (receiverCapTarget? st receiver) S0 =
        .ok ({ results := #[] }, S0) := rfl
    rw [hTC] at h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    obtain ⟨rfl, -, hS0, ⟨t0, hP⟩, hRRes, hRS⟩ :=
      receiveCallTake_ok_eq (receiver := receiver) hEp hH hTs hNC hDual
    subst hS0
    have hSRes : d0.isReserved = false := by
      unfold lookupTcb at hP; cases h : d0.isReserved <;> simp_all
    have hIpc := receiveCallTakeState_callerBlocked st endpointId d0 sTcb receiver rid t0
      (getTcb?_of_lookupTcb _ _ _ hP) hRS
    have hBs := receiveCallTakeState_bindings st endpointId d0 sTcb receiver rid d0
    have hBr := receiveCallTakeState_bindings st endpointId d0 sTcb receiver rid receiver
    obtain ⟨rt, hRTo, hDN⟩ : ∃ rt, st.getTcb? receiver = some rt ∧
        callDonatesNothing sTcb rt = true := by
      revert hDN
      unfold callLendsNothing
      cases st.getTcb? receiver with
      | none => intro h; cases h
      | some rt => intro h; exact ⟨rt, rfl, h⟩
    obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIpc
    have hCall : rendezvousDequeuedCall (receiveCallTakeState st endpointId d0 sTcb receiver rid)
        d0 = true := by
      unfold rendezvousDequeuedCall
      simp only [lookupTcb, hSRes, Bool.false_eq_true, ↓reduceIte, hx, hxI]
      exact (receiveCallTakeState_lendsOnTake (t := sTcb) rfl hx (by assumption)).trans hLT
    have hNone : callDonationSchedContext? (receiveCallTakeState st endpointId d0 sTcb receiver rid)
        d0 receiver = none := by
      rw [callDonationSchedContext?_congr (s := st) hBs hBr, callDonationSchedContext?_eq_bindings]
      simp only [lookupTcb, hRRes, hSRes, Bool.false_eq_true, ↓reduceIte, hRTo, hTs,
        Option.map_some]
      revert hDN
      unfold callDonatesNothing
      cases rt.schedContextBinding <;> cases sTcb.schedContextBinding <;>
        simp [donationOfBindings, SchedContextBinding.scId?]
    obtain rfl := receiveRendezvousHandoffG_call_nothing hCall hNone h2 ⟨0⟩ core core
    rw [CapTransferSummary.capInfo_empty, receiveCallTakeState_eq_hold _ _ _ _ _ _,
      receiveCallMidW_msg _ _ _ _ _ _ _ _ _ _ _ _ _ _ hRS]
    have hAP := ipcBufferReadsAgree_storePopHead st endpointId d0
    have hReadP : ∀ j, j < mi.length - 4 → ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr
        (storePopHead st endpointId d0) d0 j = .ok w := fun j hj => by
      rw [hAP.ipcBufferReadMr]; exact hRead j hj
    rw [(blockedSender_of_routedLong _ d0 sTcb capAddr mi hR hReadP hF).2,
      TCB.ipcBadgeView_eq_opt]
    have hGt := (routedLong_length hR).1
    have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
    rw [hSz] at hGt
    have hAX := ((receiveCallMidW_noLend_bufferReadsAgree rr dn holder _ d0 receiver ⟨0⟩ core core).trans
      ((ipcBufferReadsAgree_storeReceiveCallReady st endpointId d0 receiver rid).trans hAP.symm))
    unfold performReceiveCallDeliveredLong
    exact (deliverLongSendFrame_eq _ _ receiver d0 SeLe4n.arm64DefaultLayout sTcb.registerContext
      mi.length _ _ 0 hAX.words hSz (by omega)
      (ipcStateHolds.of_carried (receiveCallMidW_ipcStateCarried _ _ _ _ _ _ _ _ _ _)
        (storeReceiveCallReady_ready_of_tcb st endpointId receiver rid d0 rt hRTo hRS)).forall).symm

/-- **WS-SX SX69.1: the linked take of a long caller delivering a timeout
fault, delivered**: as `receiveCallLongTake_delivered_ok`, for a caller whose
recorded fault is a timeout (`TCB.lendsOnTake` false): seL4 MCS `receiveIPC`
lends nothing then, so the hand-off finds no lending caller dequeued and the
delivered state is the plain receive's take with no middle. -/
theorem receiveCallLongTakeTimeout_delivered_ok (st S1 : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (core : CoreId)
    (s d : SeLe4n.ThreadId) (sTcb : TCB) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (summary : CapTransferSummary) (sgi : Option (CoreId × SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : callerLinksReply sTcb true = true)
    (hTO : sTcb.lendsOnTake = false)
    (hRx : ∃ rt, st.getTcb? receiver = some rt)
    (hF : sTcb.ipcFaultSend = false)
    (hR : registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
        .sendLong capAddr mi ∨
      registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
        .callLong capAddr mi)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st s j = .ok w)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
      (S1, .ok (d, summary, sgi)))
    {dn : Bool} {holder : SeLe4n.ThreadId} :
    rendezvousDequeuedCall S1 d = false ∧
    Architecture.stageDeliveredMessage S1 receiver summary.capInfo =
      performReceiveCallDeliveredLong st endpointId s receiver rid core
        sTcb.registerContext mi.length (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged false dn
        holder := by
  have hEp : st.getEndpoint? endpointId = some ep :=
    (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, hEp, Option.bind_some, hH]
  have hReq : receiveCapRequest st endpointId = none := by
    unfold receiveCapRequest
    rw [hSnd]
    simp only [hTs]
    exact (blockedSender_of_routedLong st s sTcb capAddr mi hR hRead hF).1
  unfold endpointReceiveDualWithCapsOnCore at h1
  simp only [hSnd, hReq, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h1
  split at h1
  · cases h1
  · rename_i S0 d0 sgi0 hDual
    have hTC : receiveTransferCaps none endpointId (receiverCapTarget? st receiver) S0 =
        .ok ({ results := #[] }, S0) := rfl
    rw [hTC] at h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    obtain ⟨rfl, -, hS0, ⟨t0, hP⟩, hRRes, hRS⟩ :=
      receiveCallTake_ok_eq (receiver := receiver) hEp hH hTs hNC hDual
    subst hS0
    have hSRes : d0.isReserved = false := by
      unfold lookupTcb at hP; cases h : d0.isReserved <;> simp_all
    have hIpc := receiveCallTakeState_callerBlocked st endpointId d0 sTcb receiver rid t0
      (getTcb?_of_lookupTcb _ _ _ hP) hRS
    obtain ⟨rt, hRTo⟩ := hRx
    obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIpc
    refine ⟨?_, ?_⟩
    · unfold rendezvousDequeuedCall
      simp only [lookupTcb, hSRes, Bool.false_eq_true, ↓reduceIte, hx, hxI]
      exact (receiveCallTakeState_lendsOnTake (t := sTcb) rfl hx hTs).trans hTO
    · rw [CapTransferSummary.capInfo_empty, receiveCallTakeState_eq_hold _ _ _ _ _ _]
      have hAP := ipcBufferReadsAgree_storePopHead st endpointId d0
      have hReadP : ∀ j, j < mi.length - 4 → ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr
          (storePopHead st endpointId d0) d0 j = .ok w := fun j hj => by
        rw [hAP.ipcBufferReadMr]; exact hRead j hj
      rw [(blockedSender_of_routedLong _ d0 sTcb capAddr mi hR hReadP hF).2,
        TCB.ipcBadgeView_eq_opt]
      have hGt := (routedLong_length hR).1
      have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
      rw [hSz] at hGt
      have hAX := ((receiveCallMidW_noLend_bufferReadsAgree false dn holder _ d0 receiver ⟨0⟩ core
        core).trans ((ipcBufferReadsAgree_storeReceiveCallReady st endpointId d0 receiver rid).trans
          hAP.symm))
      unfold performReceiveCallDeliveredLong
      rw [receiveCallMidW_false_noLend] at hAX ⊢
      exact (deliverLongSendFrame_eq _ _ receiver d0 SeLe4n.arm64DefaultLayout sTcb.registerContext
        mi.length _ _ 0 hAX.words hSz (by omega)
        (storeReceiveCallReady_ready_of_tcb st endpointId receiver rid d0 rt hRTo hRS).forall).symm

/-! ## A receive taking a blocked caller within the inline words -/

/-- What a thread whose saved frame routes as a capability-free call within
the inline words sends: its inline words under its capability's badge, and no
capability (`blockedSender_of_routedSend`'s call). -/
theorem blockedSender_of_routedCall (st : SystemState) (s : SeLe4n.ThreadId) (sTcb : TCB)
    (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (h : registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
      .call capAddr mi)
    (hF : sTcb.ipcFaultSend = false) :
    blockedSenderCapRequest st s sTcb = none ∧
      blockedSenderMessage st s sTcb =
        { registers := Architecture.regMessageBody SeLe4n.arm64DefaultLayout
            sTcb.registerContext mi.length,
          badge := sTcb.ipcBadgeView } := by
  obtain ⟨d, hDec, _, _, _, hMi, hX, hRegs⟩ :=
    decodeSyscallArgsFromState_of_routedCall st s _ _ 32 capAddr mi h
  refine ⟨?_, ?_⟩
  · have hE : ∀ s t, (senderExtraCapAddrs s t d.msgInfo.extraCaps).isEmpty = true := by
      intro s t; rw [hMi, hX, senderExtraCapAddrs_zero]; rfl
    unfold blockedSenderCapRequest senderFrameCapRequest blockedSenderDecode
    rw [hDec]
    simp only [hF, Bool.false_eq_true, ↓reduceIte, hE, ite_self]
  · unfold blockedSenderMessage blockedSenderMessageOf blockedSenderDecode
    rw [hDec]
    simp only [hF, Bool.false_eq_true, ↓reduceIte, senderFrameMessage, hRegs, hMi]
    rfl

/-- **The receive's take of a blocked caller within the inline words,
delivered**: the caller popped, blocked on the reply and linked, the receiver
made ready holding no message, then the
caller's inline words, read from its saved registers `rf`, written into the
receiver's saved registers (`writeDeliveredFrameIfReady`).  No message is
built on the path a ready receiver takes. The proofs'
form: the compiled take runs `performReceiveCallLending`, one body for both values of its
lend flag. -/
noncomputable def performReceiveCallDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (core : CoreId) (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge)
    (badged : Bool) (rr dn : Bool) (holder : SeLe4n.ThreadId) : SystemState :=
  let Y := (receiveCallMidW rr dn holder (storeReceiveCallReady st endpointId s receiver rid)
        s receiver ⟨0⟩ core core false)
  writeDeliveredFrameIfReady Y receiver
    (Architecture.regMessageFrameW SeLe4n.arm64DefaultLayout rf len badgeWord badged)
    (fun _ => Y)

/-- A caller blocked by a routed capability-free call within the inline
words holds a short frame of its declared length. -/
theorem BlockedSenderShort.of_routedCall {st : SystemState} {endpointId : SeLe4n.ObjId}
    {s : SeLe4n.ThreadId} {sTcb : TCB}
    {capAddr : SeLe4n.CPtr} {mi : MessageInfo}
    (h : registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
      .call capAddr mi)
    (hF : sTcb.ipcFaultSend = false) : BlockedSenderShort st endpointId s sTcb mi.length :=
  ⟨(blockedSender_of_routedCall _ s sTcb capAddr mi h hF).1,
    (blockedSender_of_routedCall _ s sTcb capAddr mi h hF).2⟩

/-- **A long send or call whose first overflow slot does not read holds a
short frame of the four inline words**: the decode clamps it
(`clampedFrameDecode`, seL4's `handleInvocation` with no IPC buffer), on the
entry state and on the state its pop leaves, which reads every buffer alike
(`ipcBufferReadsAgree_storePopHead`). -/
theorem BlockedSenderShort.of_clamped {st : SystemState} {endpointId : SeLe4n.ObjId}
    {s : SeLe4n.ThreadId} {sTcb : TCB} {capAddr : SeLe4n.CPtr} {mi : MessageInfo}
    (hR : registerRoutedSyscall
        (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout
          sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
          .sendLong capAddr mi ∨
      registerRoutedSyscall
        (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout
          sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
          .callLong capAddr mi)
    (hF : sTcb.ipcFaultSend = false) (hUn : overflowWordsRead st s = false) :
    BlockedSenderShort st endpointId s sTcb 4 := by
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  obtain ⟨e, h0⟩ : ∃ e, Architecture.IpcBufferRead.ipcBufferReadMr st s 0 = .error e := by
    unfold overflowWordsRead at hUn
    rw [Architecture.IpcBufferRead.ipcBufferReadMrK_eq] at hUn
    cases h : Architecture.IpcBufferRead.ipcBufferReadMr st s 0 with
    | error e => exact ⟨e, rfl⟩
    | ok w => rw [h] at hUn; cases hUn
  have hGt : 0 < mi.length - 4 := by
    rcases hR with hR | hR
    · have := (decodeSyscallArgsFromState_of_routedSendLong st s _ _ 32 capAddr mi hR).1
      rw [hSz] at this; omega
    · have := (decodeSyscallArgsFromState_of_routedCallLong st s _ _ 32 capAddr mi hR).1
      rw [hSz] at this; omega
  have key : ∀ Y : SystemState,
      Architecture.IpcBufferRead.ipcBufferReadMr Y s 0 = .error e →
      ∃ sid, blockedSenderDecode Y s sTcb = .ok (clampedFrameDecode sid sTcb.registerContext capAddr mi) ∧
        mi.extraCaps = 0 := by
    intro Y hY
    unfold blockedSenderDecode
    rcases hR with hR | hR
    · exact ⟨.send, decodeSyscallArgsFromState_of_routedSendLong_clamped Y s _ capAddr mi hR
        0 hGt e hY, (decodeSyscallArgsFromState_of_routedSendLong Y s _ _ 32 capAddr mi hR).2.2.1⟩
    · exact ⟨.call, decodeSyscallArgsFromState_of_routedCallLong_clamped Y s _ capAddr mi hR
        0 hGt e hY, (decodeSyscallArgsFromState_of_routedCallLong Y s _ _ 32 capAddr mi hR).2.2.1⟩
  have hP : Architecture.IpcBufferRead.ipcBufferReadMr
      (storePopHead st endpointId s) s 0 = .error e := by
    rw [(ipcBufferReadsAgree_storePopHead st endpointId s).ipcBufferReadMr]
    exact h0
  refine ⟨?_, ?_⟩
  · obtain ⟨sid, hD, hX⟩ := key st h0
    have hE : ∀ s t, (senderExtraCapAddrs s t
        (clampedFrameDecode sid sTcb.registerContext capAddr mi).msgInfo.extraCaps).isEmpty =
          true := by
      intro s t; unfold clampedFrameDecode; simp only [hX, senderExtraCapAddrs_zero]; rfl
    unfold blockedSenderCapRequest senderFrameCapRequest
    rw [hD]
    simp only [hF, Bool.false_eq_true, ↓reduceIte, hE, ite_self]
  · obtain ⟨sid, hD, -⟩ := key _ hP
    unfold blockedSenderMessage blockedSenderMessageOf
    rw [hD]
    simp only [hF, Bool.false_eq_true, ↓reduceIte, senderFrameMessage, clampedFrameDecode]
    rfl

/-- **The receive's take of a blocked caller within the inline words,
delivered, is the specification's**: under `receiveCallTakesInPlace`, for a
caller blocked by a routed capability-free call of at most four words, the
WithCaps receive installs nothing and commits the take, the rendezvous hands
off no SchedContext, and staging the
receiver's message writes `performReceiveCallDelivered`'s state. -/
theorem receiveCallTake_delivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (core : CoreId) (s : SeLe4n.ThreadId) (sTcb : TCB)
    (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hG : receiveCallTakesInPlace st endpointId receiver s sTcb rid = true)
    (hLT : sTcb.lendsOnTake = true)
    (hF : sTcb.ipcFaultSend = false)
    (hR : registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
      .call capAddr mi) :
    endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
        (receiveCallTakeState st endpointId s sTcb receiver rid,
          .ok (s, { results := #[] }, none)) ∧
      applyReceiveRendezvousDonation (receiveCallTakeState st endpointId s sTcb receiver rid)
          receiver s =
        .ok (receiveCallTakeState st endpointId s sTcb receiver rid) ∧
      Architecture.stageDeliveredMessage (receiveCallTakeState st endpointId s sTcb receiver rid) receiver 0 =
        performReceiveCallDelivered st endpointId s receiver rid core
          sTcb.registerContext mi.length (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
          false false receiver := by
  obtain ⟨hTake, hIpc, hBs, hBr⟩ :=
    receiveCallTake_inPlace st endpointId ep receiver rid core s sTcb hE hH hT
      (receiveCallTakesReplyInPlace_of_inPlace hG)
  have hG' := receiveCallTakesReplyInPlace_of_inPlace hG
  simp only [receiveCallTakesReplyInPlace, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne,
    ne_eq] at hG'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSG, hRRes⟩, hRSne⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hRT⟩, _⟩, _⟩ := hG'
  have hSG' := hSG
  simp only [sendWakesInPlace, Bool.and_eq_true, Bool.not_eq_true'] at hSG'
  obtain ⟨⟨hSRes, _⟩, hFE⟩ := hSG'
  obtain ⟨rt, hRTo⟩ := Option.isSome_iff_exists.mp hRT
  have hDN := receiveCallTakesInPlace_lendsNothing hG hRTo
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIpc
  refine ⟨?_, ?_, ?_⟩
  · have hSnd : receiveRendezvousSender? st endpointId = some s := by
      simp only [receiveRendezvousSender?, (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE,
        Option.bind_some, hH]
    have hReq : receiveCapRequest st endpointId = none := by
      unfold receiveCapRequest
      rw [hSnd]
      simp only [hTs]
      exact (blockedSender_of_routedCall st s sTcb capAddr mi hR hF).1
    unfold endpointReceiveDualWithCapsOnCore
    rw [hTake]
    simp only [hSnd, hReq, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    rfl
  · have hCall : rendezvousDequeuedCall (receiveCallTakeState st endpointId s sTcb receiver rid)
        s = true := by
      unfold rendezvousDequeuedCall
      simp only [lookupTcb, hSRes, Bool.false_eq_true, ↓reduceIte, hx, hxI]
      exact (receiveCallTakeState_lendsOnTake (t := sTcb) rfl hx (by assumption)).trans hLT
    obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp
      ((SeLe4n.ThreadId.toValid?_isSome_iff s).mpr hSRes)
    obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp
      ((SeLe4n.ThreadId.toValid?_isSome_iff receiver).mpr hRRes)
    have hNone : callDonationSchedContext? (receiveCallTakeState st endpointId s sTcb receiver rid)
        s receiver = none := by
      rw [callDonationSchedContext?_congr (s := st) hBs hBr, callDonationSchedContext?_eq_bindings]
      simp only [lookupTcb, hRRes, hSRes, Bool.false_eq_true, ↓reduceIte, hRTo, hTs,
        Option.map_some]
      revert hDN
      unfold callDonatesNothing
      cases rt.schedContextBinding <;> cases sTcb.schedContextBinding <;>
        simp [donationOfBindings, SchedContextBinding.scId?]
    exact applyReceiveRendezvousDonation_of_no_donation _ receiver s sv rv hsv hrv hNone
  · rw [receiveCallTakeState_eq_hold _ _ _ _ _ _]
    have hSz : (blockedSenderMessage (storePopHead st endpointId s) s
        sTcb).registers.size ≤ 4 := by
      rw [(blockedSender_of_routedCall _ s sTcb capAddr mi hR hF).2]
      simp only [Architecture.regMessageBody_size, Architecture.regMessageLength]
      have : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
      omega
    rw [stageDeliveredMessage_holdMessage _ _ _ hSz,
      (blockedSender_of_routedCall _ s sTcb capAddr mi hR hF).2,
      Architecture.returnFrameOfMessage_regMessageBody, TCB.ipcBadgeView_eq_opt]
    unfold performReceiveCallDelivered
    rw [receiveCallMidW_false_noLend, Architecture.regMessageFrameW_eq]
    exact writeDeliveredFrameIfReady_of_ready _ _ _
      (storeReceiveCallReady_ready_of_tcb st endpointId receiver rid s rt hRTo hRSne).forall

/-- **The linked take that succeeds, delivered**: as
`receiveCallTake_delivered`, asking only the caller's shape and that the
take lends no SchedContext (read on the entry
state); every slot fact the in-place guard asked follows from the
specification's success (`receiveCallTake_ok_eq`). -/
theorem receiveCallTake_delivered_ok (st S1 S2 : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (core : CoreId)
    (s d : SeLe4n.ThreadId) (sTcb : TCB) (len : Nat)
    (summary : CapTransferSummary) (sgi : Option (CoreId × SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : callerLinksReply sTcb true = true)
    (hLT : sTcb.lendsOnTake = true)
    (hDN : callLendsNothing st receiver sTcb = true)
    (hS : BlockedSenderShort st endpointId s sTcb len)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
      (S1, .ok (d, summary, sgi)))
    {rr dn : Bool} {holder : SeLe4n.ThreadId}
    (h2 : receiveRendezvousHandoffG rr dn holder S1 receiver d = .ok S2) :
    Architecture.stageDeliveredMessage S2 receiver summary.capInfo =
      performReceiveCallDelivered st endpointId s receiver rid core
        sTcb.registerContext len (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged rr dn holder := by
  have hEp : st.getEndpoint? endpointId = some ep :=
    (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, hEp, Option.bind_some, hH]
  have hReq : receiveCapRequest st endpointId = none := by
    unfold receiveCapRequest
    rw [hSnd]
    simp only [hTs]
    exact hS.1
  unfold endpointReceiveDualWithCapsOnCore at h1
  simp only [hSnd, hReq, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h1
  split at h1
  · cases h1
  · rename_i S0 d0 sgi0 hDual
    have hTC : receiveTransferCaps none endpointId (receiverCapTarget? st receiver) S0 =
        .ok ({ results := #[] }, S0) := rfl
    rw [hTC] at h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    obtain ⟨rfl, -, hS0, ⟨t0, hP⟩, hRRes, hRS⟩ :=
      receiveCallTake_ok_eq (receiver := receiver) hEp hH hTs hNC hDual
    subst hS0
    have hSRes : d0.isReserved = false := by
      unfold lookupTcb at hP; cases h : d0.isReserved <;> simp_all
    have hIpc := receiveCallTakeState_callerBlocked st endpointId d0 sTcb receiver rid t0
      (getTcb?_of_lookupTcb _ _ _ hP) hRS
    have hBs := receiveCallTakeState_bindings st endpointId d0 sTcb receiver rid d0
    have hBr := receiveCallTakeState_bindings st endpointId d0 sTcb receiver rid receiver
    obtain ⟨rt, hRTo, hDN⟩ : ∃ rt, st.getTcb? receiver = some rt ∧
        callDonatesNothing sTcb rt = true := by
      revert hDN
      unfold callLendsNothing
      cases st.getTcb? receiver with
      | none => intro h; cases h
      | some rt => intro h; exact ⟨rt, rfl, h⟩
    obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIpc
    have hCall : rendezvousDequeuedCall (receiveCallTakeState st endpointId d0 sTcb receiver rid)
        d0 = true := by
      unfold rendezvousDequeuedCall
      simp only [lookupTcb, hSRes, Bool.false_eq_true, ↓reduceIte, hx, hxI]
      exact (receiveCallTakeState_lendsOnTake (t := sTcb) rfl hx (by assumption)).trans hLT
    have hNone : callDonationSchedContext? (receiveCallTakeState st endpointId d0 sTcb receiver rid)
        d0 receiver = none := by
      rw [callDonationSchedContext?_congr (s := st) hBs hBr, callDonationSchedContext?_eq_bindings]
      simp only [lookupTcb, hRRes, hSRes, Bool.false_eq_true, ↓reduceIte, hRTo, hTs,
        Option.map_some]
      revert hDN
      unfold callDonatesNothing
      cases rt.schedContextBinding <;> cases sTcb.schedContextBinding <;>
        simp [donationOfBindings, SchedContextBinding.scId?]
    obtain rfl := receiveRendezvousHandoffG_call_nothing hCall hNone h2 ⟨0⟩ core core
    rw [CapTransferSummary.capInfo_empty, receiveCallTakeState_eq_hold _ _ _ _ _ _,
      receiveCallMidW_msg _ _ _ _ _ _ _ _ _ _ _ _ _ _ hRS]
    have hSz : (blockedSenderMessage (storePopHead st endpointId d0) d0
        sTcb).registers.size ≤ 4 := by
      rw [hS.2]
      simp only [Architecture.regMessageBody_size, Architecture.regMessageLength]
      have : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
      omega
    rw [stageDeliveredMessage_holdMessage _ _ _ hSz,
      hS.2,
      Architecture.returnFrameOfMessage_regMessageBody, TCB.ipcBadgeView_eq_opt]
    unfold performReceiveCallDelivered
    rw [Architecture.regMessageFrameW_eq]
    exact writeDeliveredFrameIfReady_of_ready _ _ _
      (ipcStateHolds.of_carried (receiveCallMidW_ipcStateCarried _ _ _ _ _ _ _ _ _ _)
        (storeReceiveCallReady_ready_of_tcb st endpointId receiver rid d0 rt hRTo hRS)).forall

/-! ## A receive taking a caller it links to no reply -/

/-- **WS-SX SX69.1: the linked take of a caller delivering a timeout fault,
delivered**: as `receiveCallTake_delivered_ok`, for a caller whose recorded
fault is a timeout (`TCB.lendsOnTake` false).  seL4 MCS `receiveIPC` lends no
scheduling context then, so the hand-off is the one of a take that dequeued no
lending caller (`rendezvousDequeuedCall` false) and the delivered state is the
plain receive's take, with no middle. -/
theorem receiveCallTakeTimeout_delivered_ok (st S1 : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (core : CoreId)
    (s d : SeLe4n.ThreadId) (sTcb : TCB) (len : Nat)
    (summary : CapTransferSummary) (sgi : Option (CoreId × SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : callerLinksReply sTcb true = true)
    (hTO : sTcb.lendsOnTake = false)
    (hRx : ∃ rt, st.getTcb? receiver = some rt)
    (hS : BlockedSenderShort st endpointId s sTcb len)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
      (S1, .ok (d, summary, sgi)))
    {dn : Bool} {holder : SeLe4n.ThreadId} :
    rendezvousDequeuedCall S1 d = false ∧
    Architecture.stageDeliveredMessage S1 receiver summary.capInfo =
      performReceiveCallDelivered st endpointId s receiver rid core
        sTcb.registerContext len (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged false dn
        holder := by
  have hEp : st.getEndpoint? endpointId = some ep :=
    (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, hEp, Option.bind_some, hH]
  have hReq : receiveCapRequest st endpointId = none := by
    unfold receiveCapRequest
    rw [hSnd]
    simp only [hTs]
    exact hS.1
  unfold endpointReceiveDualWithCapsOnCore at h1
  simp only [hSnd, hReq, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h1
  split at h1
  · cases h1
  · rename_i S0 d0 sgi0 hDual
    have hTC : receiveTransferCaps none endpointId (receiverCapTarget? st receiver) S0 =
        .ok ({ results := #[] }, S0) := rfl
    rw [hTC] at h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    obtain ⟨rfl, -, hS0, ⟨t0, hP⟩, hRRes, hRS⟩ :=
      receiveCallTake_ok_eq (receiver := receiver) hEp hH hTs hNC hDual
    subst hS0
    have hSRes : d0.isReserved = false := by
      unfold lookupTcb at hP; cases h : d0.isReserved <;> simp_all
    have hIpc := receiveCallTakeState_callerBlocked st endpointId d0 sTcb receiver rid t0
      (getTcb?_of_lookupTcb _ _ _ hP) hRS
    have hK := receiveCallTakeState_faultKind st endpointId d0 sTcb receiver rid d0
    obtain ⟨rt, hRTo⟩ := hRx
    obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIpc
    have hxK : x.faultKind = sTcb.faultKind := by
      rw [hx, hTs] at hK
      simpa using hK
    refine ⟨?_, ?_⟩
    · unfold rendezvousDequeuedCall
      simp only [lookupTcb, hSRes, Bool.false_eq_true, ↓reduceIte, hx, hxI]
      unfold TCB.lendsOnTake at hTO ⊢
      rw [hxK]
      exact hTO
    · rw [CapTransferSummary.capInfo_empty, receiveCallTakeState_eq_hold _ _ _ _ _ _]
      have hSz : (blockedSenderMessage (storePopHead st endpointId d0) d0
          sTcb).registers.size ≤ 4 := by
        rw [hS.2]
        simp only [Architecture.regMessageBody_size, Architecture.regMessageLength]
        have : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
        omega
      rw [stageDeliveredMessage_holdMessage _ _ _ hSz,
        hS.2,
        Architecture.returnFrameOfMessage_regMessageBody, TCB.ipcBadgeView_eq_opt]
      unfold performReceiveCallDelivered
      rw [receiveCallMidW_false_noLend, Architecture.regMessageFrameW_eq]
      exact writeDeliveredFrameIfReady_of_ready _ _ _
        (storeReceiveCallReady_ready_of_tcb st endpointId receiver rid d0 rt hRTo hRS).forall

/-- **The no-link take that succeeds is the written take**: asking only the
caller's shape and that the specification's receive succeeded (`hD`), the
receive is the written take (`receiveCallNoLinkTake_ok_eq`) and the hand-off
finds no caller dequeued.  The receiver may be the caller. -/
theorem receiveCallNoLinkTake_ok_take (st S0 : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (receiver : SeLe4n.ThreadId) (replyId : Option SeLe4n.ReplyId)
    (core : CoreId) (s d0 : SeLe4n.ThreadId) (sTcb : TCB) (sgi0 : Option (CoreId × SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : callerLinksNoReply sTcb replyId.isSome = true)
    (hD : endpointReceiveDualOnCore endpointId receiver replyId core st = (S0, .ok (d0, sgi0))) :
    endpointReceiveDualOnCore endpointId receiver replyId core st =
        (receiveCallNoLinkTakeState st endpointId s sTcb receiver, .ok (s, none)) ∧
      rendezvousDequeuedCall (receiveCallNoLinkTakeState st endpointId s sTcb receiver) s =
        false := by
  have hEp : st.getEndpoint? endpointId = some ep :=
    (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  obtain ⟨rfl, rfl, hS0, ⟨t0, hP⟩, -⟩ :=
    receiveCallNoLinkTake_ok_eq (receiver := receiver) hEp hH hTs hNC hD
  refine ⟨by rw [hD, hS0], ?_⟩
  unfold receiveCallNoLinkTakeState
  generalize storePopHead st endpointId d0 = P at *
  generalize blockedSenderMessage P d0 sTcb = msg
  have hRes : d0.isReserved = false := by
    unfold lookupTcb at hP; cases h : d0.isReserved <;> simp_all
  have hPs := getTcb?_of_lookupTcb _ _ _ hP
  have hXs : ((P.updateTcb d0 receiverReady).updateTcb d0 (TCB.inactiveAfterCall true)).getTcb?
      d0 = some (TCB.inactiveAfterCall true (receiverReady t0)) := by
    rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.mapTcbInPlace_getTcb?_self,
      SystemState.updateTcb_eq_mapTcbInPlace, SystemState.mapTcbInPlace_getTcb?_self, hPs]
    rfl
  generalize (P.updateTcb d0 receiverReady).updateTcb d0 (TCB.inactiveAfterCall true) = X at *
  by_cases hd : receiver = d0
  · have hL : lookupTcb (X.updateTcb receiver (callReceiverTcb msg)) d0 =
        (X.getTcb? d0).map (callReceiverTcb msg) := by
      simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte]
      rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getTcb?_mapTcbInPlace,
        ite_eq_left hd]
    unfold rendezvousDequeuedCall
    rw [hL]
    cases X.getTcb? d0 <;> simp [callReceiverTcb]
  · have hL : lookupTcb (X.updateTcb receiver (callReceiverTcb msg)) d0 = X.getTcb? d0 := by
      simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte]
      rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getTcb?_mapTcbInPlace,
        ite_eq_right hd]
    unfold rendezvousDequeuedCall
    rw [hL, hXs]
    rfl

/-- **The receive's no-link take, delivered**: the caller popped, stored `.ready`
and made `Inactive` (none of its registers written, as seL4's `receiveIPC`), the
receiver made ready, and the six words of the delivered frame -- read from the
caller's saved registers before any write -- written into the receiver's saved
registers.  No message is built, no thread is woken. -/
@[noinline] def performReceiveCallNoLinkDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (receiver : SeLe4n.ThreadId)
    (w0 w1 w2 w3 w4 w5 : UInt64) : SystemState :=
  let X := ((storePopHead st endpointId s).updateTcb
    s receiverReady).updateTcb s (TCB.inactiveAfterCall true)
  (X.updateTcb receiver receiverReady).mapTcbInPlace
    receiver (withFrameWords w0 w1 w2 w3 w4 w5)

/-- **The no-link take that succeeds, delivered**: as the
linked take's (`receiveCallTake_delivered_ok`), with no in-place guard asked (see
`receiveTake_delivered_ok`). -/
theorem receiveCallNoLinkTake_delivered_ok (st S1 : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId) (core : CoreId) (s d : SeLe4n.ThreadId) (sTcb : TCB)
    (len : Nat) (summary : CapTransferSummary)
    (sgi : Option (CoreId × SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : callerLinksNoReply sTcb replyId.isSome = true)
    (hS : BlockedSenderShort st endpointId s sTcb len)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver replyId core st =
      (S1, .ok (d, summary, sgi)))  :
    let f := Architecture.regMessageFrame SeLe4n.arm64DefaultLayout sTcb.registerContext
      len sTcb.ipcBadgeView
    rendezvousDequeuedCall S1 d = false ∧
      Architecture.stageDeliveredMessage S1 receiver summary.capInfo =
      performReceiveCallNoLinkDelivered st endpointId s receiver
        f.x0 f.x1 f.x2 f.x3 f.x4 f.x5 := by
  intro f
  have hEp : st.getEndpoint? endpointId = some ep :=
    (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, hEp, Option.bind_some, hH]
  have hReq : receiveCapRequest st endpointId = none := by
    unfold receiveCapRequest
    rw [hSnd]
    simp only [hTs]
    exact hS.1
  unfold endpointReceiveDualWithCapsOnCore at h1
  simp only [hSnd, hReq, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h1
  split at h1
  · cases h1
  · rename_i S0 d0 sgi0 hDual
    have hTC : receiveTransferCaps none endpointId (receiverCapTarget? st receiver) S0 =
        .ok ({ results := #[] }, S0) := rfl
    rw [hTC] at h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    obtain ⟨rfl, -, hS0, ⟨t0, hP⟩, ⟨rt, hW⟩⟩ :=
      receiveCallNoLinkTake_ok_eq (receiver := receiver) hEp hH hTs hNC hDual
    have hMsg := hS.2
    rw [CapTransferSummary.capInfo_empty]
    unfold performReceiveCallNoLinkDelivered
    unfold receiveCallNoLinkTakeState at hS0
    generalize storePopHead st endpointId d0 = P at *
    generalize blockedSenderMessage P d0 sTcb = msg at *
    have hRes : d0.isReserved = false := by
      unfold lookupTcb at hP; cases h : d0.isReserved <;> simp_all
    have hPs := getTcb?_of_lookupTcb _ _ _ hP
    have hXs : ((P.updateTcb d0 receiverReady).updateTcb d0 (TCB.inactiveAfterCall true)).getTcb?
        d0 = some (TCB.inactiveAfterCall true (receiverReady t0)) := by
      rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.mapTcbInPlace_getTcb?_self,
        SystemState.updateTcb_eq_mapTcbInPlace, SystemState.mapTcbInPlace_getTcb?_self, hPs]
      rfl
    generalize (P.updateTcb d0 receiverReady).updateTcb d0 (TCB.inactiveAfterCall true) = X at *
    have hDQ : rendezvousDequeuedCall S0 d0 = false := by
      by_cases hd : receiver = d0
      · have hL : lookupTcb S0 d0 = (X.getTcb? d0).map (callReceiverTcb msg) := by
          rw [hS0]
          simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte]
          rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getTcb?_mapTcbInPlace,
            ite_eq_left hd]
        unfold rendezvousDequeuedCall
        rw [hL]
        cases X.getTcb? d0 <;> simp [callReceiverTcb]
      · have hL : lookupTcb S0 d0 = X.getTcb? d0 := by
          rw [hS0]
          simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte]
          rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getTcb?_mapTcbInPlace,
            ite_eq_right hd]
        unfold rendezvousDequeuedCall
        rw [hL, hXs]
        rfl
    refine ⟨hDQ, ?_⟩
    have hWr := getTcb?_of_lookupTcb _ _ _ hW
    have hS4 : S0 = (X.updateTcb receiver receiverReady).mapTcbInPlace receiver
        (holdMessage msg) := by
      rw [hS0, SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
        SystemState.updateTcb_eq_mapTcbInPlace _ _ _, SystemState.mapTcbInPlace_mapTcbInPlace,
        holdMessage_receiverReady]
    have hYr : (X.updateTcb receiver receiverReady).getTcb? receiver =
        some (receiverReady rt) := by
      rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
        SystemState.mapTcbInPlace_getTcb?_self, hWr]
      rfl
    have hSz : msg.registers.size ≤ 4 := by
      rw [hMsg]
      simp only [Architecture.regMessageBody_size, Architecture.regMessageLength]
      have : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
      omega
    rw [hS4, stageDeliveredMessage_holdMessage _ _ _ hSz, hMsg,
      Architecture.returnFrameOfMessage_regMessageBody]
    unfold writeDeliveredFrameIfReady
    rw [hYr]
    simp only [receiverReady, TCB.ipcState_setIpcState, ↓reduceIte]
    rfl

/-! ## A receive taking a blocked long sender -/

/-- **The receive's take of a blocked long sender, delivered**: the sender
popped, made ready and woken (none of its registers written, as seL4's
`receiveIPC`), the receiver made ready, then the sender's four inline words
(read from its saved registers before any write) written into the receiver's saved registers and its overflow words copied from
its IPC buffer into the receiver's (`deliverLongSendFrameWords`).  No message
is built. -/
@[noinline] def performReceiveDeliveredLong (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (receiver : SeLe4n.ThreadId) (core : CoreId)
    (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) (w0 w1 w2 w3 : UInt64) :
    SystemState :=
  let X := (wakeThread ((storePopHead st endpointId s).updateTcb
    s receiverReady) s core).1
  deliverLongSendFrameWords (X.updateTcb receiver receiverReady) receiver len s badgeWord badged 0 w0 w1 w2 w3

/-- **The take of a long plain sender that succeeds, delivered**: a sender
blocked by a routed capability-free send of more than four words, not a caller,
not delivering a fault and whose overflow slots all read, taken by a WithCaps
receive and hand-off that succeed: staging the receiver's message writes
`performReceiveDeliveredLong`'s state.  No in-place guard is asked (see
`receiveTake_delivered_ok`). -/
theorem receiveTakeLong_delivered_ok (st S1 : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (receiver : SeLe4n.ThreadId) (replyId : Option SeLe4n.ReplyId)
    (core : CoreId) (s d : SeLe4n.ThreadId) (sTcb : TCB) (capAddr : SeLe4n.CPtr)
    (mi : MessageInfo) (summary : CapTransferSummary) (sgi : Option (CoreId × SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : senderNotCaller sTcb = true)
    (hR : registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
        .sendLong capAddr mi ∨
      registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
        .callLong capAddr mi)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st s j = .ok w)
    (hF : sTcb.ipcFaultSend = false)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver replyId core st =
      (S1, .ok (d, summary, sgi)))  :
    rendezvousDequeuedCall S1 d = false ∧
      Architecture.stageDeliveredMessage S1 receiver summary.capInfo =
      performReceiveDeliveredLong st endpointId s receiver core
        mi.length (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 0)
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 1)
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 2)
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 3) := by
  have hEp : st.getEndpoint? endpointId = some ep :=
    (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, hEp, Option.bind_some, hH]
  have hReq : receiveCapRequest st endpointId = none := by
    unfold receiveCapRequest
    rw [hSnd]
    simp only [hTs]
    exact (blockedSender_of_routedLong st s sTcb capAddr mi hR hRead hF).1
  unfold endpointReceiveDualWithCapsOnCore at h1
  simp only [hSnd, hReq, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h1
  split at h1
  · cases h1
  · rename_i S0 d0 sgi0 hDual
    have hTC : receiveTransferCaps none endpointId (receiverCapTarget? st receiver) S0 =
        .ok ({ results := #[] }, S0) := rfl
    rw [hTC] at h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    obtain ⟨rfl, -, hS0, ⟨t0, hP⟩, ⟨rt, hW⟩⟩ := receiveTake_ok_eq (receiver := receiver) hEp hH hTs
      hNC hDual
    have hAP := ipcBufferReadsAgree_storePopHead st endpointId d0
    have hReadP : ∀ j, j < mi.length - 4 → ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr
        (storePopHead st endpointId d0) d0 j = .ok w := fun j hj => by
      rw [hAP.ipcBufferReadMr]; exact hRead j hj
    obtain ⟨_, hMsg⟩ := blockedSender_of_routedLong _ d0 sTcb capAddr mi hR hReadP hF
    rw [CapTransferSummary.capInfo_empty]
    unfold performReceiveDeliveredLong
    generalize hPd : storePopHead st endpointId d0 = P at *
    generalize hmsg : blockedSenderMessage P d0 sTcb = msg at *
    have hRes : d0.isReserved = false := by
      unfold lookupTcb at hP; cases h : d0.isReserved <;> simp_all
    have hPs := getTcb?_of_lookupTcb _ _ _ hP
    have hQs : (P.updateTcb d0 receiverReady).getTcb? d0 = some (receiverReady t0) := by
      rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.mapTcbInPlace_getTcb?_self, hPs]
      rfl
    have hFQ : (P.updateTcb d0 receiverReady).objects.findsKey d0.toObjId = true :=
      ObjectStore.findsKey_of_getElem? ((SystemState.getTcb?_eq_some_iff _ _ _).mp hQs)
    have hA := enqueueRunnableOnCore_agree_of_findsKey (P.updateTcb d0 receiverReady)
      (determineTargetCore (P.updateTcb d0 receiverReady) d0) d0 _ hQs rfl hFQ
    have hAY : ipcBufferReadsAgree ((wakeThread (P.updateTcb d0 receiverReady) d0 core).1.updateTcb
        receiver receiverReady) P :=
      (ipcBufferReadsAgree_updateTcb _ receiver receiverReady (fun _ => ⟨rfl, rfl⟩)).trans
        ((ipcBufferReadsAgree_wakeThread _ d0 core).trans
          (ipcBufferReadsAgree_updateTcb _ d0 receiverReady (fun _ => ⟨rfl, rfl⟩)))
    generalize hQ : P.updateTcb d0 receiverReady = Q at *
    have hWe : (wakeThread Q d0 core).1 = enqueueRunnableOnCore Q (determineTargetCore Q d0) d0 :=
      rfl
    rw [hWe] at hS0 hW hAY ⊢
    generalize enqueueRunnableOnCore Q (determineTargetCore Q d0) d0 = W1 at *
    have hDQ : rendezvousDequeuedCall S0 d0 = false := by
      by_cases hd : receiver = d0
      · have hL : lookupTcb S0 d0 = (W1.getTcb? d0).map (callReceiverTcb msg) := by
          rw [hS0]
          simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte]
          rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getTcb?_mapTcbInPlace,
            ite_eq_left hd]
        unfold rendezvousDequeuedCall
        rw [hL]
        cases W1.getTcb? d0 <;> simp [callReceiverTcb]
      · have hL : lookupTcb S0 d0 = lookupTcb W1 d0 := by
          rw [hS0]
          simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte]
          rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getTcb?_mapTcbInPlace,
            ite_eq_right hd]
        have h' : rendezvousDequeuedCall S0 d0 = rendezvousDequeuedCall W1 d0 := by
          unfold rendezvousDequeuedCall; rw [hL]
        rw [h', rendezvousDequeuedCall_of_objectsAgreeOffRunLinks hA d0]
        unfold rendezvousDequeuedCall
        simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte, hQs, receiverReady,
          TCB.ipcState_setIpcState]
    refine ⟨hDQ, ?_⟩
    have hWr := getTcb?_of_lookupTcb _ _ _ hW
    have hS4 : S0 = (W1.updateTcb receiver receiverReady).mapTcbInPlace receiver
        (holdMessage msg) := by
      rw [hS0, SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
        SystemState.updateTcb_eq_mapTcbInPlace _ _ _, SystemState.mapTcbInPlace_mapTcbInPlace,
        holdMessage_receiverReady]
    have hZr : (W1.updateTcb receiver receiverReady).getTcb? receiver =
        some (receiverReady rt) := by
      rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
        SystemState.mapTcbInPlace_getTcb?_self, hWr]
      rfl
    have hGt := (routedLong_length hR).1
    have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
    rw [hSz] at hGt
    rw [hS4, hMsg, TCB.ipcBadgeView_eq_opt,
      deliverLongSendFrameWords_eq _ _ SeLe4n.arm64DefaultLayout sTcb.registerContext _ _ _ _ 0]
    exact (deliverLongSendFrame_eq _ _ receiver d0 SeLe4n.arm64DefaultLayout sTcb.registerContext
      mi.length _ _ 0 hAY.words hSz (by omega) (fun t h => by
        rw [hZr] at h; cases h; simp only [receiverReady, TCB.ipcState_setIpcState])).symm

/-! ## A receive taking a long caller it links to no reply -/

/-- **The receive's no-link take of a long caller, delivered**: the caller
popped, stored `.ready` and made `Inactive` (none of its registers written, as
seL4's `receiveIPC`), the receiver made ready, then the caller's four inline
words (read from its saved registers before any write) written into the
receiver's saved registers and its overflow words copied from its IPC buffer
into the receiver's (`deliverLongSendFrameWords`).  No message is built, no
thread is woken. -/
@[noinline] def performReceiveCallNoLinkDeliveredLong (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId)
    (receiver : SeLe4n.ThreadId) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (w0 w1 w2 w3 : UInt64) : SystemState :=
  let X := ((storePopHead st endpointId s).updateTcb
    s receiverReady).updateTcb s (TCB.inactiveAfterCall true)
  deliverLongSendFrameWords (X.updateTcb receiver receiverReady) receiver len s badgeWord badged 0
    w0 w1 w2 w3

/-- **The no-link long take that succeeds, delivered**: as
`receiveCallNoLinkTake_delivered_ok` for a caller blocked by a routed
capability-free call of more than four words whose overflow slots all read;
staging the receiver's message writes `performReceiveCallNoLinkDeliveredLong`'s
state. -/
theorem receiveCallNoLinkTakeLong_delivered_ok (st S1 : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId) (core : CoreId) (s d : SeLe4n.ThreadId) (sTcb : TCB)
    (capAddr : SeLe4n.CPtr) (mi : MessageInfo) (summary : CapTransferSummary)
    (sgi : Option (CoreId × SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : callerLinksNoReply sTcb replyId.isSome = true)
    (hF : sTcb.ipcFaultSend = false)
    (hR : registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
        .sendLong capAddr mi ∨
      registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
        .callLong capAddr mi)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st s j = .ok w)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver replyId core st =
      (S1, .ok (d, summary, sgi)))  :
    rendezvousDequeuedCall S1 d = false ∧
      Architecture.stageDeliveredMessage S1 receiver summary.capInfo =
      performReceiveCallNoLinkDeliveredLong st endpointId s receiver
        mi.length (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 0)
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 1)
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 2)
        (Architecture.regMessageWord SeLe4n.arm64DefaultLayout sTcb.registerContext mi.length 3) := by
  have hEp : st.getEndpoint? endpointId = some ep :=
    (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, hEp, Option.bind_some, hH]
  have hReq : receiveCapRequest st endpointId = none := by
    unfold receiveCapRequest
    rw [hSnd]
    simp only [hTs]
    exact (blockedSender_of_routedLong st s sTcb capAddr mi hR hRead hF).1
  unfold endpointReceiveDualWithCapsOnCore at h1
  simp only [hSnd, hReq, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h1
  split at h1
  · cases h1
  · rename_i S0 d0 sgi0 hDual
    have hTC : receiveTransferCaps none endpointId (receiverCapTarget? st receiver) S0 =
        .ok ({ results := #[] }, S0) := rfl
    rw [hTC] at h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    obtain ⟨rfl, -, hS0, ⟨t0, hP⟩, ⟨rt, hW⟩⟩ :=
      receiveCallNoLinkTake_ok_eq (receiver := receiver) hEp hH hTs hNC hDual
    have hAP := ipcBufferReadsAgree_storePopHead st endpointId d0
    have hReadP : ∀ j, j < mi.length - 4 → ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr
        (storePopHead st endpointId d0) d0 j = .ok w := fun j hj => by
      rw [hAP.ipcBufferReadMr]; exact hRead j hj
    obtain ⟨_, hMsg⟩ := blockedSender_of_routedLong _ d0 sTcb capAddr mi hR hReadP hF
    rw [CapTransferSummary.capInfo_empty]
    unfold performReceiveCallNoLinkDeliveredLong
    unfold receiveCallNoLinkTakeState at hS0
    generalize storePopHead st endpointId d0 = P at *
    generalize blockedSenderMessage P d0 sTcb = msg at *
    have hRes : d0.isReserved = false := by
      unfold lookupTcb at hP; cases h : d0.isReserved <;> simp_all
    have hPs := getTcb?_of_lookupTcb _ _ _ hP
    have hXs : ((P.updateTcb d0 receiverReady).updateTcb d0 (TCB.inactiveAfterCall true)).getTcb?
        d0 = some (TCB.inactiveAfterCall true (receiverReady t0)) := by
      rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.mapTcbInPlace_getTcb?_self,
        SystemState.updateTcb_eq_mapTcbInPlace, SystemState.mapTcbInPlace_getTcb?_self, hPs]
      rfl
    have hAX : ipcBufferReadsAgree
        ((P.updateTcb d0 receiverReady).updateTcb d0 (TCB.inactiveAfterCall true)) P :=
      (ipcBufferReadsAgree_updateTcb _ d0 (TCB.inactiveAfterCall true) (fun _ => ⟨rfl, rfl⟩)).trans
        (ipcBufferReadsAgree_updateTcb _ d0 receiverReady (fun _ => ⟨rfl, rfl⟩))
    generalize (P.updateTcb d0 receiverReady).updateTcb d0 (TCB.inactiveAfterCall true) = X at *
    have hDQ : rendezvousDequeuedCall S0 d0 = false := by
      by_cases hd : receiver = d0
      · have hL : lookupTcb S0 d0 = (X.getTcb? d0).map (callReceiverTcb msg) := by
          rw [hS0]
          simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte]
          rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getTcb?_mapTcbInPlace,
            ite_eq_left hd]
        unfold rendezvousDequeuedCall
        rw [hL]
        cases X.getTcb? d0 <;> simp [callReceiverTcb]
      · have hL : lookupTcb S0 d0 = X.getTcb? d0 := by
          rw [hS0]
          simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte]
          rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getTcb?_mapTcbInPlace,
            ite_eq_right hd]
        unfold rendezvousDequeuedCall
        rw [hL, hXs]
        rfl
    refine ⟨hDQ, ?_⟩
    have hWr := getTcb?_of_lookupTcb _ _ _ hW
    have hS4 : S0 = (X.updateTcb receiver receiverReady).mapTcbInPlace receiver
        (holdMessage msg) := by
      rw [hS0, SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
        SystemState.updateTcb_eq_mapTcbInPlace _ _ _, SystemState.mapTcbInPlace_mapTcbInPlace,
        holdMessage_receiverReady]
    have hYr : (X.updateTcb receiver receiverReady).getTcb? receiver =
        some (receiverReady rt) := by
      rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
        SystemState.mapTcbInPlace_getTcb?_self, hWr]
      rfl
    have hGt := (routedLong_length hR).1
    have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
    rw [hSz] at hGt
    have hAY : ipcBufferReadsAgree (X.updateTcb receiver receiverReady) P :=
      (ipcBufferReadsAgree_updateTcb _ receiver receiverReady (fun _ => ⟨rfl, rfl⟩)).trans hAX
    rw [hS4, hMsg, TCB.ipcBadgeView_eq_opt,
      deliverLongSendFrameWords_eq _ _ SeLe4n.arm64DefaultLayout sTcb.registerContext _ _ _ _ 0]
    exact (deliverLongSendFrame_eq _ _ receiver d0 SeLe4n.arm64DefaultLayout sTcb.registerContext
      mi.length _ _ 0 hAY.words hSz (by omega) (fun t h => by
        rw [hYr] at h; cases h; simp only [receiverReady, TCB.ipcState_setIpcState])).symm

/-! ## A receive taking a queued fault it links to no reply -/

/-- **The receive's no-link take of a queued fault, delivered**: the faulting
caller popped, stored `.ready` and made `Inactive`, keeping its fault (seL4's
`receiveIPC` leaves a fault it links to no reply `Inactive`), the receiver made
ready, then the fault delivered in place from the caller's fault words
(`deliverFaultFrame`), read before any write.  No thread is woken. -/
@[noinline] def performFaultReceiveNoLinkDelivered (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId)
    (receiver : SeLe4n.ThreadId) (badgeWord : SeLe4n.Badge) (badged : Bool) (k : Nat)
    (flag : Bool) (w0 w1 : UInt64) (lk : UInt64)
    (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) : SystemState :=
  let X := ((storePopHead st endpointId s).updateTcb
    s receiverReady).updateTcb s (TCB.inactiveAfterCall true)
  deliverFaultFrame (X.updateTcb receiver receiverReady) receiver badgeWord badged k flag w0 w1 lk
    ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7

/-- **The no-link fault take that succeeds, delivered**: the
faulting caller popped, stored `.ready` and made `Inactive`, the rendezvous
handing off nothing, then the fault written from the caller's fault words
(`performFaultReceiveNoLinkDelivered`), asking only the caller's shape; every slot
fact the in-place guard asked follows from the specification's success
(`receiveCallNoLinkTake_ok_eq`). -/
theorem receiveFaultNoLinkTake_delivered_ok (st S1 : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId) (core : CoreId) (s d : SeLe4n.ThreadId) (sTcb : TCB)
    (f : Fault) (summary : CapTransferSummary) (sgi : Option (CoreId × SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : callerLinksNoReply sTcb replyId.isSome = true)
    (hF : sTcb.ipcFaultSend = true) (hf : sTcb.faultWords.fault? = some f)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver replyId core st =
      (S1, .ok (d, summary, sgi)))  :
    rendezvousDequeuedCall S1 d = false ∧
      Architecture.stageDeliveredMessage S1 receiver summary.capInfo =
      performFaultReceiveNoLinkDelivered st endpointId s receiver
        (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.faultKind sTcb.faultFlag
        sTcb.faultWord0 sTcb.faultWord1 sTcb.faultLookup sTcb.faultIp sTcb.faultSp sTcb.faultLr
        sTcb.faultSpsr sTcb.faultX0 sTcb.faultX1 sTcb.faultX2 sTcb.faultX3 sTcb.faultX4
        sTcb.faultX5 sTcb.faultX6 sTcb.faultX7 := by
  have hEp : st.getEndpoint? endpointId = some ep :=
    (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, hEp, Option.bind_some, hH]
  have hReq : receiveCapRequest st endpointId = none := by
    unfold receiveCapRequest
    rw [hSnd]
    simp only [hTs, blockedSenderCapRequest, hF, ↓reduceIte]
  unfold endpointReceiveDualWithCapsOnCore at h1
  simp only [hSnd, hReq, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h1
  split at h1
  · cases h1
  · rename_i S0 d0 sgi0 hDual
    have hTC : receiveTransferCaps none endpointId (receiverCapTarget? st receiver) S0 =
        .ok ({ results := #[] }, S0) := rfl
    rw [hTC] at h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    obtain ⟨rfl, -, hS0, ⟨t0, hP⟩, ⟨rt, hW⟩⟩ :=
      receiveCallNoLinkTake_ok_eq (receiver := receiver) hEp hH hTs hNC hDual
    have hMsg : blockedSenderMessage (storePopHead st endpointId d0) d0
        sTcb = faultMessage f sTcb.faultWords.context
          (SeLe4n.Badge.opt (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged) := by
      unfold blockedSenderMessage blockedSenderMessageOf
      rw [ite_eq_left hF, TCB.pendingFault]
      unfold ThreadFaultWords.decode
      rw [hf]
      rfl
    rw [CapTransferSummary.capInfo_empty]
    unfold performFaultReceiveNoLinkDelivered
    unfold receiveCallNoLinkTakeState at hS0
    generalize storePopHead st endpointId d0 = P at *
    generalize blockedSenderMessage P d0 sTcb = msg at *
    have hRes : d0.isReserved = false := by
      unfold lookupTcb at hP; cases h : d0.isReserved <;> simp_all
    have hPs := getTcb?_of_lookupTcb _ _ _ hP
    have hXs : ((P.updateTcb d0 receiverReady).updateTcb d0 (TCB.inactiveAfterCall true)).getTcb?
        d0 = some (TCB.inactiveAfterCall true (receiverReady t0)) := by
      rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.mapTcbInPlace_getTcb?_self,
        SystemState.updateTcb_eq_mapTcbInPlace, SystemState.mapTcbInPlace_getTcb?_self, hPs]
      rfl
    generalize (P.updateTcb d0 receiverReady).updateTcb d0 (TCB.inactiveAfterCall true) = X at *
    have hDQ : rendezvousDequeuedCall S0 d0 = false := by
      by_cases hd : receiver = d0
      · have hL : lookupTcb S0 d0 = (X.getTcb? d0).map (callReceiverTcb msg) := by
          rw [hS0]
          simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte]
          rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getTcb?_mapTcbInPlace,
            ite_eq_left hd]
        unfold rendezvousDequeuedCall
        rw [hL]
        cases X.getTcb? d0 <;> simp [callReceiverTcb]
      · have hL : lookupTcb S0 d0 = X.getTcb? d0 := by
          rw [hS0]
          simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte]
          rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getTcb?_mapTcbInPlace,
            ite_eq_right hd]
        unfold rendezvousDequeuedCall
        rw [hL, hXs]
        rfl
    refine ⟨hDQ, ?_⟩
    have hWr := getTcb?_of_lookupTcb _ _ _ hW
    have hS4 : S0 = (X.updateTcb receiver receiverReady).mapTcbInPlace receiver
        (holdMessage msg) := by
      rw [hS0, SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
        SystemState.updateTcb_eq_mapTcbInPlace _ _ _, SystemState.mapTcbInPlace_mapTcbInPlace,
        holdMessage_receiverReady]
    have hYr : (X.updateTcb receiver receiverReady).getTcb? receiver =
        some (receiverReady rt) := by
      rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
        SystemState.mapTcbInPlace_getTcb?_self, hWr]
      rfl
    rw [hS4, hMsg]
    exact (deliverFaultFrame_eq _ receiver sTcb.faultWords f hf _ _
      ⟨_, hYr, by simp only [receiverReady, TCB.ipcState_setIpcState]⟩).symm

end SeLe4n.Kernel
