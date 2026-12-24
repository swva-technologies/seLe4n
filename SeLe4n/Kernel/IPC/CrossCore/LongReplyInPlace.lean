-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.LongReceiveInPlace

/-!
# A reply of more than four words, written in place

A reply whose message runs past the inline words is decoded as the entry
decodes it (`longMessageDecode`): the inline words in the replier's saved
registers, the rest in its IPC buffer.  When every write of the reply stays in
its slot (`replyWakesInPlace`), the reply here wakes the caller holding no
message, runs the server's priority walk, then writes the inline words into
the caller's saved registers and copies the overflow words from the replier's
IPC buffer into the caller's, word by word (`deliverLongSendFrame`), as seL4's
`doReplyTransfer` copies them (`copyMRs`).  No message is built
(`performReplyRendezvous_eq_deliveredLong`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood SeLe4n.Kernel.Concurrency
open Architecture.RegisterDecode
open Architecture.SyscallArgDecode

/-- The decode a long message's frame reads to: the inline words and then its
overflow slots' words, as `sid` (a reply, a reply-receive, or a send or a call
transferring capabilities). -/
def longMessageDecode (sid : SyscallId) (st : SystemState) (tid : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo) : SyscallDecodeResult :=
  { capAddr, msgInfo := mi, syscallId := sid,
    msgRegs := Architecture.regMessageRegs SeLe4n.arm64DefaultLayout rf ++
      (overflowRegsFrom st tid 0 (mi.length - 4)).toArray,
    inlineCount := 4, overflowCount := mi.length - 4 ,
    canReply := Syscall.wordCanReply (readRegWord rf SeLe4n.arm64DefaultLayout.syscallNumReg),
    replyCPtr := SeLe4n.CPtr.ofWord (readRegWord rf SeLe4n.arm64DefaultLayout.replyReg)}

@[simp] theorem longMessageDecode_overflowCount (sid : SyscallId) (st : SystemState)
    (tid : SeLe4n.ThreadId) (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr)
    (mi : MessageInfo) : (longMessageDecode sid st tid rf capAddr mi).overflowCount = mi.length - 4 :=
  rfl

/-- What a long reply, reply-receive or capability-carrying send or call pins
about the decode, any of the routes. -/
theorem decodeSyscallArgsFromState_of_routedReplyLongAny (st : SystemState)
    (tid : SeLe4n.ThreadId) (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (sid : SyscallId)
    (hR : (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyLong capAddr mi ∧
        sid = .reply) ∨
      (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyRecvLong capAddr mi ∧
        sid = .replyRecv) ∨
      (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .transferring sid capAddr mi ∧
        4 < mi.length)) :
    SeLe4n.arm64DefaultLayout.msgRegs.size < mi.length ∧ mi.length ≤ maxMessageRegisters ∧
    decodeSyscallArgsFromState opCode st tid SeLe4n.arm64DefaultLayout rf 32 =
      mergeOverflowWords st tid
        { capAddr, msgInfo := mi, syscallId := sid,
          msgRegs := SeLe4n.arm64DefaultLayout.msgRegs.map (readReg rf),
          inlineCount := SeLe4n.arm64DefaultLayout.msgRegs.size, overflowCount := 0 ,
          canReply := Syscall.wordCanReply (readRegWord rf SeLe4n.arm64DefaultLayout.syscallNumReg),
          replyCPtr := SeLe4n.CPtr.ofWord (readRegWord rf SeLe4n.arm64DefaultLayout.replyReg)} := by
  rcases hR with ⟨hR, rfl⟩ | ⟨hR, rfl⟩ | ⟨hR, hGt⟩
  · exact decodeSyscallArgsFromState_of_routedReplyLong st tid _ rf 32 capAddr mi hR
  · exact decodeSyscallArgsFromState_of_routedReplyRecvLong st tid _ rf 32 capAddr mi hR
  · obtain ⟨-, -, hMax, -, hLong⟩ :=
      decodeSyscallArgsFromState_of_routedTransferring st tid _ rf 32 sid capAddr mi hR
    exact ⟨hGt, hMax, hLong hGt⟩

/-- **A routed long reply whose overflow slots all read decodes** to the
inline words and then those slots' words (`longMessageDecode`). -/
theorem decodeSyscallArgsFromState_of_routedReplyLong_ok (st : SystemState)
    (tid : SeLe4n.ThreadId) (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (sid : SyscallId)
    (hR : (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyLong capAddr mi ∧
        sid = .reply) ∨
      (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyRecvLong capAddr mi ∧
        sid = .replyRecv) ∨
      (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .transferring sid capAddr mi ∧
        4 < mi.length))
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w) :
    decodeSyscallArgsFromState opCode st tid SeLe4n.arm64DefaultLayout rf 32 =
      .ok (longMessageDecode sid st tid rf capAddr mi) := by
  obtain ⟨_, _, hDec⟩ := decodeSyscallArgsFromState_of_routedReplyLongAny st tid rf capAddr mi sid hR
  have hRd : syscallReadsOverflow sid = true := by
    rcases hR with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hR, -⟩
    · rfl
    · rfl
    · rcases (decodeSyscallArgsFromState_of_routedTransferring st tid _ rf 32 sid capAddr mi
        hR).1 with rfl | rfl <;> rfl
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  have hM := mapM_readOverflowWord st tid (mi.length - 4) 0
    (fun j _ h2 => hRead j (by omega))
  rw [hDec]
  unfold mergeOverflowWords
  simp only [hRd, ↓reduceIte,
    Array.size_map, hSz, List.range_eq_range', hM, overflowRegsFrom_eq_map, List.map_map,
    pure, Except.pure, longMessageDecode]
  rfl

/-- …and one with an overflow slot that does not read is clamped to its inline
words (`clampedFrameDecode`), as seL4 clamps a message with no IPC buffer. -/
theorem decodeSyscallArgsFromState_of_routedReplyLong_clamped (st : SystemState)
    (tid : SeLe4n.ThreadId) (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (sid : SyscallId)
    (hR : (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyLong capAddr mi ∧
        sid = .reply) ∨
      (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyRecvLong capAddr mi ∧
        sid = .replyRecv) ∨
      (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .transferring sid capAddr mi ∧
        4 < mi.length))
    (j : Nat) (hj : j < mi.length - 4) (e : Architecture.IpcBufferRead.IpcBufferReadError)
    (h0 : Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .error e) :
    decodeSyscallArgsFromState opCode st tid SeLe4n.arm64DefaultLayout rf 32 =
      .ok (clampedFrameDecode sid rf capAddr mi) := by
  obtain ⟨hGt, _, hDec⟩ := decodeSyscallArgsFromState_of_routedReplyLongAny st tid rf capAddr mi sid hR
  have hRd : syscallReadsOverflow sid = true := by
    rcases hR with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hR, -⟩
    · rfl
    · rfl
    · rcases (decodeSyscallArgsFromState_of_routedTransferring st tid _ rf 32 sid capAddr mi
        hR).1 with rfl | rfl <;> rfl
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  rw [hSz] at hGt
  rw [hDec]
  rw [mergeOverflowWords_clamped st tid rf _ capAddr mi hRd
    ⟨_, by rw [List.range_eq_range']
           exact mapM_readOverflowWord_error st tid (mi.length - 4) 0
             ⟨j, e, Nat.zero_le _, by omega, h0⟩⟩]

/-- A long reply's message, read as the decode reads it, is its inline words
and then the words its IPC buffer holds (`longSendMessage`). -/
theorem longMessageDecode_message (sid : SyscallId) (st : SystemState) (tid : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (badge : Option SeLe4n.Badge) (hGt : 4 ≤ mi.length) (hLen : mi.length ≤ maxMessageRegisters) :
    ({ registers := extractMessageRegisters (longMessageDecode sid st tid rf capAddr mi).msgRegs mi,
       badge := badge } : IpcMessage) =
      longSendMessage SeLe4n.arm64DefaultLayout rf st tid mi.length badge := by
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  simp only [extractMessageRegisters, longSendMessage, longMessageDecode]
  congr 1
  apply Array.extract_eq_self_of_le
  simp only [Array.size_append, Architecture.regMessageRegs, Array.size_map, hSz,
    List.size_toArray, overflowRegsFrom_length]
  omega

/-! ## The reply, delivered -/

/-- The frame cut writes Replies alone, so no IPC buffer read moves. -/
theorem ipcBufferReadsAgree_cutReplyFrameOutOrSelfInPlace (X : SystemState)
    (rid : SeLe4n.ReplyId) : ipcBufferReadsAgree (cutReplyFrameOutOrSelfInPlace X rid) X :=
  cutReplyFrameOutOrSelfInPlace_induct (P := fun s => ipcBufferReadsAgree s X)
    (fun s id f h => by
      rcases storeReplyWith_cases s id f with e | e <;> rw [e]
      · exact h
      · exact (ipcBufferReadsAgree_modifyObject s id _ (fun o => by cases o <;> rfl)).trans h)
    ⟨fun _ => rfl, rfl⟩ rid

theorem ipcBufferReadsAgree_storeReplyLegReady (st : SystemState)
    (c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) :
    ipcBufferReadsAgree (storeReplyLegReady st c rid) st := by
  unfold storeReplyLegReady
  dsimp only
  generalize hS1 : st.updateTcb c receiverReady = S1
  have a1 : ipcBufferReadsAgree S1 st :=
    hS1 ▸ ipcBufferReadsAgree_updateTcb st c receiverReady (fun _ => ⟨rfl, rfl⟩)
  generalize hS2 : enqueueRunnableOnCore S1 (determineTargetCore S1 c) c = S2
  have a2 : ipcBufferReadsAgree S2 S1 :=
    hS2 ▸ ipcBufferReadsAgree_enqueueRunnableOnCore S1 _ c
  have a2' := ipcBufferReadsAgree_cutReplyFrameOutOrSelfInPlace S2 rid
  generalize cutReplyFrameOutOrSelfInPlace S2 rid = S2' at a2'
  generalize hS3 : S2'.modifyObject rid.toObjId replyConsumedObject = S3
  have a3 : ipcBufferReadsAgree S3 S2 :=
    (hS3 ▸ ipcBufferReadsAgree_modifyObject S2' rid.toObjId replyConsumedObject
      (fun o => by cases o <;> rfl)).trans a2'
  have a4 := ipcBufferReadsAgree_updateTcb S3 c (fun t => { t with replyObjectCode := 0 })
    (fun _ => ⟨rfl, rfl⟩)
  exact (a4.trans (a3.trans (a2.trans a1)))

end SeLe4n.Kernel
