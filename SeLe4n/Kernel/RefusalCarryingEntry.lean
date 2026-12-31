-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.RefusalCarryingEndpoint
import SeLe4n.Kernel.RefusalCarryingOverflowed
import SeLe4n.Kernel.RefusalCarryingReplyRecvEquations
import SeLe4n.Kernel.RefusalCarryingInvocation
import SeLe4n.Kernel.RefusalCarryingDeclassification
import SeLe4n.Kernel.Architecture.RoutedRegisterDecode
import SeLe4n.Kernel.RefusalCarryingReplyRecvAfterReply

/-!
# The checked syscall entry, refusing in the state it was refused in

WS-ZA ZA1.3.  `syscallEntryCheckedR` is `syscallEntryChecked` in the
`RefusalCarrying` form (`syscallEntryCheckedR_agrees`): the syscalls whose
arguments all sit in registers and whose checks all precede their first write
are routed on the register file to the dispatches of `RefusalCarryingDispatch`,
`RefusalCarryingEndpoint`, `RefusalCarryingReplyRecv`, `RefusalCarryingInvocation`
and `RefusalCarryingDeclassification`; every other call takes
`RefusalCarrying.ofKernel` of the specification.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture.RegisterDecode (clampedFrameDecode
  truncationMinimum_of_routedOverflowOne)

/-- **How many extra capabilities a routed frame's syscall `sid` looks up**
(`operationExtraCapCount`): bits 7..8 of its message-info word, read as the word
so the entry builds no message info; none on a receive-phase syscall. -/
@[inline] def routedExtraCapCount (sid : OperationId) (rf : SeLe4n.RegisterFile) : Nat :=
  operationExtraCapCount sid
    ((SeLe4n.readRegWord rf SeLe4n.arm64DefaultLayout.msgInfoReg >>> 7) &&& 3).toNat

/-- `routedExtraCapCount` read through `wordToNatSmall`: two bits never build a
big number. -/
@[inline] def routedExtraCapCountImpl (sid : OperationId) (rf : SeLe4n.RegisterFile) : Nat :=
  operationExtraCapCount sid
    (wordToNatSmall ((SeLe4n.readRegWord rf SeLe4n.arm64DefaultLayout.msgInfoReg >>> 7) &&& 3))

@[csimp] theorem routedExtraCapCount_eq_impl : @routedExtraCapCount = @routedExtraCapCountImpl := by
  funext sid rf; unfold routedExtraCapCount routedExtraCapCountImpl
  rw [wordToNatSmall_and _ _ (by decide)]

/-- **What a route the decode refuses answers**, read on the caller `tcb`
the entry found: a label the invoked capability's type does not take is
refused once the operand and the message's extra capabilities are looked up,
as seL4's `handleInvocation` orders `lookupCapAndSlot` and `lookupExtraCaps`
before `decodeInvocation` (`unselectedLabelAnswer`); a number naming no
syscall and a message-info refusal answer as the decode does. -/
@[inline] noncomputable def routedRefusalOf (st : SystemState) (tcb : TCB) (e : KernelError) :
    KernelError :=
  match e with
  | .invalidSyscallNumber =>
    if Syscall.wordNames (SeLe4n.readRegWord tcb.registerContext
        SeLe4n.arm64DefaultLayout.syscallNumReg) then
      unselectedLabelAnswer st tcb (SeLe4n.CPtr.ofWord (SeLe4n.readRegWord tcb.registerContext
          SeLe4n.arm64DefaultLayout.capPtrReg))
        (msgInfoWordExtraCaps (SeLe4n.readRegWord tcb.registerContext
          SeLe4n.arm64DefaultLayout.msgInfoReg))
    else .invalidSyscallNumber
  | e => e

/-- A routed frame's count is that of any decode of its frame. -/
theorem routedExtraCapCount_of_msgInfo {st : SystemState} {tid : SeLe4n.ThreadId}
    {rf : SeLe4n.RegisterFile} {sid : OperationId} {n : Nat}
    (h : ∃ decoded, SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout rf) st tid
      SeLe4n.arm64DefaultLayout rf 32 = .ok decoded ∧ decoded.msgInfo.extraCaps = n) :
    routedExtraCapCount sid rf = operationExtraCapCount sid n := by
  obtain ⟨decoded, hDec, rfl⟩ := h
  obtain ⟨mi, hM, hX, -⟩ := decodeSyscallArgsFromState_msgInfo hDec
  rw [← SeLe4n.Kernel.Architecture.RegisterDecode.decodeMsgInfoWord_readReg] at hM
  rw [hX, decodeMsgInfoWord_extraCaps hM]
  rfl

/-- A routed frame's count is its decode's. -/
theorem routedExtraCapCount_eq {st : SystemState} {tid : SeLe4n.ThreadId}
    {rf : SeLe4n.RegisterFile} {decoded : SyscallDecodeResult} {sid : OperationId}
    (hDec : SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout rf) st tid
      SeLe4n.arm64DefaultLayout rf 32 = .ok decoded)
    (hSid : decoded.operation = sid) :
    routedExtraCapCount sid rf =
      operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps := by
  obtain ⟨mi, hM, hX, -⟩ := decodeSyscallArgsFromState_msgInfo hDec
  rw [← SeLe4n.Kernel.Architecture.RegisterDecode.decodeMsgInfoWord_readReg] at hM
  rw [hSid, hX, decodeMsgInfoWord_extraCaps hM]
  rfl

/-- WS-SX SX74.1: **a syscall that reads no overflow word keeps the length
its message-info word carries**: only the overflow merge clamps it. -/
theorem decodeSyscallArgsFromState_length_of_noOverflow {opCode : Nat} {st : SystemState}
    {tid : SeLe4n.ThreadId} {layout : SeLe4n.SyscallRegisterLayout} {regs : SeLe4n.RegisterFile}
    {n : Nat} {d : SyscallDecodeResult}
    (h : SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState opCode st tid
      layout regs n = .ok d)
    (hO : SeLe4n.Kernel.Architecture.RegisterDecode.operationReadsOverflow d.operation = false) :
    d.msgInfo.length = SeLe4n.Kernel.Architecture.RegisterDecode.msgInfoWordLength
      (SeLe4n.readRegWord regs layout.msgInfoReg) := by
  unfold SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState at h
  cases hB : SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgs opCode layout regs n with
  | error e => simp only [hB, bind, Except.bind] at h; cases h
  | ok base =>
    have hb := decodeSyscallArgs_msgInfo hB
    rw [← SeLe4n.Kernel.Architecture.RegisterDecode.decodeMsgInfoWord_readReg] at hb
    have hL := SeLe4n.Kernel.Architecture.RegisterDecode.decodeMsgInfoWord_length hb
    simp only [hB, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h; exact hL
    · split at h
      · rename_i hR
        split at h
        · cases h; simp at hO; rw [hO] at hR; cases hR
        · cases h; simp [SeLe4n.Kernel.Architecture.RegisterDecode.clampToInline] at hO
          rw [hO] at hR; cases hR
      · cases h; exact hL

/-- A route that carries a message info counts its extra capabilities as the
routed frame does: the arm reads the count off the route's message info, the
entry's specification off the register word. -/
theorem routedExtraCapCount_of_route {rf : SeLe4n.RegisterFile}
    {r : SeLe4n.Kernel.Architecture.RegisterDecode.RegisterRoutedSyscall} {capAddr : SeLe4n.CPtr}
    {msgInfo : MessageInfo} (sid : OperationId)
    (h : SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall opCode
      SeLe4n.arm64DefaultLayout rf 32 = r)
    (hr : r = .send capAddr msgInfo ∨ r = .call capAddr msgInfo ∨ r = .reply capAddr msgInfo ∨
      r = .replyRecv capAddr msgInfo ∨ r = .sendLong capAddr msgInfo ∨
      r = .callLong capAddr msgInfo ∨ r = .replyLong capAddr msgInfo ∨
      r = .replyRecvLong capAddr msgInfo ∨ ∃ sid, r = .transferring sid capAddr msgInfo) :
    operationExtraCapCount sid msgInfo.extraCaps = routedExtraCapCount sid rf := by
  unfold routedExtraCapCount
  rw [decodeMsgInfoWord_extraCaps
    (SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall_msgInfo_decode _ _ _ h hr)]

/-- **A thread's routed send or call is its frame's blocked-sender route**: the
entry routes on the operation the thread selected (`threadOperationCode`), a
rendezvous reads the same frame as a blocked sender's (`blockedSenderCode`), and
a send or a call is the code the frame's syscall word names
(`blockedSenderCode_of_threadOperationCode`). -/
theorem blockedSenderRoute_of_thread {st : SystemState} {tid : SeLe4n.ThreadId}
    {rf : SeLe4n.RegisterFile} {r : SeLe4n.Kernel.Architecture.RegisterDecode.RegisterRoutedSyscall}
    (h : SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout rf) SeLe4n.arm64DefaultLayout rf 32 = r)
    (hc : threadOperationCode st tid SeLe4n.arm64DefaultLayout rf = OperationId.send.toNat ∨
      threadOperationCode st tid SeLe4n.arm64DefaultLayout rf = OperationId.call.toNat) :
    SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout rf) SeLe4n.arm64DefaultLayout rf 32 = r := by
  rw [blockedSenderCode_of_threadOperationCode hc]; exact h

/-- A thread's routed send, short or long, is its frame's blocked-sender route
(a route reached only under the send's code, `registerRoutedSyscall_code_of_send`). -/
theorem blockedSenderRoute_of_send {st : SystemState} {tid : SeLe4n.ThreadId}
    {rf : SeLe4n.RegisterFile} {r : SeLe4n.Kernel.Architecture.RegisterDecode.RegisterRoutedSyscall}
    {capAddr : SeLe4n.CPtr} {msgInfo : MessageInfo}
    (h : SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout rf) SeLe4n.arm64DefaultLayout rf 32 = r)
    (hr : r = .send capAddr msgInfo ∨ r = .sendLong capAddr msgInfo) :
    SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout rf) SeLe4n.arm64DefaultLayout rf 32 = r :=
  by rcases hr with rfl | rfl
     · exact blockedSenderRoute_of_thread h (.inl (SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall_code_of_send (.inl h)))
     · exact blockedSenderRoute_of_thread h (.inl (SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall_code_of_send (.inr (.inl h))))

/-- A thread's routed call, short or long, is its frame's blocked-sender route
(`registerRoutedSyscall_code_of_call`). -/
theorem blockedSenderRoute_of_call {st : SystemState} {tid : SeLe4n.ThreadId}
    {rf : SeLe4n.RegisterFile} {r : SeLe4n.Kernel.Architecture.RegisterDecode.RegisterRoutedSyscall}
    {capAddr : SeLe4n.CPtr} {msgInfo : MessageInfo}
    (h : SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout rf) SeLe4n.arm64DefaultLayout rf 32 = r)
    (hr : r = .call capAddr msgInfo ∨ r = .callLong capAddr msgInfo) :
    SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout rf) SeLe4n.arm64DefaultLayout rf 32 = r :=
  by rcases hr with rfl | rfl
     · exact blockedSenderRoute_of_thread h (.inr (SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall_code_of_call (.inl h)))
     · exact blockedSenderRoute_of_thread h (.inr (SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall_code_of_call (.inr (.inl h))))

/-- A thread's routed capability-carrying send or call is its frame's
blocked-sender route (`registerRoutedSyscall_code_of_transferring`). -/
theorem blockedSenderRoute_of_transferring {st : SystemState} {tid : SeLe4n.ThreadId}
    {rf : SeLe4n.RegisterFile} {sid : OperationId} {capAddr : SeLe4n.CPtr} {msgInfo : MessageInfo}
    (h : SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout rf) SeLe4n.arm64DefaultLayout rf 32 =
        .transferring sid capAddr msgInfo)
    (hs : sid = .send ∨ sid = .call) :
    SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout rf) SeLe4n.arm64DefaultLayout rf 32 =
        .transferring sid capAddr msgInfo := by
  have hc := SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall_code_of_transferring h
  exact blockedSenderRoute_of_thread h (by rcases hs with rfl | rfl <;> simp [hc])

/-- A receive looks no extra capability up. -/
theorem routedExtraCapCount_receive (rf : SeLe4n.RegisterFile) :
    routedExtraCapCount .receive rf = 0 := rfl

/-- `syscallEntryChecked`, refusing in the state it was handed
(`syscallEntryCheckedR_agrees`), on the hardware's register layout
(`arm64DefaultLayout`, 32 registers).  A signal, wait, yield, capability-free send or call,
reply, receive, capability invocation (`routedInvocation`), or declassification or
audit call (`routedAudited`) whose arguments all sit in registers is routed on the
register file
itself (`registerRoutedSyscall`),
before any decode record exists: the decode writes nothing, so its dispatch is
handed the entry's own state and refuses in it.  Every other call keeps the
specification's form.

A specification: the compiled entry runs the continued form
(`syscallEntryCheckedK`, compiled as `syscallEntryRoutedK`), so no code is
generated for it. -/
noncomputable def syscallEntryCheckedR (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) : RefusalCarrying Unit :=
  fun st =>
    if isInsecureDefaultContext ctx then .error (.policyDenied, st)
    else
    match st.scheduler.currentOnCore executingCore with
    | none => .error (.illegalState, st)
    | some tid =>
      -- `lookupThreadRegisterContext`, read in place: its `.ok (regs, st)` is
      -- two cells this match never needs.
      match st.getObject? tid.toObjId with
      | some (.tcb tcb) =>
        match SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
                (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
                SeLe4n.arm64DefaultLayout tcb.registerContext 32 with
        | .signal capAddr =>
          dispatchSignalCheckedR ctx capAddr tid executingCore (routedExtraCapCount .notificationSignal tcb.registerContext) st
        | .wait capAddr =>
          dispatchWaitCheckedR ctx capAddr tid executingCore (routedExtraCapCount .notificationWait tcb.registerContext) st
        -- WS-ZA ZA4.3: a yield reads no operand and checks nothing a write
        -- precedes, so a refusal is in the entry's own state.
        | .yield =>
          match yieldOnCoreR st executingCore with
          | .error r => .error r
          | .ok st' => .ok ((), st')
        -- WS-ZA ZA4.7: a send with no capabilities to transfer checks
        -- everything before its first write.
        | .send capAddr msgInfo =>
          dispatchSendCheckedR ctx capAddr SeLe4n.arm64DefaultLayout tcb.registerContext msgInfo.length
            tid executingCore (routedExtraCapCount .send tcb.registerContext) st
        -- WS-ZA ZA4.7: a call with no capabilities to transfer.
        | .call capAddr msgInfo =>
          dispatchCallCheckedR ctx capAddr SeLe4n.arm64DefaultLayout tcb.registerContext msgInfo.length
            tid executingCore (routedExtraCapCount .call tcb.registerContext) st
        -- WS-ZA ZA4.7: a reply; one whose checks all pass before its first
        -- write writes in place.
        | .reply capAddr msgInfo =>
          dispatchReplyCheckedR ctx capAddr SeLe4n.arm64DefaultLayout tcb.registerContext msgInfo.length
            msgInfo.extraCaps msgInfo.label tid executingCore (routedExtraCapCount .reply tcb.registerContext) st
        -- WS-ZA ZA4.7: a receive, with or without a reply object; one that
        -- blocks checks everything, the reply object included, before its
        -- first write.
        | .receive capAddr canReply replyAddr =>
          dispatchReceiveCheckedR ctx capAddr canReply replyAddr tid executingCore (routedExtraCapCount .receive tcb.registerContext) st
        -- WS-ZA ZA4.7: a reply-receive; one that answers a caller blocked on
        -- this server and then blocks writes in place, after every check.
        | .replyRecv capAddr msgInfo =>
          dispatchReplyRecvCheckedR ctx capAddr SeLe4n.arm64DefaultLayout tcb.registerContext msgInfo.length
            msgInfo.extraCaps msgInfo.label tid executingCore (routedExtraCapCount .replyRecv tcb.registerContext) st
        -- WS-ZA ZA5.1: a capability invocation outside IPC, its arguments
        -- read from the caller's registers.
        | .invoke sid capAddr =>
          dispatchInvocationCheckedR ctx sid capAddr tcb.registerContext tid executingCore (routedExtraCapCount sid tcb.registerContext) st
        -- WS-ZA ZA5.2, ZA5.5: a scheduling-context configure or a service
        -- register, its fifth word read from overflow slot 0 of the caller's
        -- IPC buffer.  The read writes nothing, so the dispatch is handed the
        -- entry's own state.
        | .overflowOne sid capAddr =>
          SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0
            (fun _ => dispatchShortArgsCheckedR sid capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext) st)
            (fun w =>
              dispatchOverflowOneCheckedR ctx sid capAddr tcb.registerContext w tid executingCore (routedExtraCapCount sid tcb.registerContext) st)
        -- WS-ZA ZA6.35: a send of more than four words.  Its overflow slots lie
        -- in the frame of the caller's IPC buffer (`lookupIPCBuffer`), so the
        -- decode reads them all exactly when it reads slot 0
        -- (`ipcBufferOverflowReadable`), and the send's arm copies the words in
        -- place.
        | .sendLong capAddr msgInfo =>
            SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0
              (fun _ => dispatchSendCheckedR ctx capAddr SeLe4n.arm64DefaultLayout
                tcb.registerContext 4 tid executingCore (routedExtraCapCount .send tcb.registerContext) st)
              (fun _ =>
                    dispatchSendCheckedR ctx capAddr SeLe4n.arm64DefaultLayout tcb.registerContext
                      msgInfo.length tid executingCore (routedExtraCapCount .send tcb.registerContext) st)
        -- A call of more than four words: read as the long send's,
        -- the call's arm copying the words in place.
        | .callLong capAddr msgInfo =>
            SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0
              (fun _ => dispatchCallCheckedR ctx capAddr SeLe4n.arm64DefaultLayout
                tcb.registerContext 4 tid executingCore (routedExtraCapCount .call tcb.registerContext) st)
              (fun _ =>
                    dispatchCallLongCheckedR ctx capAddr SeLe4n.arm64DefaultLayout tcb.registerContext
                      msgInfo.length tid executingCore (routedExtraCapCount .call tcb.registerContext) st)
        -- A reply of more than four words: read as the long send's,
        -- the reply's arm copying the words in place.
        | .replyLong capAddr msgInfo =>
            SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0
              (fun _ => dispatchReplyCheckedR ctx capAddr SeLe4n.arm64DefaultLayout
                tcb.registerContext 4 msgInfo.extraCaps msgInfo.label tid executingCore (routedExtraCapCount .reply tcb.registerContext) st)
              (fun _ =>
                    dispatchReplyLongCheckedR ctx capAddr tcb.registerContext msgInfo.length
                      msgInfo.extraCaps msgInfo.label tid executingCore (routedExtraCapCount .reply tcb.registerContext) st)
        -- A reply-receive of more than four words: read as the
        -- long reply's, the arm copying the words in place.
        | .replyRecvLong capAddr msgInfo =>
            SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0
              (fun _ => dispatchReplyRecvCheckedR ctx capAddr SeLe4n.arm64DefaultLayout
                tcb.registerContext 4 msgInfo.extraCaps msgInfo.label tid executingCore (routedExtraCapCount .replyRecv tcb.registerContext) st)
              (fun _ =>
                    dispatchReplyRecvLongCheckedR ctx capAddr tcb.registerContext msgInfo.length
                      msgInfo.extraCaps msgInfo.label tid executingCore (routedExtraCapCount .replyRecv tcb.registerContext) st)
        -- A send or call carrying capabilities: the capability operand checked
        -- before the first write; one that blocks writes in place, one that
        -- meets a receiver takes the specification's transfer
        -- (`dispatchTransferringCheckedR_eq`).  Past the inline words, its
        -- overflow slots read as the long send's.
        | .transferring sid capAddr msgInfo =>
          if msgInfo.length ≤ 4 then
            dispatchTransferringCheckedR ctx sid capAddr tcb.registerContext msgInfo.length tid
              executingCore (routedExtraCapCount sid tcb.registerContext) st
          else
            SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0
              (fun _ => dispatchTransferringCheckedR ctx sid capAddr tcb.registerContext 4 tid
                executingCore (routedExtraCapCount sid tcb.registerContext) st)
              (fun _ =>
                    dispatchTransferringCheckedR ctx sid capAddr tcb.registerContext
                      msgInfo.length tid executingCore (routedExtraCapCount sid tcb.registerContext) st)
        -- WS-ZA ZA5.13: a declassification or an audit call, its arguments
        -- read from the caller's registers; an admitted one writes the audit
        -- ring, the taint words and the return registers in place.
        | .audited sid capAddr =>
          dispatchAuditedCheckedR ctx sid capAddr tcb.registerContext tid executingCore (routedExtraCapCount sid tcb.registerContext) st
        -- A call past the inline words whose dispatch reads no word past slot
        -- 0: its overflow slots read as the long send's are, then
        -- the short route's dispatch (`dispatchOverflowedCheckedR_agrees`).
        | .overflowed sid capAddr len =>
            SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0
              (fun _ => dispatchShortArgsCheckedR sid capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext) st)
              (fun w =>
                    dispatchOverflowedCheckedR ctx sid capAddr tcb.registerContext w
                      (overflowWordAt st tid 1) len tid executingCore
                      (routedExtraCapCount sid tcb.registerContext) st)
        -- A five-word invocation of the inline words alone, short of its
        -- fifth argument: refused once its capability is found and checked.
        | .shortArgs sid capAddr => dispatchShortArgsCheckedR sid capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext) st
        -- A message-info word or a syscall number the decode refuses: refused
        -- before any write, a label nothing selects once the extra
        -- capabilities are looked up (`routedRefusalOf`).
        | .refused e => .error (routedRefusalOf st tcb e, st)
        | .viaDecode =>
          RefusalCarrying.ofKernel (syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32) st
      | some _ => .error (.illegalState, st)
      | none => .error (.objectNotFound, st)

/-- The saved registers the entry routes on are the executing thread's own,
which is what the send and call arms read their message from. -/
theorem frameOf {st : SystemState} {tid : SeLe4n.ThreadId} {tcb : TCB}
    (hObj : st.getObject? tid.toObjId = some (.tcb tcb)) :
    ∀ t, st.getTcb? tid = some t → t.registerContext = tcb.registerContext := by
  intro t ht
  have hT : st.getTcb? tid = some tcb := by
    rw [SystemState.getObject?_eq_getElem] at hObj
    simp only [SystemState.getTcb?, hObj]
  rw [hT] at ht
  cases ht
  rfl

/-- **The state a routed reply-receive's refusal reports**: the reply-receive's
operand report (`replyRecvOperandReport` under `operandReport`) on the decode of
its frame, which the short route and every path of the long route dispatch on
(`syscallEntryCheckedR_eq_of_replyRecv`, `syscallEntryCheckedR_eq_of_replyRecvLong`):
the skipped reply's receive cancels its busy reply's holder before a refusal
that follows it.  The state as it was when the frame decodes to no reply-receive. -/
noncomputable def replyRecvEntryReport (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (executingCore : Concurrency.CoreId) (st : SystemState) :
    SystemState :=
  match SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout rf) st tid
      SeLe4n.arm64DefaultLayout rf 32 with
  | .ok decoded =>
    if decoded.operation = .replyRecv then
      replyRecvRoutedReport ctx decoded tid executingCore
        (operandReport decoded.capAddr tid executingCore
          (operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps)
          (replyRecvOperandReport ctx tid decoded.msgInfo decoded.msgRegs
            decoded.replyCPtr executingCore (operationRequiredRight .replyRecv))) st
    else st
  | .error _ => st

/-- **The state a refusal of the checked entry reports** (WS-SX SX4, SX6): a
receive routed on the register file whose endpoint and flow gate pass has
cancelled its busy reply's holder in place (seL4-MCS `receiveIPC`'s
`cancelIPC(replyTCB)`) before the refusals that can follow, and those report the
cancelled state (`receiveOperandReport`); so has a reply-receive whose extra
capabilities fail, since it skips its reply and receives
(`replyRecvEntryReport`); every other refusal writes nothing before it and
reports the state the entry was handed. -/
noncomputable def cancelReceiveBusyReply (ctx : LabelingContext) (executingCore : Concurrency.CoreId)
    (st : SystemState) : SystemState :=
  if isInsecureDefaultContext ctx then st
  else
  match st.scheduler.currentOnCore executingCore with
  | none => st
  | some tid =>
    match st.getObject? tid.toObjId with
    | some (.tcb tcb) =>
      match SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
              (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
              SeLe4n.arm64DefaultLayout tcb.registerContext 32 with
      | .receive capAddr canReply replyAddr =>
        operandReport capAddr tid executingCore (routedExtraCapCount .receive tcb.registerContext)
          (receiveOperandReport ctx tid canReply replyAddr (operationRequiredRight .receive)) st
      | .replyRecv _ _ | .replyRecvLong _ _ =>
        replyRecvEntryReport ctx tid tcb.registerContext executingCore st
      | _ => st
    | _ => st

/-- The routed receive's report is the state handed to it or its busy reply's
cancel, the holder its decode's busy-reply code names through any gate on the
caller's CSpace root. -/
private theorem receiveEntryReport_cases (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (capAddr : SeLe4n.CPtr) (canReply : Bool) (replyAddr : SeLe4n.CPtr)
    (hObj : st.getObject? tid.toObjId = some (.tcb tcb))
    (hRecvRegs : SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .receive capAddr canReply replyAddr) :
    operandReport capAddr tid executingCore (routedExtraCapCount .receive tcb.registerContext)
        (receiveOperandReport ctx tid canReply replyAddr (operationRequiredRight .receive))
        st = st ∨
      ∃ (decoded : SyscallDecodeResult) (k : UInt64),
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
          (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) st tid
          SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .ok decoded ∧
        decoded.operation = .receive ∧
        (∀ gate : SyscallGate, gate.cspaceRootCap = callerCspaceRoot st tid →
          recvBusyReplyHolderCode ctx tid gate decoded st = k ∧ k ≠ 0) ∧
        operandReport capAddr tid executingCore (routedExtraCapCount .receive tcb.registerContext)
          (receiveOperandReport ctx tid canReply replyAddr (operationRequiredRight .receive))
          st = cancelReplyHolder st ⟨k⟩ := by
  obtain ⟨decoded, hDec, hRecv, -, -, hLen, hReplyAddr⟩ :=
    SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReceive
      st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 capAddr canReply replyAddr hRecvRegs
  have hCode : ∀ k, receiveArmHolderCode ctx tid canReply replyAddr st = k ∧ k ≠ 0 →
      ∀ gate : SyscallGate, gate.cspaceRootCap = callerCspaceRoot st tid →
        recvBusyReplyHolderCode ctx tid gate decoded st = k ∧ k ≠ 0 := by
    intro k hK gate hRoot
    rw [← receiveArmHolderCode_eq ctx tid gate decoded canReply replyAddr st hRoot
      (by rw [receiveReplyAddr?_of_receive' hRecv, hLen, hReplyAddr])]
    exact hK
  -- the arm's report, through the operand and the receive's checks
  have hArm : ∀ cap? : Option Capability,
      receiveOperandReport ctx tid canReply replyAddr (operationRequiredRight .receive)
          cap? st = st ∨
        ∃ k, (receiveArmHolderCode ctx tid canReply replyAddr st = k ∧ k ≠ 0) ∧
          receiveOperandReport ctx tid canReply replyAddr
            (operationRequiredRight .receive) cap? st = cancelReplyHolder st ⟨k⟩ := by
    intro cap?
    unfold receiveOperandReport
    split
    · exact Or.inl rfl
    rename_i cap
    split
    · exact Or.inl rfl
    split
    · exact Or.inl rfl
    split
    · unfold receiveArmReport
      split
      · split
        · exact Or.inl rfl
        · unfold cancelReceiveArmBusyReply
          dsimp only
          split
          · exact Or.inl rfl
          · rename_i hK
            exact Or.inr ⟨_, ⟨rfl, hK⟩, rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl
  unfold operandReport
  split
  · exact Or.inl rfl
  rw [hObj]
  simp only
  split
  · rename_i ref _
    simp only [routedExtraCapCount_receive, extraCapsLookupFault?_zero]
    split
    · exact Or.inl rfl
    rcases hArm (SystemState.lookupSlotCap st ref) with h | ⟨k, hK, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨decoded, k, hDec, hRecv, hCode k hK, h⟩
  · exact Or.inl rfl

/-- **A reply-receive's operand report reached its answering report** (WS-SX
SX34): the operand `cap?` is a capability the reply-receive accepts, on an
endpoint whose receive flow gate passes, no extra capability faults, the reply
capability resolves to a caller the reply answers on a receive that completes
no bound notification, and the report `s` is the state the transition's
refusing step stopped in (`replyRecvTransferStoppedState`), with the flow its
refusal carries (`replyRecvEntryRefusalTaint`). -/
def ReplyRecvAnsweringReported (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (decoded : SyscallDecodeResult)
    (cap? : Option Capability) (st s : SystemState) : Prop :=
  ∃ (cap : Capability) (epId : SeLe4n.ObjId) (rid : SeLe4n.ReplyId) (c : SeLe4n.ThreadId)
    (badge : Option SeLe4n.Badge) (grant : Bool),
    cap? = some cap ∧
    SeLe4n.Kernel.capTargetsReservedKernelObject cap = false ∧
    operationTargetAccepted .replyRecv st cap = true ∧
    cap.admitsRight (operationRequiredRight .replyRecv) = true ∧
    cap.target = .object epId ∧
    endpointFlowGate ctx epId (ctx.endpointLabelOf epId) (ctx.threadLabelOf tid) = true ∧
    callerExtraCapsFault? st tid decoded.msgInfo.extraCaps = none ∧
    resolveReplyRecvReplyR st tid decoded.replyCPtr = .ok (some (rid, c, badge, grant)) ∧
    replyRecvReplyAnswers ctx st tid c = true ∧
    receiveCompletesSignal ctx st tid = false ∧
    s = replyRecvEntryRefusalTaint ctx tid decoded.msgInfo.extraCaps decoded.replyCPtr cap st
      (replyRecvTransferStoppedState epId tid rid c decoded.msgInfo.label
        { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs decoded.msgInfo,
          badge := badge }
        grant executingCore st)

/-- A refusal whose extra capability fails carries no reply-receive flow. -/
theorem replyRecvEntryRefusalTaint_of_fault {ctx : LabelingContext} {tid : SeLe4n.ThreadId}
    {xc : Nat} {replyAddr : SeLe4n.CPtr} {cap : Capability} {st : SystemState} {f}
    (h : callerExtraCapsFault? st tid xc = some f) (s : SystemState) :
    replyRecvEntryRefusalTaint ctx tid xc replyAddr cap st s = s := by
  unfold replyRecvEntryRefusalTaint; rw [h]

/-- A refusal whose reply answers no caller carries no reply-receive flow. -/
theorem replyRecvEntryRefusalTaint_of_skips {ctx : LabelingContext} {tid : SeLe4n.ThreadId}
    {xc : Nat} {replyAddr : SeLe4n.CPtr} {cap : Capability} {st : SystemState}
    (h : (replyRecvRepliesToNoOne st tid replyAddr ||
      replyRecvReplyRefused ctx st tid replyAddr) = true) (s : SystemState) :
    replyRecvEntryRefusalTaint ctx tid xc replyAddr cap st s = s := by
  unfold replyRecvEntryRefusalTaint
  unfold replyRecvRepliesToNoOne replyRecvReplyRefused at h
  split
  · rfl
  · split
    · rename_i c _ _ _ hR
      rw [hR] at h
      simp only [Bool.false_or, Bool.not_eq_true'] at h
      rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true)]
    · rfl

/-- A reply-receive's report on its decode is the state handed to it or its
busy reply's cancel: the latter only when it skipped its reply and received,
its extra capabilities failing or its reply answering no caller, the holder
named by the receive's busy-reply code through any gate on the caller's CSpace
root. -/
theorem replyRecvDecodedReport_cases (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (decoded : SyscallDecodeResult) (xc : Nat)
    (st : SystemState) (hRR : decoded.operation = .replyRecv) :
    operandReport decoded.capAddr tid executingCore xc
        (replyRecvOperandReport ctx tid decoded.msgInfo decoded.msgRegs
          decoded.replyCPtr executingCore (operationRequiredRight .replyRecv)) st = st ∨
      (∃ k : UInt64, replyRecvSkipsReply decoded tid st = true ∧
        (∀ gate : SyscallGate, gate.cspaceRootCap = callerCspaceRoot st tid →
          recvBusyReplyHolderCode ctx tid gate decoded st = k ∧ k ≠ 0) ∧
        operandReport decoded.capAddr tid executingCore xc
          (replyRecvOperandReport ctx tid decoded.msgInfo decoded.msgRegs
            decoded.replyCPtr executingCore (operationRequiredRight .replyRecv)) st =
          cancelReplyHolder st ⟨k⟩) ∨
      (st.scheduler.currentOnCore executingCore = some tid ∧
        ∃ (tcb : TCB) (ref : CSpaceAddr), st.getObject? tid.toObjId = some (.tcb tcb) ∧
          lookupSlot tcb decoded.capAddr st = .ok ref ∧
          ReplyRecvAnsweringReported ctx tid executingCore decoded (SystemState.lookupSlotCap st ref)
            st (operandReport decoded.capAddr tid executingCore xc
              (replyRecvOperandReport ctx tid decoded.msgInfo decoded.msgRegs
                decoded.replyCPtr executingCore (operationRequiredRight .replyRecv)) st)) := by
  have hRecvCase : ∀ cap : Capability,
      replyRecvSkipsReply decoded tid st = true →
      receiveArmReport ctx tid true decoded.replyCPtr cap st = st ∨
        ∃ k : UInt64, replyRecvSkipsReply decoded tid st = true ∧
          (∀ gate : SyscallGate, gate.cspaceRootCap = callerCspaceRoot st tid →
            recvBusyReplyHolderCode ctx tid gate decoded st = k ∧ k ≠ 0) ∧
          receiveArmReport ctx tid true decoded.replyCPtr cap st =
            cancelReplyHolder st ⟨k⟩ := by
    intro cap hD
    unfold receiveArmReport
    split
    · split
      · exact Or.inl rfl
      · unfold cancelReceiveArmBusyReply
        dsimp only
        split
        · exact Or.inl rfl
        · rename_i hK
          refine Or.inr ⟨receiveArmHolderCode ctx tid true decoded.replyCPtr st,
             hD, fun gate hRoot => ?_, rfl⟩
          rw [← receiveArmHolderCode_eq ctx tid gate decoded true decoded.replyCPtr st hRoot
            (by rw [receiveReplyAddr?_of_replyRecv' hRR]; rfl)]
          exact ⟨rfl, hK⟩
    · exact Or.inl rfl
  have hRefCase : ∀ cap : Capability,
      replyRecvReplyRefused ctx st tid decoded.replyCPtr = true →
      receiveArmReport ctx tid true decoded.replyCPtr cap st = st ∨
        ∃ k : UInt64, replyRecvSkipsReply decoded tid st = true ∧
          (∀ gate : SyscallGate, gate.cspaceRootCap = callerCspaceRoot st tid →
            recvBusyReplyHolderCode ctx tid gate decoded st = k ∧ k ≠ 0) ∧
          receiveArmReport ctx tid true decoded.replyCPtr cap st =
            cancelReplyHolder st ⟨k⟩ := by
    intro cap hRef
    by_cases hD : replyRecvSkipsReply decoded tid st = true
    · exact hRecvCase cap hD
    left
    unfold replyRecvReplyRefused at hRef
    rw [resolveReplyRecvReplyR_eq st tid (callerReplyGate st tid decoded) decoded rfl rfl] at hRef
    unfold replyRecvSkipsReply at hD
    cases hRs : resolveReplyRecvReply (callerReplyGate st tid decoded) decoded st with
    | error e => rw [hRs] at hRef; cases hRef
    | ok r =>
      cases r with
      | none => rw [hRs] at hRef; cases hRef
      | some r =>
        obtain ⟨rid, c, b, g⟩ := r
        rw [hRs] at hRef hD
        have hAw : replyRecvCallerAwaitsReply st c = true := by
          cases hN : replyRecvCallerAwaitsReply st c with
          | true => rfl
          | false => simp [hN] at hD
        have hF : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = false := by
          simpa [replyRecvReplyAnswers, hAw] using hRef
        have h0 := recvBusyReplyHolderCode_eq_zero_of_replyFlowDenied hRR hRs hF
        unfold receiveArmReport
        split
        · split
          · rfl
          · unfold cancelReceiveArmBusyReply
            rw [receiveArmHolderCode_eq ctx tid
              (callerReplyGate st tid decoded) decoded true
              decoded.replyCPtr st rfl (by rw [receiveReplyAddr?_of_replyRecv' hRR]; rfl), h0]
            rfl
        · rfl
  have hArm : ∀ cap? : Option Capability,
      replyRecvOperandReport ctx tid decoded.msgInfo decoded.msgRegs
          decoded.replyCPtr executingCore (operationRequiredRight .replyRecv) cap? st = st ∨
        (∃ k : UInt64, replyRecvSkipsReply decoded tid st = true ∧
          (∀ gate : SyscallGate, gate.cspaceRootCap = callerCspaceRoot st tid →
            recvBusyReplyHolderCode ctx tid gate decoded st = k ∧ k ≠ 0) ∧
          replyRecvOperandReport ctx tid decoded.msgInfo decoded.msgRegs
            decoded.replyCPtr executingCore (operationRequiredRight .replyRecv) cap? st =
            cancelReplyHolder st ⟨k⟩) ∨
        ReplyRecvAnsweringReported ctx tid executingCore decoded cap? st
          (replyRecvOperandReport ctx tid decoded.msgInfo decoded.msgRegs
            decoded.replyCPtr executingCore (operationRequiredRight .replyRecv) cap? st) := by
    intro cap?
    unfold replyRecvOperandReport replyRecvArmReport
    split
    · exact Or.inl rfl
    rename_i cap
    split
    · exact Or.inl rfl
    rename_i hRes
    split
    · exact Or.inl rfl
    rename_i hAcc
    split
    · rename_i hRight
      split
      · rename_i hXc
        rw [replyRecvEntryRefusalTaint_of_fault hXc]
        exact (hRecvCase _ (by simp [replyRecvSkipsReply, hXc])).imp_right Or.inl
      · rename_i hXc
        split
        · rename_i hNo
          rw [replyRecvEntryRefusalTaint_of_skips hNo]
          rcases (Bool.or_eq_true _ _).mp hNo with hNo | hRef
          · exact (hRecvCase _
              (by simp [replyRecvSkipsReply, resolveReplyRecvReply_of_repliesToNoOne hNo])).imp_right
              Or.inl
          · exact (hRefCase _ hRef).imp_right Or.inl
        · rename_i hNo
          unfold replyRecvAnsweringReport
          split
          · rename_i epId hTgt
            split
            · rename_i hFlow
              split
              · rename_i rid c badge grant hR
                split
                · exact Or.inl (replyRecvEntryRefusalTaint_self ..)
                · rename_i hSig
                  have hAns : replyRecvReplyAnswers ctx st tid c = true := by
                    simp only [replyRecvRepliesToNoOne, replyRecvReplyRefused, hR, Bool.false_or,
                      Bool.not_eq_true'] at hNo
                    simpa using hNo
                  exact Or.inr (Or.inr ⟨cap, epId, rid, c, badge, grant, rfl,
                    by simpa using hRes, by simpa using hAcc, hRight, hTgt, hFlow, hXc, hR, hAns,
                    by simpa using hSig, rfl⟩)
              · exact Or.inl (replyRecvEntryRefusalTaint_self ..)
            · exact Or.inl (replyRecvEntryRefusalTaint_self ..)
          · exact Or.inl (replyRecvEntryRefusalTaint_self ..)
    · exact Or.inl rfl
  unfold operandReport
  split
  · exact Or.inl rfl
  rename_i hCurNe
  split
  · rename_i tcb hObj
    split
    · rename_i ref hRef
      split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · rcases hArm (SystemState.lookupSlotCap st ref) with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨by simpa using hCurNe, tcb, ref, hObj, hRef, h⟩)
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- **A routed reply-receive's report**: `kReport`'s where the after-reply route
does not run, the state handed in where the caller is not current, or the
after-reply composite's stopped state (WS-SX SX36.1). -/
theorem replyRecvRoutedReport_cases (ctx : LabelingContext) (decoded : SyscallDecodeResult)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (kReport : SystemState → SystemState) (st : SystemState) :
    (replyRecvRefusedOnEntry? ctx decoded tid st = none ∧
        replyRecvRoutedReport ctx decoded tid executingCore kReport st = kReport st) ∨
      replyRecvRoutedReport ctx decoded tid executingCore kReport st = st ∨
      (st.scheduler.currentOnCore executingCore = some tid ∧
        ∃ gate rid prevCaller replyBadge replyGrant,
          replyRecvRefusedOnEntry? ctx decoded tid st =
            some (gate, rid, prevCaller, replyBadge, replyGrant) ∧
          replyRecvRoutedReport ctx decoded tid executingCore kReport st =
            replyRecvAfterReplyRefusalTaint ctx decoded tid executingCore gate rid prevCaller
              replyBadge replyGrant st
              (_root_.SeLe4n.Kernel.RefusalCarrying.stoppedState
                (replyRecvAnsweringThenR ctx (replyRecvReceiveEndpoint ctx gate tid) decoded tid
                  executingCore rid prevCaller replyBadge replyGrant) st)) := by
  unfold replyRecvRoutedReport
  cases hR : replyRecvRefusedOnEntry? ctx decoded tid st with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some q =>
    obtain ⟨gate, rid, prevCaller, replyBadge, replyGrant⟩ := q
    obtain ⟨-, -, -, -, hA, -⟩ := replyRecvRefusedOnEntry?_some hR
    dsimp only
    by_cases hC : st.scheduler.currentOnCore executingCore = some tid
    · rw [ite_eq_right (fun h => h hC)]
      refine Or.inr (Or.inr ⟨hC, gate, rid, prevCaller, replyBadge, replyGrant, rfl, ?_⟩)
      unfold replyRecvAfterReplyAnsweringReport
      rw [hA]
    · rw [ite_eq_left hC]; exact Or.inr (Or.inl rfl)

/-- **A refusal of the checked entry reported a reply-receive's after-reply
stopped state** (WS-SX SX36.1): the executing core runs `tid`, whose frame
decodes, in a secure labelling context, to a reply-receive whose reply answers
and whose receive capability the entry refuses (`replyRecvRefusedOnEntry?`), and
the report `s` is the state the after-reply composite stopped in, with the reply
leg's edge where the reply was delivered and the receive leg's where the
receive copied a sender's message (`replyRecvAfterReplyRefusalTaint`). -/
def ReplyRecvAfterReplyEntry (ctx : LabelingContext) (executingCore : Concurrency.CoreId)
    (st s : SystemState) : Prop :=
  ∃ (tid : SeLe4n.ThreadId) (tcb : TCB) (decoded : SyscallDecodeResult) (gate : SyscallGate)
    (rid : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId) (replyBadge : Option SeLe4n.Badge)
    (replyGrant : Bool),
    ¬ isInsecureDefaultContext ctx = true ∧
    st.scheduler.currentOnCore executingCore = some tid ∧
    st.getObject? tid.toObjId = some (.tcb tcb) ∧
    SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) st tid
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .ok decoded ∧
    decoded.operation = .replyRecv ∧
    replyRecvRefusedOnEntry? ctx decoded tid st =
      some (gate, rid, prevCaller, replyBadge, replyGrant) ∧
    s = replyRecvAfterReplyRefusalTaint ctx decoded tid executingCore gate rid prevCaller
      replyBadge replyGrant st
      (_root_.SeLe4n.Kernel.RefusalCarrying.stoppedState
        (replyRecvAnsweringThenR ctx (replyRecvReceiveEndpoint ctx gate tid) decoded tid
          executingCore rid prevCaller replyBadge replyGrant) st)

/-- **A refusal of the checked entry reported a reply-receive's stopped state**
(WS-SX SX34): the executing core runs `tid`, whose frame decodes, in a secure
labelling context, to a reply-receive whose operand resolves and whose arm
reached its answering report (`ReplyRecvAnsweringReported`) with report `s`. -/
def ReplyRecvAnsweringEntry (ctx : LabelingContext) (executingCore : Concurrency.CoreId)
    (st s : SystemState) : Prop :=
  ∃ (tid : SeLe4n.ThreadId) (tcb : TCB) (decoded : SyscallDecodeResult) (ref : CSpaceAddr),
    ¬ isInsecureDefaultContext ctx = true ∧
    st.scheduler.currentOnCore executingCore = some tid ∧
    st.getObject? tid.toObjId = some (.tcb tcb) ∧
    SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) st tid
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .ok decoded ∧
    decoded.operation = .replyRecv ∧
    lookupSlot tcb decoded.capAddr st = .ok ref ∧
    ReplyRecvAnsweringReported ctx tid executingCore decoded (SystemState.lookupSlotCap st ref) st s

/-- A resolved reply capability names the reply object's recorded caller. -/
theorem resolveReplyRecvReplyR_some_caller {st : SystemState} {tid : SeLe4n.ThreadId}
    {replyAddr : SeLe4n.CPtr} {rid : SeLe4n.ReplyId} {c : SeLe4n.ThreadId}
    {badge : Option SeLe4n.Badge} {grant : Bool}
    (h : resolveReplyRecvReplyR st tid replyAddr = .ok (some (rid, c, badge, grant))) :
    replyAnsweredCaller? st rid = some c := by
  unfold resolveReplyRecvReplyR at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i hC
      cases h
      exact hC
    · cases h

/-- Every property the taint step keeps, the entry route's refusal flow
keeps. -/
theorem replyRecvEntryRefusalTaint_induct (P : SystemState → Prop)
    (hStep : ∀ (plan : TaintPlan) (pre s : SystemState), P s → P (applySyscallTaint plan pre s))
    {ctx : LabelingContext} {tid : SeLe4n.ThreadId} {xc : Nat} {replyAddr : SeLe4n.CPtr}
    {cap : Capability} {st s : SystemState} (h : P s) :
    P (replyRecvEntryRefusalTaint ctx tid xc replyAddr cap st s) := by
  have hR : ∀ c x, P x → P (replyRecvRefusalTaint st tid c x) := by
    intro c x hx
    unfold replyRecvRefusalTaint
    split
    · exact hx
    · exact hStep _ _ _ hx
  unfold replyRecvEntryRefusalTaint
  have hL : ∀ epId, P (replyRecvReceiveLegRefusalTaint st tid epId s) := by
    intro epId
    unfold replyRecvReceiveLegRefusalTaint
    split
    · split
      · exact hStep _ _ _ h
      · exact h
    · exact h
  have hI : P (match cap.target with
      | .object epId => replyRecvReceiveLegRefusalTaint st tid epId s
      | _ => s) := by
    split
    · exact hL _
    · exact h
  split
  · exact h
  · split
    · split
      · exact hR _ _ hI
      · exact h
    · exact h

/-- What a reply-receive's stopped-state report gives its consumers: the
running thread, the answered caller, the receive leg's flow gate and the
report as the transition's stopped state, with its refusal's flow
(`replyRecvEntryRefusalTaint`). -/
theorem ReplyRecvAnsweringEntry.stopped {ctx : LabelingContext} {e : Concurrency.CoreId}
    {st s : SystemState} (h : ReplyRecvAnsweringEntry ctx e st s) :
    ∃ (tid : SeLe4n.ThreadId) (epId : SeLe4n.ObjId) (rid : SeLe4n.ReplyId) (c : SeLe4n.ThreadId)
      (label : Nat) (msg : IpcMessage) (grant : Bool) (xc : Nat) (replyAddr : SeLe4n.CPtr)
      (cap : Capability),
      st.scheduler.currentOnCore e = some tid ∧ replyAnsweredCaller? st rid = some c ∧
      endpointFlowGate ctx epId (ctx.endpointLabelOf epId) (ctx.threadLabelOf tid) = true ∧
      s = replyRecvEntryRefusalTaint ctx tid xc replyAddr cap st
        (replyRecvTransferStoppedState epId tid rid c label msg grant e st) := by
  obtain ⟨tid, -, decoded, -, -, hCur, -, -, -, -, cap, epId, rid, c, badge, grant, -, -, -, -, -,
    hFlow, -, hR, -, -, hS⟩ := h
  exact ⟨tid, epId, rid, c, _, _, grant, _, _, cap, hCur, resolveReplyRecvReplyR_some_caller hR,
    hFlow, hS⟩

/-- **What a refusal of the checked entry reports is the state handed to it or
its busy reply's cancel**: `cancelReceiveBusyReply` is the identity, or the
routed receive's arm, or a routed reply-receive that skipped its reply, cancelled
the holder its decode's busy-reply code names through any gate on the caller's
CSpace root (`recvBusyReplyHolderCode`). -/
theorem cancelReceiveBusyReply_cases_decoded (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState) :
    cancelReceiveBusyReply ctx executingCore st = st ∨
      (∃ (tid : SeLe4n.ThreadId) (tcb : TCB) (decoded : SyscallDecodeResult) (k : UInt64),
        st.scheduler.currentOnCore executingCore = some tid ∧
        st.getObject? tid.toObjId = some (.tcb tcb) ∧
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
          (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) st tid
          SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .ok decoded ∧
        receivesWithoutReply decoded tid st ∧
        (∀ gate : SyscallGate, gate.cspaceRootCap = callerCspaceRoot st tid →
          recvBusyReplyHolderCode ctx tid gate decoded st = k ∧ k ≠ 0) ∧
        cancelReceiveBusyReply ctx executingCore st = cancelReplyHolder st ⟨k⟩) ∨
      ReplyRecvAnsweringEntry ctx executingCore st (cancelReceiveBusyReply ctx executingCore st) ∨
      ReplyRecvAfterReplyEntry ctx executingCore st (cancelReceiveBusyReply ctx executingCore st) := by
  unfold cancelReceiveBusyReply
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  rename_i tid hCur
  split
  · rename_i tcb hObj
    split
    · rename_i capAddr canReply replyAddr hRecvRegs
      rcases receiveEntryReport_cases ctx executingCore st tid tcb capAddr canReply replyAddr hObj
        hRecvRegs with h | ⟨decoded, k, hDec, hRecv, hK, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨tid, tcb, decoded, k, hCur, hObj, hDec, .inl hRecv, hK, h⟩)
    all_goals first
      | exact Or.inl rfl
      | (unfold replyRecvEntryReport
         split
         · rename_i decoded hDec
           split
           · rename_i hRR
             rcases replyRecvRoutedReport_cases ctx decoded tid executingCore _ st with
               ⟨-, hK⟩ | hK | ⟨-, gate, rid, p, b, g, hRo, hK⟩
             · rw [hK]
               rcases replyRecvDecodedReport_cases ctx tid executingCore decoded _ st hRR with
                 h | ⟨k, hXc, hK, h⟩ | ⟨-, tcb', ref, hObj', hRef, hA⟩
               · exact Or.inl h
               · exact Or.inr (Or.inl ⟨tid, tcb, decoded, k, hCur, hObj, hDec, .inr ⟨hRR, hXc⟩, hK, h⟩)
               · rw [hObj] at hObj'
                 cases hObj'
                 exact Or.inr (Or.inr (Or.inl ⟨tid, tcb, decoded, ref, by assumption, hCur, hObj, hDec,
                   hRR, hRef, hA⟩))
             · exact Or.inl hK
             · rw [hK]
               exact Or.inr (Or.inr (Or.inr ⟨tid, tcb, decoded, gate, rid, p, b, g, by assumption, hCur,
                 hObj, hDec, hRR, hRo, rfl⟩))
           · exact Or.inl rfl
         · exact Or.inl rfl)
  · exact Or.inl rfl

/-- `cancelReceiveBusyReply_cases_decoded` at the holder: the identity, or the
cancel of a holder that is not the receiving thread, which the executing core
runs. -/
theorem cancelReceiveBusyReply_cases_holder (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState) :
    cancelReceiveBusyReply ctx executingCore st = st ∨
      (∃ (tid holder : SeLe4n.ThreadId), st.scheduler.currentOnCore executingCore = some tid ∧
        holder ≠ tid ∧
        cancelReceiveBusyReply ctx executingCore st = cancelReplyHolder st holder) ∨
      ReplyRecvAnsweringEntry ctx executingCore st (cancelReceiveBusyReply ctx executingCore st) ∨
      ReplyRecvAfterReplyEntry ctx executingCore st (cancelReceiveBusyReply ctx executingCore st) := by
  rcases cancelReceiveBusyReply_cases_decoded ctx executingCore st with
    h | ⟨tid, _, decoded, k, hCur, -, -, -, hK, h⟩ | h
  · exact Or.inl h
  · let gate : SyscallGate :=
      { callerId := tid, cspaceRootCap := callerCspaceRoot st tid, capAddr := decoded.capAddr,
        requiredRight := operationRequiredRight .receive }
    have hC := hK gate rfl
    exact Or.inr (Or.inl ⟨tid, ⟨k⟩, hCur, busyReplyHolder?_ne (recvBusyReplyHolderCode_holder hC.1 hC.2), h⟩)
  · exact Or.inr (Or.inr h)

/-- **A refused reply leg returns the state handed to it**: every refusal of
`endpointReplyOnCore`, the caller's removal from its stack included, reports
its entry state. -/
theorem endpointReplyOnCore_error_state {replier target : SeLe4n.ThreadId} {msg : IpcMessage}
    {core : Concurrency.CoreId} {st : SystemState} {e : KernelError}
    (h : (endpointReplyOnCore replier target msg core st).2 = .error e) :
    (endpointReplyOnCore replier target msg core st).1 = st := by
  revert h
  unfold endpointReplyOnCore
  repeat' (first | (intro h; cases h; done) | (intro _; rfl) | split)

/-- **Where the reply-receive's composite stops** (WS-SX SX34): on a well-formed
object table whose pop is admitted, a refusal of the refusal-carrying composite
reports the state handed in where the reply leg refused
(`endpointReplyOnCore_error_state`), and otherwise the
nothing-received outcome (`replyRecvNothingReceived`) on the state the receive
was handed, whether the receive or its post-receive donation refused: the
receive refuses on the state it was handed
(`endpointReceiveWithCapsOnCore_error_state`) and a refused donation
reports that state too, committing no part of the receive.  A refused pop is
impossible there (`replyRecvPopDonation_ok_of_admits`). -/
theorem endpointReplyRecvAnsweringBodyR_stopped {answer : Option Architecture.FaultReplyOutcome}
    {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId}
    {prevCaller : SeLe4n.ThreadId} {msg : IpcMessage} {core : Concurrency.CoreId}
    {req : Option (Capability × Array SeLe4n.CPtr)}
    {target : Option (TCB × Option CSpaceAddr)} {st s : SystemState} {e : KernelError}
    (hInv : st.objects.invExt) (hA : replyRecvPopAdmits st rid prevCaller = true)
    (h : endpointReplyRecvAnsweringBodyR answer epId tid rid prevCaller msg core req target st =
      .error (e, s)) :
    ((∃ e', (endpointReplyOnCore tid prevCaller msg core st).2 = .error e') ∧ s = st) ∨
      ∃ sgi ret? popped, (endpointReplyOnCore tid prevCaller msg core st).2 = .ok sgi ∧
        replyRecvPopDonation rid prevCaller (endpointReplyOnCore tid prevCaller msg core st).1 =
          .ok (ret?, popped) ∧
        popped.objects.invExt ∧
        s = replyRecvNothingReceived core ret?
          (receiveReturnSchedContext true
            (replyRecvAnswerCaller answer (receiveTransferCapsDone req none target popped).2
              prevCaller (receiveTransferCapsDone req none target popped).1.capInfo) tid) := by
  unfold endpointReplyRecvAnsweringBodyR at h
  generalize hR : endpointReplyOnCore tid prevCaller msg core st = R at h
  obtain ⟨st1, r1⟩ := R
  cases r1 with
  | error e1 =>
    have hSt := endpointReplyOnCore_error_state (e := e1) (by rw [hR])
    rw [hR] at hSt
    cases h; exact Or.inl ⟨⟨_, rfl⟩, hSt⟩
  | ok sgi =>
  have hInv1 : st1.objects.invExt := by
    have := endpointReplyOnCore_preserves_objects_invExt tid prevCaller msg core st hInv
    rw [hR] at this; exact this
  obtain ⟨⟨ret?, popped⟩, hPop⟩ := replyRecvPopDonation_ok_of_admits (replier := tid) (msg := msg)
    (core := core) hInv (by rw [hR]) hA
  rw [hR] at hPop
  dsimp only at hPop
  have hPopR : replyRecvPopDonationR rid prevCaller st1 = .ok (ret?, popped) := by
    have := replyRecvPopDonationR_eq rid prevCaller st1
    rw [hPop] at this
    cases hq : replyRecvPopDonationR rid prevCaller st1 with
    | error es => rw [hq] at this; cases this
    | ok r => rw [hq] at this; cases this; rfl
  have hInvP := replyRecvPopDonation_preserves_objects_invExt rid prevCaller st1 popped ret? hInv1 hPop
  dsimp only at h
  rw [replyRecvEntryPopRefusal?_none_of_pop hR hPop] at h
  dsimp only at h
  rw [hPopR] at h
  dsimp only at h
  refine Or.inr ⟨sgi, ret?, popped, rfl, hPop, hInvP, ?_⟩
  generalize receiveReturnSchedContext true
    (replyRecvAnswerCaller answer (receiveTransferCapsDone req none target popped).2 prevCaller
      (receiveTransferCapsDone req none target popped).1.capInfo) tid = X at h ⊢
  generalize hV : endpointReceiveWithCapsOnCore epId tid (some rid) core X = V at h
  obtain ⟨st2, r2⟩ := V
  cases r2 with
  | error e2 => cases h; rw [endpointReceiveWithCapsOnCore_error_state hV]
  | ok v =>
  obtain ⟨next, summary, sgi'⟩ := v
  dsimp only at h
  split at h
  · cases h; rfl
  · cases h

/-- **Where the after-reply composite stops** (WS-SX SX36.1):
`endpointReplyRecvAnsweringBodyR_stopped` for `endpointReplyRecvAnsweringBodyThenR`,
with one more case: the receive's endpoint, read on the answered state, refuses,
and the report is the nothing-received outcome on that state. -/
theorem endpointReplyRecvAnsweringBodyThenR_stopped {answer : Option Architecture.FaultReplyOutcome}
    {recvEp : SystemState → Except KernelError SeLe4n.ObjId} {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId}
    {prevCaller : SeLe4n.ThreadId} {msg : IpcMessage} {core : Concurrency.CoreId}
    {req : Option (Capability × Array SeLe4n.CPtr)}
    {target : Option (TCB × Option CSpaceAddr)} {st s : SystemState} {e : KernelError}
    (hInv : st.objects.invExt) (hA : replyRecvPopAdmits st rid prevCaller = true)
    (h : endpointReplyRecvAnsweringBodyThenR answer recvEp tid rid prevCaller msg core req target st =
      .error (e, s)) :
    ((∃ e', (endpointReplyOnCore tid prevCaller msg core st).2 = .error e') ∧ s = st) ∨
      ∃ sgi ret? popped, (endpointReplyOnCore tid prevCaller msg core st).2 = .ok sgi ∧
        replyRecvPopDonation rid prevCaller (endpointReplyOnCore tid prevCaller msg core st).1 =
          .ok (ret?, popped) ∧
        popped.objects.invExt ∧
        ((∃ eR, recvEp
              (replyRecvAnswerCaller answer (receiveTransferCapsDone req none target popped).2
                prevCaller (receiveTransferCapsDone req none target popped).1.capInfo) = .error eR ∧
            s = replyRecvNothingReceived core ret?
              (replyRecvAnswerCaller answer (receiveTransferCapsDone req none target popped).2
                prevCaller (receiveTransferCapsDone req none target popped).1.capInfo)) ∨
         ∃ epId, recvEp
              (replyRecvAnswerCaller answer (receiveTransferCapsDone req none target popped).2
                prevCaller (receiveTransferCapsDone req none target popped).1.capInfo) = .ok epId ∧
        s = replyRecvNothingReceived core ret?
          (receiveReturnSchedContext true
            (replyRecvAnswerCaller answer (receiveTransferCapsDone req none target popped).2
              prevCaller (receiveTransferCapsDone req none target popped).1.capInfo) tid)) := by
  unfold endpointReplyRecvAnsweringBodyThenR at h
  generalize hR : endpointReplyOnCore tid prevCaller msg core st = R at h
  obtain ⟨st1, r1⟩ := R
  cases r1 with
  | error e1 =>
    have hSt := endpointReplyOnCore_error_state (e := e1) (by rw [hR])
    rw [hR] at hSt
    cases h; exact Or.inl ⟨⟨_, rfl⟩, hSt⟩
  | ok sgi =>
  have hInv1 : st1.objects.invExt := by
    have := endpointReplyOnCore_preserves_objects_invExt tid prevCaller msg core st hInv
    rw [hR] at this; exact this
  obtain ⟨⟨ret?, popped⟩, hPop⟩ := replyRecvPopDonation_ok_of_admits (replier := tid) (msg := msg)
    (core := core) hInv (by rw [hR]) hA
  rw [hR] at hPop
  dsimp only at hPop
  have hPopR : replyRecvPopDonationR rid prevCaller st1 = .ok (ret?, popped) := by
    have := replyRecvPopDonationR_eq rid prevCaller st1
    rw [hPop] at this
    cases hq : replyRecvPopDonationR rid prevCaller st1 with
    | error es => rw [hq] at this; cases this
    | ok r => rw [hq] at this; cases this; rfl
  have hInvP := replyRecvPopDonation_preserves_objects_invExt rid prevCaller st1 popped ret? hInv1 hPop
  dsimp only at h
  rw [replyRecvEntryPopRefusal?_none_of_pop hR hPop] at h
  dsimp only at h
  rw [hPopR] at h
  dsimp only at h
  refine Or.inr ⟨sgi, ret?, popped, rfl, hPop, hInvP, ?_⟩
  generalize hXo : receiveTransferCapsDone req none target popped = Xo at h ⊢
  obtain ⟨xs, st1p⟩ := Xo
  dsimp only at h ⊢
  cases hE : recvEp (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) with
  | error eR =>
    rw [hE] at h
    injection h with h
    injection h with _ h2
    exact Or.inl ⟨eR, rfl, h2.symm⟩
  | ok epId =>
  rw [hE] at h
  dsimp only at h
  refine Or.inr ⟨epId, rfl, ?_⟩
  generalize receiveReturnSchedContext true
    (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) tid = X at h ⊢
  generalize hV : endpointReceiveWithCapsOnCore epId tid (some rid) core X = V at h
  obtain ⟨st2, r2⟩ := V
  cases r2 with
  | error e2 => cases h; rw [endpointReceiveWithCapsOnCore_error_state hV]
  | ok v =>
  obtain ⟨next, summary, sgi'⟩ := v
  dsimp only at h
  split at h
  · cases h; rfl
  · cases h

/-- **The after-reply composite's stopped state is the state handed in, or its
body's refusal state after an admitted pop** (WS-SX SX36.1). -/
theorem replyRecvTransferThenR_stoppedState_cases
    (recvEp : SystemState → Except KernelError SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId) (label : Nat) (msg : IpcMessage)
    (grant : Bool) (c : Concurrency.CoreId) (st : SystemState) :
    _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState
        (replyRecvTransferThenR recvEp tid rid prevCaller label msg grant c) st = st ∨
      (replyRecvPopAdmits st rid prevCaller = true ∧ ∃ e,
        endpointReplyRecvAnsweringBodyThenR (replyRecvCallerFaultAnswer? st prevCaller label msg)
          recvEp tid rid prevCaller
          (replyRecvLegMessage (replyRecvCallerFaultAnswer? st prevCaller label msg) msg) c
          (if (replyRecvCallerFaultAnswer? st prevCaller label msg).isSome then none
            else replyCapRequest st tid grant)
          (receiverCapTarget? st prevCaller) st =
        .error (e, _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState
          (replyRecvTransferThenR recvEp tid rid prevCaller label msg grant c) st)) := by
  unfold _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState replyRecvTransferThenR
  cases hA : replyRecvPopAdmits st rid prevCaller
  · exact Or.inl rfl
  simp only [↓reduceIte]
  cases hB : endpointReplyRecvAnsweringBodyThenR (replyRecvCallerFaultAnswer? st prevCaller label msg)
      recvEp tid rid prevCaller
      (replyRecvLegMessage (replyRecvCallerFaultAnswer? st prevCaller label msg) msg) c
      (if (replyRecvCallerFaultAnswer? st prevCaller label msg).isSome then none
        else replyCapRequest st tid grant)
      (receiverCapTarget? st prevCaller) st with
  | ok _ => exact Or.inl rfl
  | error es => obtain ⟨e, s⟩ := es; exact Or.inr ⟨by simp, e, rfl⟩

/-- **Where an answering reply-receive whose receive is read after its reply
stops** (WS-SX SX36.1): where it started; after the reply leg alone, where its
receive completes the bound notification (the reply's state, which the read of
the receive's endpoint or the completion refused on); or where the after-reply
composite stopped. -/
theorem replyRecvAnsweringThenR_stoppedState_cases (ctx : LabelingContext)
    (recvEp : SystemState → Except KernelError SeLe4n.ObjId) (decoded : SyscallDecodeResult)
    (tid : SeLe4n.ThreadId) (core : Concurrency.CoreId) (rid : SeLe4n.ReplyId)
    (prevCaller : SeLe4n.ThreadId) (replyBadge : Option SeLe4n.Badge) (replyGrant : Bool)
    (st : SystemState) :
    _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState
        (replyRecvAnsweringThenR ctx recvEp decoded tid core rid prevCaller replyBadge replyGrant)
        st = st ∨
      (∃ st1, replyTransferOnCoreChecked ctx tid prevCaller
          (replyRecvReplyMessageInfo decoded.msgInfo.label
            { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs
                decoded.msgInfo, badge := replyBadge })
          (Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs decoded.msgInfo)
          { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs
              decoded.msgInfo, badge := replyBadge } replyGrant core st true = .ok ((), st1) ∧
        _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState
          (replyRecvAnsweringThenR ctx recvEp decoded tid core rid prevCaller replyBadge
            replyGrant) st = st1) ∨
      _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState
          (replyRecvAnsweringThenR ctx recvEp decoded tid core rid prevCaller replyBadge
            replyGrant) st =
        _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState
          (replyRecvTransferThenR recvEp tid rid prevCaller decoded.msgInfo.label
            { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs
                decoded.msgInfo, badge := replyBadge } replyGrant core) st := by
  unfold _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState replyRecvAnsweringThenR
  dsimp only
  by_cases hSig : receiveCompletesSignal ctx st tid = true
  · rw [ite_eq_left hSig]
    unfold replyRecvCompletesSignalArmThenR
    cases hR : replyTransferOnCoreChecked ctx tid prevCaller
        (replyRecvReplyMessageInfo decoded.msgInfo.label
          { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs
              decoded.msgInfo, badge := replyBadge })
        (Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs decoded.msgInfo)
        { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs
            decoded.msgInfo, badge := replyBadge } replyGrant core st true with
    | error _ => exact Or.inl rfl
    | ok p =>
      obtain ⟨⟨⟩, st1⟩ := p
      dsimp only
      cases hE : recvEp st1 with
      | error _ => exact Or.inr (Or.inl ⟨st1, rfl, rfl⟩)
      | ok _ =>
        dsimp only
        by_cases hC : (receiveCompletesSignal ctx st1 tid && receiverIpcReady st1 tid &&
          completeSignalAdmits st1 tid) = true
        · rw [ite_eq_left hC]
          cases completeSignalArm ctx tid (receiverBoundNotification st1 tid) core st1 with
          | error _ => exact Or.inr (Or.inl ⟨st1, rfl, rfl⟩)
          | ok _ => exact Or.inl rfl
        · rw [ite_eq_right hC]; exact Or.inl rfl
  · rw [ite_eq_right hSig]
    refine Or.inr (Or.inr ?_)
    cases replyRecvTransferThenR recvEp tid rid prevCaller decoded.msgInfo.label
        { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs
            decoded.msgInfo, badge := replyBadge } replyGrant core st with
    | error es => rfl
    | ok r => rfl

/-- **The state a refused reply-receive transition reports is the state handed
in, or the composite's stopped state** (WS-SX SX34): the admission's refusal and
a transition that does not refuse report the state handed in; any other refusal
is the refusal-carrying composite's, after an admitted pop, which
`endpointReplyRecvAnsweringBodyR_stopped` resolves. -/
theorem replyRecvTransferStoppedState_cases (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId) (label : Nat) (msg : IpcMessage)
    (grant : Bool) (core : Concurrency.CoreId) (st : SystemState) :
    replyRecvTransferStoppedState epId tid rid prevCaller label msg grant core st = st ∨
      (replyRecvPopAdmits st rid prevCaller = true ∧
        ∃ e, endpointReplyRecvAnsweringBodyR (replyRecvCallerFaultAnswer? st prevCaller label msg)
            epId tid rid prevCaller
            (replyRecvLegMessage (replyRecvCallerFaultAnswer? st prevCaller label msg) msg) core
            (if (replyRecvCallerFaultAnswer? st prevCaller label msg).isSome then none
              else replyCapRequest st tid grant)
            (receiverCapTarget? st prevCaller) st =
          .error (e, replyRecvTransferStoppedState epId tid rid prevCaller label msg grant core st)) := by
  unfold replyRecvTransferStoppedState replyRecvTransferOnCoreR
  by_cases hA : replyRecvPopAdmits st rid prevCaller = true
  · rw [ite_eq_left hA]
    dsimp only
    generalize endpointReplyRecvAnsweringBodyR _ _ _ _ _ _ _ _ _ st = B
    cases B with
    | error es => obtain ⟨e, s⟩ := es; exact Or.inr ⟨hA, e, rfl⟩
    | ok _ => exact Or.inl rfl
  · rw [ite_eq_right hA]; exact Or.inl rfl

/-- **A relation every leg of the reply-receive keeps holds across its stopped
state** (WS-SX SX34): a reflexive, transitive relation that each leg the
composite runs before it stops keeps on a well-formed object table -- the
reply leg, the pop, the reply's capability transfer, the caller's answer, the
receiver's context return, and a placement deschedule -- holds from the state handed in to the state a refused reply-receive
transition reports.  Each family states its own legs and this composes them.
The receive leg is not among them: a refused receive leg reports the state the
receive was handed, so a refused reply-receive commits none of it. -/
theorem replyRecvTransferStoppedState_induct {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat} {msg : IpcMessage}
    {grant : Bool} {core : Concurrency.CoreId} {st : SystemState}
    (R : SystemState → SystemState → Prop)
    (hRefl : ∀ s : SystemState, s.objects.invExt → R s s)
    (hTrans : ∀ a b c : SystemState, a.objects.invExt → R a b → R b c → R a c)
    (hReply : ∀ (r t : SeLe4n.ThreadId) (m : IpcMessage) (c : Concurrency.CoreId) (s : SystemState),
      s.objects.invExt → R s (endpointReplyOnCore r t m c s).1)
    (hPop : ∀ (rid : SeLe4n.ReplyId) (t : SeLe4n.ThreadId) (s s' : SystemState)
      (r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)),
      s.objects.invExt → replyRecvPopDonation rid t s = .ok (r, s') → R s s')
    (hXfer : ∀ (req : Option (Capability × Array SeLe4n.CPtr))
      (target : Option (TCB × Option CSpaceAddr)) (s s' : SystemState) (x : CapTransferSummary),
      s.objects.invExt → receiveTransferCaps req none target s = .ok (x, s') → R s s')
    (hAns : ∀ (a : Option Architecture.FaultReplyOutcome) (s : SystemState) (t : SeLe4n.ThreadId)
      (capInfo : Nat), s.objects.invExt → R s (replyRecvAnswerCaller a s t capInfo))
    (hRrsc : ∀ (s : SystemState) (t : SeLe4n.ThreadId), s.objects.invExt →
      R s (receiveReturnSchedContext true s t))
    (hDesched : ∀ (s : SystemState) (t : SeLe4n.ThreadId), s.objects.invExt →
      R s (descheduleAtPlacement s t))
    (hInv : st.objects.invExt) :
    R st (replyRecvTransferStoppedState epId tid rid prevCaller label msg grant core st) := by
  have hNR : ∀ (ret? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId))
      (s : SystemState), s.objects.invExt → R s (replyRecvNothingReceived core ret? s) := by
    intro ret? s hS
    unfold replyRecvNothingReceived
    cases ret? with
    | none => exact hRefl s hS
    | some p =>
      obtain ⟨_, holder⟩ := p
      try dsimp only
      by_cases hK : s.scheduler.currentOnCore core = some holder
      · rw [descheduleKeepingCurrentOnCore_of_current s holder core hK]
        exact hRefl s hS
      rw [descheduleKeepingCurrentOnCore_of_not_current s holder core hK]
      exact hDesched s holder hS
  rcases replyRecvTransferStoppedState_cases epId tid rid prevCaller label msg grant core st with
    hE | ⟨hA, e, hB⟩
  · rw [hE]; exact hRefl st hInv
  generalize replyRecvTransferStoppedState epId tid rid prevCaller label msg grant core st = s at hB ⊢
  revert hB
  generalize replyRecvCallerFaultAnswer? st prevCaller label msg = a
  generalize replyRecvLegMessage a msg = m
  generalize (if a.isSome = true then none else replyCapRequest st tid grant) = req
  generalize receiverCapTarget? st prevCaller = target
  intro hB
  rcases endpointReplyRecvAnsweringBodyR_stopped hInv hA hB with
    ⟨-, hS⟩ | ⟨sgi, ret?, popped, hR1, hPop1, hInvP, hTail⟩
  · rw [hS]; exact hRefl st hInv
  have hInv1 := endpointReplyOnCore_preserves_objects_invExt tid prevCaller m core st hInv
  have h1 := hReply tid prevCaller m core st hInv
  have h2 := hTrans _ _ _ hInv h1 (hPop _ _ _ _ _ hInv1 hPop1)
  have hXo := receiveTransferCaps_eq_done req none target popped
  generalize receiveTransferCapsDone req none target popped = D at hTail hXo
  have hInvD : D.2.objects.invExt := receiveTransferCaps_objects_invExt hInvP hXo
  have h3 := hTrans _ _ _ hInv h2 (hXfer _ _ _ _ _ hInvP hXo)
  have hInvA := replyRecvAnswerCaller_preserves_objects_invExt a D.2 prevCaller D.1.capInfo hInvD
  have h4 := hTrans _ _ _ hInv h3 (hAns a D.2 prevCaller D.1.capInfo hInvD)
  have hInvX := receiveReturnSchedContext_objects_invExt true _ tid hInvA
  have h5 := hTrans _ _ _ hInv h4 (hRrsc _ tid hInvA)
  generalize receiveReturnSchedContext true (replyRecvAnswerCaller a D.2 prevCaller D.1.capInfo) tid
    = X at hTail h5 hInvX
  rw [hTail]
  exact hTrans _ _ _ hInv h5 (hNR _ _ hInvX)

/-- **A refused reply-receive keeps the object table well formed** (WS-SX SX34):
every leg it ran before it stopped does. -/
theorem replyRecvTransferStoppedState_objects_invExt {epId : SeLe4n.ObjId}
    {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat}
    {msg : IpcMessage} {grant : Bool} {core : Concurrency.CoreId} {st : SystemState}
    (hInv : st.objects.invExt) :
    (replyRecvTransferStoppedState epId tid rid prevCaller label msg grant core st).objects.invExt :=
  replyRecvTransferStoppedState_induct (fun _ b => b.objects.invExt) (fun _ h => h)
    (fun _ _ _ _ _ h => h)
    (fun r t m c s h => endpointReplyOnCore_preserves_objects_invExt r t m c s h)
    (fun rid t s s' r h hP => replyRecvPopDonation_preserves_objects_invExt rid t s s' r h hP)
    (fun _ _ _ _ _ h hX => receiveTransferCaps_objects_invExt h hX)
    (fun a s t n h => replyRecvAnswerCaller_preserves_objects_invExt a s t n h)
    (fun s t h => receiveReturnSchedContext_objects_invExt true s t h)
    (fun s t h => descheduleAtPlacement_preserves_objects_invExt s t h)
    hInv

/-! ### The after-reply composite's stopped state (WS-SX SX36.1) -/

/-- **A relation every leg of the after-reply composite keeps holds across its
stopped state** (WS-SX SX36.1): `replyRecvTransferStoppedState_induct` for
`endpointReplyRecvAnsweringBodyThenR`, whose receive endpoint is read after the
reply (`recvEp`).  A refusal of the read reports the nothing-received outcome
on the answered state, a refusal of the receive leg on the state the receive
was handed. -/
theorem endpointReplyRecvAnsweringBodyThenR_stoppedState_induct
    {answer : Option Architecture.FaultReplyOutcome}
    {recvEp : SystemState → Except KernelError SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {msg : IpcMessage}
    {core : Concurrency.CoreId}
    {req : Option (Capability × Array SeLe4n.CPtr)} {target : Option (TCB × Option CSpaceAddr)}
    {st : SystemState}
    (R : SystemState → SystemState → Prop)
    (hRefl : ∀ s : SystemState, s.objects.invExt → R s s)
    (hTrans : ∀ a b c : SystemState, a.objects.invExt → R a b → R b c → R a c)
    (hReply : ∀ (r t : SeLe4n.ThreadId) (m : IpcMessage) (c : Concurrency.CoreId) (s : SystemState),
      s.objects.invExt → R s (endpointReplyOnCore r t m c s).1)
    (hPop : ∀ (rid : SeLe4n.ReplyId) (t : SeLe4n.ThreadId) (s s' : SystemState)
      (r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)),
      s.objects.invExt → replyRecvPopDonation rid t s = .ok (r, s') → R s s')
    (hXfer : ∀ (req : Option (Capability × Array SeLe4n.CPtr))
      (target : Option (TCB × Option CSpaceAddr)) (s s' : SystemState) (x : CapTransferSummary),
      s.objects.invExt → receiveTransferCaps req none target s = .ok (x, s') → R s s')
    (hAns : ∀ (a : Option Architecture.FaultReplyOutcome) (s : SystemState) (t : SeLe4n.ThreadId)
      (capInfo : Nat), s.objects.invExt → R s (replyRecvAnswerCaller a s t capInfo))
    (hRrsc : ∀ (s : SystemState) (t : SeLe4n.ThreadId), s.objects.invExt →
      R s (receiveReturnSchedContext true s t))
    (hDesched : ∀ (s : SystemState) (t : SeLe4n.ThreadId), s.objects.invExt →
      R s (descheduleAtPlacement s t))
    (hInv : st.objects.invExt) (hA : replyRecvPopAdmits st rid prevCaller = true) :
    R st (_root_.SeLe4n.Kernel.RefusalCarrying.stoppedState (endpointReplyRecvAnsweringBodyThenR answer recvEp tid rid
      prevCaller msg core req target) st) := by
  have hNR : ∀ (ret? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId))
      (s : SystemState), s.objects.invExt → R s (replyRecvNothingReceived core ret? s) := by
    intro ret? s hS
    unfold replyRecvNothingReceived
    cases ret? with
    | none => exact hRefl s hS
    | some p =>
      obtain ⟨_, holder⟩ := p
      try dsimp only
      by_cases hK : s.scheduler.currentOnCore core = some holder
      · rw [descheduleKeepingCurrentOnCore_of_current s holder core hK]
        exact hRefl s hS
      rw [descheduleKeepingCurrentOnCore_of_not_current s holder core hK]
      exact hDesched s holder hS
  unfold _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState endpointReplyRecvAnsweringBodyThenR
  have h1 := hReply tid prevCaller msg core st hInv
  have hInv1 := endpointReplyOnCore_preserves_objects_invExt tid prevCaller msg core st hInv
  generalize hRp : endpointReplyOnCore tid prevCaller msg core st = Rp at h1 hInv1
  obtain ⟨st1, r1⟩ := Rp
  cases r1 with
  | error e1 => exact h1
  | ok sgi =>
  dsimp only
  obtain ⟨⟨ret?, popped⟩, hPop1⟩ := replyRecvPopDonation_ok_of_admits (replier := tid) (msg := msg)
    (core := core) hInv (by rw [hRp]) hA
  rw [hRp] at hPop1
  dsimp only at hPop1
  have hPopR : replyRecvPopDonationR rid prevCaller st1 = .ok (ret?, popped) := by
    have := replyRecvPopDonationR_eq rid prevCaller st1
    rw [hPop1] at this
    cases hq : replyRecvPopDonationR rid prevCaller st1 with
    | error es => rw [hq] at this; cases this
    | ok r => rw [hq] at this; cases this; rfl
  have hInvP := replyRecvPopDonation_preserves_objects_invExt rid prevCaller st1 popped ret? hInv1 hPop1
  rw [replyRecvEntryPopRefusal?_none_of_pop hRp hPop1]
  dsimp only
  rw [hPopR]
  dsimp only
  have h2 := hTrans _ _ _ hInv h1 (hPop _ _ _ _ _ hInv1 hPop1)
  have hXo := receiveTransferCaps_eq_done req none target popped
  generalize receiveTransferCapsDone req none target popped = D at hXo ⊢
  obtain ⟨summary, st1p⟩ := D
  dsimp only
  have hInvD : st1p.objects.invExt := receiveTransferCaps_objects_invExt hInvP hXo
  have h3 := hTrans _ _ _ hInv h2 (hXfer _ _ _ _ _ hInvP hXo)
  have hInvA := replyRecvAnswerCaller_preserves_objects_invExt answer st1p prevCaller
    summary.capInfo hInvD
  have h4 := hTrans _ _ _ hInv h3 (hAns answer st1p prevCaller summary.capInfo hInvD)
  generalize replyRecvAnswerCaller answer st1p prevCaller summary.capInfo = stA at h4 hInvA ⊢
  cases recvEp stA with
  | error e => exact hTrans _ _ _ hInv h4 (hNR _ _ hInvA)
  | ok epId =>
  dsimp only
  have hInvX := receiveReturnSchedContext_objects_invExt true _ tid hInvA
  have h5 := hTrans _ _ _ hInv h4 (hRrsc _ tid hInvA)
  generalize receiveReturnSchedContext true stA tid = X at h5 hInvX ⊢
  generalize hV : endpointReceiveWithCapsOnCore epId tid (some rid) core X = V
  obtain ⟨st2, r2⟩ := V
  cases r2 with
  | error e2 =>
    rw [endpointReceiveWithCapsOnCore_error_state hV]
    exact hTrans _ _ _ hInv h5 (hNR _ _ hInvX)
  | ok v =>
  obtain ⟨next, summary', sgi'⟩ := v
  dsimp only
  cases replyRecvPostReceiveDonationR tid next ret? st2 with
  | ok u => exact hRefl st hInv
  | error es =>
    obtain ⟨e3, s3⟩ := es
    exact hTrans _ _ _ hInv h5 (hNR _ _ hInvX)

/-- The after-reply transfer arm's stopped state: a refused pop admission
stops where it started; past it, the composite's
(`endpointReplyRecvAnsweringBodyThenR_stoppedState_induct`). -/
theorem replyRecvTransferThenR_stoppedState_induct
    {recvEp : SystemState → Except KernelError SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat} {msg : IpcMessage}
    {grant : Bool} {core : Concurrency.CoreId} {st : SystemState}
    (R : SystemState → SystemState → Prop)
    (hRefl : ∀ s : SystemState, s.objects.invExt → R s s)
    (hTrans : ∀ a b c : SystemState, a.objects.invExt → R a b → R b c → R a c)
    (hReply : ∀ (r t : SeLe4n.ThreadId) (m : IpcMessage) (c : Concurrency.CoreId) (s : SystemState),
      s.objects.invExt → R s (endpointReplyOnCore r t m c s).1)
    (hPop : ∀ (rid : SeLe4n.ReplyId) (t : SeLe4n.ThreadId) (s s' : SystemState)
      (r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)),
      s.objects.invExt → replyRecvPopDonation rid t s = .ok (r, s') → R s s')
    (hXfer : ∀ (req : Option (Capability × Array SeLe4n.CPtr))
      (target : Option (TCB × Option CSpaceAddr)) (s s' : SystemState) (x : CapTransferSummary),
      s.objects.invExt → receiveTransferCaps req none target s = .ok (x, s') → R s s')
    (hAns : ∀ (a : Option Architecture.FaultReplyOutcome) (s : SystemState) (t : SeLe4n.ThreadId)
      (capInfo : Nat), s.objects.invExt → R s (replyRecvAnswerCaller a s t capInfo))
    (hRrsc : ∀ (s : SystemState) (t : SeLe4n.ThreadId), s.objects.invExt →
      R s (receiveReturnSchedContext true s t))
    (hDesched : ∀ (s : SystemState) (t : SeLe4n.ThreadId), s.objects.invExt →
      R s (descheduleAtPlacement s t))
    (hInv : st.objects.invExt) :
    R st (_root_.SeLe4n.Kernel.RefusalCarrying.stoppedState (replyRecvTransferThenR recvEp tid rid
      prevCaller label msg grant core) st) := by
  by_cases hA : replyRecvPopAdmits st rid prevCaller = true
  · have h := endpointReplyRecvAnsweringBodyThenR_stoppedState_induct R hRefl hTrans hReply hPop
      hXfer hAns hRrsc hDesched hInv hA (tid := tid) (rid := rid) (core := core)
      (answer := replyRecvCallerFaultAnswer? st prevCaller label msg) (recvEp := recvEp)
      (msg := replyRecvLegMessage (replyRecvCallerFaultAnswer? st prevCaller label msg) msg)
      (req := if (replyRecvCallerFaultAnswer? st prevCaller label msg).isSome then none
        else replyCapRequest st tid grant)
      (target := receiverCapTarget? st prevCaller)
    unfold _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState at h ⊢
    unfold replyRecvTransferThenR
    rw [ite_eq_left hA]
    exact h
  · unfold _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState replyRecvTransferThenR
    rw [ite_eq_right hA]
    exact hRefl st hInv

/-- The after-reply signal arm's stopped state: the state handed in, or the
state the `.reply` arm's transition left. -/
theorem replyRecvCompletesSignalArmThenR_stoppedState_induct {ctx : LabelingContext}
    {recvEp : SystemState → Except KernelError SeLe4n.ObjId} {tid prevCaller : SeLe4n.ThreadId}
    {label : Nat} {msg : IpcMessage} {grant : Bool} {core : Concurrency.CoreId} {st : SystemState}
    (R : SystemState → SystemState → Prop)
    (hRefl : ∀ s : SystemState, s.objects.invExt → R s s)
    (hReplyArm : ∀ (s s' : SystemState), s.objects.invExt →
      replyTransferOnCoreChecked ctx tid prevCaller (replyRecvReplyMessageInfo label msg)
        msg.registers msg grant core s true = .ok ((), s') → R s s')
    (hInv : st.objects.invExt) :
    R st (_root_.SeLe4n.Kernel.RefusalCarrying.stoppedState (replyRecvCompletesSignalArmThenR ctx
      recvEp tid prevCaller label msg grant core) st) := by
  unfold _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState replyRecvCompletesSignalArmThenR
  cases hT : replyTransferOnCoreChecked ctx tid prevCaller (replyRecvReplyMessageInfo label msg)
      msg.registers msg grant core st true with
  | error e => exact hRefl st hInv
  | ok p =>
    obtain ⟨⟨⟩, st1⟩ := p
    have h1 := hReplyArm st st1 hInv hT
    dsimp only
    cases recvEp st1 with
    | error e => exact h1
    | ok epId =>
      dsimp only
      by_cases hC : (receiveCompletesSignal ctx st1 tid && receiverIpcReady st1 tid &&
          completeSignalAdmits st1 tid) = true
      · rw [ite_eq_left hC]
        cases completeSignalArm ctx tid (receiverBoundNotification st1 tid) core st1 with
        | ok r => exact hRefl st hInv
        | error e => exact h1
      · rw [ite_eq_right hC]; exact hRefl st hInv

/-- **A relation every leg of an answering reply-receive in seL4's order keeps
holds across its stopped state** (WS-SX SX36.1): the transfer arm
(`replyRecvTransferThenR_stoppedState_induct`) or the arm whose receive
completes a bound notification, through the `.reply` arm's transition
(`hReplyArm`, `replyRecvCompletesSignalArmThenR_stoppedState_induct`). -/
theorem replyRecvAnsweringThenR_stoppedState_induct {ctx : LabelingContext}
    {recvEp : SystemState → Except KernelError SeLe4n.ObjId} {decoded : SyscallDecodeResult}
    {tid : SeLe4n.ThreadId} {core : Concurrency.CoreId} {rid : SeLe4n.ReplyId}
    {prevCaller : SeLe4n.ThreadId} {replyBadge : Option SeLe4n.Badge} {replyGrant : Bool}
    {st : SystemState}
    (R : SystemState → SystemState → Prop)
    (hRefl : ∀ s : SystemState, s.objects.invExt → R s s)
    (hTrans : ∀ a b c : SystemState, a.objects.invExt → R a b → R b c → R a c)
    (hReply : ∀ (r t : SeLe4n.ThreadId) (m : IpcMessage) (c : Concurrency.CoreId) (s : SystemState),
      s.objects.invExt → R s (endpointReplyOnCore r t m c s).1)
    (hPop : ∀ (rid : SeLe4n.ReplyId) (t : SeLe4n.ThreadId) (s s' : SystemState)
      (r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)),
      s.objects.invExt → replyRecvPopDonation rid t s = .ok (r, s') → R s s')
    (hXfer : ∀ (req : Option (Capability × Array SeLe4n.CPtr))
      (target : Option (TCB × Option CSpaceAddr)) (s s' : SystemState) (x : CapTransferSummary),
      s.objects.invExt → receiveTransferCaps req none target s = .ok (x, s') → R s s')
    (hAns : ∀ (a : Option Architecture.FaultReplyOutcome) (s : SystemState) (t : SeLe4n.ThreadId)
      (capInfo : Nat), s.objects.invExt → R s (replyRecvAnswerCaller a s t capInfo))
    (hRrsc : ∀ (s : SystemState) (t : SeLe4n.ThreadId), s.objects.invExt →
      R s (receiveReturnSchedContext true s t))
    (hDesched : ∀ (s : SystemState) (t : SeLe4n.ThreadId), s.objects.invExt →
      R s (descheduleAtPlacement s t))
    (hReplyArm : ∀ (info : MessageInfo) (regs : Array SeLe4n.RegValue) (msg : IpcMessage)
      (s s' : SystemState), s.objects.invExt →
      replyTransferOnCoreChecked ctx tid prevCaller info regs msg replyGrant core s true = .ok ((), s') →
      R s s')
    (hInv : st.objects.invExt) :
    R st (_root_.SeLe4n.Kernel.RefusalCarrying.stoppedState (replyRecvAnsweringThenR ctx recvEp
      decoded tid core rid prevCaller replyBadge replyGrant) st) := by
  have hS := replyRecvCompletesSignalArmThenR_stoppedState_induct (ctx := ctx) (recvEp := recvEp)
    (tid := tid) (prevCaller := prevCaller) (label := decoded.msgInfo.label)
    (msg := { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs decoded.msgInfo, badge := replyBadge }) (grant := replyGrant) (core := core) R hRefl
    (fun s s' h hT => hReplyArm _ _ _ s s' h hT) hInv
  have hX := replyRecvTransferThenR_stoppedState_induct (recvEp := recvEp) (tid := tid) (rid := rid)
    (prevCaller := prevCaller) (label := decoded.msgInfo.label)
    (msg := { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs decoded.msgInfo, badge := replyBadge }) (grant := replyGrant) (core := core)
    R hRefl hTrans hReply hPop hXfer hAns hRrsc hDesched hInv
  unfold _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState at hS hX ⊢
  unfold replyRecvAnsweringThenR
  dsimp only
  by_cases hSig : receiveCompletesSignal ctx st tid = true
  · rw [ite_eq_left hSig]; exact hS
  · rw [ite_eq_right hSig]
    cases hY : replyRecvTransferThenR recvEp tid rid prevCaller decoded.msgInfo.label
        { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs decoded.msgInfo, badge := replyBadge }
        replyGrant core st with
    | error es => rw [hY] at hX; exact hX
    | ok r => exact hRefl st hInv


/-- **A relation every reply-receive leg keeps holds across an after-reply
report** (`replyRecvAnsweringThenR_stoppedState_induct` at the entry's
reply-receive). -/
theorem ReplyRecvAfterReplyEntry.induct {ctx : LabelingContext} {e : Concurrency.CoreId}
    {st s : SystemState} (h : ReplyRecvAfterReplyEntry ctx e st s)
    (R : SystemState → SystemState → Prop)
    (hRefl : ∀ s : SystemState, s.objects.invExt → R s s)
    (hTrans : ∀ a b c : SystemState, a.objects.invExt → R a b → R b c → R a c)
    (hReply : ∀ (r t : SeLe4n.ThreadId) (m : IpcMessage) (c : Concurrency.CoreId) (s : SystemState),
      s.objects.invExt → R s (endpointReplyOnCore r t m c s).1)
    (hPop : ∀ (rid : SeLe4n.ReplyId) (t : SeLe4n.ThreadId) (s s' : SystemState)
      (r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)),
      s.objects.invExt → replyRecvPopDonation rid t s = .ok (r, s') → R s s')
    (hXfer : ∀ (req : Option (Capability × Array SeLe4n.CPtr))
      (target : Option (TCB × Option CSpaceAddr)) (s s' : SystemState) (x : CapTransferSummary),
      s.objects.invExt → receiveTransferCaps req none target s = .ok (x, s') → R s s')
    (hAns : ∀ (a : Option Architecture.FaultReplyOutcome) (s : SystemState) (t : SeLe4n.ThreadId)
      (capInfo : Nat), s.objects.invExt → R s (replyRecvAnswerCaller a s t capInfo))
    (hRrsc : ∀ (s : SystemState) (t : SeLe4n.ThreadId), s.objects.invExt →
      R s (receiveReturnSchedContext true s t))
    (hDesched : ∀ (s : SystemState) (t : SeLe4n.ThreadId), s.objects.invExt →
      R s (descheduleAtPlacement s t))
    (hReplyArm : ∀ (t p : SeLe4n.ThreadId) (info : MessageInfo) (regs : Array SeLe4n.RegValue)
      (msg : IpcMessage) (g : Bool) (c : Concurrency.CoreId) (s s' : SystemState),
      s.objects.invExt →
      replyTransferOnCoreChecked ctx t p info regs msg g c s true = .ok ((), s') → R s s')
    (hTaint : ∀ (plan : TaintPlan) (pre s0 s : SystemState), R s0 s →
      R s0 (applySyscallTaint plan pre s))
    (hInv : st.objects.invExt) : R st s := by
  obtain ⟨tid, -, decoded, gate, rid, prevCaller, replyBadge, replyGrant, -, -, -, -, -, -, rfl⟩ := h
  have h0 : R st (_root_.SeLe4n.Kernel.RefusalCarrying.stoppedState
      (replyRecvAnsweringThenR ctx (replyRecvReceiveEndpoint ctx gate tid) decoded tid e rid
        prevCaller replyBadge replyGrant) st) :=
    replyRecvAnsweringThenR_stoppedState_induct R hRefl hTrans hReply hPop hXfer hAns hRrsc
    hDesched
    (fun info regs msg s s' hs hT => hReplyArm tid prevCaller info regs msg replyGrant e s s' hs hT)
    hInv
  exact replyRecvAfterReplyRefusalTaint_induct (fun x => R st x)
    (fun plan pre x hx => hTaint plan pre st x hx) h0

/-- The entry routed to a receive: `syscallEntryCheckedR_agrees`'s receive case. -/
theorem syscallEntryCheckedR_eq_of_receive (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (capAddr : SeLe4n.CPtr) (canReply : Bool) (replyAddr : SeLe4n.CPtr)
    (hCtx : ¬ isInsecureDefaultContext ctx = true)
    (hCur : st.scheduler.currentOnCore executingCore = some tid)
    (hObj : st.getObject? tid.toObjId = some (.tcb tcb))
    (hRecvRegs : SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .receive capAddr canReply replyAddr) :
    syscallEntryCheckedR ctx executingCore st =
      RefusalCarrying.ofKernelReporting (cancelReceiveBusyReply ctx executingCore)
        (syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32) st := by
  have hRegs : lookupThreadRegisterContext tid st = .ok (tcb.registerContext, st) := by
    simp only [lookupThreadRegisterContext, hObj]
  obtain ⟨decoded, hDec, hRecv, hCap, hZero, hLen, hReplyAddr⟩ :=
    SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReceive
      st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 capAddr canReply replyAddr hRecvRegs
  subst hCap
  simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRecvRegs, Bool.false_eq_true, ↓reduceIte]
  rw [routedExtraCapCount_eq hDec hRecv]
  rw [dispatchReceiveCheckedR_eq ctx decoded tid executingCore canReply replyAddr hRecv hLen
    hReplyAddr]
  simp only [RefusalCarrying.ofKernelReporting, cancelReceiveBusyReply, syscallEntryChecked, hCtx,
    hCur, hRegs, hDec, hObj, hRecvRegs, Bool.false_eq_true, ↓reduceIte, routedExtraCapCount_eq hDec hRecv]

/-- The entry routed to a short reply-receive: `syscallEntryCheckedR_agrees`'s
reply-receive case, reporting the skipped reply's receive's cancel
(`replyRecvEntryReport`). -/
theorem syscallEntryCheckedR_eq_of_replyRecv (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (capAddr : SeLe4n.CPtr) (msgInfo : MessageInfo)
    (hCtx : ¬ isInsecureDefaultContext ctx = true)
    (hCur : st.scheduler.currentOnCore executingCore = some tid)
    (hObj : st.getObject? tid.toObjId = some (.tcb tcb))
    (hRRRegs : SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .replyRecv capAddr msgInfo) :
    syscallEntryCheckedR ctx executingCore st =
      RefusalCarrying.ofKernelReporting (cancelReceiveBusyReply ctx executingCore)
        (syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32) st := by
  have hRegs : lookupThreadRegisterContext tid st = .ok (tcb.registerContext, st) := by
    simp only [lookupThreadRegisterContext, hObj]
  obtain ⟨decoded, hDec, hRR, hCap, hZero, hInfo, hRegs', hReply⟩ :=
    SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReplyRecv
      st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 capAddr msgInfo hRRRegs
  subst hCap hInfo
  simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRRRegs, Bool.false_eq_true, ↓reduceIte]
  rw [routedExtraCapCount_eq hDec hRR]
  rw [dispatchReplyRecvCheckedR_eq ctx decoded tid executingCore SeLe4n.arm64DefaultLayout
    tcb.registerContext hRR hRegs'.symm hReply (by decide) st
    (ReplyFrameCounted.of_decode (frameOf hObj) hDec (by rw [hRR]; rfl))]
  simp only [RefusalCarrying.ofKernelReporting, syscallEntryChecked, hCtx, hCur, hRegs, hDec,
    hObj, hRRRegs, hRR, cancelReceiveBusyReply, replyRecvEntryReport, Bool.false_eq_true,
    ↓reduceIte]

/-- The entry routed to a long reply-receive: `syscallEntryCheckedR_agrees`'s long
reply-receive case, reporting the skipped reply's receive's cancel
(`replyRecvEntryReport`). -/
theorem syscallEntryCheckedR_eq_of_replyRecvLong (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (capAddr : SeLe4n.CPtr) (msgInfo : MessageInfo)
    (hCtx : ¬ isInsecureDefaultContext ctx = true)
    (hCur : st.scheduler.currentOnCore executingCore = some tid)
    (hObj : st.getObject? tid.toObjId = some (.tcb tcb))
    (hRRLRegs : SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .replyRecvLong capAddr msgInfo) :
    syscallEntryCheckedR ctx executingCore st =
      RefusalCarrying.ofKernelReporting (cancelReceiveBusyReply ctx executingCore)
        (syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32) st := by
  have hRegs : lookupThreadRegisterContext tid st = .ok (tcb.registerContext, st) := by
    simp only [lookupThreadRegisterContext, hObj]
  simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRRLRegs, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hGt, hMax, -⟩ :=
    SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReplyRecvLong
      st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 capAddr msgInfo hRRLRegs
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  rw [hSz] at hGt
  have hT : st.getTcb? tid = some tcb := by
    rw [SystemState.getObject?_eq_getElem] at hObj
    simp only [SystemState.getTcb?, hObj]
  have hn0 : 0 < msgInfo.length - 4 := by omega
  have hn : msgInfo.length - 4 ≤ SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots := by
    have h116 : SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
    have h120 : maxMessageRegisters = 120 := rfl
    rw [h116]; rw [h120] at hMax; omega
  rw [SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq]
  cases hR0 : SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMr st tid 0 with
  | error e =>
    have hD := decodeSyscallArgsFromState_of_routedReplyLong_clamped st tid _ capAddr msgInfo
      .replyRecv (.inr (.inl ⟨hRRLRegs, rfl⟩)) 0 hn0 e hR0
    rw [routedExtraCapCount_of_msgInfo (n := msgInfo.extraCaps) ⟨_, hD, rfl⟩]
    have hE := dispatchReplyRecvCheckedR_eq ctx (clampedFrameDecode .replyRecv tcb.registerContext capAddr msgInfo)
      tid executingCore SeLe4n.arm64DefaultLayout tcb.registerContext rfl rfl rfl (by decide) st
      (ReplyFrameCounted.of_decode (frameOf hObj) hD rfl)
    simp only [clampedFrameDecode] at hE
    rw [hE]
    simp only [RefusalCarrying.ofKernelReporting, syscallEntryChecked, hCtx, hCur, hRegs, hD,
      cancelReceiveBusyReply, hObj, hRRLRegs, replyRecvEntryReport,
      Bool.false_eq_true, ↓reduceIte, clampedFrameDecode]
  | ok w0 =>
    dsimp only
    have hRead := SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferOverflowReadable
      hn ⟨w0, hR0⟩
    have hD := decodeSyscallArgsFromState_of_routedReplyLong_ok st tid _ capAddr msgInfo
      .replyRecv (.inr (.inl ⟨hRRLRegs, rfl⟩)) hRead
    rw [routedExtraCapCount_of_msgInfo (n := msgInfo.extraCaps) ⟨_, hD, rfl⟩]
    simp only [RefusalCarrying.ofKernelReporting, syscallEntryChecked, hCtx, hCur, hRegs, hD,
    cancelReceiveBusyReply, hObj, hRRLRegs, replyRecvEntryReport,
      Bool.false_eq_true, ↓reduceIte]
    exact dispatchReplyRecvLongCheckedR_eq ctx
      (longMessageDecode .replyRecv st tid tcb.registerContext capAddr msgInfo)
      tcb.registerContext capAddr tid executingCore st rfl hRRLRegs rfl rfl hRead
      (frameOf hObj)
/-- The entry routes the executing core's caller to a capability invocation. -/
def syscallEntryRoutesInvocation (ctx : LabelingContext) (executingCore : Concurrency.CoreId)
    (st : SystemState) : Prop :=
  ∃ tid tcb sid capAddr, ¬ isInsecureDefaultContext ctx = true ∧
    st.scheduler.currentOnCore executingCore = some tid ∧
    st.getObject? tid.toObjId = some (.tcb tcb) ∧
    SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .invoke sid capAddr

/-- The entry routes the executing core's caller to an invocation whose
arguments run past the layout's message registers. -/
def syscallEntryRoutesOverflowed (ctx : LabelingContext) (executingCore : Concurrency.CoreId)
    (st : SystemState) : Prop :=
  ∃ tid tcb sid capAddr len, ¬ isInsecureDefaultContext ctx = true ∧
    st.scheduler.currentOnCore executingCore = some tid ∧
    st.getObject? tid.toObjId = some (.tcb tcb) ∧
    SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .overflowed sid capAddr len

/-- The entry is its specification, each refusal reporting the receive's
cancel, on every route but a capability invocation's and an overflowed
invocation's (`syscallEntryCheckedR_agrees` covers those). -/
theorem syscallEntryCheckedR_eq_of_not_invocation (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (hNI : ¬ syscallEntryRoutesInvocation ctx executingCore st)
    (hNO : ¬ syscallEntryRoutesOverflowed ctx executingCore st) :
    syscallEntryCheckedR ctx executingCore st =
      RefusalCarrying.ofKernelReporting (cancelReceiveBusyReply ctx executingCore)
        (syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32) st := by
  by_cases hR : ∃ tid tcb, ¬ isInsecureDefaultContext ctx = true ∧
      st.scheduler.currentOnCore executingCore = some tid ∧
      st.getObject? tid.toObjId = some (.tcb tcb) ∧
      ((∃ capAddr canReply replyAddr, SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
          (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
          SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .receive capAddr canReply replyAddr) ∨
        (∃ capAddr msgInfo, SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
          (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
          SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .replyRecv capAddr msgInfo) ∨
        (∃ capAddr msgInfo, SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
          (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
          SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .replyRecvLong capAddr msgInfo))
  · obtain ⟨tid, tcb, hCtx, hCur, hObj, hRoute⟩ := hR
    rcases hRoute with ⟨capAddr, canReply, replyAddr, hRecvRegs⟩ | ⟨capAddr, msgInfo, hRRRegs⟩ |
      ⟨capAddr, msgInfo, hRRLRegs⟩
    · exact syscallEntryCheckedR_eq_of_receive ctx executingCore st tid tcb capAddr canReply replyAddr
        hCtx hCur hObj hRecvRegs
    · exact syscallEntryCheckedR_eq_of_replyRecv ctx executingCore st tid tcb capAddr msgInfo
        hCtx hCur hObj hRRRegs
    · exact syscallEntryCheckedR_eq_of_replyRecvLong ctx executingCore st tid tcb capAddr msgInfo
        hCtx hCur hObj hRRLRegs
  have hFix : cancelReceiveBusyReply ctx executingCore st = st := by
    unfold cancelReceiveBusyReply
    split
    · rfl
    · next hCtx =>
      split
      · rfl
      · next tid hCur =>
        split
        · next tcb hObj =>
          split
          · next capAddr canReply replyAddr hRecvRegs =>
            exact absurd ⟨tid, tcb, hCtx, hCur, hObj, .inl ⟨capAddr, canReply, replyAddr, hRecvRegs⟩⟩ hR
          · next capAddr msgInfo hRRRegs =>
            exact absurd ⟨tid, tcb, hCtx, hCur, hObj, .inr (.inl ⟨capAddr, msgInfo, hRRRegs⟩)⟩ hR
          · next capAddr msgInfo hRRLRegs =>
            exact absurd ⟨tid, tcb, hCtx, hCur, hObj, .inr (.inr ⟨capAddr, msgInfo, hRRLRegs⟩)⟩ hR
          · rfl
        · rfl
  rw [RefusalCarrying.ofKernelReporting_of_fixed _ hFix]
  simp only [syscallEntryCheckedR]
  split
  · next hCtx => simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, ↓reduceIte]
  · next hCtx =>
    split
    · next hCur => simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur,
        Bool.false_eq_true, ↓reduceIte]
    · next tid hCur =>
      split
      · next tcb hObj =>
        have hRegs : lookupThreadRegisterContext tid st = .ok (tcb.registerContext, st) := by
          simp only [lookupThreadRegisterContext, hObj]
        split
        · next capAddr hSigRegs =>
          obtain ⟨decoded, hDec, hSig, hCap, hZero⟩ :=
            SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedSignal
              st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 capAddr hSigRegs
          subst hCap
          rw [routedExtraCapCount_eq hDec hSig]
          rw [dispatchSignalCheckedR_eq ctx decoded tid executingCore hSig]
          simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hDec,
            Bool.false_eq_true, ↓reduceIte]
        · next capAddr hWaitRegs =>
          obtain ⟨decoded, hDec, hWait, hCap, hZero⟩ :=
            SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedWait
              st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 capAddr hWaitRegs
          subst hCap
          rw [routedExtraCapCount_eq hDec hWait]
          rw [dispatchWaitCheckedR_eq ctx decoded tid executingCore hWait]
          simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hDec,
            Bool.false_eq_true, ↓reduceIte]
        · next hYieldRegs =>
          obtain ⟨decoded, hDec, hYield, hZero⟩ :=
            SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedYield
              st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 hYieldRegs
          simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hDec,
            Bool.false_eq_true, ↓reduceIte,
            dispatchSyscallChecked, hYield, ne_eq, not_true_eq_false, dispatchYield,
            yieldOnCoreR_eq]
          cases yieldOnCore st executingCore <;> rfl
        · next capAddr msgInfo hSendRegs =>
          obtain ⟨decoded, hDec, hSend, hCap, hZero, -, -, -⟩ :=
            SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedSend
              st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 capAddr msgInfo hSendRegs
          subst hCap
          rw [routedExtraCapCount_eq hDec hSend]
          rw [dispatchSendCheckedR_eq ctx decoded _ _ _ tid executingCore st hSend
            (frameOf hObj) (.inl (blockedSenderRoute_of_send hSendRegs (.inl rfl)))]
          simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hDec,
            Bool.false_eq_true, ↓reduceIte]
        · next capAddr msgInfo hCallRegs =>
          obtain ⟨decoded, hDec, hCall, hCap, hZero, -, -, -⟩ :=
            SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedCall
              st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 capAddr msgInfo hCallRegs
          subst hCap
          rw [routedExtraCapCount_eq hDec hCall]
          rw [dispatchCallCheckedR_eq ctx decoded _ _ _ tid executingCore st hCall
            (frameOf hObj) (.inl (blockedSenderRoute_of_call hCallRegs (.inl rfl)))]
          simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hDec,
            Bool.false_eq_true, ↓reduceIte]
        · next capAddr msgInfo hReplyRegs =>
          obtain ⟨decoded, hDec, hReply, hCap, hZero, hInfo, hRegs'⟩ :=
            SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReply
              st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 capAddr msgInfo hReplyRegs
          subst hCap hInfo
          rw [routedExtraCapCount_eq hDec hReply]
          rw [dispatchReplyCheckedR_eq ctx decoded tid executingCore SeLe4n.arm64DefaultLayout tcb.registerContext
            hReply hRegs'.symm (by decide) st
            (ReplyFrameCounted.of_decode (frameOf hObj) hDec (by rw [hReply]; rfl))]
          simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hDec,
            Bool.false_eq_true, ↓reduceIte]
        · next capAddr canReply replyAddr hRecvRegs =>
          exact absurd ⟨tid, tcb, hCtx, hCur, hObj, .inl ⟨capAddr, canReply, replyAddr, hRecvRegs⟩⟩ hR
        · next capAddr msgInfo hRRRegs =>
          exact absurd ⟨tid, tcb, hCtx, hCur, hObj, .inr (.inl ⟨capAddr, msgInfo, hRRRegs⟩)⟩ hR
        · next sid capAddr hInvRegs =>
          exact absurd ⟨tid, tcb, sid, capAddr, hCtx, hCur, hObj, hInvRegs⟩ hNI
        · next sid capAddr hCfgRegs =>
          obtain ⟨hRouted, msgInfo, hMl, hDec⟩ :=
            SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedOverflowOne
              st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 sid capAddr hCfgRegs
          rw [routedExtraCapCount_of_msgInfo (n := msgInfo.extraCaps)
            (by rw [hDec]; split <;> exact ⟨_, rfl, rfl⟩)]
          rw [SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq]
          cases hR : SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMr st tid 0 with
          | error e =>
            have hE := dispatchShortArgsCheckedR_eq ctx
              (clampedFrameDecode sid tcb.registerContext capAddr msgInfo)
              tid executingCore (by simp [clampedFrameDecode, hRouted])
              (by simp [clampedFrameDecode, truncationMinimum_of_routedOverflowOne
                hRouted])
            simp only [clampedFrameDecode] at hE
            rw [congrFun hE st]
            simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hDec,
              SeLe4n.Kernel.Architecture.RegisterDecode.readOverflowWord, hR,
              SeLe4n.Kernel.Architecture.RegisterDecode.clampToInline, Array.size_map,
              show SeLe4n.arm64DefaultLayout.msgRegs.size = 4 from rfl,
              Bool.false_eq_true, ↓reduceIte]
          | ok w =>
            have hD := dispatchOverflowOneCheckedR_eq ctx
              { capAddr, msgInfo, operation := sid,
                msgRegs := SeLe4n.arm64DefaultLayout.msgRegs.map (readReg tcb.registerContext) ++
                  #[(⟨w⟩ : RegValue)],
                inlineCount := SeLe4n.arm64DefaultLayout.msgRegs.size, overflowCount := 1 ,
                canReply := Syscall.wordCanReply (readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.syscallNumReg),
                replyCPtr := SeLe4n.CPtr.ofWord (readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg)}
              tcb.registerContext w tid executingCore hRouted (.of_eq rfl 5)
              (show msgInfo.length = 5 by rw [hMl]; rfl)
            simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hDec,
              SeLe4n.Kernel.Architecture.RegisterDecode.readOverflowWord, hR,
              Bool.false_eq_true, ↓reduceIte]
            exact congrFun hD st
        · next capAddr msgInfo hLongRegs =>
          obtain ⟨hGt, hMax, -, -⟩ :=
            SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedSendLong
              st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 capAddr msgInfo hLongRegs
          have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
          rw [hSz] at hGt
          have hT : st.getTcb? tid = some tcb := by
            rw [SystemState.getObject?_eq_getElem] at hObj
            simp only [SystemState.getTcb?, hObj]
          have hn0 : 0 < msgInfo.length - 4 := by omega
          have hn : msgInfo.length - 4 ≤ SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots := by
            have h116 : SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
            have h120 : maxMessageRegisters = 120 := rfl
            rw [h116]; rw [h120] at hMax; omega
          rw [SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq]
          cases hR0 : SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMr st tid 0 with
          | error e =>
            have hD := decodeSyscallArgsFromState_of_routedSendLong_clamped st tid _ capAddr msgInfo
              hLongRegs 0 hn0 e hR0
            rw [routedExtraCapCount_of_msgInfo (n := msgInfo.extraCaps) ⟨_, hD, rfl⟩]
            have hE := dispatchSendCheckedR_eq ctx (clampedFrameDecode .send tcb.registerContext capAddr msgInfo)
              tcb.registerContext capAddr { msgInfo with length := 4 } tid executingCore st rfl
              (frameOf hObj) (.inr (.inr ⟨msgInfo, blockedSenderRoute_of_send hLongRegs (.inr rfl), rfl, 0, e, hn0, hR0⟩))
            simp only [clampedFrameDecode] at hE
            rw [hE]
            simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hD,
              Bool.false_eq_true, ↓reduceIte, clampedFrameDecode]
          | ok w0 =>
            dsimp only
            have hRead := SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferOverflowReadable
              hn ⟨w0, hR0⟩
            have hD := decodeSyscallArgsFromState_of_routedSendLong_ok st tid _ capAddr msgInfo
              hLongRegs hRead
            rw [routedExtraCapCount_of_msgInfo (n := msgInfo.extraCaps) ⟨_, hD, rfl⟩]
            simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hD,
              Bool.false_eq_true, ↓reduceIte]
            exact dispatchSendCheckedR_eq ctx
              (longSendDecode st tid tcb.registerContext capAddr msgInfo)
              tcb.registerContext capAddr msgInfo tid executingCore st rfl (frameOf hObj)
              (.inr (.inl ⟨blockedSenderRoute_of_send hLongRegs (.inr rfl), hRead⟩))
        · next capAddr msgInfo hCallLongRegs =>
          obtain ⟨hGt, hMax, -, -⟩ :=
            SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedCallLong
              st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 capAddr msgInfo hCallLongRegs
          have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
          rw [hSz] at hGt
          have hT : st.getTcb? tid = some tcb := by
            rw [SystemState.getObject?_eq_getElem] at hObj
            simp only [SystemState.getTcb?, hObj]
          have hn0 : 0 < msgInfo.length - 4 := by omega
          have hn : msgInfo.length - 4 ≤ SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots := by
            have h116 : SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
            have h120 : maxMessageRegisters = 120 := rfl
            rw [h116]; rw [h120] at hMax; omega
          rw [SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq]
          cases hR0 : SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMr st tid 0 with
          | error e =>
            have hD := decodeSyscallArgsFromState_of_routedCallLong_clamped st tid _ capAddr msgInfo
              hCallLongRegs 0 hn0 e hR0
            rw [routedExtraCapCount_of_msgInfo (n := msgInfo.extraCaps) ⟨_, hD, rfl⟩]
            have hE := dispatchCallCheckedR_eq ctx (clampedFrameDecode .call tcb.registerContext capAddr msgInfo)
              tcb.registerContext capAddr { msgInfo with length := 4 } tid executingCore st rfl
              (frameOf hObj) (.inr ⟨msgInfo, blockedSenderRoute_of_call hCallLongRegs (.inr rfl), rfl, 0, e, hn0, hR0⟩)
            simp only [clampedFrameDecode] at hE
            rw [hE]
            simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hD,
              Bool.false_eq_true, ↓reduceIte, clampedFrameDecode]
          | ok w0 =>
            dsimp only
            have hRead := SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferOverflowReadable
              hn ⟨w0, hR0⟩
            have hD := decodeSyscallArgsFromState_of_routedCallLong_ok st tid _ capAddr msgInfo
              hCallLongRegs hRead
            rw [routedExtraCapCount_of_msgInfo (n := msgInfo.extraCaps) ⟨_, hD, rfl⟩]
            simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hD,
              Bool.false_eq_true, ↓reduceIte]
            exact dispatchCallLongCheckedR_eq ctx
              (longCallDecode st tid tcb.registerContext capAddr msgInfo)
              tcb.registerContext capAddr msgInfo tid executingCore st rfl (frameOf hObj)
              (blockedSenderRoute_of_call hCallLongRegs (.inr rfl)) hRead
        · next capAddr msgInfo hReplyLongRegs =>
          obtain ⟨hGt, hMax, -⟩ :=
            SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReplyLong
              st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 capAddr msgInfo hReplyLongRegs
          have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
          rw [hSz] at hGt
          have hT : st.getTcb? tid = some tcb := by
            rw [SystemState.getObject?_eq_getElem] at hObj
            simp only [SystemState.getTcb?, hObj]
          have hn0 : 0 < msgInfo.length - 4 := by omega
          have hn : msgInfo.length - 4 ≤ SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots := by
            have h116 : SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
            have h120 : maxMessageRegisters = 120 := rfl
            rw [h116]; rw [h120] at hMax; omega
          rw [SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq]
          cases hR0 : SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMr st tid 0 with
          | error e =>
            have hD := decodeSyscallArgsFromState_of_routedReplyLong_clamped st tid _ capAddr msgInfo
              .reply (.inl ⟨hReplyLongRegs, rfl⟩) 0 hn0 e hR0
            rw [routedExtraCapCount_of_msgInfo (n := msgInfo.extraCaps) ⟨_, hD, rfl⟩]
            have hE := dispatchReplyCheckedR_eq ctx (clampedFrameDecode .reply tcb.registerContext capAddr msgInfo)
              tid executingCore SeLe4n.arm64DefaultLayout tcb.registerContext rfl rfl (by decide) st
              (ReplyFrameCounted.of_decode (frameOf hObj) hD rfl)
            simp only [clampedFrameDecode] at hE
            rw [hE]
            simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hD,
              Bool.false_eq_true, ↓reduceIte, clampedFrameDecode]
          | ok w0 =>
            dsimp only
            have hRead := SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferOverflowReadable
              hn ⟨w0, hR0⟩
            have hD := decodeSyscallArgsFromState_of_routedReplyLong_ok st tid _ capAddr msgInfo
              .reply (.inl ⟨hReplyLongRegs, rfl⟩) hRead
            rw [routedExtraCapCount_of_msgInfo (n := msgInfo.extraCaps) ⟨_, hD, rfl⟩]
            simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hD,
              Bool.false_eq_true, ↓reduceIte]
            exact dispatchReplyLongCheckedR_eq ctx
              (longMessageDecode .reply st tid tcb.registerContext capAddr msgInfo)
              tcb.registerContext capAddr tid executingCore st rfl hReplyLongRegs rfl hRead
              (frameOf hObj)
        · next capAddr msgInfo hReplyRecvLongRegs =>
          exact absurd ⟨tid, tcb, hCtx, hCur, hObj, .inr (.inr ⟨capAddr, msgInfo, hReplyRecvLongRegs⟩)⟩ hR
        · next sid capAddr msgInfo hTrRegs =>
          obtain ⟨hSC, -, hMax, hShortDec, -⟩ :=
            SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedTransferring
              st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 sid capAddr msgInfo hTrRegs
          have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
          split
          · next hShort =>
            rw [routedExtraCapCount_of_msgInfo (n := msgInfo.extraCaps)
              ⟨_, hShortDec (by rw [hSz]; exact hShort), rfl⟩]
            rw [show dispatchTransferringCheckedR ctx sid capAddr tcb.registerContext msgInfo.length
                tid executingCore (operationExtraCapCount sid msgInfo.extraCaps) st = _ from
              dispatchTransferringCheckedR_eq ctx
                { capAddr, msgInfo, operation := sid,
                  msgRegs := SeLe4n.arm64DefaultLayout.msgRegs.map (readReg tcb.registerContext),
                  inlineCount := SeLe4n.arm64DefaultLayout.msgRegs.size, overflowCount := 0 ,
                  canReply := Syscall.wordCanReply (readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.syscallNumReg),
                  replyCPtr := SeLe4n.CPtr.ofWord (readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg)}
                sid tid executingCore st rfl hSC tcb.registerContext capAddr msgInfo
                (frameOf hObj) (.inl ⟨blockedSenderRoute_of_transferring hTrRegs hSC, fun h => absurd hShort (by omega)⟩)]
            simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs,
              hShortDec (by rw [hSz]; exact hShort), Bool.false_eq_true, ↓reduceIte]
          · next hLong =>
            have hGt : 4 < msgInfo.length := by omega
            have hRR : (SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) SeLe4n.arm64DefaultLayout tcb.registerContext 32 =
                  .replyLong capAddr msgInfo ∧ sid = .reply) ∨
                (SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) SeLe4n.arm64DefaultLayout tcb.registerContext 32 =
                  .replyRecvLong capAddr msgInfo ∧ sid = .replyRecv) ∨
                (SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) SeLe4n.arm64DefaultLayout tcb.registerContext 32 =
                  .transferring sid capAddr msgInfo ∧ 4 < msgInfo.length) :=
              .inr (.inr ⟨hTrRegs, hGt⟩)
            have hT : st.getTcb? tid = some tcb := by
              rw [SystemState.getObject?_eq_getElem] at hObj
              simp only [SystemState.getTcb?, hObj]
            have hn0 : 0 < msgInfo.length - 4 := by omega
            have hn : msgInfo.length - 4 ≤ SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots := by
              have h116 : SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
              have h120 : maxMessageRegisters = 120 := rfl
              rw [h116]; rw [h120] at hMax; omega
            rw [SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq]
            cases hR0 : SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMr st tid 0 with
            | error e =>
              have hD := decodeSyscallArgsFromState_of_routedReplyLong_clamped st tid _ capAddr msgInfo
                sid hRR 0 hn0 e hR0
              rw [routedExtraCapCount_of_msgInfo (n := msgInfo.extraCaps) ⟨_, hD, rfl⟩]
              have hE := dispatchTransferringCheckedR_eq ctx
                (clampedFrameDecode sid tcb.registerContext capAddr msgInfo)
                sid tid executingCore st rfl hSC tcb.registerContext capAddr
                { msgInfo with length := 4 } (frameOf hObj)
                (.inr ⟨msgInfo, blockedSenderRoute_of_transferring hTrRegs hSC, rfl, 0, e, hn0, hR0⟩)
              simp only [clampedFrameDecode] at hE
              rw [hE]
              simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hD,
                Bool.false_eq_true, ↓reduceIte, clampedFrameDecode]
            | ok w0 =>
              dsimp only
              have hRead := SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferOverflowReadable
                hn ⟨w0, hR0⟩
              have hD := decodeSyscallArgsFromState_of_routedReplyLong_ok st tid _ capAddr msgInfo
                sid hRR hRead
              rw [routedExtraCapCount_of_msgInfo (n := msgInfo.extraCaps) ⟨_, hD, rfl⟩]
              simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hD,
                Bool.false_eq_true, ↓reduceIte]
              exact dispatchTransferringCheckedR_eq ctx
                (longMessageDecode sid st tid tcb.registerContext capAddr msgInfo)
                sid tid executingCore st rfl hSC tcb.registerContext capAddr msgInfo
                (frameOf hObj) (.inl ⟨blockedSenderRoute_of_transferring hTrRegs hSC, fun _ => hRead⟩)
        · next sid capAddr hAudRegs =>
          obtain ⟨decoded, hDec, hSid, hRouted, hCap, hZero, hRegs', hMIa⟩ :=
            SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedAudited
              st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 sid capAddr hAudRegs
          subst hCap hSid
          rw [routedExtraCapCount_eq hDec rfl]
          rw [dispatchAuditedCheckedR_eq ctx decoded tcb.registerContext tid executingCore
            hRouted (.of_eq hRegs' 4) (routedLength_of_decode hMIa).symm]
          simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hDec,
            Bool.false_eq_true, ↓reduceIte]
        · next sid capAddr len hOvRegs =>
          exact absurd ⟨tid, tcb, sid, capAddr, len, hCtx, hCur, hObj, hOvRegs⟩ hNO
        · next sid capAddr hShortRegs =>
          obtain ⟨decoded, hDec, hSid, hRouted, hCap, hZero, -, hT⟩ :=
            SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedShortArgs
              st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 sid capAddr hShortRegs
          subst hCap hSid
          rw [routedExtraCapCount_eq hDec rfl]
          rw [dispatchShortArgsCheckedR_eq ctx decoded tid executingCore hRouted hT]
          simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hDec,
            Bool.false_eq_true, ↓reduceIte]
        · next e hRefRegs =>
          have hD := SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedRefused
            st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 e hRefRegs
          simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hD,
            Bool.false_eq_true, ↓reduceIte]
          unfold routedRefusalOf decodeRefusalAnswer
          rw [hObj, Syscall.isSome_ofWord?]
          rfl
        · rfl
      · next o hNot hObj =>
        have hRegs : lookupThreadRegisterContext tid st = .error .illegalState := by
          unfold lookupThreadRegisterContext; rw [hObj]
          cases o <;> first | rfl | exact absurd rfl (hNot _)
        simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs,
          Bool.false_eq_true, ↓reduceIte]
      · next hObj =>
        have hRegs : lookupThreadRegisterContext tid st = .error .objectNotFound := by
          simp only [lookupThreadRegisterContext, hObj]
        simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs,
          Bool.false_eq_true, ↓reduceIte]


-- ============================================================================
-- The entry with its operand's failed resolution told apart
-- ============================================================================


/-- **An overflowed invocation agrees with its specification**: its arm, read
from the long message's words, is the checked dispatch of the decode they read
to, but that an untyped retype's reset may stop at a preemption point
(`dispatchOverflowedCheckedR_agrees`). -/
theorem syscallEntryCheckedR_agrees_of_overflowed (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (sid : OperationId) (capAddr : SeLe4n.CPtr) (len : Nat)
    (hCtx : ¬ isInsecureDefaultContext ctx = true)
    (hCur : st.scheduler.currentOnCore executingCore = some tid)
    (hObj : st.getObject? tid.toObjId = some (.tcb tcb))
    (hOvRegs : SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .overflowed sid capAddr len) :
    RefusalCarrying.Agrees (cancelReceiveBusyReply ctx executingCore st)
      (syscallEntryCheckedR ctx executingCore st)
      (syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32 st) := by
  have hFix : cancelReceiveBusyReply ctx executingCore st = st := by
    simp only [cancelReceiveBusyReply, hCtx, hCur, hObj, hOvRegs, Bool.false_eq_true,
      ↓reduceIte]
  rw [hFix]
  have hRegs : lookupThreadRegisterContext tid st = .ok (tcb.registerContext, st) := by
    simp only [lookupThreadRegisterContext, hObj]
  simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hOvRegs, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨msgInfo, hMI, hLenEq, hGt, hMax, hRt, -⟩ :=
    SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedOverflowed
      st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 sid capAddr len hOvRegs
  subst hLenEq
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  rw [hSz] at hGt
  have hT : st.getTcb? tid = some tcb := by
    rw [SystemState.getObject?_eq_getElem] at hObj
    simp only [SystemState.getTcb?, hObj]
  have hn0 : 0 < msgInfo.length - 4 := by omega
  have hn : msgInfo.length - 4 ≤ SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots := by
    have h116 : SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
    have h120 : maxMessageRegisters = 120 := rfl
    rw [h116]; rw [h120] at hMax; omega
  rw [SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq]
  cases hR0 : SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMr st tid 0 with
  | error e =>
    have hD := decodeSyscallArgsFromState_of_routedOverflowed_clamped st tid _ sid capAddr
      msgInfo hMI hOvRegs 0 hn0 e hR0
    rw [routedExtraCapCount_of_msgInfo (n := msgInfo.extraCaps) ⟨_, hD, rfl⟩]
    have hE := dispatchShortArgsCheckedR_eq ctx (clampedFrameDecode sid tcb.registerContext capAddr msgInfo)
      tid executingCore (by simp [clampedFrameDecode, hRt])
      (by simp [clampedFrameDecode, truncationMinimum_of_routedOverflowOne hRt])
    simp only [clampedFrameDecode] at hE
    left
    rw [congrFun hE st]
    simp only [RefusalCarrying.ofKernel, syscallEntryChecked, hCtx, hCur, hRegs, hD,
      Bool.false_eq_true, ↓reduceIte, clampedFrameDecode]
    split <;> next h => simp only [h]
  | ok w0 =>
    dsimp only
    have hRead := SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferOverflowReadable
      hn ⟨w0, hR0⟩
    have hD := decodeSyscallArgsFromState_of_routedOverflowed_ok st tid _ sid capAddr
      msgInfo hMI hOvRegs hRead
    rw [routedExtraCapCount_of_msgInfo (n := msgInfo.extraCaps) ⟨_, hD, rfl⟩]
    have hW : overflowWordAt st tid 0 = w0 := by rw [overflowWordAt_eq, hR0]
    have hDisp := dispatchOverflowedCheckedR_agrees ctx st tid tcb.registerContext sid
      capAddr msgInfo executingCore hRt (by omega) st
    simp only [hW] at hDisp
    simp only [syscallEntryChecked, hCtx, hCur, hRegs, hD, Bool.false_eq_true, ↓reduceIte]
    exact hDisp

/-- WS-SX SX53.3 part 2 (D94): **the entry agrees with its specification**: on
every route its specification with each refusal reporting the receive's cancel,
except that a capability invocation whose delete loop stopped, or an untyped
retype whose reset stopped, answers an internal code with the state the
specification commits (`dispatchInvocationCheckedR_agrees`,
`syscallEntryCheckedR_agrees_of_overflowed`). -/
theorem syscallEntryCheckedR_agrees (ctx : LabelingContext) (executingCore : Concurrency.CoreId)
    (st : SystemState) :
    RefusalCarrying.Agrees (cancelReceiveBusyReply ctx executingCore st)
      (syscallEntryCheckedR ctx executingCore st)
      (syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32 st) := by
  by_cases hI : syscallEntryRoutesInvocation ctx executingCore st
  · obtain ⟨tid, tcb, sid, capAddr, hCtx, hCur, hObj, hInvRegs⟩ := hI
    have hFix : cancelReceiveBusyReply ctx executingCore st = st := by
      simp only [cancelReceiveBusyReply, hCtx, hCur, hObj, hInvRegs, Bool.false_eq_true,
        ↓reduceIte]
    rw [hFix]
    have hRegs : lookupThreadRegisterContext tid st = .ok (tcb.registerContext, st) := by
      simp only [lookupThreadRegisterContext, hObj]
    obtain ⟨decoded, hDec, hSid, hRouted, hCap, hZero, hRegs', hLenT⟩ :=
      SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedInvoke
        st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 sid capAddr hInvRegs
    subst hCap hSid
    have hE : syscallEntryCheckedR ctx executingCore st =
        dispatchInvocationCheckedR ctx decoded.operation decoded.capAddr tcb.registerContext tid
          executingCore (routedExtraCapCount decoded.operation tcb.registerContext) st := by
      simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hInvRegs, Bool.false_eq_true, ↓reduceIte]
    have hK : syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32 st =
        dispatchSyscallChecked ctx decoded tid executingCore st := by
      simp only [syscallEntryChecked, hCtx, hCur, hRegs, hDec, Bool.false_eq_true, ↓reduceIte]
    rw [hE, hK, routedExtraCapCount_eq hDec rfl]
    exact dispatchInvocationCheckedR_agrees ctx decoded tcb.registerContext tid executingCore
      hRouted (.of_eq hRegs' 4) hLenT (fun hW => decodeSyscallArgsFromState_length_of_noOverflow hDec
        (by rw [hW]; rfl)) st
  · by_cases hO : syscallEntryRoutesOverflowed ctx executingCore st
    · obtain ⟨tid, tcb, sid, capAddr, len, hCtx, hCur, hObj, hOvRegs⟩ := hO
      exact syscallEntryCheckedR_agrees_of_overflowed ctx executingCore st tid tcb sid capAddr len
        hCtx hCur hObj hOvRegs
    · exact RefusalCarrying.agrees_of_eq_reporting
        (syscallEntryCheckedR_eq_of_not_invocation ctx executingCore st hI hO)

/-- Whether a resolved slot holds no capability user space may hold
(`capHeldNone`). -/
@[inline] def slotHeldNone (c : Option Capability) : Bool := capHeldNone c

/-- Whether a receive refuses the capability in a resolved slot at its type or
its right (`receiveGateRefuses`), on the slot's words
(`operationTargetAcceptedW`). -/
@[inline] def receiveSlotRefused (sid : OperationId) (tid : SeLe4n.ThreadId) (st : SystemState)
    (c : Option Capability) : Bool :=
  match c with
  | some cap => receiveGateRefuses sid tid st cap
  | none => false

/-- Whether a resolved slot's capability is refused as seL4's `handleRecv`
refuses it, its lookup's failure rather than the arm's: `false`, with nothing
read, on every syscall that does not receive on its capability. -/
@[inline] def receiveRefusedAt (sid : OperationId) (tid : SeLe4n.ThreadId) (st : SystemState)
    (c : Option Capability) : Bool :=
  operationReceivesOnCap sid && receiveSlotRefused sid tid st c

theorem receiveRefusedAt_some (sid : OperationId) (tid : SeLe4n.ThreadId) (st : SystemState)
    (cap : Capability) :
    receiveRefusedAt sid tid st (some cap) = receiveGateRefuses sid tid st cap := by
  unfold receiveRefusedAt receiveSlotRefused receiveGateRefuses
  cases operationReceivesOnCap sid <;> rfl

/-- The arm's result on a resolved slot.  Where the slot holds no capability
user space may hold (`noCap`: an empty slot, or a capability naming a reserved
idle object, `capHeldNone`), the resolution `syscallResolveCap` fails with
`.invalidCapability`, so a refusal with that error is the resolution's, handed
to `onLookup`; any other result is the arm's, handed to `kArm`.  The arm runs
once, on the slot's contents, as `dispatchOperandCheckedR` runs it. -/
@[inline] noncomputable def noCapRefusal {β : Type} (noCap : Bool)
    (kArm : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (onLookup : KernelError → SystemState → β)
    (r : Except (KernelError × SystemState) (Unit × SystemState)) : β :=
  match r with
  | .error (e, s) =>
    if noCap = true ∧ e = (.invalidCapability 0) then onLookup e s else kArm (.error (e, s))
  | .ok v => kArm (.ok v)

/-- The gate a receive's reply capability is looked up through: the caller's
CSpace root and the reply capability's address.  The right it carries is never
read: `lookupReplyCap` asks the reply authority itself, whatever the gate
carries (`lookupReplyCap_congr`), so the gate carries `none`, which the
compiled code builds with no closed term. -/
@[inline] def replyCapGate (tid : SeLe4n.ThreadId) (root : Option Capability)
    (replyAddr : SeLe4n.CPtr) : SyscallGate :=
  { callerId := tid, cspaceRootCap := root, capAddr := replyAddr, requiredRight := none }

set_option compiler.extract_closed false in
/-- **A receive's arm result, its reply capability's failed lookup told
apart** (seL4-MCS's `lookupReply`, `syscall.c`): on a receive that names a reply
capability (`names`), a `failedLookup` refusal that the reply capability's own
lookup through `gate` raises, re-read on the state the refusal hands back
(`lookupReplyCap`), is handed to `onReply` with its lookup fault, which the
entry raises as the receive's capability fault at the reply capability's
address (`receiveReplyFaults`); every other result is the arm's, handed to
`kArm`. -/
@[inline] def replyLookupRefusal {β : Type} (names : Bool) (tid : SeLe4n.ThreadId)
    (replyAddr : SeLe4n.CPtr)
    (kArm : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (onReply : LookupFault → SystemState → β)
    (r : Except (KernelError × SystemState) (Unit × SystemState)) : β :=
  match r with
  | .error (.failedLookup w lf, s) =>
    if names && !w then
      match lookupReplyCap (replyCapGate tid (callerCspaceRoot s tid) replyAddr) s with
      | .error lf' => if lf' = lf then onReply lf s else kArm (.error (.failedLookup w lf, s))
      | .ok _ => kArm (.error (.failedLookup w lf, s))
    else kArm (.error (.failedLookup w lf, s))
  | r => kArm r

/-- A function of `replyLookupRefusal`'s result is the refusal told apart with
the function taken into each continuation. -/
theorem replyLookupRefusal_map {β γ : Type} (g : β → γ) (names : Bool) (tid : SeLe4n.ThreadId)
    (replyAddr : SeLe4n.CPtr)
    (kArm : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (onReply : LookupFault → SystemState → β)
    (r : Except (KernelError × SystemState) (Unit × SystemState)) :
    g (replyLookupRefusal names tid replyAddr kArm onReply r) =
      replyLookupRefusal names tid replyAddr (fun r => g (kArm r)) (fun lf s => g (onReply lf s)) r := by
  unfold replyLookupRefusal
  split
  · split
    · split
      · split <;> rfl
      · rfl
    · rfl
  · rfl

/-- The reply capability's address a reply-receive names: its reply register
(seL4-MCS `replyRegister`), as the arm reads it (`endpointReplyRecvCheckedArmR`). -/
@[inline] def replyRecvReplyAddr (rf : SeLe4n.RegisterFile) : SeLe4n.CPtr :=
  SeLe4n.CPtr.ofWord (SeLe4n.readRegWord rf SeLe4n.arm64DefaultLayout.replyReg)

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **`dispatchOperandCheckedR`, continued**: a refusal before the operand's
resolution is handed to `kPre`; a resolution that fails as `syscallResolveCap`
fails -- the address not resolving, or the slot holding no capability user
space may hold -- is handed to `onLookup` with the operand's address, its
error and the state the refusal carries; an extra capability whose lookup
fails (`extraCapsLookupK`, seL4's `lookupExtraCaps`) is handed to `onLookup`
with its own address and `.failedLookup false`; a receive's capability of the
wrong type or without its right likewise, at the operand's address; and the
arm's result on a capability the operand resolved to is handed to `kArm`
(`dispatchOperandCheckedK_spec`).  The entry delivers a lookup failure as a
capability fault from the words it already has, the address and the error, so
each lookup runs once. -/
@[inline] noncomputable def dispatchOperandCheckedK {β : Type} (sid : OperationId) (capAddr : SeLe4n.CPtr)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (xc : Nat)
    (arm : Option Capability → RefusalCarrying Unit) (st : SystemState)
    (kPre kArm : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (onLookup : SeLe4n.CPtr → KernelError → SystemState → β) : β :=
  if !(st.scheduler.currentOnCore executingCore).isEqSome tid then
    kPre (.error (.illegalState, st))
  else
  match st.getObject? tid.toObjId with
  | some (.tcb tcb) =>
    lookupSlotK tcb capAddr st
      (fun t a b c => onLookup capAddr (.lookupRefused t a b c) st)
      (fun cnode slot =>
        -- seL4's `lookupExtraCaps`, after `lookupCapAndSlot` and before the
        -- invocation's decode; a receive-phase syscall looks none up
        extraCapsLookupK st tcb xc
          (fun cptr t a b c' =>
            onLookup cptr (.lookupRefused t a b c') st)
          (fun _ =>
            let c := SystemState.lookupSlotCap st { cnode := cnode, slot := slot }
            -- a slot holding no capability user space may hold is refused
            -- without running the arm: the receive's capability fault
            -- (seL4 `handleRecv`), any other syscall's `InvalidCapability`
            -- error (seL4 `decodeInvocation` on the null capability)
            if slotHeldNone c then
              if operationReceivesOnCap sid then onLookup capAddr (.invalidCapability 0) st
              else kArm (.error (.invalidCapability 0, st))
            else
              -- a receive's capability of the wrong type or without its right
              -- is the lookup's failure (seL4 `handleRecv`), asked before the
              -- arm takes the state; the arm runs once on either branch
              let k := fun noCap => noCapRefusal noCap kArm (onLookup capAddr) (arm c st)
              if receiveRefusedAt sid tid st c then k true else k false))
  | some _ => kPre (.error (.illegalState, st))
  | none => kPre (.error (.objectNotFound, st))

/-- **What `dispatchOperandCheckedK` hands on.**  Either the refusal before the
resolution, as `dispatchOperandCheckedR` returns it; or, the caller's TCB and
CSpace root found, the arm's result, every refusal of which differs from any
error the lookup raises; or the lookup's failure (`operationOperandLookup`), at
the address that failed, its error the one `dispatchOperandCheckedR` refuses
with. -/
theorem dispatchOperandCheckedK_spec {β : Type} (sid : OperationId) (capAddr : SeLe4n.CPtr)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (xc : Nat)
    (arm : Option Capability → RefusalCarrying Unit) (st : SystemState)
    (kPre kArm : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (onLookup : SeLe4n.CPtr → KernelError → SystemState → β) (rr : Option AccessRight) :
    (dispatchOperandCheckedK sid capAddr tid executingCore xc arm st kPre kArm onLookup =
        kPre (dispatchOperandCheckedR capAddr tid executingCore xc arm st) ∧
      ∀ tcb, st.scheduler.currentOnCore executingCore = some tid →
        st.getObject? tid.toObjId ≠ some (.tcb tcb)) ∨
      ∃ tcb, st.getObject? tid.toObjId = some (.tcb tcb) ∧
        ((dispatchOperandCheckedK sid capAddr tid executingCore xc arm st kPre kArm onLookup =
            kArm (dispatchOperandCheckedR capAddr tid executingCore xc arm st) ∧
          ∀ ke s, dispatchOperandCheckedR capAddr tid executingCore xc arm st = .error (ke, s) →
            ∀ a e, operationOperandLookup sid ⟨tid, tcb.cspaceRootCap, capAddr, rr⟩ xc st =
              .error (a, e) → e ≠ ke) ∨
         ∃ a e s, dispatchOperandCheckedK sid capAddr tid executingCore xc arm st kPre kArm
            onLookup = onLookup a e s ∧
          dispatchOperandCheckedR capAddr tid executingCore xc arm st = .error (e, s) ∧
          operationOperandLookup sid ⟨tid, tcb.cspaceRootCap, capAddr, rr⟩ xc st =
            .error (a, e)) := by
  unfold dispatchOperandCheckedK dispatchOperandCheckedR
  by_cases hc : (!(st.scheduler.currentOnCore executingCore).isEqSome tid) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    refine .inl ⟨rfl, fun _ hCur => absurd hc ?_⟩
    simp only [(threadId_isEqSome_iff _ _).2 hCur, Bool.not_true, Bool.false_eq_true,
      not_false_eq_true]
  rw [ite_eq_right hc, ite_eq_right hc]
  cases hObj : st.getObject? tid.toObjId with
  | none => exact .inl ⟨rfl, fun _ _ h => by cases h⟩
  | some o =>
  cases o <;> (try dsimp only) <;> try exact .inl ⟨rfl, fun _ _ h => by cases h⟩
  rename_i tcb
  refine .inr ⟨tcb, rfl, ?_⟩
  have hXf : callerExtraCapsFault? st tid xc = extraCapsLookupFault? st tcb xc :=
    callerExtraCapsFault?_of_tcb hObj xc
  simp only [lookupSlotK_eq]
  cases hRes : lookupSlot tcb capAddr st with
  | error f =>
    simp only [KernelError.lookupRefused_word]
    exact .inr ⟨_, _, st, rfl, rfl, by
      simp only [operationOperandLookup, syscallResolveCap, SyscallGate.lookupSlot_mk, hRes]⟩
  | ok ref =>
    obtain ⟨cn, sl⟩ := ref
    dsimp only
    rw [extraCapsLookupK_eq]
    cases hX : lookupExtraCaps st tcb xc with
    | error p =>
      obtain ⟨cptr, f⟩ := p
      have hF : extraCapsLookupFault? st tcb xc = some (cptr, f) := by
        simp only [extraCapsLookupFault?, hX]
      simp only [hF, KernelError.lookupRefused_word]
      refine .inr ⟨cptr, _, st, rfl, rfl, ?_⟩
      cases hC : SystemState.lookupSlotCap st { cnode := cn, slot := sl } with
      | none =>
        simp only [operationOperandLookup, syscallResolveCap, SyscallGate.lookupSlot_mk, hRes, hC,
          hXf, hF]
      | some cap =>
        by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true <;>
          simp only [operationOperandLookup, syscallResolveCap, SyscallGate.lookupSlot_mk, hRes, hC,
            hXf, hF, hIdle, ↓reduceIte, Bool.false_eq_true]
    | ok refs =>
      have hF : extraCapsLookupFault? st tcb xc = none := by
        simp only [extraCapsLookupFault?, hX]
      simp only [hF]
      by_cases hN : capHeldNone (SystemState.lookupSlotCap st { cnode := cn, slot := sl }) = true
      · rw [ite_eq_left (by simpa only [slotHeldNone] using hN), ite_eq_left hN]
        have hLk : operationOperandLookup sid ⟨tid, tcb.cspaceRootCap, capAddr, rr⟩ xc st =
            if operationReceivesOnCap sid then .error (capAddr, .invalidCapability 0) else .ok () := by
          revert hN
          cases hC : SystemState.lookupSlotCap st { cnode := cn, slot := sl } with
          | none =>
            intro _
            simp only [operationOperandLookup, syscallResolveCap, SyscallGate.lookupSlot_mk, hRes,
              hC, hXf, hF]
          | some cap =>
            intro hN
            simp only [capHeldNone] at hN
            simp only [operationOperandLookup, syscallResolveCap, SyscallGate.lookupSlot_mk, hRes,
              hC, hN, ↓reduceIte, hXf, hF]
        by_cases hRecv : operationReceivesOnCap sid = true
        · rw [ite_eq_left hRecv]
          exact .inr ⟨capAddr, .invalidCapability 0, st, rfl, rfl, by rw [hLk, ite_eq_left hRecv]⟩
        · rw [ite_eq_right hRecv]
          refine .inl ⟨rfl, fun ke s _ a e h => ?_⟩
          rw [hLk, ite_eq_right hRecv] at h
          cases h
      rw [ite_eq_right (by simpa only [slotHeldNone] using hN), ite_eq_right hN]
      obtain ⟨cap, hC, hIdle⟩ : ∃ cap, SystemState.lookupSlotCap st { cnode := cn, slot := sl } =
          some cap ∧ SeLe4n.Kernel.capTargetsReservedKernelObject cap = false := by
        revert hN
        cases SystemState.lookupSlotCap st { cnode := cn, slot := sl } with
        | none => intro hN; exact absurd rfl hN
        | some cap => intro hN; exact ⟨cap, rfl, by simpa only [capHeldNone, Bool.not_eq_true] using hN⟩
      have hResolve : syscallResolveCap ⟨tid, tcb.cspaceRootCap, capAddr, rr⟩ st = .ok (cap, st) := by
        simp only [syscallResolveCap, SyscallGate.lookupSlot_mk, hRes, hC, hIdle, Bool.false_eq_true,
          ↓reduceIte]
      simp only [hC]
      -- the receive's refusal flag
      obtain ⟨noCap, hK, hLk⟩ : ∃ noCap : Bool,
          (if receiveRefusedAt sid tid st (some cap) = true then
              noCapRefusal true kArm (onLookup capAddr) (arm (some cap) st)
            else noCapRefusal false kArm (onLookup capAddr) (arm (some cap) st)) =
            noCapRefusal noCap kArm (onLookup capAddr) (arm (some cap) st) ∧
          (noCap = true → operationOperandLookup sid
            ⟨tid, tcb.cspaceRootCap, capAddr, rr⟩ xc st = .error (capAddr, .invalidCapability 0)) ∧
          (∀ a e, operationOperandLookup sid ⟨tid, tcb.cspaceRootCap, capAddr, rr⟩ xc st =
            .error (a, e) → noCap = true ∧ a = capAddr ∧ e = (.invalidCapability 0)) := by
        rw [receiveRefusedAt_some]
        by_cases hG : receiveGateRefuses sid tid st cap = true
        · refine ⟨true, by simp [hG], fun _ => ?_, fun a e h => ?_⟩
          · simp only [operationOperandLookup, hResolve, hXf, hF, hG, ↓reduceIte]
          · simp only [operationOperandLookup, hResolve, hXf, hF, hG, ↓reduceIte,
              Except.error.injEq, Prod.mk.injEq] at h
            exact ⟨rfl, h.1.symm, h.2.symm⟩
        · refine ⟨false, by simp [hG], (fun h => nomatch h), fun a e h => ?_⟩
          simp only [operationOperandLookup, hResolve, hXf, hF, hG] at h
          cases h
      rw [hK]
      unfold noCapRefusal
      rcases hA : arm (some cap) st with ⟨e, s⟩ | v <;> (try dsimp only)
      · by_cases hX2 : noCap = true ∧ e = (.invalidCapability 0)
        · rw [ite_eq_left hX2]
          refine .inr ⟨capAddr, e, s, rfl, rfl, ?_⟩
          rw [hX2.2]; exact hLk.1 hX2.1
        · rw [ite_eq_right hX2]
          refine .inl ⟨rfl, fun ke s' h a e' h' => ?_⟩
          cases h
          obtain ⟨hN', -, hE⟩ := hLk.2 a e' h'
          subst hE
          exact fun h => hX2 ⟨hN', h.symm⟩
      · exact .inl ⟨rfl, fun ke s' h => by cases h⟩

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The one-overflow-word route's operand arm**: the configure's, the
service register's or the CNode copy's, with its fifth word `w`, and the CNode
mint's refusal short of its sixth; no other syscall is routed here
(`routedOverflowOne`, `dispatchOverflowOneCheckedR_eq_operand`). -/
@[inline] def overflowOneOperandArmR (ctx : LabelingContext) (sid : OperationId)
    (regs : RegisterFile) (w : UInt64) (tid : SeLe4n.ThreadId) (xc : Nat) :
    Option Capability → RefusalCarrying Unit :=
  match sid with
  | .cspaceCopy => copyOperandArmR ctx tid xc regs w
  | .cspaceMint => shortArgsOperandArmR .cspaceMint
  | .untypedRetype => shortArgsOperandArmR .untypedRetype
  | _ => configureOperandArmR regs w tid xc

theorem dispatchOverflowOneCheckedR_eq_operand (ctx : LabelingContext) (sid : OperationId)
    (capAddr : SeLe4n.CPtr) (regs : RegisterFile) (w : UInt64) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat)
    (h : Architecture.RegisterDecode.routedOverflowOne sid = true) :
    dispatchOverflowOneCheckedR ctx sid capAddr regs w tid executingCore xc =
      dispatchOperandCheckedR capAddr tid executingCore xc
        (overflowOneOperandArmR ctx sid regs w tid xc) := by
  cases sid <;> first | (cases h; done) | rfl

/-- A function of `ipcBufferReadMrK`'s result is the read with the function
taken into each continuation. -/
theorem ipcBufferReadMrK_comp {α β : Type} (f : α → β) (st : SystemState) (tid : SeLe4n.ThreadId)
    (idx : Nat) (err : SeLe4n.Kernel.Architecture.IpcBufferRead.IpcBufferReadError → α)
    (ok : UInt64 → α) :
    f (SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid idx err ok) =
      SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid idx (fun e => f (err e))
        (fun w => f (ok w)) := by
  rw [SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq,
    SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq]
  cases SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMr st tid idx <;> rfl

/-- **A reply-receive's after-reply result, handed on** (WS-SX SX36.1): the
outcome the capability-fault decision reads for it (`syscallCapFaultAt`).  A
committed state, and every refusal whose operand lookup passed on the entry's
state or that is not the post-reply lookup's own failure, go to `kRes`, or to
`kLook` at the reply capability's address where the refusal is that
capability's own failed lookup (`receiveReplyFaults`); a refusal that is the
failure of the receive capability's lookup on the state the reply step left
goes to `kLook` at its address. -/
noncomputable def replyRecvAfterReplyOutcome {β : Type} (tid : SeLe4n.ThreadId) (decoded : SyscallDecodeResult)
    (gate : SyscallGate) (st : SystemState)
    (kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : SeLe4n.CPtr → KernelError → SystemState → β)
    (r : Except (KernelError × SystemState) (Unit × SystemState)) : β :=
  match r with
  | .ok v => kRes (.ok v)
  | .error (ke, s) =>
    let replyFault : β :=
      match receiveReplyFaults { gate with cspaceRootCap := callerCspaceRoot s tid } decoded s ke with
      | some (replyAddr, lf) => kLook replyAddr (.failedLookup false lf) s
      | none => kRes (.error (ke, s))
    match operationOperandLookup decoded.operation gate
        (operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps) st with
    | .ok _ => replyFault
    | .error _ =>
      match operationOperandLookup decoded.operation gate
          (operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps) s with
      | .error (a, e) => if e = ke then kLook a e s else replyFault
      | .ok _ => replyFault

/-- **The routed reply-receive, continued** (WS-SX SX36.1): `k` where the entry's
order holds (`replyRecvRefusedOnEntry?`); otherwise the after-reply route's
result (`replyRecvRoutedR`), handed on as `replyRecvAfterReplyOutcome` reads it.
A specification, as `syscallEntryCheckedKBy` is. -/
noncomputable def replyRecvRoutedK {β : Type} (ctx : LabelingContext) (decoded : SyscallDecodeResult)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (st : SystemState)
    (kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : SeLe4n.CPtr → KernelError → SystemState → β) (k : β) : β :=
  match replyRecvRefusedOnEntry? ctx decoded tid st with
  | none => k
  | some (gate, _) =>
    replyRecvAfterReplyOutcome tid decoded gate st kRes kLook
      (replyRecvRoutedR ctx decoded tid executingCore (fun s => .error (.illegalState, s)) st)

theorem replyRecvRoutedK_of_none {β : Type} {ctx : LabelingContext} {decoded : SyscallDecodeResult}
    {tid : SeLe4n.ThreadId} {executingCore : Concurrency.CoreId} {st : SystemState}
    {kRes : Except (KernelError × SystemState) (Unit × SystemState) → β}
    {kLook : SeLe4n.CPtr → KernelError → SystemState → β} {k : β}
    (h : replyRecvRefusedOnEntry? ctx decoded tid st = none) :
    replyRecvRoutedK ctx decoded tid executingCore st kRes kLook k = k := by
  unfold replyRecvRoutedK
  rw [h]

theorem replyRecvRoutedR_of_none {ctx : LabelingContext} {decoded : SyscallDecodeResult}
    {tid : SeLe4n.ThreadId} {executingCore : Concurrency.CoreId} {k : RefusalCarrying Unit}
    {st : SystemState} (h : replyRecvRefusedOnEntry? ctx decoded tid st = none) :
    replyRecvRoutedR ctx decoded tid executingCore k st = k st := by
  unfold replyRecvRoutedR
  rw [h]

/-- The after-reply route reads no `k` where it runs. -/
theorem replyRecvRoutedR_of_some {ctx : LabelingContext} {decoded : SyscallDecodeResult}
    {tid : SeLe4n.ThreadId} {executingCore : Concurrency.CoreId} (k k' : RefusalCarrying Unit)
    {st : SystemState} {q} (h : replyRecvRefusedOnEntry? ctx decoded tid st = some q) :
    replyRecvRoutedR ctx decoded tid executingCore k st =
      replyRecvRoutedR ctx decoded tid executingCore k' st := by
  unfold replyRecvRoutedR
  rw [h]

/-- **What the entry hands on for a reply-receive whose receive capability was
looked up after its reply** (WS-SX SX36.1): the running thread's frame decodes
to a reply-receive whose reply answers and whose receive capability the entry
refuses, and `result` is `syscallEntryCheckedR`'s result handed on as
`replyRecvAfterReplyOutcome` reads it. -/
def ReplyRecvAfterReplyOutcome {β : Type} (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : OperationId → SeLe4n.CPtr → KernelError → SystemState → β) (result : β) : Prop :=
  ∃ (tid : SeLe4n.ThreadId) (tcb : TCB) (decoded : SyscallDecodeResult) (gate : SyscallGate)
    (q : SeLe4n.ReplyId × SeLe4n.ThreadId × Option SeLe4n.Badge × Bool),
    st.scheduler.currentOnCore executingCore = some tid ∧
    st.getObject? tid.toObjId = some (.tcb tcb) ∧
    SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) st tid
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .ok decoded ∧
    decoded.operation = .replyRecv ∧
    replyRecvRefusedOnEntry? ctx decoded tid st = some (gate, q) ∧
    result = replyRecvAfterReplyOutcome tid (replyRecvDecodeNorm decoded) gate st kRes
      (kLook .replyRecv) (syscallEntryCheckedR ctx executingCore st)


/-- **`syscallEntryCheckedR`, continued, its operand's failed resolution told
apart** (`syscallEntryCheckedK_spec`): each call routed to an operand dispatch
runs `dispatchOperandCheckedK`, which hands a failed resolution to `kLook`
with the syscall, the operand's address and the error, and the arm's result
on a resolved operand to `kRes`; every other result -- a refusal before the
resolution, and every call not routed to an operand dispatch -- is handed to
`kGen` as `syscallEntryCheckedR` returns it.  The routing, the arms and the
resolution are `syscallEntryCheckedR`'s own.

A specification too: with each result's report slot cleared
(`syscallEntryCheckedK`) it is the dispatch over the out-of-line arms
(`syscallEntryRoutedK`, through `syscallEntryCheckedK_eq_routed`), so an entry
that inlines it holds one dispatch rather than every arm, and no code is
generated for this form. -/
noncomputable def syscallEntryCheckedKBy {β : Type} (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (kGen kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : OperationId → SeLe4n.CPtr → KernelError → SystemState → β) : β :=
  if isInsecureDefaultContext ctx then kGen (.error (.policyDenied, st))
  else
  match st.scheduler.currentOnCore executingCore with
  | none => kGen (.error (.illegalState, st))
  | some tid =>
    match st.getObject? tid.toObjId with
    | some (.tcb tcb) =>
      match SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
              (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
              SeLe4n.arm64DefaultLayout tcb.registerContext 32 with
      | .signal capAddr =>
        dispatchOperandCheckedK .notificationSignal capAddr tid executingCore (routedExtraCapCount .notificationSignal tcb.registerContext)
          (signalOperandArmThenTaintR ctx tid executingCore
            (operationRequiredRight .notificationSignal)) st kGen kRes
          (kLook .notificationSignal)
      | .wait capAddr =>
        dispatchOperandCheckedK .notificationWait capAddr tid executingCore (routedExtraCapCount .notificationWait tcb.registerContext)
          (waitOperandArmThenTaintR ctx tid executingCore (operationRequiredRight .notificationWait))
          st kGen kRes (kLook .notificationWait)
      | .yield =>
        kGen (match yieldOnCoreR st executingCore with
          | .error r => .error r
          | .ok st' => .ok ((), st'))
      | .send capAddr msgInfo =>
        dispatchOperandCheckedK .send capAddr tid executingCore (routedExtraCapCount .send tcb.registerContext)
          (sendOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout tcb.registerContext
            msgInfo.length tid executingCore (operationRequiredRight .send)) st kGen kRes
          (kLook .send)
      | .call capAddr msgInfo =>
        dispatchOperandCheckedK .call capAddr tid executingCore (routedExtraCapCount .call tcb.registerContext)
          (callOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout tcb.registerContext
            msgInfo.length tid executingCore (operationRequiredRight .call)) st kGen kRes
          (kLook .call)
      | .reply capAddr msgInfo =>
        dispatchOperandCheckedK .reply capAddr tid executingCore (routedExtraCapCount .reply tcb.registerContext)
          (replyOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout tcb.registerContext
            msgInfo.length msgInfo.extraCaps msgInfo.label tid executingCore
            (operationRequiredRight .reply)) st kGen kRes (kLook .reply)
      | .receive capAddr canReply replyAddr =>
        dispatchOperandCheckedK .receive capAddr tid executingCore (routedExtraCapCount .receive tcb.registerContext)
          (receiveOperandArmThenTaintR ctx tid canReply replyAddr executingCore
            (operationRequiredRight .receive)) st kGen
          (replyLookupRefusal canReply tid replyAddr kRes
            (fun lf s => kLook .receive replyAddr (.failedLookup false lf) s))
          (kLook .receive)
      | .replyRecv capAddr msgInfo =>
        replyRecvRoutedK ctx
          (replyRecvRoutedDecode capAddr
            (Architecture.regMessageRegs SeLe4n.arm64DefaultLayout tcb.registerContext)
            (SeLe4n.CPtr.ofWord (SeLe4n.readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg))
            msgInfo.length msgInfo.extraCaps msgInfo.label)
          tid executingCore st kRes (kLook .replyRecv)
        (dispatchOperandCheckedK .replyRecv capAddr tid executingCore (routedExtraCapCount .replyRecv tcb.registerContext)
          (replyRecvOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout tcb.registerContext
            msgInfo.length msgInfo.extraCaps msgInfo.label tid executingCore
            (operationRequiredRight .replyRecv)) st kGen
          (replyLookupRefusal true tid (replyRecvReplyAddr tcb.registerContext) kRes
            (fun lf s => kLook .replyRecv (replyRecvReplyAddr tcb.registerContext)
              (.failedLookup false lf) s))
          (kLook .replyRecv))
      | .invoke sid capAddr =>
        dispatchOperandCheckedK sid capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext)
          (invocationOperandArmR ctx sid capAddr (routedExtraCapCount sid tcb.registerContext) tcb.registerContext tid executingCore) st kGen
          kRes (kLook sid)
      | .overflowOne sid capAddr =>
        -- the continuations taken into both of the read's, so each is a tail
        -- call the compiled read jumps to (`ipcBufferReadMrK_comp`); the
        -- dispatch's refusals reach `kRes` and `kLook` as the entry found them
        -- (`dispatchOperandCheckedK_spec`).
        SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0
            (fun _ => dispatchOperandCheckedK sid capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext) (shortArgsOperandArmR sid)
              st kGen kRes (kLook sid))
            (fun w => dispatchOperandCheckedK sid capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext)
              (overflowOneOperandArmR ctx sid tcb.registerContext w tid (routedExtraCapCount sid tcb.registerContext)) st kGen kRes
              (kLook sid))
      | .sendLong capAddr msgInfo =>
          SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0
              (fun _ => dispatchOperandCheckedK .send capAddr tid executingCore (routedExtraCapCount .send tcb.registerContext)
                (sendOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout tcb.registerContext 4 tid
                  executingCore (operationRequiredRight .send)) st kGen kRes (kLook .send))
              (fun _ => dispatchOperandCheckedK .send capAddr tid executingCore (routedExtraCapCount .send tcb.registerContext)
                    (sendOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout tcb.registerContext
                      msgInfo.length tid executingCore (operationRequiredRight .send))
                    st kGen kRes (kLook .send))
      | .callLong capAddr msgInfo =>
          SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0
              (fun _ => dispatchOperandCheckedK .call capAddr tid executingCore (routedExtraCapCount .call tcb.registerContext)
                (callOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout tcb.registerContext 4 tid
                  executingCore (operationRequiredRight .call)) st kGen kRes (kLook .call))
              (fun _ => dispatchOperandCheckedK .call capAddr tid executingCore (routedExtraCapCount .call tcb.registerContext)
                    (callLongOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout tcb.registerContext
                      msgInfo.length tid executingCore (operationRequiredRight .call))
                    st kGen kRes (kLook .call))
      | .replyLong capAddr msgInfo =>
          SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0
              (fun _ => dispatchOperandCheckedK .reply capAddr tid executingCore (routedExtraCapCount .reply tcb.registerContext)
                (replyOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout tcb.registerContext 4
                  msgInfo.extraCaps msgInfo.label tid executingCore (operationRequiredRight .reply))
                st kGen kRes (kLook .reply))
              (fun _ => dispatchOperandCheckedK .reply capAddr tid executingCore (routedExtraCapCount .reply tcb.registerContext)
                    (replyLongOperandArmThenTaintR ctx tcb.registerContext msgInfo.length
                      msgInfo.extraCaps msgInfo.label tid executingCore (operationRequiredRight .reply))
                    st kGen kRes (kLook .reply))
      | .replyRecvLong capAddr msgInfo =>
          SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0
              (fun _ => replyRecvRoutedK ctx
                (replyRecvRoutedDecode capAddr
                  (Architecture.regMessageRegs SeLe4n.arm64DefaultLayout tcb.registerContext)
                  (SeLe4n.CPtr.ofWord (SeLe4n.readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg))
                  4 msgInfo.extraCaps msgInfo.label)
                tid executingCore st kRes (kLook .replyRecv)
                (dispatchOperandCheckedK .replyRecv capAddr tid executingCore (routedExtraCapCount .replyRecv tcb.registerContext)
                (replyRecvOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout tcb.registerContext 4
                  msgInfo.extraCaps msgInfo.label tid executingCore (operationRequiredRight .replyRecv))
                st kGen
                (replyLookupRefusal true tid (replyRecvReplyAddr tcb.registerContext) kRes
                  (fun lf s => kLook .replyRecv (replyRecvReplyAddr tcb.registerContext)
                    (.failedLookup false lf) s))
                (kLook .replyRecv)))
              (fun _ => replyRecvRoutedK ctx
                (replyRecvRoutedDecode capAddr (longReplyRegs st tid tcb.registerContext msgInfo.length)
                  (SeLe4n.CPtr.ofWord (SeLe4n.readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg))
                  msgInfo.length msgInfo.extraCaps msgInfo.label)
                tid executingCore st kRes (kLook .replyRecv)
                (dispatchOperandCheckedK .replyRecv capAddr tid executingCore (routedExtraCapCount .replyRecv tcb.registerContext)
                    (replyRecvLongOperandArmThenTaintR ctx tcb.registerContext msgInfo.length
                      msgInfo.extraCaps msgInfo.label tid executingCore
                      (operationRequiredRight .replyRecv))
                    st kGen
                    (replyLookupRefusal true tid (replyRecvReplyAddr tcb.registerContext) kRes
                      (fun lf s => kLook .replyRecv (replyRecvReplyAddr tcb.registerContext)
                        (.failedLookup false lf) s))
                    (kLook .replyRecv)))
      | .transferring sid capAddr msgInfo =>
        if msgInfo.length ≤ 4 then
          dispatchOperandCheckedK sid capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext)
            (transferringOperandArmThenTaintR ctx sid tcb.registerContext msgInfo.length tid
              executingCore (operationRequiredRight sid))
            st kGen kRes (kLook sid)
        else
          SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0
              (fun _ => dispatchOperandCheckedK sid capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext)
                (transferringOperandArmThenTaintR ctx sid tcb.registerContext 4 tid
                  executingCore (operationRequiredRight sid)) st kGen kRes (kLook sid))
              (fun _ => dispatchOperandCheckedK sid capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext)
                    (transferringOperandArmThenTaintR ctx sid tcb.registerContext
                      msgInfo.length tid executingCore (operationRequiredRight sid))
                    st kGen kRes (kLook sid))
      | .audited sid capAddr =>
        dispatchOperandCheckedK sid capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext)
          (auditedOperandArmR ctx sid tcb.registerContext capAddr tid executingCore
            (routedExtraCapCount sid tcb.registerContext)) st kGen kRes
          (kLook sid)
      | .overflowed sid capAddr len =>
          -- a five-word invocation behind the long route's operand dispatch,
          -- its refusals handed to `kRes` and `kLook` as the dispatch told them
          -- apart (`dispatchOperandCheckedK_spec`), so none is resolved again; one whose
          -- overflow slot does not read is clamped to its inline words and
          -- refused short of its arguments, as seL4's `handleInvocation`
          -- clamps a message with no IPC buffer.
          SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0
              (fun _ => dispatchOperandCheckedK sid capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext) (shortArgsOperandArmR sid)
                st kGen kRes (kLook sid))
              (fun w =>
                    dispatchOperandCheckedK sid capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext)
                      (overflowedArmOf ctx sid tcb.registerContext w (overflowWordAt st tid 1)
                        len tid executingCore capAddr
                        (routedExtraCapCount sid tcb.registerContext))
                      st kGen kRes (kLook sid))
      | .shortArgs sid capAddr =>
        dispatchOperandCheckedK sid capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext) (shortArgsOperandArmR sid) st kGen kRes
          (kLook sid)
      -- A label nothing selects: the operand and the extra capabilities
      -- looked up first, a failed lookup faulting in the send phase at its
      -- address, as seL4's `handleInvocation` faults before
      -- `decodeInvocation` refuses the label (`labelOperandArmR`).
      | .refused e =>
        match e with
        | .invalidSyscallNumber =>
          if Syscall.wordNames (SeLe4n.readRegWord tcb.registerContext
              SeLe4n.arm64DefaultLayout.syscallNumReg) then
            dispatchOperandCheckedK .send (SeLe4n.CPtr.ofWord (SeLe4n.readRegWord
                tcb.registerContext SeLe4n.arm64DefaultLayout.capPtrReg)) tid executingCore
              (msgInfoWordExtraCaps (SeLe4n.readRegWord tcb.registerContext
                SeLe4n.arm64DefaultLayout.msgInfoReg))
              (labelOperandArmR .send true) st kGen kRes (kLook .send)
          else kGen (.error (.invalidSyscallNumber, st))
        | e => kGen (.error (e, st))
      | .viaDecode =>
        kGen (RefusalCarrying.ofKernel
          (syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32) st)
    | some _ => kGen (.error (.illegalState, st))
    | none => kGen (.error (.objectNotFound, st))

/-- **The continued entry, each result handed on with its report slot
cleared**: `syscallEntryCheckedKBy` into continuations that receive the arm's
result, or a failed resolution's state, with the report slot cleared
(`reportCleared`, `SystemState.popEntryReport`).  The compiled entry runs each
arm out of line and reads the arm's result back from that slot
(`syscallEntryRoutedK`), clearing it as it does, so this is the form it is
equal to (`syscallEntryCheckedK_eq_routed`).  Clearing the slot changes no
other field (`SystemState.popEntryReport_eq`). -/
noncomputable def syscallEntryCheckedK {β : Type} (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (kGen kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : OperationId → SeLe4n.CPtr → KernelError → SystemState → β) : β :=
  syscallEntryCheckedKBy ctx executingCore st (fun r => kGen (reportCleared r))
    (fun r => kRes (reportCleared r)) (fun sid a e s => kLook sid a e s.popEntryReport)

/-- **A label nothing selects, refused by the operand dispatch**: run on
the operand and extra capabilities the caller's message names with the arm
that refuses the label (`labelOperandArmR`), `dispatchOperandCheckedR` refuses
as the specification does (`unselectedLabelAnswer`), in the state it was
handed. -/
theorem dispatchOperandCheckedR_unselected (capAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat) (st : SystemState) (tcb : TCB)
    (hCur : st.scheduler.currentOnCore executingCore = some tid)
    (hObj : st.getObject? tid.toObjId = some (.tcb tcb)) :
    dispatchOperandCheckedR capAddr tid executingCore xc (labelOperandArmR .send true) st =
      .error (unselectedLabelAnswer st tcb capAddr xc, st) := by
  unfold dispatchOperandCheckedR unselectedLabelAnswer
  simp only [(threadId_isEqSome_iff _ _).2 hCur, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, hObj, lookupSlotK_eq]
  cases lookupSlot tcb capAddr st with
  | error f => simp only [KernelError.lookupRefused_word]
  | ok ref =>
    dsimp only
    cases extraCapsLookupFault? st tcb xc with
    | some p => rfl
    | none =>
      dsimp only
      cases SystemState.lookupSlotCap st ref with
      | none => rfl
      | some cap =>
        simp only [capHeldNone]
        by_cases hRes : capTargetsReservedKernelObject cap = true
        · simp only [hRes, ↓reduceIte]
        · simp only [hRes, Bool.false_eq_true, ↓reduceIte, labelOperandArmR]

/-- The decode facts a capability fault reads: the caller current, its TCB, its
saved frame's decode and its CSpace root, and what the continued entry handed
on -- the arm's result, every refusal of which differs from any error the
operand's resolution raises and names no reply capability's fault; or the
resolution's failure, refused alike; or a receive's reply capability's failed
lookup (`receiveReplyFaults`), raised at the reply capability's address. -/
def EntryOperandOutcome {β : Type} (ctx : LabelingContext) (executingCore : Concurrency.CoreId)
    (st : SystemState) (kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : OperationId → SeLe4n.CPtr → KernelError → SystemState → β) (result : β) : Prop :=
  ∃ tid tcb decoded,
    st.scheduler.currentOnCore executingCore = some tid ∧
    st.getObject? tid.toObjId = some (.tcb tcb) ∧
    SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) st tid
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .ok decoded ∧
    replyRecvLooksUpAfterReply ctx decoded tid st = false ∧
    ((result = kRes (syscallEntryCheckedR ctx executingCore st) ∧
      ∀ ke s, syscallEntryCheckedR ctx executingCore st = .error (ke, s) → (∀ a e,
        operationOperandLookup decoded.operation ⟨tid, tcb.cspaceRootCap, decoded.capAddr,
          operationRequiredRight decoded.operation⟩
          (operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps) st =
            .error (a, e) → e ≠ ke) ∧
        receiveReplyFaults ⟨tid, callerCspaceRoot s tid, decoded.capAddr,
          operationRequiredRight decoded.operation⟩ decoded s ke = none) ∨
     (∃ a e s, result = kLook decoded.operation a e s ∧
      syscallEntryCheckedR ctx executingCore st = .error (e, s) ∧
      operationOperandLookup decoded.operation ⟨tid, tcb.cspaceRootCap, decoded.capAddr,
        operationRequiredRight decoded.operation⟩
        (operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps) st = .error (a, e)) ∨
     ∃ ke s replyAddr lf, result = kLook decoded.operation replyAddr (.failedLookup false lf) s ∧
      syscallEntryCheckedR ctx executingCore st = .error (ke, s) ∧
      (∀ a e, operationOperandLookup decoded.operation ⟨tid, tcb.cspaceRootCap, decoded.capAddr,
          operationRequiredRight decoded.operation⟩
          (operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps) st =
            .error (a, e) → e ≠ ke) ∧
      receiveReplyFaults ⟨tid, callerCspaceRoot s tid, decoded.capAddr,
        operationRequiredRight decoded.operation⟩ decoded s ke = some (replyAddr, lf))

/-- One routed operand dispatch's share of `syscallEntryCheckedK_spec`. -/
theorem entryOperandOutcome_of_dispatch {β : Type} (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (kGen kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : OperationId → SeLe4n.CPtr → KernelError → SystemState → β)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (decoded : SyscallDecodeResult) (sid : OperationId)
    (hNR : operationNamesReply sid = false)
    (arm : Option Capability → RefusalCarrying Unit)
    (hCur : st.scheduler.currentOnCore executingCore = some tid)
    (hObj : st.getObject? tid.toObjId = some (.tcb tcb))
    (hDec : SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) st tid
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .ok decoded)
    (hSid : decoded.operation = sid)
    (hR : syscallEntryCheckedR ctx executingCore st =
      dispatchOperandCheckedR decoded.capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext) arm st) :
    dispatchOperandCheckedK sid decoded.capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext) arm st kGen kRes
        (kLook sid) = kGen (syscallEntryCheckedR ctx executingCore st) ∨
      EntryOperandOutcome ctx executingCore st kRes kLook
        (dispatchOperandCheckedK sid decoded.capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext) arm st kGen kRes
          (kLook sid)) := by
  rw [routedExtraCapCount_eq hDec hSid] at hR ⊢
  rw [hR]
  subst hSid
  rcases dispatchOperandCheckedK_spec decoded.operation decoded.capAddr tid executingCore _ arm st kGen kRes
      (kLook decoded.operation) (operationRequiredRight decoded.operation) with
    h | ⟨tcb', hObj', h⟩
  · exact .inl h.1
  · rw [hObj] at hObj'
    cases hObj'
    have hNone' : ∀ g s ke, receiveReplyFaults g decoded s ke = none := fun g s ke => by
      exact receiveReplyFaults_none_of_namesReply g decoded s ke hNR
    have hFl : replyRecvLooksUpAfterReply ctx decoded tid st = false :=
      replyRecvLooksUpAfterReply_of_ne (fun h => by rw [h] at hNR; cases hNR)
    rcases h with ⟨hK, hNe⟩ | hL
    · exact .inr ⟨tid, tcb, decoded, hCur, hObj, hDec, hFl, .inl ⟨by rw [hR]; exact hK,
        fun ke s hE => ⟨hNe ke s (by rw [← hR]; exact hE), hNone' _ s ke⟩⟩⟩
    · exact .inr ⟨tid, tcb, decoded, hCur, hObj, hDec, hFl, .inr (.inl (by rw [hR]; exact hL))⟩

/-- `replyLookupRefusal` either hands a receive's `failedLookup` refusal to its
reply continuation, or hands its result on unchanged, no refusal of which is a
`failedLookup` it was asked to tell apart. -/
theorem replyLookupRefusal_cases {β : Type} (names : Bool) (tid : SeLe4n.ThreadId)
    (replyAddr : SeLe4n.CPtr)
    (kArm : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (onReply : LookupFault → SystemState → β)
    (r : Except (KernelError × SystemState) (Unit × SystemState)) :
    (∃ lf s, names = true ∧ r = .error (.failedLookup false lf, s) ∧
        lookupReplyCap (replyCapGate tid (callerCspaceRoot s tid) replyAddr) s = .error lf ∧
        replyLookupRefusal names tid replyAddr kArm onReply r = onReply lf s) ∨
      (replyLookupRefusal names tid replyAddr kArm onReply r = kArm r ∧
        ∀ ke s, r = .error (ke, s) → names = true → ∀ lf,
          lookupReplyCap (replyCapGate tid (callerCspaceRoot s tid) replyAddr) s = .error lf → ke ≠ .failedLookup false lf) := by
  unfold replyLookupRefusal
  split
  · next w lf s =>
    cases names
    · exact .inr ⟨rfl, fun _ _ _ h => nomatch h⟩
    · cases w
      · simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
        cases hL : lookupReplyCap (replyCapGate tid (callerCspaceRoot s tid) replyAddr) s with
        | error lf' =>
          by_cases hEq : lf' = lf
          · subst hEq; exact .inl ⟨lf', s, by simp, by simp, hL, by simp⟩
          · refine .inr ⟨by simp [hEq], fun ke s' hr _ lf'' hL' hke => ?_⟩
            cases hr
            simp only [KernelError.failedLookup.injEq, true_and] at hke
            subst hke
            rw [hL] at hL'; cases hL'; exact hEq rfl
        | ok _ =>
          refine .inr ⟨rfl, fun ke s' hr _ lf'' hL' _ => ?_⟩
          cases hr; rw [hL] at hL'; cases hL'
      · refine .inr ⟨rfl, fun ke s' hr _ lf' _ hke => ?_⟩
        cases hr; cases hke
  · next r hNot =>
    refine .inr ⟨rfl, fun ke s hr _ lf _ hke => ?_⟩
    subst hr hke
    exact hNot false lf s rfl

/-- A receive route's arm result, its reply capability's failed lookup told
apart (`replyLookupRefusal`), is the outcome `EntryOperandOutcome` names: the
address the route hands the fault is the one `receiveReplyAddr?` reads, and the
lookup it re-reads is the one `receiveReplyFaults` reads. -/
theorem entryOperandOutcome_of_replyArm {β : Type} (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : OperationId → SeLe4n.CPtr → KernelError → SystemState → β)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (decoded : SyscallDecodeResult) (names : Bool)
    (replyAddr : SeLe4n.CPtr) (result : β)
    (hFl : replyRecvLooksUpAfterReply ctx decoded tid st = false)
    (hCur : st.scheduler.currentOnCore executingCore = some tid)
    (hObj : st.getObject? tid.toObjId = some (.tcb tcb))
    (hDec : SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) st tid
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .ok decoded)
    (hRA : names = true → receiveReplyAddr? decoded = some replyAddr)
    (hRN : names = false → receiveReplyAddr? decoded = none)
    (h : (result = replyLookupRefusal names tid replyAddr kRes
            (fun lf s => kLook decoded.operation replyAddr (.failedLookup false lf) s)
            (syscallEntryCheckedR ctx executingCore st) ∧
          ∀ ke s, syscallEntryCheckedR ctx executingCore st = .error (ke, s) → ∀ a e,
            operationOperandLookup decoded.operation ⟨tid, tcb.cspaceRootCap, decoded.capAddr,
              operationRequiredRight decoded.operation⟩ (operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps) st =
                .error (a, e) → e ≠ ke) ∨
        ∃ a e s, result = kLook decoded.operation a e s ∧
          syscallEntryCheckedR ctx executingCore st = .error (e, s) ∧
          operationOperandLookup decoded.operation ⟨tid, tcb.cspaceRootCap, decoded.capAddr,
            operationRequiredRight decoded.operation⟩ (operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps) st = .error (a, e)) :
    EntryOperandOutcome ctx executingCore st kRes kLook result := by
  -- The reply capability's lookup is re-read on the state the refusal hands
  -- back, from that state's own CSpace root, as `replyLookupRefusal` reads it.
  have hRF : ∀ s ke, names = true →
      receiveReplyFaults ⟨tid, callerCspaceRoot s tid, decoded.capAddr,
          operationRequiredRight decoded.operation⟩ decoded s ke =
        match lookupReplyCap (replyCapGate tid (callerCspaceRoot s tid) replyAddr) s with
        | .error lf => if ke = .failedLookup false lf then some (replyAddr, lf) else none
        | .ok _ => none := by
    intro s ke hn
    unfold receiveReplyFaults receiveReplyFault?
    rw [hRA hn]
    dsimp only
    have hC := lookupReplyCap_congr (st := s)
      { callerId := tid, cspaceRootCap := callerCspaceRoot s tid, capAddr := replyAddr,
        requiredRight := operationRequiredRight decoded.operation }
      (replyCapGate tid (callerCspaceRoot s tid) replyAddr) rfl rfl rfl
    rw [hC]
    cases lookupReplyCap (replyCapGate tid (callerCspaceRoot s tid) replyAddr) s <;> rfl
  rcases h with ⟨hK, hNe⟩ | hL
  · rcases replyLookupRefusal_cases names tid replyAddr kRes
        (fun lf s => kLook decoded.operation replyAddr (.failedLookup false lf) s)
        (syscallEntryCheckedR ctx executingCore st) with
      ⟨lf, s, hn, hE, hLk, hEq⟩ | ⟨hEq, hNot⟩
    · refine ⟨tid, tcb, decoded, hCur, hObj, hDec, hFl, .inr (.inr ⟨_, s, replyAddr, lf,
        by rw [hK, hEq], hE, hNe _ s hE, ?_⟩)⟩
      rw [hRF s _ hn, hLk]; simp
    · refine ⟨tid, tcb, decoded, hCur, hObj, hDec, hFl, .inl ⟨by rw [hK, hEq],
        fun ke s hE => ⟨hNe ke s hE, ?_⟩⟩⟩
      cases names with
      | false =>
        unfold receiveReplyFaults receiveReplyFault?
        rw [hRN rfl]
      | true =>
        rw [hRF s ke rfl]
        cases hLk : lookupReplyCap (replyCapGate tid (callerCspaceRoot s tid) replyAddr) s with
        | ok _ => rfl
        | error lf => simp [hNot ke s hE rfl lf hLk]
  · exact ⟨tid, tcb, decoded, hCur, hObj, hDec, hFl, .inr (.inl hL)⟩

/-- A receive that can reply names the reply capability its reply register
holds (seL4-MCS `handleRecv`'s `lookupReply`). -/
theorem receiveReplyAddr?_of_receive (decoded : SyscallDecodeResult)
    (hSid : decoded.operation = .receive) (hCan : decoded.canReply = true) :
    receiveReplyAddr? decoded = some decoded.replyCPtr := by
  simp [receiveReplyAddr?, hSid, hCan]

/-- A receive that cannot reply (`Wait`, `NBWait`) names none. -/
theorem receiveReplyAddr?_of_receive_none (decoded : SyscallDecodeResult)
    (hSid : decoded.operation = .receive) (hCan : decoded.canReply = false) :
    receiveReplyAddr? decoded = none := by
  simp [receiveReplyAddr?, hSid, hCan]

/-- A receive route's operand dispatch, its reply capability's failed lookup
told apart, and its share of `syscallEntryCheckedK_spec`. -/
theorem entryOperandOutcome_of_replyDispatch {β : Type} (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (kGen kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : OperationId → SeLe4n.CPtr → KernelError → SystemState → β)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (decoded : SyscallDecodeResult) (sid : OperationId)
    (arm : Option Capability → RefusalCarrying Unit) (names : Bool) (replyAddr : SeLe4n.CPtr)
    (hFl : replyRecvLooksUpAfterReply ctx decoded tid st = false)
    (hCur : st.scheduler.currentOnCore executingCore = some tid)
    (hObj : st.getObject? tid.toObjId = some (.tcb tcb))
    (hDec : SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) st tid
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .ok decoded)
    (hSid : decoded.operation = sid)
    (hR : syscallEntryCheckedR ctx executingCore st =
      dispatchOperandCheckedR decoded.capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext) arm st)
    (hRA : names = true → receiveReplyAddr? decoded = some replyAddr)
    (hRN : names = false → receiveReplyAddr? decoded = none) :
    (dispatchOperandCheckedK sid decoded.capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext) arm st kGen
        (replyLookupRefusal names tid replyAddr kRes
          (fun lf s => kLook sid replyAddr (.failedLookup false lf) s))
        (kLook sid) = kGen (syscallEntryCheckedR ctx executingCore st) ∧
      ∀ tcb, st.scheduler.currentOnCore executingCore = some tid →
        st.getObject? tid.toObjId ≠ some (.tcb tcb)) ∨
      EntryOperandOutcome ctx executingCore st kRes kLook
        (dispatchOperandCheckedK sid decoded.capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext) arm st kGen
          (replyLookupRefusal names tid replyAddr kRes
            (fun lf s => kLook sid replyAddr (.failedLookup false lf) s))
          (kLook sid)) := by
  rw [routedExtraCapCount_eq hDec hSid] at hR ⊢
  rw [hR]
  subst hSid
  rcases dispatchOperandCheckedK_spec decoded.operation decoded.capAddr tid executingCore _ arm st
      kGen (replyLookupRefusal names tid replyAddr kRes
        (fun lf s => kLook decoded.operation replyAddr (.failedLookup false lf) s))
      (kLook decoded.operation) (operationRequiredRight decoded.operation) with
    h | ⟨tcb', hObj', h⟩
  · exact .inl h
  · rw [hObj] at hObj'
    cases hObj'
    exact .inr (entryOperandOutcome_of_replyArm (hFl := hFl) ctx executingCore st kRes kLook tid tcb decoded
      names replyAddr _ hCur hObj hDec hRA hRN (by rw [hR]; exact h))

/-- The reply-receive's long route, its reply capability's failed lookup told
apart, and its share of `syscallEntryCheckedK_spec`. -/
theorem entryOperandOutcome_of_replyLong {β : Type} (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (kGen kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : OperationId → SeLe4n.CPtr → KernelError → SystemState → β)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (decoded : SyscallDecodeResult) (sid : OperationId)
    (capAddr : SeLe4n.CPtr) (arm : Option Capability → RefusalCarrying Unit)
    (replyAddr : SeLe4n.CPtr)
    (hFl : replyRecvLooksUpAfterReply ctx decoded tid st = false)
    (hCur : st.scheduler.currentOnCore executingCore = some tid)
    (hObj : st.getObject? tid.toObjId = some (.tcb tcb))
    (hDec : SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) st tid
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .ok decoded)
    (hSid : decoded.operation = sid) (hCap : decoded.capAddr = capAddr)
    (hR : syscallEntryCheckedR ctx executingCore st =
      dispatchOperandCheckedR capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext) arm st)
    (hRA : receiveReplyAddr? decoded = some replyAddr) :
    (dispatchOperandCheckedK sid capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext) arm st kGen
        (replyLookupRefusal true tid replyAddr kRes
          (fun lf s => kLook sid replyAddr (.failedLookup false lf) s))
        (kLook sid) = kGen (syscallEntryCheckedR ctx executingCore st) ∧
      ∀ tcb, st.scheduler.currentOnCore executingCore = some tid →
        st.getObject? tid.toObjId ≠ some (.tcb tcb)) ∨
      EntryOperandOutcome ctx executingCore st kRes kLook
        (dispatchOperandCheckedK sid capAddr tid executingCore (routedExtraCapCount sid tcb.registerContext) arm st kGen
          (replyLookupRefusal true tid replyAddr kRes
            (fun lf s => kLook sid replyAddr (.failedLookup false lf) s))
          (kLook sid)) := by
  rw [routedExtraCapCount_eq hDec hSid] at hR ⊢
  rw [hR]
  subst hSid hCap
  rcases dispatchOperandCheckedK_spec decoded.operation decoded.capAddr tid executingCore _ arm st kGen
      (replyLookupRefusal true tid replyAddr kRes
        (fun lf s => kLook decoded.operation replyAddr (.failedLookup false lf) s))
      (kLook decoded.operation) (operationRequiredRight decoded.operation) with h | ⟨tcb', hObj', h⟩
  · exact .inl h
  · rw [hObj] at hObj'
    cases hObj'
    exact .inr (entryOperandOutcome_of_replyArm (hFl := hFl) ctx executingCore st kRes kLook tid tcb decoded
      true replyAddr _ hCur hObj hDec (fun _ => hRA) (fun h => nomatch h) (by rw [hR]; exact h))

/-- **A routed reply-receive's share of `syscallEntryCheckedK_spec`** (WS-SX
SX36.1): where the entry's order holds, the operand route's (`hk`); where the
receive capability is looked up after the reply, the after-reply outcome. -/
theorem entryOutcome_of_replyRecvRouted {β : Type} (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (kGen kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : OperationId → SeLe4n.CPtr → KernelError → SystemState → β)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (decoded : SyscallDecodeResult) (k : β)
    (kR : RefusalCarrying Unit)
    (hCur : st.scheduler.currentOnCore executingCore = some tid)
    (hObj : st.getObject? tid.toObjId = some (.tcb tcb))
    (hDec : SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) st tid
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .ok decoded)
    (hSid : decoded.operation = .replyRecv)
    (hRArm : syscallEntryCheckedR ctx executingCore st =
      replyRecvRoutedR ctx (replyRecvDecodeNorm decoded) tid executingCore kR st)
    (hk : replyRecvLooksUpAfterReply ctx decoded tid st = false →
      syscallEntryCheckedR ctx executingCore st = kR st →
      (k = kGen (syscallEntryCheckedR ctx executingCore st) ∧
        ∀ tcb, st.scheduler.currentOnCore executingCore = some tid →
          st.getObject? tid.toObjId ≠ some (.tcb tcb)) ∨
        EntryOperandOutcome ctx executingCore st kRes kLook k) :
    EntryOperandOutcome ctx executingCore st kRes kLook
        (replyRecvRoutedK ctx (replyRecvDecodeNorm decoded) tid executingCore st kRes
          (kLook .replyRecv) k) ∨
      ReplyRecvAfterReplyOutcome ctx executingCore st kRes kLook
        (replyRecvRoutedK ctx (replyRecvDecodeNorm decoded) tid executingCore st kRes
          (kLook .replyRecv) k) := by
  cases hRo : replyRecvRefusedOnEntry? ctx decoded tid st with
  | none =>
    have hRo' : replyRecvRefusedOnEntry? ctx (replyRecvDecodeNorm decoded) tid st = none := by
      rw [replyRecvRefusedOnEntry?_norm]; exact hRo
    rw [replyRecvRoutedK_of_none hRo']
    rcases hk (replyRecvLooksUpAfterReply_of_none hRo)
      (by rw [hRArm, replyRecvRoutedR_of_none hRo']) with h | h
    · exact absurd hObj (h.2 tcb hCur)
    · exact .inl h
  | some q =>
    obtain ⟨gate, q'⟩ := q
    have hRo' : replyRecvRefusedOnEntry? ctx (replyRecvDecodeNorm decoded) tid st =
        some (gate, q') := by
      rw [replyRecvRefusedOnEntry?_norm]; exact hRo
    refine .inr ⟨tid, tcb, decoded, gate, q', hCur, hObj, hDec, hSid, hRo, ?_⟩
    unfold replyRecvRoutedK
    rw [hRo']
    dsimp only
    rw [hRArm, replyRecvRoutedR_of_some kR (fun s => .error (.illegalState, s)) hRo']

/-- The short reply-receive route's operand dispatch, once its caller's TCB is
found: its share of `syscallEntryCheckedK_spec` (WS-SX SX36.1). -/
theorem replyRecv_entryOperandOutcome {β : Type} (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (kGen kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : OperationId → SeLe4n.CPtr → KernelError → SystemState → β)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (decoded : SyscallDecodeResult)
    (hCtx : ¬ isInsecureDefaultContext ctx = true)
    (hCur : st.scheduler.currentOnCore executingCore = some tid)
    (hObj : st.getObject? tid.toObjId = some (.tcb tcb))
    (hRt : SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .replyRecv decoded.capAddr decoded.msgInfo)
    (hDec : SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) st tid
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .ok decoded)
    (hSid : decoded.operation = .replyRecv)
    (hRegs : decoded.msgRegs = SeLe4n.arm64DefaultLayout.msgRegs.map (readReg tcb.registerContext))
    (hReply : decoded.replyCPtr =
      SeLe4n.CPtr.ofWord (readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg)) :
    EntryOperandOutcome ctx executingCore st kRes kLook
        (syscallEntryCheckedKBy ctx executingCore st kGen kRes kLook) ∨
      ReplyRecvAfterReplyOutcome ctx executingCore st kRes kLook
        (syscallEntryCheckedKBy ctx executingCore st kGen kRes kLook) := by
  have hRD : replyRecvRoutedDecode decoded.capAddr
      (Architecture.regMessageRegs SeLe4n.arm64DefaultLayout tcb.registerContext)
      (SeLe4n.CPtr.ofWord (SeLe4n.readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg))
      decoded.msgInfo.length decoded.msgInfo.extraCaps decoded.msgInfo.label =
      replyRecvDecodeNorm decoded := by
    rw [← replyRecvRoutedDecode_eq_norm hSid, ← hReply]
    unfold Architecture.regMessageRegs
    rw [hRegs]
  have hRArm : syscallEntryCheckedR ctx executingCore st =
      replyRecvRoutedR ctx (replyRecvDecodeNorm decoded) tid executingCore
        (dispatchOperandCheckedR decoded.capAddr tid executingCore
          (routedExtraCapCount .replyRecv tcb.registerContext)
          (replyRecvOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout tcb.registerContext
            decoded.msgInfo.length decoded.msgInfo.extraCaps decoded.msgInfo.label tid
            executingCore (operationRequiredRight .replyRecv))) st := by
    simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
    unfold dispatchReplyRecvCheckedR
    rw [hRD]
  simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
  rw [hRD]
  exact (entryOutcome_of_replyRecvRouted ctx executingCore st kGen kRes kLook tid tcb
    decoded _ _ hCur hObj hDec hSid hRArm (fun hFl hR => entryOperandOutcome_of_replyDispatch ctx
      executingCore st kGen kRes kLook tid tcb decoded _ _ true
      (replyRecvReplyAddr tcb.registerContext) (hFl := hFl) hCur hObj hDec hSid hR
      (fun _ => by rw [@receiveReplyAddr?_of_replyRecv' decoded hSid, hReply]; rfl)
      (fun h => nomatch h)))

/-- The long reply-receive route's operand dispatch, once its caller's TCB is
found, ends in the outcome `EntryOperandOutcome` names: `syscallEntryCheckedKBy`
hands nothing to `kGen` on it. -/
theorem replyRecvLong_entryOperandOutcome {β : Type} (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (kGen kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : OperationId → SeLe4n.CPtr → KernelError → SystemState → β)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (capAddr : SeLe4n.CPtr) (msgInfo : MessageInfo)
    (hCtx : ¬ isInsecureDefaultContext ctx = true)
    (hCur : st.scheduler.currentOnCore executingCore = some tid)
    (hObj : st.getObject? tid.toObjId = some (.tcb tcb))
    (hRt : SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .replyRecvLong capAddr msgInfo) :
    EntryOperandOutcome ctx executingCore st kRes kLook
        (syscallEntryCheckedKBy ctx executingCore st kGen kRes kLook) ∨
      ReplyRecvAfterReplyOutcome ctx executingCore st kRes kLook
        (syscallEntryCheckedKBy ctx executingCore st kGen kRes kLook) := by
  obtain ⟨hGt, hMax, -⟩ :=
    SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReplyRecvLong
      st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 capAddr msgInfo hRt
  have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
  rw [hSz] at hGt
  have hT : st.getTcb? tid = some tcb := by
    rw [SystemState.getObject?_eq_getElem] at hObj
    simp only [SystemState.getTcb?, hObj]
  have hn0 : 0 < msgInfo.length - 4 := by omega
  have hn : msgInfo.length - 4 ≤ SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots := by
    have h116 : SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
    have h120 : maxMessageRegisters = 120 := rfl
    rw [h116]; rw [h120] at hMax; omega
  simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
  rw [SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq]
  cases hR0 : SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMr st tid 0 with
  | error e =>
    have hD := decodeSyscallArgsFromState_of_routedReplyLong_clamped st tid _ capAddr msgInfo
      .replyRecv (.inr (.inl ⟨hRt, rfl⟩)) 0 hn0 e hR0
    have hRD : replyRecvRoutedDecode capAddr
        (Architecture.regMessageRegs SeLe4n.arm64DefaultLayout tcb.registerContext)
        (SeLe4n.CPtr.ofWord (SeLe4n.readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg))
        4 msgInfo.extraCaps msgInfo.label =
        replyRecvDecodeNorm (clampedFrameDecode .replyRecv tcb.registerContext capAddr msgInfo) :=
      rfl
    have hRArm : syscallEntryCheckedR ctx executingCore st =
        replyRecvRoutedR ctx
          (replyRecvDecodeNorm (clampedFrameDecode .replyRecv tcb.registerContext capAddr msgInfo))
          tid executingCore
          (dispatchOperandCheckedR capAddr tid executingCore
            (routedExtraCapCount .replyRecv tcb.registerContext)
            (replyRecvOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout tcb.registerContext 4
              msgInfo.extraCaps msgInfo.label tid executingCore (operationRequiredRight .replyRecv)))
          st := by
      simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt,
        Bool.false_eq_true, ↓reduceIte, SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq, hR0]
      unfold dispatchReplyRecvCheckedR
      rw [hRD]
    rw [hRD]
    exact entryOutcome_of_replyRecvRouted ctx executingCore st kGen kRes kLook tid tcb _ _ _
      hCur hObj hD rfl hRArm (fun hFl hR => entryOperandOutcome_of_replyDispatch ctx
      executingCore st kGen kRes kLook tid tcb
      (clampedFrameDecode .replyRecv tcb.registerContext capAddr msgInfo) .replyRecv _ true
      (replyRecvReplyAddr tcb.registerContext) (hFl := hFl) hCur hObj hD rfl hR
      (fun _ => @receiveReplyAddr?_of_replyRecv' _ rfl) (fun h => nomatch h))
  | ok w0 =>
    dsimp only
    have hRead := SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferOverflowReadable hn ⟨w0, hR0⟩
    have hDec := decodeSyscallArgsFromState_of_routedReplyLong_ok st tid _ capAddr msgInfo
      .replyRecv (.inr (.inl ⟨hRt, rfl⟩)) hRead
    have hRD : replyRecvRoutedDecode capAddr (longReplyRegs st tid tcb.registerContext msgInfo.length)
        (SeLe4n.CPtr.ofWord (SeLe4n.readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg))
        msgInfo.length msgInfo.extraCaps msgInfo.label =
        replyRecvDecodeNorm (longMessageDecode .replyRecv st tid tcb.registerContext capAddr msgInfo) :=
      rfl
    have hRArm : syscallEntryCheckedR ctx executingCore st =
        replyRecvRoutedR ctx
          (replyRecvDecodeNorm (longMessageDecode .replyRecv st tid tcb.registerContext capAddr msgInfo))
          tid executingCore
          (dispatchOperandCheckedR capAddr tid executingCore
            (routedExtraCapCount .replyRecv tcb.registerContext)
            (replyRecvLongOperandArmThenTaintR ctx tcb.registerContext msgInfo.length
              msgInfo.extraCaps msgInfo.label tid executingCore (operationRequiredRight .replyRecv)))
          st := by
      simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true,
        ↓reduceIte, SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq, hR0]
      unfold dispatchReplyRecvLongCheckedR
      rw [hRD]
    rw [hRD]
    exact entryOutcome_of_replyRecvRouted ctx executingCore st kGen kRes kLook tid tcb _ _ _
      hCur hObj hDec rfl hRArm (fun hFl hR => entryOperandOutcome_of_replyLong ctx
      executingCore st kGen kRes kLook tid tcb
      (longMessageDecode .replyRecv st tid tcb.registerContext capAddr msgInfo) .replyRecv capAddr
      (replyRecvLongOperandArmThenTaintR ctx tcb.registerContext msgInfo.length
        msgInfo.extraCaps msgInfo.label tid executingCore
        (operationRequiredRight .replyRecv))
      (replyRecvReplyAddr tcb.registerContext) (hFl := hFl) hCur hObj hDec rfl rfl hR
      (@receiveReplyAddr?_of_replyRecv' _ rfl))

/-- **A label nothing selects, refused or faulted as an invocation is**: the
entry accepts its labelling context, the caller is current and a thread, its
decode refuses the operation code, and the number it trapped with names a
syscall.  The entry then runs the operand
dispatch of a send (`dispatchOperandCheckedK`) on the operand `x0` names and
the extra capabilities the message names, its arm refusing the label
(`labelOperandArmR`): a failed lookup is handed to `kLook` in the send phase,
as seL4's `handleInvocation` faults on `lookupCapAndSlot` and
`lookupExtraCaps` before `decodeInvocation` refuses the label; and the
specification refuses as that dispatch does. -/
def UnselectedLabelOutcome {β : Type} (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (kGen kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : OperationId → SeLe4n.CPtr → KernelError → SystemState → β) (result : β) : Prop :=
  ∃ tid tcb,
    isInsecureDefaultContext ctx = false ∧
    st.scheduler.currentOnCore executingCore = some tid ∧
    st.getObject? tid.toObjId = some (.tcb tcb) ∧
    SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) st tid
      SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .error .invalidSyscallNumber ∧
    Syscall.wordNames (SeLe4n.readRegWord tcb.registerContext
      SeLe4n.arm64DefaultLayout.syscallNumReg) = true ∧
    result = dispatchOperandCheckedK .send (SeLe4n.CPtr.ofWord (SeLe4n.readRegWord
        tcb.registerContext SeLe4n.arm64DefaultLayout.capPtrReg)) tid executingCore
      (msgInfoWordExtraCaps (SeLe4n.readRegWord tcb.registerContext
        SeLe4n.arm64DefaultLayout.msgInfoReg))
      (labelOperandArmR .send true) st kGen kRes (kLook .send) ∧
    syscallEntryCheckedR ctx executingCore st =
      dispatchOperandCheckedR (SeLe4n.CPtr.ofWord (SeLe4n.readRegWord
        tcb.registerContext SeLe4n.arm64DefaultLayout.capPtrReg)) tid executingCore
      (msgInfoWordExtraCaps (SeLe4n.readRegWord tcb.registerContext
        SeLe4n.arm64DefaultLayout.msgInfoReg))
      (labelOperandArmR .send true) st

/-- **What `syscallEntryCheckedKBy` hands on**: `syscallEntryCheckedR`'s result to
`kGen`, or, on a call routed to an operand dispatch whose caller's TCB, decode
and CSpace root were found, the outcome `EntryOperandOutcome` names. -/
theorem syscallEntryCheckedK_spec {β : Type} (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (kGen kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : OperationId → SeLe4n.CPtr → KernelError → SystemState → β) :
    syscallEntryCheckedKBy ctx executingCore st kGen kRes kLook =
        kGen (syscallEntryCheckedR ctx executingCore st) ∨
      EntryOperandOutcome ctx executingCore st kRes kLook
        (syscallEntryCheckedKBy ctx executingCore st kGen kRes kLook) ∨
      ReplyRecvAfterReplyOutcome ctx executingCore st kRes kLook
        (syscallEntryCheckedKBy ctx executingCore st kGen kRes kLook) ∨
      UnselectedLabelOutcome ctx executingCore st kGen kRes kLook
        (syscallEntryCheckedKBy ctx executingCore st kGen kRes kLook) := by
  by_cases hCtx : isInsecureDefaultContext ctx = true
  · exact .inl (by simp only [syscallEntryCheckedKBy, syscallEntryCheckedR, hCtx, ↓reduceIte])
  cases hCur : st.scheduler.currentOnCore executingCore with
  | none =>
    exact .inl (by simp only [syscallEntryCheckedKBy, syscallEntryCheckedR, hCtx, hCur,
      Bool.false_eq_true, ↓reduceIte])
  | some tid =>
  cases hObj : st.getObject? tid.toObjId with
  | none =>
    exact .inl (by simp only [syscallEntryCheckedKBy, syscallEntryCheckedR, hCtx, hCur, hObj,
      Bool.false_eq_true, ↓reduceIte])
  | some o =>
  cases o <;> try (refine .inl ?_; simp only [syscallEntryCheckedKBy, syscallEntryCheckedR, hCtx,
    hCur, hObj, Bool.false_eq_true, ↓reduceIte]; done)
  rename_i tcb
  · have hD := entryOperandOutcome_of_dispatch ctx executingCore st kGen kRes kLook tid tcb
    cases hRt : SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
        (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
        SeLe4n.arm64DefaultLayout tcb.registerContext 32 with
    | signal capAddr =>
      refine Or.imp_right Or.inl ?_
      obtain ⟨decoded, hDec, hSid, hCap, -⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedSignal
          st tid _ _ 32 capAddr hRt
      subst hCap
      simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
      exact hD decoded _ (by decide) _ hCur hObj hDec hSid (by
        simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
        rfl)
    | wait capAddr =>
      refine Or.imp_right Or.inl ?_
      obtain ⟨decoded, hDec, hSid, hCap, -⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedWait
          st tid _ _ 32 capAddr hRt
      subst hCap
      simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
      exact hD decoded _ (by decide) _ hCur hObj hDec hSid (by
        simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
        rfl)
    | send capAddr msgInfo =>
      refine Or.imp_right Or.inl ?_
      obtain ⟨decoded, hDec, hSid, hCap, -⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedSend
          st tid _ _ 32 capAddr msgInfo hRt
      subst hCap
      simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
      exact hD decoded _ (by decide) _ hCur hObj hDec hSid (by
        simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
        rfl)
    | call capAddr msgInfo =>
      refine Or.imp_right Or.inl ?_
      obtain ⟨decoded, hDec, hSid, hCap, -⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedCall
          st tid _ _ 32 capAddr msgInfo hRt
      subst hCap
      simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
      exact hD decoded _ (by decide) _ hCur hObj hDec hSid (by
        simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
        rfl)
    | reply capAddr msgInfo =>
      refine Or.imp_right Or.inl ?_
      obtain ⟨decoded, hDec, hSid, hCap, -⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReply
          st tid _ _ 32 capAddr msgInfo hRt
      subst hCap
      simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
      exact hD decoded _ (by decide) _ hCur hObj hDec hSid (by
        simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
        rfl)
    | receive capAddr canReply replyAddr =>
      refine Or.imp_right Or.inl ?_
      obtain ⟨decoded, hDec, hSid, hCap, -, hLen, hR0⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReceive
          st tid _ _ 32 capAddr canReply replyAddr hRt
      subst hCap
      simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
      refine (entryOperandOutcome_of_replyDispatch ctx executingCore st kGen kRes kLook tid tcb
        decoded _ _ canReply replyAddr (hFl := replyRecvLooksUpAfterReply_of_ne (by rw [hSid]; decide))
        hCur hObj hDec hSid (by
        simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
        rfl)
        (fun h => by rw [receiveReplyAddr?_of_receive decoded hSid (by rw [hLen]; exact h), hR0])
        (fun h => receiveReplyAddr?_of_receive_none decoded hSid (by rw [hLen]; exact h))).imp_left
        And.left
    | replyRecv capAddr msgInfo =>
      obtain ⟨decoded, hDec, hSid, hCap, -, hMI, hRegs, hReply⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReplyRecv
          st tid _ _ 32 capAddr msgInfo hRt
      subst hCap hMI
      exact .inr ((replyRecv_entryOperandOutcome ctx executingCore st kGen kRes kLook tid tcb decoded
        hCtx hCur hObj hRt hDec hSid hRegs hReply).imp_right Or.inl)
    | invoke sid capAddr =>
      refine Or.imp_right Or.inl ?_
      obtain ⟨decoded, hDec, hSid, hRI, hCap, -⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedInvoke
          st tid _ _ 32 sid capAddr hRt
      subst hCap
      simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
      exact hD decoded _ (operationNamesReply_of_routedInvocation hRI) _ hCur hObj hDec hSid (by
        simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
        rfl)
    | audited sid capAddr =>
      refine Or.imp_right Or.inl ?_
      obtain ⟨decoded, hDec, hSid, hRA, hCap, -⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedAudited
          st tid _ _ 32 sid capAddr hRt
      subst hCap
      simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
      exact hD decoded _ (operationNamesReply_of_routedAudited hRA) _ hCur hObj hDec hSid (by
        simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
        rfl)
    | overflowOne sid capAddr =>
      refine Or.imp_right Or.inl ?_
      obtain ⟨hRouted, msgInfo, -, hDecM⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedOverflowOne
          st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 sid capAddr hRt
      have hNRs := operationNamesReply_of_routedOverflowOne hRouted
      simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
      rw [SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq]
      cases hR0 : SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMr st tid 0 with
      | error e =>
        exact hD (SeLe4n.Kernel.Architecture.RegisterDecode.clampToInline
            { capAddr, msgInfo, operation := sid,
              msgRegs := SeLe4n.arm64DefaultLayout.msgRegs.map (readReg tcb.registerContext),
              inlineCount := SeLe4n.arm64DefaultLayout.msgRegs.size, overflowCount := 0 ,
              canReply := Syscall.wordCanReply (readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.syscallNumReg),
              replyCPtr := SeLe4n.CPtr.ofWord (readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg)})
          sid hNRs _ hCur hObj (by rw [hDecM]; simp only [SeLe4n.Kernel.Architecture.RegisterDecode.readOverflowWord, hR0])
          rfl (by
            simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt,
          Bool.false_eq_true, ↓reduceIte, SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq, hR0]
            rfl)
      | ok w =>
        dsimp only
        have hDec : SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
          (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) st tid SeLe4n.arm64DefaultLayout
            tcb.registerContext 32 = .ok
              { capAddr, msgInfo, operation := sid,
                msgRegs := SeLe4n.arm64DefaultLayout.msgRegs.map (readReg tcb.registerContext) ++
                  #[(⟨w⟩ : RegValue)],
                inlineCount := SeLe4n.arm64DefaultLayout.msgRegs.size, overflowCount := 1 ,
                canReply := Syscall.wordCanReply (readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.syscallNumReg),
                replyCPtr := SeLe4n.CPtr.ofWord (readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg)} := by
          rw [hDecM]
          simp only [SeLe4n.Kernel.Architecture.RegisterDecode.readOverflowWord, hR0]
        exact entryOperandOutcome_of_dispatch ctx executingCore st kGen kRes kLook tid tcb _ sid hNRs
          (overflowOneOperandArmR ctx sid tcb.registerContext w tid (routedExtraCapCount sid tcb.registerContext)) hCur hObj hDec rfl
          (by
            simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true,
              ↓reduceIte, SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq, hR0,
              dispatchOverflowOneCheckedR_eq_operand ctx sid capAddr _ w tid _ _ hRouted])
    | sendLong capAddr msgInfo =>
      refine Or.imp_right Or.inl ?_
      obtain ⟨hGt, hMax, -, -⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedSendLong
          st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 capAddr msgInfo hRt
      have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
      rw [hSz] at hGt
      have hT : st.getTcb? tid = some tcb := by
        rw [SystemState.getObject?_eq_getElem] at hObj
        simp only [SystemState.getTcb?, hObj]
      have hn0 : 0 < msgInfo.length - 4 := by omega
      have hn : msgInfo.length - 4 ≤ SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots := by
        have h116 : SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
        have h120 : maxMessageRegisters = 120 := rfl
        rw [h116]; rw [h120] at hMax; omega
      simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
      rw [SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq]
      cases hR0 : SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMr st tid 0 with
      | error e =>
        exact hD (clampedFrameDecode .send tcb.registerContext capAddr msgInfo) .send (by decide) _ hCur hObj
          (decodeSyscallArgsFromState_of_routedSendLong_clamped st tid _ capAddr msgInfo hRt 0 hn0 e hR0)
          rfl (by
            simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt,
          Bool.false_eq_true, ↓reduceIte, SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq, hR0]
            rfl)
      | ok w0 =>
        dsimp only
        have hRead := SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferOverflowReadable hn ⟨w0, hR0⟩
        have hDec := decodeSyscallArgsFromState_of_routedSendLong_ok st tid _ capAddr msgInfo hRt hRead
        exact entryOperandOutcome_of_dispatch ctx executingCore st kGen kRes kLook tid tcb
          (longSendDecode st tid tcb.registerContext capAddr msgInfo) .send (by decide)
          (sendOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout tcb.registerContext
            msgInfo.length tid executingCore (operationRequiredRight .send)) hCur hObj hDec rfl (by
            simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true,
              ↓reduceIte, SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq, hR0]
            rfl)
    | callLong capAddr msgInfo =>
      refine Or.imp_right Or.inl ?_
      obtain ⟨hGt, hMax, -, -⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedCallLong
          st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 capAddr msgInfo hRt
      have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
      rw [hSz] at hGt
      have hT : st.getTcb? tid = some tcb := by
        rw [SystemState.getObject?_eq_getElem] at hObj
        simp only [SystemState.getTcb?, hObj]
      have hn0 : 0 < msgInfo.length - 4 := by omega
      have hn : msgInfo.length - 4 ≤ SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots := by
        have h116 : SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
        have h120 : maxMessageRegisters = 120 := rfl
        rw [h116]; rw [h120] at hMax; omega
      simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
      rw [SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq]
      cases hR0 : SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMr st tid 0 with
      | error e =>
        exact hD (clampedFrameDecode .call tcb.registerContext capAddr msgInfo) .call (by decide) _ hCur hObj
          (decodeSyscallArgsFromState_of_routedCallLong_clamped st tid _ capAddr msgInfo hRt 0 hn0 e hR0)
          rfl (by
            simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt,
          Bool.false_eq_true, ↓reduceIte, SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq, hR0]
            rfl)
      | ok w0 =>
        dsimp only
        have hRead := SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferOverflowReadable hn ⟨w0, hR0⟩
        have hDec := decodeSyscallArgsFromState_of_routedCallLong_ok st tid _ capAddr msgInfo hRt hRead
        exact entryOperandOutcome_of_dispatch ctx executingCore st kGen kRes kLook tid tcb
          (longCallDecode st tid tcb.registerContext capAddr msgInfo) .call (by decide)
          (callLongOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout tcb.registerContext
            msgInfo.length tid executingCore (operationRequiredRight .call)) hCur hObj hDec rfl (by
            simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true,
              ↓reduceIte, SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq, hR0]
            rfl)
    | replyLong capAddr msgInfo =>
      refine Or.imp_right Or.inl ?_
      obtain ⟨hGt, hMax, -⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReplyLong
          st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 capAddr msgInfo hRt
      have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
      rw [hSz] at hGt
      have hT : st.getTcb? tid = some tcb := by
        rw [SystemState.getObject?_eq_getElem] at hObj
        simp only [SystemState.getTcb?, hObj]
      have hn0 : 0 < msgInfo.length - 4 := by omega
      have hn : msgInfo.length - 4 ≤ SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots := by
        have h116 : SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
        have h120 : maxMessageRegisters = 120 := rfl
        rw [h116]; rw [h120] at hMax; omega
      simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
      rw [SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq]
      cases hR0 : SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMr st tid 0 with
      | error e =>
        exact hD (clampedFrameDecode .reply tcb.registerContext capAddr msgInfo) .reply (by decide) _ hCur hObj
          (decodeSyscallArgsFromState_of_routedReplyLong_clamped st tid _ capAddr msgInfo .reply (.inl ⟨hRt, rfl⟩) 0 hn0 e hR0)
          rfl (by
            simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt,
          Bool.false_eq_true, ↓reduceIte, SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq, hR0]
            rfl)
      | ok w0 =>
        dsimp only
        have hRead := SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferOverflowReadable hn ⟨w0, hR0⟩
        have hDec := decodeSyscallArgsFromState_of_routedReplyLong_ok st tid _ capAddr msgInfo
          .reply (.inl ⟨hRt, rfl⟩) hRead
        exact entryOperandOutcome_of_dispatch ctx executingCore st kGen kRes kLook tid tcb
          (longMessageDecode .reply st tid tcb.registerContext capAddr msgInfo) .reply (by decide)
          (replyLongOperandArmThenTaintR ctx tcb.registerContext msgInfo.length
            msgInfo.extraCaps msgInfo.label tid executingCore (operationRequiredRight .reply)) hCur hObj hDec rfl (by
            simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true,
              ↓reduceIte, SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq, hR0]
            rfl)
    | replyRecvLong capAddr msgInfo =>
      exact .inr ((replyRecvLong_entryOperandOutcome ctx executingCore st kGen kRes kLook tid tcb
        capAddr msgInfo hCtx hCur hObj hRt).imp_right Or.inl)
    | transferring sid capAddr msgInfo =>
      refine Or.imp_right Or.inl ?_
      have hNRs : operationNamesReply sid = false := by
        rcases (SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedTransferring
          st tid _ _ 32 sid capAddr msgInfo hRt).1 with h | h <;> subst h <;> rfl
      by_cases hShort : msgInfo.length ≤ 4
      · obtain ⟨-, -, -, hShortDec, -⟩ :=
          SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedTransferring
            st tid _ _ 32 sid capAddr msgInfo hRt
        have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
        have hDec := hShortDec (by rw [hSz]; exact hShort)
        simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, hShort, Bool.false_eq_true,
          ↓reduceIte]
        exact hD
          ({ capAddr := capAddr, msgInfo := msgInfo, operation := sid,
             msgRegs := SeLe4n.arm64DefaultLayout.msgRegs.map (readReg tcb.registerContext),
             inlineCount := SeLe4n.arm64DefaultLayout.msgRegs.size,
             overflowCount := 0 ,
             canReply := Syscall.wordCanReply (readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.syscallNumReg),
             replyCPtr := SeLe4n.CPtr.ofWord (readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg)} : SyscallDecodeResult)
          sid hNRs _ hCur hObj hDec rfl (by
          simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, hShort, Bool.false_eq_true,
            ↓reduceIte]
          rfl)
      · obtain ⟨-, -, hMax, -, -⟩ :=
          SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedTransferring
            st tid _ _ 32 sid capAddr msgInfo hRt
        have hGt : 4 < msgInfo.length := by omega
        have hRR : (SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) SeLe4n.arm64DefaultLayout tcb.registerContext 32 =
              .replyLong capAddr msgInfo ∧ sid = .reply) ∨
            (SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) SeLe4n.arm64DefaultLayout tcb.registerContext 32 =
              .replyRecvLong capAddr msgInfo ∧ sid = .replyRecv) ∨
            (SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext) SeLe4n.arm64DefaultLayout tcb.registerContext 32 =
              .transferring sid capAddr msgInfo ∧ 4 < msgInfo.length) :=
          .inr (.inr ⟨hRt, hGt⟩)
        have hT : st.getTcb? tid = some tcb := by
          rw [SystemState.getObject?_eq_getElem] at hObj
          simp only [SystemState.getTcb?, hObj]
        have hn0 : 0 < msgInfo.length - 4 := by omega
        have hn : msgInfo.length - 4 ≤ SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots := by
          have h116 : SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
          have h120 : maxMessageRegisters = 120 := rfl
          rw [h116]; rw [h120] at hMax; omega
        simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, hShort, Bool.false_eq_true,
          ↓reduceIte]
        rw [SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq]
        cases hR0 : SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMr st tid 0 with
        | error e =>
          exact hD (clampedFrameDecode sid tcb.registerContext capAddr msgInfo) sid hNRs _ hCur hObj
            (decodeSyscallArgsFromState_of_routedReplyLong_clamped st tid _ capAddr msgInfo sid hRR 0 hn0 e hR0)
            rfl (by
              simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, hShort,
            Bool.false_eq_true, ↓reduceIte, SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq, hR0]
              rfl)
        | ok w0 =>
          dsimp only
          have hRead := SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferOverflowReadable hn ⟨w0, hR0⟩
          have hDec := decodeSyscallArgsFromState_of_routedReplyLong_ok st tid _ capAddr msgInfo
            sid hRR hRead
          exact entryOperandOutcome_of_dispatch ctx executingCore st kGen kRes kLook tid tcb
            (longMessageDecode sid st tid tcb.registerContext capAddr msgInfo) sid hNRs
            (transferringOperandArmThenTaintR ctx sid tcb.registerContext
              msgInfo.length tid executingCore (operationRequiredRight sid)) hCur hObj hDec rfl (by
              simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, hShort,
                Bool.false_eq_true, ↓reduceIte, SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq, hR0]
              rfl)
    | overflowed sid capAddr len =>
      refine Or.imp_right Or.inl ?_
      obtain ⟨msgInfo, hMI, hLenEq, hGt, hMax, hOv, -⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedOverflowed
          st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 sid capAddr len hRt
      have hNRs := operationNamesReply_of_routedOverflowOne hOv
      subst hLenEq
      have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
      rw [hSz] at hGt
      have hT : st.getTcb? tid = some tcb := by
        rw [SystemState.getObject?_eq_getElem] at hObj
        simp only [SystemState.getTcb?, hObj]
      have hn0 : 0 < msgInfo.length - 4 := by omega
      have hn : msgInfo.length - 4 ≤ SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots := by
        have h116 : SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots = 116 := rfl
        have h120 : maxMessageRegisters = 120 := rfl
        rw [h116]; rw [h120] at hMax; omega
      simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
      rw [SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq]
      cases hR0 : SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMr st tid 0 with
      | error e =>
        exact hD (clampedFrameDecode sid tcb.registerContext capAddr msgInfo) sid hNRs _ hCur hObj
          (decodeSyscallArgsFromState_of_routedOverflowed_clamped st tid _ sid capAddr msgInfo hMI hRt 0 hn0 e hR0)
          rfl (by
            simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt,
          Bool.false_eq_true, ↓reduceIte, SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq, hR0]
            rfl)
      | ok w0 =>
        dsimp only
        have hRead := SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferOverflowReadable hn ⟨w0, hR0⟩
        have hDec := decodeSyscallArgsFromState_of_routedOverflowed_ok st tid _ sid capAddr
          msgInfo hMI hRt hRead
        exact entryOperandOutcome_of_dispatch ctx executingCore st kGen kRes kLook tid tcb
          (overflowedDecode st tid tcb.registerContext sid capAddr msgInfo) sid hNRs
          (overflowedArmOf ctx sid tcb.registerContext w0 (overflowWordAt st tid 1)
            msgInfo.length tid executingCore capAddr
            (routedExtraCapCount sid tcb.registerContext)) hCur hObj hDec rfl (by
            simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true,
              ↓reduceIte, SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq, hR0,
              dispatchOverflowedCheckedR_eq_operand ctx sid capAddr tcb.registerContext
                w0 _ _ tid executingCore _ hOv]
            rfl)
    | shortArgs sid capAddr =>
      refine Or.imp_right Or.inl ?_
      obtain ⟨decoded, hDec, hSid, hRS, hCap, -⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedShortArgs
          st tid _ _ 32 sid capAddr hRt
      subst hCap
      simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
      exact hD decoded _ (by
          rcases Bool.or_eq_true _ _ ▸ hRS with h | h
          · exact operationNamesReply_of_routedInvocation h
          · exact operationNamesReply_of_routedOverflowOne h) _ hCur hObj hDec hSid (by
        simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
        rfl)
    | yield | viaDecode =>
      refine Or.imp_right Or.inl ?_
      exact .inl (by simp only [syscallEntryCheckedKBy, syscallEntryCheckedR, hCtx, hCur, hObj,
        hRt, Bool.false_eq_true, ↓reduceIte])
    | refused e =>
      have hR : syscallEntryCheckedR ctx executingCore st = .error (routedRefusalOf st tcb e, st) := by
        simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
      by_cases hE : e = .invalidSyscallNumber
      · subst hE
        by_cases hS : Syscall.wordNames (SeLe4n.readRegWord tcb.registerContext
            SeLe4n.arm64DefaultLayout.syscallNumReg) = true
        · refine .inr (.inr (.inr ⟨tid, tcb, Bool.eq_false_iff.2 hCtx, hCur, hObj,
            SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedRefused
              st tid SeLe4n.arm64DefaultLayout tcb.registerContext 32 _ hRt, hS, ?_, ?_⟩))
          · simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, hS, Bool.false_eq_true,
              ↓reduceIte]
          · rw [hR, dispatchOperandCheckedR_unselected _ _ _ _ _ tcb hCur hObj]
            simp only [routedRefusalOf, ite_eq_left hS]
        · refine .inl ?_
          rw [hR]
          simp only [syscallEntryCheckedKBy, routedRefusalOf, hCtx, hCur, hObj, hRt, hS,
            Bool.false_eq_true, ↓reduceIte]
      · refine .inl ?_
        have hRO : routedRefusalOf st tcb e = e := by
          unfold routedRefusalOf; split
          · exact absurd rfl hE
          · rfl
        rw [hR, hRO]
        simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]


/-- `syscallEntryCheckedK_spec` with the report told apart: a result handed to
`kGen` is one whose refusals report the state the entry was handed
(`cancelReceiveBusyReply` leaves it as it is), and a receive whose busy reply's
cancel the report names is an operand dispatch whose arm ran. -/
theorem syscallEntryCheckedK_spec_fixedReport {β : Type} (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (kGen kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : OperationId → SeLe4n.CPtr → KernelError → SystemState → β) :
    (syscallEntryCheckedKBy ctx executingCore st kGen kRes kLook =
        kGen (syscallEntryCheckedR ctx executingCore st) ∧
      cancelReceiveBusyReply ctx executingCore st = st) ∨
      EntryOperandOutcome ctx executingCore st kRes kLook
        (syscallEntryCheckedKBy ctx executingCore st kGen kRes kLook) ∨
      ReplyRecvAfterReplyOutcome ctx executingCore st kRes kLook
        (syscallEntryCheckedKBy ctx executingCore st kGen kRes kLook) ∨
      UnselectedLabelOutcome ctx executingCore st kGen kRes kLook
        (syscallEntryCheckedKBy ctx executingCore st kGen kRes kLook) := by
  by_cases hFix : cancelReceiveBusyReply ctx executingCore st = st
  · exact (syscallEntryCheckedK_spec ctx executingCore st kGen kRes kLook).imp_left
      (fun h => ⟨h, hFix⟩)
  right
  unfold cancelReceiveBusyReply at hFix
  split at hFix
  · exact absurd rfl hFix
  next hCtx =>
  split at hFix
  · exact absurd rfl hFix
  next tid hCur =>
  split at hFix
  · next tcb hObj =>
    split at hFix
    · next capAddr canReply replyAddr hRt =>
      obtain ⟨decoded, hDec, hSid, hCap, -, hLen, hR0⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReceive
          st tid _ _ 32 capAddr canReply replyAddr hRt
      subst hCap
      simp only [syscallEntryCheckedKBy, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
      rcases entryOperandOutcome_of_replyDispatch ctx executingCore st kGen kRes kLook tid tcb
        decoded _ _ canReply replyAddr (hFl := replyRecvLooksUpAfterReply_of_ne (by rw [hSid]; decide))
        hCur hObj hDec hSid (by
        simp only [syscallEntryCheckedR, hCtx, hCur, hObj, hRt, Bool.false_eq_true, ↓reduceIte]
        rfl)
        (fun h => by rw [receiveReplyAddr?_of_receive decoded hSid (by rw [hLen]; exact h), hR0])
        (fun h => receiveReplyAddr?_of_receive_none decoded hSid (by rw [hLen]; exact h)) with h | h
      · exact absurd hObj (h.2 tcb hCur)
      · exact .inl h
    · next capAddr msgInfo hRt =>
      obtain ⟨decoded, hDec, hSid, hCap, -, hMI, hRegs, hReply⟩ :=
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReplyRecv
          st tid _ _ 32 capAddr msgInfo hRt
      subst hCap hMI
      exact (replyRecv_entryOperandOutcome ctx executingCore st kGen kRes kLook tid tcb decoded
        hCtx hCur hObj hRt hDec hSid hRegs hReply).imp_right Or.inl
    · next capAddr msgInfo hRt =>
      exact (replyRecvLong_entryOperandOutcome ctx executingCore st kGen kRes kLook tid tcb capAddr
        msgInfo hCtx hCur hObj hRt).imp_right Or.inl
    · exact absurd rfl hFix
  · exact absurd rfl hFix

end SeLe4n.Kernel
