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

end SeLe4n.Kernel
