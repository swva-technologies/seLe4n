-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.FaultInPlace
import SeLe4n.Kernel.IPC.CrossCore.ReplyUnheldPopFrame

/-!
# A fault answered in place, on every reply shape

A faulted caller is answered with its fault reply: `decodeFaultReply` of the
handler's label and words against the fault it carries, then
`faultReplyApplyOnCore` (restart or abandon, the record cleared).  The `.reply`
arm does it after the reply's writes (`faultReplyOnCore`); a fault handler's
server loop answers with `ReplyRecv`, whose transition
(`replyRecvTransferOnCore`) runs the reply leg with the empty message and the
receive leg unchanged, and answers the caller in place of staging a message.

Both arms apply one answer, read from words (`performFaultAnswer`,
`FaultInPlace.lean`): the caller's fault kind and saved context off its TCB on
the pre-state, the reply's label and words off the register file.  This file
composes it with each arm's in-place legs on the shapes the arms already write
in place, and proves each composite the specification's:

* `.replyRecv` blocking on the endpoint after any reply arm
  (`performReplyRecvArmFaultAnswer`, `ReplyRecvBlockComposed.lean`), built on
  the fault reply leg here (`storeFaultReplyLeg`);
* `.reply` on every reply-stack shape, through the written pop
  (`performFaultReplyPopAnswer`, `FaultPopDelivered.lean`), built on the fault
  reply legs here and in `FaultInPlace.lean`; its rendezvous form is
  `performFaultReplyAnswer` (`FaultInPlace.lean`).

None builds the fault record, the reply's message, the outcome or a frame.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood SeLe4n.Kernel.Concurrency

/-- A reply-receive's words (WS-SX SX7.3: the whole message, MR0 onward, since
the reply capability is named by the reply register) are the layout's. -/
theorem wordAt_regMessageBody (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (len i : Nat)
    (h : i < Architecture.regMessageLength layout len) :
    Architecture.wordAt (Architecture.regMessageBody layout rf len) i =
      Architecture.regLayoutWord layout rf i := by
  rw [← Architecture.regMessageWord_eq_regLayoutWord layout rf len i h,
    ← Architecture.regMessageBody_word]
  unfold Architecture.wordAt Architecture.wordOf
  cases (Architecture.regMessageBody layout rf len)[i]? <;> rfl

/-- The answer a reply-receive owes a caller carrying fault `tf`. -/
theorem replyRecvCallerFaultAnswer?_of_fault (st : SystemState) (c : SeLe4n.ThreadId)
    (ct : TCB) (tf : ThreadFault) (label : Nat) (msg : IpcMessage)
    (hT : st.getTcb? c = some ct) (hPF : ct.pendingFault = some tf) :
    replyRecvCallerFaultAnswer? st c label msg =
      some (Architecture.decodeFaultReply tf.fault tf.context
        { length := msg.registers.size, extraCaps := 0, label := label } msg.registers) := by
  unfold replyRecvCallerFaultAnswer?
  rw [hT]
  simp only [hPF]

/-- The reply leg's writes with no message to a caller recording no server
(`storeReplyLeg` at `IpcMessage.empty`), written out as
`storeFaultReplyRendezvous` is, so the empty message the woken thread holds is
the one constant cell (`storeFaultReplyLeg_eq`). -/
@[noinline] def storeFaultReplyLeg (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) : SystemState :=
  let s1 := st.updateTcb c faultReplyReceiverTcb
  let s2 := enqueueRunnableOnCore s1 (determineTargetCore s1 c) c
  ((cutReplyFrameOutOrSelfInPlace s2 rid).modifyObject rid.toObjId replyConsumedObject).updateTcb c
    (fun t => { t with replyObjectCode := 0 })

theorem storeFaultReplyLeg_eq (st : SystemState) (c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) :
    storeFaultReplyLeg st c rid = storeReplyLeg st c rid IpcMessage.empty := rfl

/-- The fault reply's leg keeps the donation chain: it is `storeReplyLeg` at
the empty message (`storeFaultReplyLeg_eq`), whose chain theorem it inherits. -/
theorem storeFaultReplyLeg_preserves_donationChainWellFormed (st : SystemState)
    (c : SeLe4n.ThreadId) (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId)
    (core : Concurrency.CoreId)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep none)
    (hRO : ct.replyObject = some rid)
    (hG : replyWakesInPlace st c ct rid = true)
    (hObjInv : st.objects.invExt) (hChain : donationChainWellFormed st) :
    donationChainWellFormed (storeFaultReplyLeg st c rid) := by
  rw [storeFaultReplyLeg_eq]
  exact storeReplyLeg_preserves_donationChainWellFormed st c ct ep rid IpcMessage.empty core
    (by simp [IpcMessage.empty]) hT hIpc hRO hG hObjInv hChain

end SeLe4n.Kernel
