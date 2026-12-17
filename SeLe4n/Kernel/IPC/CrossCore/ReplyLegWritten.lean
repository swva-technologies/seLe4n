/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyInPlace
import SeLe4n.Kernel.IPC.Operations.ReplyFrameInPlace

/-!
# The reply leg written for every reply-stack shape

`storeReplyLeg` (`EndpointReplyInPlace.lean`) writes the reply leg on a reply
object linked to nothing or heading a stack, where the frame cut is the
identity.  `storeReplyLegCut` writes it on every shape: the caller handed the
message and woken, the answered frame cut off its stack in place
(`cutReplyFrameOutOrSelfInPlace`), and the caller's reply link consumed in place
(`consumeCallerReplyInPlace`).  It is the specification's leg with no
assumption beyond the caller's own reads (`replyOnCore_eq_storeLegCut`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **The reply leg's writes, on any reply-stack shape**: the caller handed the
message and woken on its home core, the answered frame cut off its stack, and
the caller's reply link consumed, each in its slot. -/
@[inline] def storeReplyLegCut (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (msg : IpcMessage) : SystemState :=
  let s1 := st.updateTcb c (callReceiverTcb msg)
  let s2 := enqueueRunnableOnCore s1 (determineTargetCore s1 c) c
  consumeCallerReplyInPlace (cutReplyFrameOutOrSelfInPlace s2 rid) c rid

/-- **The reply leg, written**: on a caller blocked on a reply that holds the
reply object `rid`, the specification's leg is `storeReplyLegCut`, off the
recorded server's reply waiters where there is one, with the caller wake's SGI. -/
theorem replyOnCore_eq_storeLegCut (st : SystemState) (replier c : SeLe4n.ThreadId)
    (server? : Option SeLe4n.ThreadId) (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (core : Concurrency.CoreId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.getTcb? c = some ct)
    (hIpc : ct.ipcState = .blockedOnReply ep server?)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false) :
    endpointReplyOnCore replier c msg core st =
      ((storeReplyLegCut st c rid msg).unlinkReplyWaiterOpt c server?,
       .ok (wakeThread (st.updateTcb c (callReceiverTcb msg)) c core).2) := by
  have hLook : lookupTcb st c = some ct := by
    simp only [lookupTcb, hCRes, Bool.false_eq_true, ↓reduceIte]; exact hT
  have hFC : st.objects.findsKey c.toObjId = true :=
    ObjectStore.findsKey_of_getElem? ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)
  have hSt1 : storeTcbIpcStateAndMessage_fromTcb st c ct .ready (some msg) =
      .ok (st.updateTcb c (callReceiverTcb msg)) := by
    unfold storeTcbIpcStateAndMessage_fromTcb
    rw [storeObject_eq_of_leaves (by simpa only [KernelObject.objectType] using
        storeLeavesIndexAndTypes_of_getTcb? hT),
      SystemState.updateTcb_eq_of_some hT]
    rfl
  rw [endpointReplyOnCore_eq_checked]
  unfold endpointReplyOnCoreChecked
  rw [if_neg hSz]
  simp only [hLook, hIpc, hRO]
  have hState : storeTcbIpcStateAndMessageState st c ct .ready (some msg) =
      st.updateTcb c (callReceiverTcb msg) := by
    have := storeTcbIpcStateAndMessage_fromTcb_eq_state st c ct .ready (some msg)
    rw [hSt1] at this
    exact (Except.ok.inj this).symm
  rw [hState]
  unfold storeReplyLegCut removeCallerReplyFrameState
  simp only [cutReplyFrameOutOrSelfInPlace_eq, consumeCallerReplyInPlace_eq]
  rfl

end SeLe4n.Kernel
