-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.DualQueue.Core
import SeLe4n.Kernel.IPC.DualQueue.SenderMessage

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- WS-F1: Transport lemmas for endpointQueuePopHead
-- ============================================================================

theorem endpointQueuePopHead_scheduler_eq
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st')) :
    st'.scheduler = st.scheduler := (endpointQueuePopHead_ringWrite hStep).scheduler_eq

theorem endpointQueuePopHead_machine_eq
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st')) :
    st'.machine = st.machine := (endpointQueuePopHead_ringWrite hStep).machine_eq

theorem endpointQueuePopHead_endpoint_backward_ne
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hNe : oid ≠ endpointId)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st'))
    (hEp : st'.objects[oid]? = some (.endpoint ep)) :
    st.objects[oid]? = some (.endpoint ep) :=
  (endpointQueuePopHead_ringWrite hStep).endpoint_backward_ne hObjInv hNe hEp

theorem endpointQueuePopHead_endpoint_forward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (headTcb : TCB) (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, headTcb, st'))
    (hEp : st.objects[oid]? = some (.endpoint ep)) :
    ∃ ep', st'.objects[oid]? = some (.endpoint ep') :=
  (endpointQueuePopHead_ringWrite hStep).endpoint_forward hObjInv hEp

theorem endpointQueuePopHead_notification_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (oid : SeLe4n.ObjId) (ntfn : Notification)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st'))
    (hNtfn : st'.objects[oid]? = some (.notification ntfn)) :
    st.objects[oid]? = some (.notification ntfn) :=
  (endpointQueuePopHead_ringWrite hStep).notification_backward hObjInv hNtfn

theorem endpointQueuePopHead_tcb_forward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (oid : SeLe4n.ObjId) (tcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st'))
    (hTcb : st.objects[oid]? = some (.tcb tcb)) :
    ∃ tcb', st'.objects[oid]? = some (.tcb tcb') :=
  (endpointQueuePopHead_ringWrite hStep).tcb_forward hObjInv hTcb

theorem endpointQueuePopHead_tcb_ipcState_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (anyTid : SeLe4n.ThreadId) (tcb' : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st'))
    (hTcb' : st'.objects[anyTid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[anyTid.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState :=
  (endpointQueuePopHead_ringWrite hStep).tcb_field_backward hObjInv TCB.ipcState
    (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) hTcb'

theorem endpointQueuePopHead_preserves_reply
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (_headTcb : TCB) (oid : SeLe4n.ObjId) (r : SeLe4n.Kernel.Reply)
    (hReply : st.objects[oid]? = some (.reply r))
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st')) :
    st'.objects[oid]? = some (.reply r) :=
  (endpointQueuePopHead_ringWrite hStep).reply_forward hObjInv hReply

theorem endpointQueuePopHead_tcb_pendingReceiveReply_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (_headTcb : TCB) (anyTid : SeLe4n.ThreadId) (tcb' : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st'))
    (hTcb' : st'.objects[anyTid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[anyTid.toObjId]? = some (.tcb tcb) ∧
      tcb.pendingReceiveReply = tcb'.pendingReceiveReply :=
  (endpointQueuePopHead_ringWrite hStep).tcb_field_backward hObjInv TCB.pendingReceiveReply
    (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) hTcb'

-- ============================================================================
-- WS-F1: Transport lemmas for endpointQueueEnqueue
-- ============================================================================

theorem endpointQueueEnqueue_scheduler_eq
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    st'.scheduler = st.scheduler := (endpointQueueEnqueue_ringWrite hStep).scheduler_eq

theorem endpointQueueEnqueue_machine_eq
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    st'.machine = st.machine := (endpointQueueEnqueue_ringWrite hStep).machine_eq

theorem endpointQueueEnqueue_endpoint_backward_ne
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (oid : SeLe4n.ObjId) (ep : Endpoint) (hNe : oid ≠ endpointId)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hEp : st'.objects[oid]? = some (.endpoint ep)) :
    st.objects[oid]? = some (.endpoint ep) :=
  (endpointQueueEnqueue_ringWrite hStep).endpoint_backward_ne hObjInv hNe hEp

theorem endpointQueueEnqueue_endpoint_forward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hEp : st.objects[oid]? = some (.endpoint ep)) :
    ∃ ep', st'.objects[oid]? = some (.endpoint ep') :=
  (endpointQueueEnqueue_ringWrite hStep).endpoint_forward hObjInv hEp

theorem endpointQueueEnqueue_notification_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (oid : SeLe4n.ObjId) (ntfn : Notification)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hNtfn : st'.objects[oid]? = some (.notification ntfn)) :
    st.objects[oid]? = some (.notification ntfn) :=
  (endpointQueueEnqueue_ringWrite hStep).notification_backward hObjInv hNtfn

theorem endpointQueueEnqueue_tcb_forward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (oid : SeLe4n.ObjId) (tcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hTcb : st.objects[oid]? = some (.tcb tcb)) :
    ∃ tcb', st'.objects[oid]? = some (.tcb tcb') :=
  (endpointQueueEnqueue_ringWrite hStep).tcb_forward hObjInv hTcb

theorem endpointQueueEnqueue_tcb_ipcState_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (anyTid : SeLe4n.ThreadId) (tcb' : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hTcb' : st'.objects[anyTid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[anyTid.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState :=
  (endpointQueueEnqueue_ringWrite hStep).tcb_field_backward hObjInv TCB.ipcState
    (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) hTcb'

theorem endpointQueueEnqueue_tcb_pendingMessage_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (anyTid : SeLe4n.ThreadId) (tcb' : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hTcb' : st'.objects[anyTid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[anyTid.toObjId]? = some (.tcb tcb) ∧ tcb.pendingMessage = tcb'.pendingMessage :=
  (endpointQueueEnqueue_ringWrite hStep).tcb_field_backward hObjInv TCB.pendingMessage
    (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) hTcb'

/-- The enqueue writes the endpoint and ring links, never the stash. -/
theorem endpointQueueEnqueue_tcb_pendingReceiveReply_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (anyTid : SeLe4n.ThreadId) (tcb' : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hTcb' : st'.objects[anyTid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[anyTid.toObjId]? = some (.tcb tcb) ∧
      tcb.pendingReceiveReply = tcb'.pendingReceiveReply :=
  (endpointQueueEnqueue_ringWrite hStep).tcb_field_backward hObjInv TCB.pendingReceiveReply
    (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) hTcb'

theorem endpointQueueEnqueue_preserves_reply
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (oid : SeLe4n.ObjId) (r : SeLe4n.Kernel.Reply)
    (hReply : st.objects[oid]? = some (.reply r))
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st') :
    st'.objects[oid]? = some (.reply r) :=
  (endpointQueueEnqueue_ringWrite hStep).reply_forward hObjInv hReply

-- ============================================================================
-- WS-F1: Transport lemmas for endpointQueueRemoveDual
-- ============================================================================

theorem endpointQueueRemoveDual_scheduler_eq
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st')) :
    st'.scheduler = st.scheduler := (endpointQueueRemoveDual_ringWrite hStep).scheduler_eq

/-- A view of the state that an endpoint store and a ring link rewrite both
keep is kept by the removal. -/
theorem endpointQueueRemoveDual_frame {α : Type} (f : SystemState → α)
    (hStoreF : ∀ (s s' : SystemState) (oid : SeLe4n.ObjId) (obj : KernelObject),
      storeObject oid obj s = .ok ((), s') → f s' = f s)
    (hLinksF : ∀ (s : SystemState) (o : ObjectStore),
      WaitRing.LinkRewrite s.objects o → f { s with objects := o } = f s)
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st')) :
    f st' = f st := by
  unfold endpointQueueRemoveDual endpointQueueRemove at hStep
  revert hStep
  cases hO : st.getObject? endpointId with
  | none => intro h; cases h
  | some o =>
    cases o with
    | endpoint ep =>
      simp only []
      cases lookupTcb st tid with
      | none => intro h; cases h
      | some tcb =>
        simp only []
        split
        · intro h; cases h
        cases hS : storeObject endpointId _ st with
        | error e => intro h; cases h
        | ok p =>
          obtain ⟨⟨⟩, st1⟩ := p
          intro h; cases h
          exact (hLinksF st1 _ (WaitRing.LinkRewrite.removeLinks _ _ _)).trans
            (hStoreF _ _ _ _ hS)
    | _ => intro h; cases h

theorem endpointQueueRemoveDual_machine_eq
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st')) :
    st'.machine = st.machine := (endpointQueueRemoveDual_ringWrite hStep).machine_eq

/-- WS-F1: Forward TCB transport for endpointQueueRemoveDual. -/
theorem endpointQueueRemoveDual_tcb_forward
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isSendQ : Bool) (tid : SeLe4n.ThreadId) (oid : SeLe4n.ObjId) (tcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemoveDual endpointId isSendQ tid st = .ok ((), st'))
    (hTcb : st.objects[oid]? = some (.tcb tcb)) :
    ∃ tcb', st'.objects[oid]? = some (.tcb tcb') :=
  (endpointQueueRemoveDual_ringWrite hStep).tcb_forward hObjInv hTcb

theorem endpointQueueRemoveDual_endpoint_backward_ne
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hNe : oid ≠ endpointId)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st'))
    (hEp : st'.objects[oid]? = some (.endpoint ep)) :
    st.objects[oid]? = some (.endpoint ep) :=
  (endpointQueueRemoveDual_ringWrite hStep).endpoint_backward_ne hObjInv hNe hEp

theorem endpointQueueRemoveDual_notification_backward
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (oid : SeLe4n.ObjId) (ntfn : Notification)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st'))
    (hNtfn : st'.objects[oid]? = some (.notification ntfn)) :
    st.objects[oid]? = some (.notification ntfn) :=
  (endpointQueueRemoveDual_ringWrite hStep).notification_backward hObjInv hNtfn

theorem endpointQueueRemoveDual_tcb_ipcState_backward
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (anyTid : SeLe4n.ThreadId) (tcb' : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st'))
    (hTcb' : st'.objects[anyTid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[anyTid.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState :=
  (endpointQueueRemoveDual_ringWrite hStep).tcb_field_backward hObjInv TCB.ipcState
    (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) hTcb'

theorem endpointQueueRemoveDual_tcb_cpuAffinity_backward
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (anyTid : SeLe4n.ThreadId) (tcb' : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st'))
    (hTcb' : st'.objects[anyTid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[anyTid.toObjId]? = some (.tcb tcb) ∧ tcb.cpuAffinity = tcb'.cpuAffinity :=
  (endpointQueueRemoveDual_ringWrite hStep).tcb_field_backward hObjInv TCB.cpuAffinity
    (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) hTcb'

/-- WS-F1/WS-E4/M-01: Send to endpoint using intrusive dual-queue semantics
with IPC message transfer.

Sender checks the intrusive receive queue first. If a receiver is waiting,
rendezvous: deliver the sender's message to the receiver's TCB and unblock the
receiver. Otherwise, enqueue the sender in the intrusive sendQ, record what its
capability contributed, and block.

**WS-ZA ZA4.7: the send is handed only what its capability contributes**
(`SendPayload`: the badge and the grant right, or a fault), as seL4's `sendIPC`
is.  The words stay in the sender's saved registers and IPC buffer, and both
arms read them there: the arm that meets a waiting receiver delivers
`sendPayloadMessage` of the sender's frame now, and the arm that blocks leaves
them for the receive that takes it (`blockedSenderMessage`), which reads the
same frame under the recorded badge and grant
(`sendPayloadMessage_frame_eq_blockedSenderMessage`).  So the two arrival
orders deliver one message, and no caller can hand the send words its frame
does not hold.  The payload bound holds by construction
(`sendPayloadMessage_bounded`): a body is cut to its declared length, at most
`maxMessageRegisters` (seL4's `seL4_MsgMaxLength`). -/
noncomputable def endpointSendDual (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload) : Kernel Unit :=
  fun st =>
    match st.getObject? endpointId with
    | some (.endpoint ep) =>
        match ep.recvHead with
        | some _ =>
            -- **The sender has to exist even when nothing looks it up**
            -- (PR #873 round 17).  On this arm the message once went straight
            -- from the argument into the receiver's TCB, so `sender` was never
            -- resolved: a caller naming a nonexistent thread, or a non-TCB
            -- object, delivered anyway and the receiver held a message
            -- attributed to it.  Only the parking arm below failed, and only
            -- because it happens to store into the sender's own TCB.
            --
            -- The frozen mirror resolved the sender on both arms, so the two
            -- disagreed on a concrete rendezvous input.  The frozen behaviour is
            -- the correct one -- a delivery attributed to a thread that does not
            -- exist is not one anybody can reason about -- so the live path is
            -- what changes.
            match st.getTcb? sender with
            | none => .error .objectNotFound
            | some _ =>
            -- WS-L1/L1-A: PopHead now returns (ThreadId × TCB × SystemState)
            -- Note: _tcb has stale queue links (WS-L1/L1-A); use st' for current state
            match endpointQueuePopHead endpointId true st with
            | .error e => .error e
            | .ok (receiver, _tcb, st') =>
                -- WS-F1: Transfer message to receiver and unblock.
                -- IPC de-threading D3 (Finding F-1): a plain `Send` completing a
                -- server-first `Recv` clears the receiver's `pendingReceiveReply` stash
                -- (no `Call` arrived, so the stashed reply object is moot).
                -- WS-ZA ZA4.7: the words are read from the sender's frame, where
                -- the receive that takes a blocked sender reads them.
                match storeTcbReceiveComplete st' receiver
                    (some (sendPayloadMessage st sender payload)) with
                | .error e => .error e
                | .ok st'' => .ok ((), ensureRunnable st'' receiver)
        | none =>
            match endpointQueueEnqueue endpointId false sender st with
            | .error e => .error e
            | .ok st' =>
                -- WS-ZA ZA4.7: the sender blocks holding its message where seL4
                -- keeps it -- its words in its registers and IPC buffer, its
                -- capability's badge and grant right in its TCB -- for the
                -- receive that takes it (`blockedSenderMessage`).
                match storeTcbIpcStateAndMessage st' sender (.blockedOnSend endpointId) none with
                | .error e => .error e
                | .ok st'' =>
                    .ok ((), recordSendCap (removeRunnable st'' sender) sender payload.badge
                      payload.grant payload.grantReply)
    | some _ => .error (.invalidCapability 0)
    | none => .error .objectNotFound

/-- WS-SM SM6 (PR #873 round 8): **the sender a receive will dequeue, or `none`
if it will block.**

Read from the endpoint's send queue at the *pre*-state, which is exactly what
`endpointReceiveDual` and `endpointReceiveDualOnCore` branch on — so this is the
receive's rendezvous classification, not an approximation of it.

**Why it has to be a function.**  `endpointSendDualWithCaps` has always had this
gate on its own side (`hasReceiver`, read from `receiveQ.head` before the send)
and the receive side never did, because the receive-side unwrap had no live
caller to expose it.  Once PR #873 wired `.receive` and `.replyRecv` through the
WithCaps receive, the missing gate became a capability-duplication defect: the
blocking branch returns the *receiver's own* id and leaves `pendingMessage`
untouched, so a receiver still holding a previously delivered caps-bearing
message had those capabilities unwrapped **again** — an extra copy of authority
installed by a receive that dequeued nothing.

The live arms already re-derived this same read three times inline (each one's
`wokenSender?`), which is the shape that lets four copies drift apart; naming it
once is the `signalDelivery` remedy applied to the receive. -/
@[inline] def receiveRendezvousSender? (st : SystemState) (endpointId : SeLe4n.ObjId) :
    Option SeLe4n.ThreadId :=
  (st.getEndpoint? endpointId).bind (·.sendHead)

/-- **WS-OD OD3.11, WS-WQ**: the TCBs an endpoint rendezvous-or-block writes
besides its two principals -- the ring neighbours the operation relinks.

Every `.send` / `.call` / `.receive` / `.replyRecv` either **pops** the first
waiter of one side or **parks** the caller on the other, decided by whether
that first side has a waiter:

* the pop (`endpointQueuePopHead`) closes the ring over the popped thread, so
  it writes the four neighbours that thread's links name
  (`TCB.ringNeighbours`);
* the park (`endpointQueueEnqueue`) splices the caller in by priority, so it
  writes the neighbours `ringJoinNeighbours` names.

One definition, and the arm question -- pop or block -- is answered by the
*same* resolver the arm's receiver/sender member already comes from
(`popped?`), so the footprint and the transition cannot disagree about which
branch this call takes. -/
def endpointQueueStructureNeighbours
    (st : SystemState) (popped? : Option SeLe4n.ThreadId)
    (joining : RingNeighbours) : RingNeighbours :=
  match popped? with
  | some h =>
      match st.getTcb? h with
      | some t => t.ringNeighbours
      | none => {}
  | none => joining

/-- **WS-OD OD3.11**: on the rendezvous branch the neighbours are the popped
thread's ring links. -/
@[simp] theorem endpointQueueStructureNeighbours_rendezvous (st : SystemState)
    (h : SeLe4n.ThreadId) (tcb : TCB) (joining : RingNeighbours)
    (hTcb : st.getTcb? h = some tcb) :
    endpointQueueStructureNeighbours st (some h) joining = tcb.ringNeighbours := by
  unfold endpointQueueStructureNeighbours
  simp only [hTcb]

/-- **WS-OD OD3.11**: on the blocking branch they are the ones the caller's
join relinks. -/
@[simp] theorem endpointQueueStructureNeighbours_block (st : SystemState)
    (joining : RingNeighbours) :
    endpointQueueStructureNeighbours st none joining = joining := rfl

/-- WS-WQ: the ring neighbours `waiter` relinks when it parks on endpoint
`endpointId`, read before the park. -/
def endpointJoinNeighbours (st : SystemState) (endpointId : SeLe4n.ObjId)
    (waiter : SeLe4n.ThreadId) : RingNeighbours :=
  match st.getEndpoint? endpointId with
  | some ep => ringJoinNeighbours st.objects ep.waitHeadCode waiter
  | none => {}

/-- **WS-OD OD3.11**: the `.receive` / `.replyRecv` instance -- those arms pop
the **send** side and park the receiver on the **receive** side.  Derived from
`receiveRendezvousSender?`, the resolver the arm's sender member and its
donation member already come from, so all three agree about the branch. -/
def receiveSideQueueStructureNeighbours (st : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) : RingNeighbours :=
  endpointQueueStructureNeighbours st (receiveRendezvousSender? st endpointId)
    (endpointJoinNeighbours st endpointId receiver)

/-- WS-ZA ZA4.7: **the capabilities a receive will try to transfer** -- the
request of the sender it dequeues (`blockedSenderCapRequest`), read from the
pre-state, or `none` when it dequeues nothing or the sender asks for nothing.
The WithCaps receives resolve and install exactly this (`receiveTransferCaps`),
and `receiveInstallsCaps` is its `isSome`. -/
@[inline] def receiveCapRequest (st : SystemState) (endpointId : SeLe4n.ObjId) :
    Option (Capability × Array SeLe4n.CPtr) :=
  match receiveRendezvousSender? st endpointId with
  | none => none
  | some sender =>
    match st.getTcb? sender with
    | none => none
    | some tcb => blockedSenderCapRequest st sender tcb

/-- WS-ZA ZA4.7: **the capabilities a send or call will transfer** -- the
request its frame makes under its capability's grant right
(`sendPayloadCapRequest`), read from the pre-state, or `none` when no receiver
waits (the send blocks, and the receive that takes it resolves the request
then) or the sender asks for nothing.  The WithCaps sends resolve and install
exactly this (`receiveTransferCaps`), only on the arm that delivers. -/
def sendCapRequest (st : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload) :
    Option (Capability × Array SeLe4n.CPtr) :=
  match (st.getEndpoint? endpointId).bind (·.recvHead) with
  | none => none
  | some _ =>
    match st.getTcb? sender with
    | none => none
    | some tcb => sendPayloadCapRequest st sender tcb payload

/-- WS-ZA ZA4.7: a send that blocks transfers nothing. -/
theorem sendCapRequest_of_no_receiver (st : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (h : (st.getEndpoint? endpointId).bind (·.recvHead) = none) :
    sendCapRequest st endpointId sender payload = none := by
  simp [sendCapRequest, h]

/-- WS-ZA ZA4.7: a fault transfers nothing. -/
@[simp] theorem sendCapRequest_fault (st : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (f : Fault) (ctx : FaultContext) (b : Option SeLe4n.Badge) (l : Bool) :
    sendCapRequest st endpointId sender (.fault f ctx b l) = none := by
  unfold sendCapRequest
  split
  · rfl
  · split <;> rfl

/-- WS-ZA ZA4.7: with no sender queued there is no capability request -- the
fact the resolved footprints use to drop the sender's CSpace-root member on a
blocking receive. -/
theorem receiveCapRequest_of_no_queued_sender (st : SystemState)
    (endpointId : SeLe4n.ObjId) (hS : receiveRendezvousSender? st endpointId = none) :
    receiveCapRequest st endpointId = none := by
  unfold receiveCapRequest
  rw [hS]

/-- WS-SM SM6 (PR #873 round 8): **may this receive install capabilities?**

The condition the WithCaps receive branches on, read from the same pre-state: a
sender is there to dequeue and asks to transfer capabilities
(`receiveCapRequest`).  Exists so the *declared lock footprint* can be resolved
from the same fact the transition uses -- `lockSet_endpointReceive` /
`lockSet_replyRecv` hold the receiver's own CSpace root in **write** mode, and
the state-level lock, whenever this is `true`, because only then can
`ipcTransferSingleCap` write them. -/
def receiveInstallsCaps (st : SystemState) (endpointId : SeLe4n.ObjId) : Bool :=
  (receiveCapRequest st endpointId).isSome

/-- WS-F1/WS-E4/M-01: Receive from endpoint using intrusive dual-queue semantics
with IPC message transfer.

Checks intrusive sendQ first. If a sender is waiting, dequeue it, extract
the pending message from the sender's TCB, deliver it into the receiver's
TCB (pendingMessage), clear the sender's pending message, and unblock sender.
Otherwise, enqueue receiver in intrusive receiveQ and block.

WS-H1/C-01: When the dequeued sender is in `blockedOnCall` state, the sender
transitions to `blockedOnReply` (not `.ready`), preserving the Call contract.
The receiver's ThreadId is recorded as the `replyTarget` so only the authorized
server can reply. Plain `blockedOnSend` senders transition to `.ready` as before.

Returns the sender's ThreadId. The transferred message is available in the
receiver's TCB.pendingMessage after the operation (matching seL4's model
where the message lands in the receiver's IPC buffer).

WS-SM SM6.D (#7.1 fold): reply-linking is now **atomic** with the blocking
transition (faithful seL4-MCS), so `blockedOnReply ⇒ replyObject` holds at the
*transition* boundary rather than only after a separate dispatch step.  The
required `replyId : Option ReplyId` is the server-supplied reply object for the
receive:
* **Call rendezvous** (a `blockedOnCall` sender is dequeued → `.blockedOnReply`):
  the dequeued caller is linked to `replyId` (`linkCallerReply`) in the same
  transition; a Call rendezvous carrying **no** reply object fails closed
  (`.replyCapInvalid`, post-state discarded) — seL4-MCS cannot answer a Call
  without a reply object.
* **Send rendezvous** (a one-way `Send` sender): links nothing (unchanged).
* **No-sender block** (receiver → `.blockedOnReceive`): `replyId` is stashed on
  the now-blocked receiver (`pendingReceiveReply`) as the server-first reply
  object a later `Call` rendezvous links to; `none` clears any stale stash. -/
noncomputable def endpointReceiveDual (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    : Kernel SeLe4n.ThreadId :=
  fun st =>
    match st.getObject? endpointId with
    | some (.endpoint ep) =>
        match ep.sendHead with
        | some _ =>
            -- WS-L1/L1-A: PopHead returns pre-dequeue TCB; read fields directly
            -- Note: senderTcb has stale queue links (WS-L1/L1-A); use st' for current state
            match endpointQueuePopHead endpointId false st with
            | .error e => .error e
            | .ok (sender, senderTcb, st') =>
                -- WS-ZA ZA4.7: the sender's message is read where it blocked holding
                -- it -- its saved registers and IPC buffer, its badge and grant right
                -- in its TCB (`blockedSenderMessage`).  The returned TCB is the
                -- pre-pop one; the pop changes only queue links, none of which the
                -- read uses.
                let (senderMsg, senderWasCall) :=
                  (some (blockedSenderMessage st' sender senderTcb), match senderTcb.ipcState with
                    | .blockedOnCall _ => true
                    | _ => false)
                -- AK1-D (I-M02 / MEDIUM): Atomic receiver (ipcState,
                -- pendingMessage) update. The `blockedThreadsPendingMessageConsistent`
                -- invariant requires any `.blockedOnReceive` /
                -- `.blockedOnNotification` thread to have `pendingMessage =
                -- none`. If the receiver entered this rendezvous path in a
                -- stale `.blockedOnReceive` state (a defensively-handled case
                -- that the kernel's `currentThreadIpcReady` invariant
                -- structurally excludes, but which we no longer need to
                -- rely on), writing `senderMsg` into `pendingMessage` while
                -- leaving the stale ipcState would violate the invariant.
                -- `storeTcbIpcStateAndMessage _ .ready senderMsg` atomically
                -- sets both fields, yielding a post-state where the receiver
                -- is `.ready` (ipcState is unconstrained by
                -- `blockedThreadsPendingMessageConsistent`). Fail-closed by
                -- construction.
                -- seL4 `receiveIPC`: a dequeued caller is linked to the reply only
                -- when its cap grants (`canGrant || canGrantReply`) and the receive
                -- supplied a reply object; otherwise it is left Inactive, unwoken.
                if senderWasCall then
                  if (senderTcb.ipcCanGrant || senderTcb.ipcCanGrantReply) && replyId.isSome then
                    -- Call path: sender transitions to blockedOnReply, NOT ready
                    match storeTcbIpcStateAndMessage st' sender
                        (.blockedOnReply endpointId) none with
                    | .error e => .error e
                    | .ok st'' =>
                        -- WS-SM SM6.D (#7.1 fold): link the dequeued caller (now
                        -- `.blockedOnReply`) to the server-supplied reply object in the
                        -- same transition.  The guard above makes `replyId` present.
                        match replyId with
                        | none => .error .replyCapInvalid
                        | some rid =>
                            match SystemState.linkCallerReply sender rid st'' with
                            | .error e => .error e
                            | .ok ((), stLinked) =>
                                -- AK1-D: Atomic (ipcState := .ready, pendingMessage := senderMsg).
                                match storeTcbIpcStateAndMessage stLinked receiver .ready senderMsg with
                                | .ok st''' => .ok (sender, st''')
                                | .error e => .error e
                  else
                    match storeTcbIpcStateAndMessage st' sender .ready none with
                    | .error e => .error e
                    | .ok st'' =>
                        match storeTcbIpcStateAndMessage
                            (st''.updateTcb sender (TCB.inactiveAfterCall true))
                            receiver .ready senderMsg with
                        | .ok st4 => .ok (sender, st4)
                        | .error e => .error e
                else
                  -- Send path: sender transitions to ready as before
                  match storeTcbIpcStateAndMessage st' sender .ready none with
                  | .error e => .error e
                  | .ok st'' =>
                      let st''' := ensureRunnable st'' sender
                      -- AK1-D: Atomic (ipcState := .ready, pendingMessage := senderMsg).
                      match storeTcbIpcStateAndMessage st''' receiver .ready senderMsg with
                      | .ok st4 => .ok (sender, st4)
                      | .error e => .error e
        | none =>
            -- AI4-A (M-01): Clean up stale donated SchedContext from a
            -- prior unanswered call before blocking on receive.
            -- AK1-A (I-H01): Use `cleanupPreReceiveDonationChecked` so that
            -- a `returnDonatedSchedContext` failure propagates as a kernel
            -- error rather than being silently absorbed. Under
            -- `ipcInvariantFull` the `.error` branch is unreachable — see
            -- `cleanupPreReceiveDonationChecked_never_errors_under_ipcInvariantFull`.
            -- AK1-D (I-M02): After cleanup, also update receiver's ipcState
            -- is handled below via `storeTcbIpcState` (no-sender branch).
            match cleanupPreReceiveDonationChecked st receiver with
            | .error e => .error e
            | .ok stClean =>
              match endpointQueueEnqueue endpointId true receiver stClean with
              | .error e => .error e
              | .ok st' =>
                  -- PR #873 round 11: clear `pendingMessage` **atomically** with the
                  -- block.  A receiver that already collected a message stays
                  -- `.ready` holding it, and blocking without the clear carried that
                  -- stale message into `.blockedOnReceive` -- violating
                  -- `blockedThreadsPendingMessageConsistent`, whose whole point is that
                  -- a wake path may overwrite `pendingMessage` without losing data, and
                  -- leaving the body of a consumed message readable on a parked thread.
                  -- It also made the receive's preservation theorem depend on an
                  -- `hReceiverMsg` hypothesis nothing established.  Same AK1-D atomic
                  -- store the rendezvous branch uses.
                  match storeTcbIpcStateAndMessage st' receiver (.blockedOnReceive endpointId) none with
                  | .error e => .error e
                  | .ok st'' =>
                      -- WS-SM SM6.D (#7.1 fold): server-first stash — record the
                      -- server-supplied reply object on the now-`.blockedOnReceive`
                      -- receiver so a later `Call` rendezvous links to it.  `none`
                      -- (a plain receive) clears any stale stash from a prior
                      -- server-first receive that woke via `Send`/was cancelled.
                      match st''.getTcb? receiver with
                      | none => .ok (receiver, removeRunnable st'' receiver)
                      | some rTcb =>
                          -- WS-SM SM6.D (PR #827 review #6): reject an invalid stashed reply
                          -- id *before* the store — `some rid` must name a present, free,
                          -- not-already-stashed Reply (mirrors the API-side `resolveRecvReplyId`
                          -- check; `none` clears the stash and is always valid).  Without this
                          -- a below-API caller could strand the now-`.blockedOnReceive` receiver
                          -- on a stash that violates `pendingReceiveReplyWellFormed`, which a
                          -- later `Call` rendezvous then fails closed on.
                          -- PR #827 review #7: validate against the *input* state `st`, not the
                          -- post-block `st''`.  After the `storeTcbIpcState` above marks the
                          -- receiver `.blockedOnReceive`, the receiver's own (possibly stale)
                          -- `pendingReceiveReply` would read as an active reservation in
                          -- `replyIsStashed`, falsely rejecting a receiver that legitimately
                          -- re-stashes its *own* reply object (same `rid`).  `cleanup`/`enqueue`
                          -- touch neither the Reply at `rid` nor any other thread's block-state,
                          -- so `replyStashValid st` equals the post-block check except for that
                          -- self-reservation artefact (the receiver is not `.blockedOnReceive`
                          -- in the input).
                          if st.replyStashValid replyId then
                            -- The reply records its stasher first (`receiveIPC`'s
                            -- `reply->replyTCB = thread`), then the receiver stashes it.
                            match storeObject receiver.toObjId
                                (.tcb { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId })
                                (st''.recordReplyStasher (SeLe4n.ReplyId.linkCode replyId) receiver) with
                            | .error e => .error e
                            | .ok ((), stStashed) =>
                                .ok (receiver, removeRunnable stStashed receiver)
                          else .error .replyCapInvalid
    | some _ => .error (.invalidCapability 0)
    | none => .error .objectNotFound

-- ============================================================================
-- WS-E4/M-12: Reply operations for bidirectional IPC
-- ============================================================================

/-- WS-F1/WS-E4/M-12: Call operation — send then block for reply, with message transfer.

If a receiver is queued: handshake with receiver (deliver the caller's message, read from
its frame as `endpointSendDual` reads it), then block caller for reply.
WS-H1/M-02: The caller's `blockedOnReply` records the receiver's ThreadId as `replyTarget`.
The block for reply happens only when the call links the receiver's stashed reply
object (seL4 `sendIPC`, `do_call`, `reply != NULL && (canGrant || canGrantReply)`,
`callRendezvousLinks`); a call that links none delivers its message as a send's,
drops the receiver's stash and leaves the caller `Inactive` with no reply.
If no receiver queued: enqueue caller as sender; its words stay in its frame.
WS-H1/C-01: The caller is enqueued with `blockedOnCall` (not `blockedOnSend`) so that
when a receiver later dequeues, the caller transitions to `blockedOnReply` instead of `.ready`.

**S4-M: Timeout semantics.** seL4's `Call` operation provides no caller-side
timeout mechanism. Once a caller enters `blockedOnCall` (or subsequently
`blockedOnReply`), it remains blocked indefinitely until a server thread
executes `Reply` or `ReplyRecv` targeting this caller. This matches seL4's
design: timeout monitoring and recovery are the responsibility of the
scheduler and fault handler, not the IPC subsystem.

A misbehaving or crashed server can cause the caller to block forever. In
production seL4 deployments, this is mitigated by:
1. A watchdog/monitor thread that tracks call durations and faults
   unresponsive servers.
2. The fault handler endpoint (the capability in `TCB.faultHandlerSlot`) which receives fault
   messages when threads are destroyed while blocked.
3. Domain scheduling, which bounds the time any domain (and its threads)
   can run before preemption.

The abstract model faithfully captures this: there is no timeout parameter
to `endpointCall` and no automatic unblocking mechanism. -/
noncomputable def endpointCall (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload) : Kernel Unit :=
  fun st =>
    -- WS-H12d/A-09: Enforce message payload bounds at send boundary
    match st.getObject? endpointId with
    | some (.endpoint ep) =>
        match ep.recvHead with
        | some r =>
          -- seL4 `sendIPC` (`do_call`): the call is linked to the receiver's reply
          -- object only when the receiver stashed one and the capability grants
          -- (`canGrant || canGrantReply`); otherwise the message is delivered as a
          -- send's and the caller is left `Inactive`, off the run queue, with no
          -- reply (`callRendezvousLinks`, as the per-core call decides it).
          if callRendezvousLinks st r payload then
            -- WS-L1/L1-A: PopHead now returns (ThreadId × TCB × SystemState)
            -- Note: _tcb has stale queue links (WS-L1/L1-A); use st' for current state
            match endpointQueuePopHead endpointId true st with
            | .error e => .error e
            | .ok (receiver, _tcb, st') =>
                -- WS-F1: Transfer message to receiver and unblock
                -- WS-ZA ZA4.7: the words are read from the caller's frame, where
                -- the receive that takes a blocked caller reads them.
                match storeTcbIpcStateAndMessage st' receiver .ready
                    (some (sendPayloadMessage st caller payload)) with
                | .error e => .error e
                | .ok st'' =>
                    let st''' := ensureRunnable st'' receiver
                    -- WS-H1/M-02: Caller blocks waiting for reply; record receiver as replyTarget
                    -- AK1-C (I-M01 / MEDIUM): Atomically clear caller's
                    -- `pendingMessage` when transitioning to `.blockedOnReply`.
                    -- Without this, a caller entering `endpointCall` with a
                    -- stale `pendingMessage := some _` (e.g., from a prior
                    -- unanswered operation) would retain it through the
                    -- blocking transition, violating fail-closed semantics.
                    -- Uses `storeTcbIpcStateAndMessage _ _ none` to set both
                    -- `ipcState` and `pendingMessage` in a single store.
                    match storeTcbIpcStateAndMessage st''' caller
                        (.blockedOnReply endpointId) none with
                    | .error e => .error e
                    | .ok st4 =>
                        -- WS-SM SM6.D (#7.3 fold): link the caller to the Reply object
                        -- the woken server stashed on its server-first `Recv` and clear
                        -- the stash, atomically (formerly the separate
                        -- `linkServerFirstCaller` dispatch step).  Fails closed when the
                        -- server provided no reply object.
                        match SystemState.linkServerStashedReply caller receiver st4 with
                        | .error e => .error e
                        | .ok ((), st5) =>
                            .ok ((), removeRunnable st5 caller)
          else
            match endpointQueuePopHead endpointId true st with
            | .error e => .error e
            | .ok (receiver, _tcb, st') =>
                -- `storeTcbReceiveComplete` drops whatever the receiver stashed
                -- (seL4 `reply_unlink`), as the per-core call's no-link arm does;
                -- the caller keeps `.ready` in IPC, queued nowhere: `Inactive`.
                match storeTcbReceiveComplete st' receiver
                    (some (sendPayloadMessage st caller payload)) with
                | .error e => .error e
                | .ok st'' =>
                    -- The caller's TCB is asked for where the linking arm stores
                    -- it: a missing caller refuses here as it does there.
                    match lookupTcb st caller with
                    | none => .error .objectNotFound
                    | some _ =>
                    .ok ((), (removeRunnable (ensureRunnable st'' receiver) caller).updateTcb caller
                      (TCB.inactiveAfterCall payload.rewindsCaller))
        | none =>
            match endpointQueueEnqueue endpointId false caller st with
            | .error e => .error e
            | .ok st' =>
                -- WS-H1/C-01: mark as blockedOnCall (not blockedOnSend), holding its
                -- message as a blocked sender does (WS-ZA ZA4.7)
                match storeTcbIpcStateAndMessage st' caller (.blockedOnCall endpointId) none with
                | .error e => .error e
                | .ok st'' =>
                    .ok ((), recordSendCap (removeRunnable st'' caller) caller payload.badge
                      payload.grant payload.grantReply)
    | some _ => .error (.invalidCapability 0)
    | none => .error .objectNotFound

/-- WS-F1/WS-E4/M-12: Reply to a thread blocked on reply, with message transfer.

Unblocks the target thread by setting its IPC state to ready, delivers the reply
`msg` into the target's TCB, and adds it to the runnable queue.
Fails if the target is not in blockedOnReply state.
WS-H1/M-02: Validates the `replier` matches the `replyTarget` recorded in the
target's `blockedOnReply` state. If `replyTarget` is `some serverId` and
`replier ≠ serverId`, the operation fails with `replyCapInvalid`, preventing
confused-deputy attacks where unauthorized threads reply to blocked callers.

WS-SM SM6.D (PR #827 review #3 fold): a delivered reply now **consumes** the
answered caller↔Reply link atomically — after the `.ready` store the transition
takes the answered frame off its reply stack and then clears `reply.caller` and
the target's `replyObject` (`removeCallerReplyFrame`, WS-RM `v0.35.6`),
keyed on the caller's own forward link (`tcb.replyObject`; a no-op when
unlinked).  A *direct* below-API reply therefore establishes
`replyCallerLinkageReciprocal` internally and the Reply object is single-use
end-to-end; the former separate dispatch-layer consume is gone.
`removeCallerReplyFrame` is total (`removeCallerReplyFrame_isOk`) — both its
legs are — so the folded transition's error surface is exactly the delivery
leg's. -/
noncomputable def endpointReply (_replier : SeLe4n.ThreadId) (target : SeLe4n.ThreadId)
    (msg : IpcMessage) : Kernel Unit :=
  fun st =>
    -- WS-H12d/A-09: Enforce message payload bounds at send boundary
    if msg.registers.size > maxMessageRegisters then .error .ipcMessageTooLarge
    else
    match lookupTcb st target with
    | none => .error .objectNotFound
    | some tcb =>
        match tcb.ipcState with
        | .blockedOnReply _ =>
            -- The reply capability is the authority, as in seL4-MCS, whose
            -- `doReplyTransfer` reads only the reply's `replyTCB`.
            -- WS-L1/L1-B: Use _fromTcb to avoid redundant lookupTcb on same state
            match storeTcbIpcStateAndMessage_fromTcb st target tcb .ready (some msg) with
            | .error e => .error e
            | .ok st' =>
                -- WS-SM SM6.D (PR #827 #3 fold): tear down the answered
                -- caller↔Reply link atomically with the delivery
                -- (single-use, seL4-MCS).  The caller was woken `.ready`
                -- above, so clearing its `replyObject` preserves the
                -- `blockedOnReply ⇒ replyObject` clause.
                -- **WS-RM (`v0.35.6`)**: and the answered frame comes off its
                -- reply stack first (`removeCallerReplyFrame`, seL4's
                -- `reply_remove`) — the same step the cross-core spine runs,
                -- and the identity wherever the answered frame is a head.
                match tcb.replyObject with
                | some rid => removeCallerReplyFrame target rid (ensureRunnable st' target)
                | none => .ok ((), ensureRunnable st' target)
        | _ => .error .replyCapInvalid

/-- WS-H12a: endpointReplyRecv now uses endpointReceiveDual instead of legacy
endpointAwaitReceive. After completing the reply, the receiver enters the
dual-queue receive path: if a sender is already waiting, an immediate
rendezvous occurs; otherwise the receiver enqueues on receiveQ.

WS-SM SM6.D (PR #827 review #3 fold): the reply leg consumes the answered
caller↔Reply link atomically (see `endpointReply`), so the prior Reply object is
freed *before* the receive leg runs — a server-supplied `replyId` naming the
same object re-links it to the next caller (one-object reuse). -/
noncomputable def endpointReplyRecv
    (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId)
    (replyTarget : SeLe4n.ThreadId)
    (msg : IpcMessage)
    -- WS-SM SM6.D (#7.1 fold): the reply object the server supplies for the
    -- *next* caller on the receive leg (seL4-MCS `ReplyRecv` provides a fresh
    -- reply object); threaded into the folded `endpointReceiveDual` so a Call
    -- rendezvous on the receive leg links atomically.  `none` = no reply object.
    (replyId : Option SeLe4n.ReplyId) : Kernel Unit :=
  fun st =>
    -- WS-H12d/A-09: Enforce message payload bounds at send boundary
    if msg.registers.size > maxMessageRegisters then .error .ipcMessageTooLarge
    else
    match lookupTcb st replyTarget with
    | none => .error .objectNotFound
    | some tcb =>
        match tcb.ipcState with
        | .blockedOnReply _ =>
            -- The reply capability is the authority, as in seL4-MCS.
            -- WS-L1/L1-B: Use _fromTcb to avoid redundant lookupTcb on same state
            match storeTcbIpcStateAndMessage_fromTcb st replyTarget tcb .ready (some msg) with
            | .error e => .error e
            | .ok st' =>
                let st'' := ensureRunnable st' replyTarget
                -- WS-SM SM6.D (PR #827 #3 fold): the reply leg tears down the
                -- answered caller↔Reply link atomically (single-use), keyed on
                -- the caller's own `replyObject` (no-op when unlinked) —
                -- freeing the prior Reply *before* the receive leg so a
                -- server-supplied `replyId` naming the same object passes the
                -- stash/link admission (faithful seL4-MCS one-object reuse).
                -- **WS-RM (`v0.35.6`)**: and the frame comes off its stack
                -- first, which is also what makes the freed Reply linkable
                -- again — `Reply.isFree` reads both links, so a frame still
                -- named from above could not be reused even once consumed.
                match (match tcb.replyObject with
                    | some rid => removeCallerReplyFrame replyTarget rid st''
                    | none => .ok ((), st'')) with
                | .error e => .error e
                | .ok ((), st3) =>
                    -- WS-H12a: Full dual-queue receive path after reply
                    -- WS-SM SM6.D (#7.1 fold): the receive leg threads the
                    -- server-supplied reply object for the next caller.
                    match endpointReceiveDual endpointId receiver replyId st3 with
                    | .error e => .error e
                    | .ok (_, st4) => .ok ((), st4)
        | _ => .error .replyCapInvalid

-- ============================================================================
-- AJ1-B (M-04): blockedOnReply replyTarget unreachability documentation
-- ============================================================================

-- AJ1-B (M-04): `blockedOnReplyHasTarget` predicate is now defined in
-- `IPC/Invariant/Defs.lean` and integrated as the 16th conjunct of
-- `ipcInvariantFull`. See Defs.lean for the formal definition.
--
-- The invariant holds because ALL production paths that create `blockedOnReply`
-- set an explicit `replyTarget`:
-- - `endpointCall` (line 1737): `.blockedOnReply endpointId`
-- - `endpointReceiveDual` call path (line 1655): `.blockedOnReply endpointId`

-- AJ1-C (M-02): Pre-send receiver linking. The theorem
-- `endpointQueuePopHead_returns_head` (IPC/Invariant/Defs.lean) proves that
-- `endpointQueuePopHead` dequeues the queue head, linking the pre-inspected
-- receiver in `endpointCallCrossCoreDispatch` (the live `.call` arm; the note
-- named the single-core `endpointCallWithDonation` until `v0.35.192` deleted it)
-- and `endpointSendDualWithCaps` to the thread actually dequeued by the
-- underlying call.

-- ============================================================================
-- WS-WQ: what a removal writes at the endpoint
-- ============================================================================

/-- WS-WQ: the removal writes the endpoint's word as the ring's removal says
(`WaitRing.removeHead`), keeping the side that waits. -/
theorem endpointQueueRemoveDual_writes_removeHead
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (ep : Endpoint)
    (hObj : st.objects[endpointId]? = some (.endpoint ep))
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st')) :
    st'.objects[endpointId]? = some (.endpoint { ep with waitHeadCode :=
      (WaitRing.removeHead st.objects (ep.headCodeOf isReceiveQ) tid.word) }) := by
  unfold endpointQueueRemoveDual endpointQueueRemove at hStep
  revert hStep
  simp only [SystemState.getObject?, hObj]
  cases lookupTcb st tid with
  | none => intro h; cases h
  | some tcb =>
    simp only []
    split
    · intro h; cases h
    cases hS : storeObject endpointId _ st with
    | error e => intro h; cases h
    | ok p =>
      obtain ⟨⟨⟩, st1⟩ := p
      intro h; cases h
      dsimp only
      have hEq := storeObject_objects_eq st _ endpointId _ hObjInv hS
      rw [(WaitRing.LinkRewrite.removeLinks st1.objects _ _).non_tcb
        (fun t h => by rw [hEq] at h; cases h)]
      exact hEq

-- ============================================================================
-- WS-WQ: an enqueue onto an empty ring
-- ============================================================================

/-- WS-WQ: an enqueue onto an empty ring makes the newcomer the first waiter on
the side it joined. -/
theorem endpointQueueEnqueue_empty_sets_head
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState)
    (ep : Endpoint)
    (hObj : st.objects[endpointId]? = some (.endpoint ep))
    (hEmpty : ep.waitHeadCode = 0)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    ∃ ep', st'.objects[endpointId]? = some (.endpoint ep') ∧ ep'.headOf isReceiveQ = some tid := by
  have hR : tid.isReserved = false := by
    revert hStep
    unfold endpointQueueEnqueue
    simp only [SystemState.getObject?, hObj]
    cases hL : lookupTcb st tid with
    | none => intro h; cases h
    | some _ =>
      intro _
      unfold lookupTcb at hL
      cases h : tid.isReserved <;> simp_all
  have hW : tid.word ≠ 0 := by intro h; simp [SeLe4n.ThreadId.isReserved, h] at hR
  revert hStep
  unfold endpointQueueEnqueue
  simp only [SystemState.getObject?, hObj]
  cases lookupTcb st tid with
  | none => intro h; cases h
  | some tcb =>
    simp only []
    split
    · intro h; cases h
    split
    · intro h; cases h
    split
    · intro h; cases h
    cases hS : storeObject endpointId _ st with
    | error e => intro h; cases h
    | ok p =>
      obtain ⟨⟨⟩, st1⟩ := p
      intro h; cases h
      have hEq := storeObject_objects_eq st _ endpointId _ hObjInv hS
      refine ⟨{ waitHeadCode := WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word
                receiversWait := isReceiveQ }, ?_, ?_⟩
      · unfold linkNtfnWaiter
        dsimp only
        rw [(WaitRing.LinkRewrite.insertLinks st1.objects _ _ _).non_tcb
          (fun t h => by rw [hEq] at h; cases h)]
        exact hEq
      · simp only [Endpoint.headOf, Endpoint.recvHead, Endpoint.sendHead, Endpoint.waitHead,
          WaitRing.headAfterInsert, hEmpty, true_or, ↓reduceIte]
        cases isReceiveQ <;>
          simp [SeLe4n.ThreadId.ofLinkCode, hW]

/-- WS-WQ: a thread enqueued onto an empty ring is the next one popped from it. -/
theorem endpointQueueEnqueue_then_popHead_succeeds
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState) (ep : Endpoint)
    (hObj : st.objects[endpointId]? = some (.endpoint ep))
    (hEmpty : ep.waitHeadCode = 0)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    ∃ tcb'' st'', endpointQueuePopHead endpointId isReceiveQ st' = .ok (tid, tcb'', st'') := by
  obtain ⟨ep', hE', hH'⟩ :=
    endpointQueueEnqueue_empty_sets_head endpointId isReceiveQ tid st st' ep hObj hEmpty hObjInv hStep
  have hR : tid.isReserved = false := by
    have := endpointQueueEnqueue_ok_link_ne hStep
    cases h : tid.isReserved
    · rfl
    · exact absurd (by cases tid; simp_all [SeLe4n.ThreadId.isReserved]) this
  have hT : ∃ t, st.objects[tid.toObjId]? = some (.tcb t) := by
    revert hStep
    unfold endpointQueueEnqueue
    simp only [SystemState.getObject?, hObj]
    cases hL : lookupTcb st tid with
    | none => intro h; cases h
    | some t =>
      intro _
      unfold lookupTcb at hL
      simp only [hR, Bool.false_eq_true, ↓reduceIte] at hL
      exact ⟨t, (SystemState.getTcb?_eq_some_iff _ _ _).mp hL⟩
  obtain ⟨t, hT⟩ := hT
  obtain ⟨t', hT'⟩ := (endpointQueueEnqueue_ringWrite hStep).tcb_forward hObjInv hT
  have hLook : lookupTcb st' tid = some t' := by
    simp only [lookupTcb, hR, Bool.false_eq_true, ↓reduceIte]
    exact (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT'
  have hLE : ∀ e : Endpoint, storeLeavesIndexAndTypes st' endpointId
      (KernelObject.endpoint e).objectType = true := fun _ => by
    unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hE']; rfl
  unfold endpointQueuePopHead
  simp only [SystemState.getObject?, hE', hH', hLook]
  rw [storeObject_eq_of_leaves (hLE _)]
  exact ⟨t', _, rfl⟩

-- ============================================================================
-- WS-WQ: the removal keeps the derivation tree and the lifecycle
-- ============================================================================

theorem endpointQueueRemove_cdt_eq
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState)
    (hStep : endpointQueueRemove endpointId isReceiveQ tid st = .ok st') :
    st'.cdt = st.cdt := (endpointQueueRemove_ringWrite hStep).cdt_eq

theorem endpointQueueRemove_lifecycle_eq
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState)
    (hStep : endpointQueueRemove endpointId isReceiveQ tid st = .ok st') :
    st'.lifecycle = st.lifecycle := (endpointQueueRemove_ringWrite hStep).lifecycle_eq

end SeLe4n.Kernel
