-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

-- STATUS: staged for WS-SM SM6.A cross-core IPC (runtime dispatch wiring
-- gated on the SM5.I FFI seam; see WS-SM SM6).

import SeLe4n.Kernel.IPC.CrossCore.EndpointCall
import SeLe4n.Kernel.IPC.CrossCore.EndpointReply
import SeLe4n.Kernel.IPC.Invariant
import SeLe4n.Kernel.IPC.Invariant.PerCoreBundle
import SeLe4n.Kernel.IPC.Invariant.PerCoreBundlePreservation
import SeLe4n.Kernel.IPC.Invariant.LookupCongruence
import SeLe4n.Kernel.Concurrency.Locks.Serializability

/-!
# WS-SM SM6.A — Cross-core endpoint-call invariant preservation

`endpointCallOnCore` preserves the kernel's IPC invariants.  The structural
content is the **keystone** that the cross-core receiver wake
(`wakeThread`/`enqueueRunnableOnCore`) is *invisible off run-queue links* on the rendezvous
path: the receiver was already set `.ready` by the preceding
`storeTcbIpcStateAndMessage`, so the wake's `ipcState := .ready` write inserts
the *same* value it found, and its other writes are TCB run-queue links (WS-ZA
ZA4.5) — every object-store **lookup** agrees off those links
(`objectsAgreeOffRunLinks`; see the §5 congruences).

The cross-core operation differs from the single-core `endpointCall` only in the
scheduler placement of the woken receiver / blocked caller.  Fourteen of the
fifteen `ipcInvariantFull` conjuncts (and `ipcInvariant`) are **lookup-only**
predicates — they read the state solely through `objects[·]?` — so the wake and
the per-core deschedule cannot disturb them, and this file derives them
(`ipcInvariant`, `dualQueueSystemInvariant`, `allPendingMessagesBounded`,
`badgeWellFormed` are proved here; the rest are lookup-only by the same
congruence).  No conjunct reads the scheduler, so the wake and the per-core
deschedule transport the whole bundle by agreement off the run links, and the
cross-core call needs no fact about the caller's scheduling context.

**WS-SM SM6.D** (final section): the per-core bundle flagship —
`endpointCallOnCore_preserves_ipcInvariantFull_perCore` proves the cross-core
call preserves **every core's** view of the nineteen-conjunct bundle
(`ipcInvariantFull_perCore`, `IPC/Invariant/PerCoreBundle.lean`), riding this
file's whole-bundle theorem through the SM6.D exact-decomposition bridges
(no idle-core assumption).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

-- ============================================================================
-- §0  The call that links no reply: its frame
-- ============================================================================

/-- **The no-reply call's post-state is read-view agreement with its receive's
store**: the wake and the deschedule write run links only, and the caller's
`Inactive` store writes its scheduler state, outside the view. -/
theorem endpointCallOnCore_noReply_readView
    (st1 st2 : SystemState) (receiver : SeLe4n.ThreadId) (msg : Option IpcMessage)
    (caller : SeLe4n.ThreadId) (executingCore : CoreId) (rewind : Bool)
    (hObjInv : st1.objects.invExt)
    (hStep : storeTcbReceiveComplete st1 receiver msg = .ok st2) :
    ipcReadViewAgreement st2
      ((removeRunnableOnCore (wakeThread st2 receiver executingCore).1 caller
        executingCore).updateTcb caller (TCB.inactiveAfterCall rewind)) :=
  (ipcReadViewAgreement.of_objectsAgreeOffRunLinks
      (endpointCallOnCore_noReply_objectsAgree st1 st2 receiver msg caller executingCore
        hObjInv hStep)).trans
    (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall _ caller rewind
      (removeRunnableOnCore_objects_invExt _ _ _
        (wakeThread_preserves_objects_invExt st2 receiver executingCore
          (storeTcbReceiveComplete_preserves_objects_invExt st1 st2 receiver msg hObjInv
            hStep))))

-- ============================================================================
-- §1  `objects.invExt` preservation (object-store integrity)
-- ============================================================================

/-! ### WS-RR RR8.16 (`v0.35.189`) — `endpointCallOnCore_preserves_objects_invExt` moved

It is a frame over a **production** transition composing only production
per-step lemmas, and it sat here, in a staged module, so the production
binding frame `endpointCallOnCore_sameSchedContextBindings` could not read it.
It lives beside the transition it frames, in `IPC/CrossCore/EndpointCall.lean`,
keeping its name and namespace.  Same rule, same cut sequence as WS-RR RR8.12
Cuts 5, 7, 8a-ii, C3a and C6g: *a new frame over a production transition goes
beside that transition, not in whichever module first needed it.* -/

-- ============================================================================
-- §2  Keystone: the cross-core receiver wake is invisible off run-queue links
-- ============================================================================

-- WS-SM SM6.A.1 (keystone): `enqueueRunnableOnCore` / `wakeThread` of an
-- already-`.ready` thread agrees with its pre-state at every object-store
-- lookup off TCB run-queue links
-- (`{enqueueRunnableOnCore,wakeThread}_objectsAgreeOffRunLinks_of_ready`).  These
-- moved to `Scheduler.Operations.PerCoreWake` (beside `wakeThread`) so the SM6.A
-- endpoint-call and SM6.B notification cross-core invariant proofs both share
-- them without either side's heavy invariant module entering the other's
-- production import closure.

-- ============================================================================
-- §3  `ipcInvariant` (notification well-formedness) preservation
-- ============================================================================

/-- WS-SM SM6.A.1: the cross-core endpoint call preserves the notification
invariant.  Mirrors the single-core `endpointCall_preserves_ipcInvariant`, with
the receiver wake discharged through the §2 object-invisibility keystone (the
receiver is already `.ready` after the message store) and the caller deschedule
through `removeRunnableOnCore`'s object-store frame. -/
theorem endpointCallOnCore_preserves_ipcInvariant
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hInv : ipcInvariant st) (hObjInv : st.objects.invExt) :
    ipcInvariant (endpointCallOnCore endpointId caller payload executingCore st).1 := by
  unfold endpointCallOnCore
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> exact hInv
  | some ep =>
    simp only
    cases hHead : ep.recvHead with
    | none =>
      simp only
      cases hEnq : endpointQueueEnqueue endpointId false caller st with
      | error e => simp only; exact hInv
      | ok st' =>
        simp only
        have hInv1 := endpointQueueEnqueue_preserves_ipcInvariant endpointId false caller st st' hInv hObjInv hEnq
        have hObj1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st' hObjInv hEnq
        cases hMsg : storeTcbIpcStateAndMessage st' caller (.blockedOnCall endpointId) none with
        | error e => simp only; exact hInv
        | ok st'' =>
          simp only
          have hInv2 := storeTcbIpcStateAndMessage_preserves_ipcInvariant st' st'' caller _ _ hInv1 hObj1 hMsg
          refine ipcInvariant_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) ?_
          show ipcInvariant (removeRunnableOnCore st'' caller executingCore)
          exact ipcInvariant_of_objectsAgreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _) hInv2
    | some rHd =>
      simp only
      by_cases hLk : callRendezvousLinks st rHd payload = true
      rotate_left
      · rw [ite_eq_right hLk]
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp only; exact hInv
        | ok pair =>
          simp only
          have hInv1 := endpointQueuePopHead_preserves_ipcInvariant endpointId true st pair.2.2 pair.1 hInv hObjInv hPop
          have hObj1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
          | error e => simp only; exact hInv
          | ok st2 =>
            simp only
            rcases hCl : lookupTcb st caller with _ | _
            · simp only; exact hInv
            simp only
            have hAgNR := endpointCallOnCore_noReply_readView pair.2.2 st2 pair.1 _ caller executingCore payload.rewindsCaller hObj1 hMsg
            exact ipcInvariant_of_readViewAgreement hAgNR (storeTcbReceiveComplete_preserves_ipcInvariant _ st2 pair.1 _ hInv1 hObj1 hMsg)
      rw [ite_eq_left hLk]
      cases hPop : endpointQueuePopHead endpointId true st with
      | error e => simp only; exact hInv
      | ok pair =>
        simp only
        have hInv1 := endpointQueuePopHead_preserves_ipcInvariant endpointId true st pair.2.2 pair.1 hInv hObjInv hPop
        have hObj1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
        cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
        | error e => simp only; exact hInv
        | ok st2 =>
          simp only
          have hInv2 := storeTcbIpcStateAndMessage_preserves_ipcInvariant pair.2.2 st2 pair.1 _ _ hInv1 hObj1 hMsg
          have hObj2 := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ _ hObj1 hMsg
          obtain ⟨tr, hTrGet, hTrReady⟩ :=
            storeTcbIpcStateAndMessage_getTcb?_ipcState pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObj1 hMsg
          have hInvW : ipcInvariant (wakeThread st2 pair.1 executingCore).1 :=
            fun oid ntfn h => hInv2 oid ntfn
              ((wakeThread_objectsAgreeOffRunLinks_of_ready st2 pair.1 executingCore tr hTrGet hTrReady
                hObj2).get_notification_iff.mp h)
          have hObjW := wakeThread_preserves_objects_invExt st2 pair.1 executingCore hObj2
          cases hCS : storeTcbIpcStateAndMessage (wakeThread st2 pair.1 executingCore).1 caller
              (.blockedOnReply endpointId) none with
          | error e => simp only; exact hInv
          | ok st4 =>
            simp only
            have hInv4 := storeTcbIpcStateAndMessage_preserves_ipcInvariant
              (wakeThread st2 pair.1 executingCore).1 st4 caller _ _ hInvW hObjW hCS
            have hObjInv4 := storeTcbIpcStateAndMessage_preserves_objects_invExt
              (wakeThread st2 pair.1 executingCore).1 st4 caller _ _ hObjW hCS
            cases hLink : SystemState.linkServerStashedReply caller pair.1 st4 with
            | error e => simp only; exact hInv
            | ok pL =>
              obtain ⟨_, st5⟩ := pL
              simp only
              have hInv5 := linkServerStashedReply_preserves_ipcInvariant st4 st5 caller pair.1 hInv4 hObjInv4 hLink
              show ipcInvariant (removeRunnableOnCore st5 caller executingCore)
              exact ipcInvariant_of_objectsAgreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _) hInv5

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2 (per-core): the cross-core `wakeThread` of an already-`.ready`
thread frames the third clause — its objects agree off run-queue fields
(`wakeThread_objectsAgreeOffRunLinks_of_ready`).  Used for the receiver wake on
`endpointCallOnCore`'s rendezvous path (the receiver is `.ready` from the preceding
message store). -/
theorem wakeThread_preserves_blockedOnReplyHasReplyObject_of_ready
    (st : SystemState) (wtid : SeLe4n.ThreadId) (ec : CoreId) (wtcb : TCB)
    (hWGet : st.getTcb? wtid = some wtcb) (hWReady : wtcb.ipcState = .ready)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st) :
    blockedOnReplyHasReplyObject (wakeThread st wtid ec).1 :=
  blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks
    (wakeThread_objectsAgreeOffRunLinks_of_ready st wtid ec wtcb hWGet hWReady hObjInv) hInv

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2 (per-core): `endpointCallOnCore` **establishes** the third clause
of `replyCallerLinkage` — the per-core analogue of
`endpointCall_establishes_blockedOnReplyHasReplyObject`.  Identical object-store backbone:
the per-core scheduler ops (`wakeThread` of the `.ready` receiver, `removeRunnableOnCore`)
are object-framing, so the same frame family composes (pop / non-blocked store / wake /
caller `.blockedOnReply` store breaking the clause only for the caller / atomic
`linkServerStashedReply` re-establishing it / `removeRunnableOnCore`). -/
theorem endpointCallOnCore_establishes_blockedOnReplyHasReplyObject
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hInv : blockedOnReplyHasReplyObject st) (hObjInv : st.objects.invExt) :
    blockedOnReplyHasReplyObject (endpointCallOnCore endpointId caller payload executingCore st).1 := by
  unfold endpointCallOnCore
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> exact hInv
  | some ep =>
    simp only
    cases hHead : ep.recvHead with
    | none =>
      simp only
      cases hEnq : endpointQueueEnqueue endpointId false caller st with
      | error e => simp only; exact hInv
      | ok st' =>
        simp only
        have hP1 := endpointQueueEnqueue_preserves_blockedOnReplyHasReplyObject endpointId false caller st st' hObjInv hInv hEnq
        have hObj1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st' hObjInv hEnq
        cases hMsg : storeTcbIpcStateAndMessage st' caller (.blockedOnCall endpointId) none with
        | error e => simp only; exact hInv
        | ok st'' =>
          simp only
          have hP2 := storeTcbIpcStateAndMessage_nonBlocked_preserves_blockedOnReplyHasReplyObject
            st' st'' caller (.blockedOnCall endpointId) none hObj1 hP1 (by simp) hMsg
          refine blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) ?_
          show blockedOnReplyHasReplyObject (removeRunnableOnCore st'' caller executingCore)
          exact blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks st'' caller executingCore) hP2
    | some rHd =>
      simp only
      by_cases hLk : callRendezvousLinks st rHd payload = true
      rotate_left
      · rw [ite_eq_right hLk]
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp only; exact hInv
        | ok pair =>
          simp only
          have hP1 := endpointQueuePopHead_preserves_blockedOnReplyHasReplyObject endpointId true st pair.2.2 pair.1 _ hObjInv hInv hPop
          have hObj1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
          | error e => simp only; exact hInv
          | ok st2 =>
            simp only
            rcases hCl : lookupTcb st caller with _ | _
            · simp only; exact hInv
            simp only
            have hAgNR := endpointCallOnCore_noReply_readView pair.2.2 st2 pair.1 _ caller executingCore payload.rewindsCaller hObj1 hMsg
            exact blockedOnReplyHasReplyObject_of_readViewAgreement hAgNR (storeTcbReceiveComplete_nonBlocked_preserves_blockedOnReplyHasReplyObject _ st2 pair.1 _ hObj1 hP1 hMsg)
      rw [ite_eq_left hLk]
      cases hPop : endpointQueuePopHead endpointId true st with
      | error e => simp only; exact hInv
      | ok pair =>
        simp only
        have hP1 := endpointQueuePopHead_preserves_blockedOnReplyHasReplyObject endpointId true st pair.2.2 pair.1 _ hObjInv hInv hPop
        have hObj1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
        cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
        | error e => simp only; exact hInv
        | ok st2 =>
          simp only
          have hP2 := storeTcbIpcStateAndMessage_nonBlocked_preserves_blockedOnReplyHasReplyObject
            pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObj1 hP1 (by simp) hMsg
          have hObj2 := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ _ hObj1 hMsg
          obtain ⟨tr, hTrGet, hTrReady⟩ :=
            storeTcbIpcStateAndMessage_getTcb?_ipcState pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObj1 hMsg
          have hPW := wakeThread_preserves_blockedOnReplyHasReplyObject_of_ready st2 pair.1 executingCore tr hTrGet hTrReady hObj2 hP2
          have hObjW := wakeThread_preserves_objects_invExt st2 pair.1 executingCore hObj2
          cases hCS : storeTcbIpcStateAndMessage (wakeThread st2 pair.1 executingCore).1 caller
              (.blockedOnReply endpointId) none with
          | error e => simp only; exact hInv
          | ok st4 =>
            simp only
            have hThirdExc := storeTcbIpcStateAndMessage_off_preserves_blockedOnReplyHasReplyObject
              (wakeThread st2 pair.1 executingCore).1 st4 caller (.blockedOnReply endpointId) none hObjW hPW hCS
            have hObjInv4 := storeTcbIpcStateAndMessage_preserves_objects_invExt
              (wakeThread st2 pair.1 executingCore).1 st4 caller _ _ hObjW hCS
            cases hLink : SystemState.linkServerStashedReply caller pair.1 st4 with
            | error e => simp only; exact hInv
            | ok pL =>
              obtain ⟨_, st5⟩ := pL
              simp only
              have hP5 := linkServerStashedReply_establishes_blockedOnReplyHasReplyObject st4 st5 caller pair.1 hObjInv4 hThirdExc hLink
              show blockedOnReplyHasReplyObject (removeRunnableOnCore st5 caller executingCore)
              exact blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks st5 caller executingCore) hP5

open SeLe4n.Model.SystemState in
-- IPC de-threading D8 (cross-core receive/reply prep): the scheduler-op frames for the
-- lookup-only conjuncts whose `removeRunnableOnCore`/`wakeThread` frames were not yet built
-- (`blockedOnReplyHasTarget` / `pendingReceiveReplyWellFormed` / `donationOwnerUnique`).  These are
-- consumed by the cross-core receive/reply bundles' Send-rendezvous (wake) and block (deschedule) legs.

/-- `removeRunnableOnCore` preserves `pendingReceiveReplyWellFormed` (objects unchanged). -/
theorem removeRunnableOnCore_preserves_pendingReceiveReplyWellFormed
    (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId)
    (h : pendingReceiveReplyWellFormed st) :
    pendingReceiveReplyWellFormed (removeRunnableOnCore st tid c) :=
  pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _) h

/-- `removeRunnableOnCore` preserves `donationOwnerUnique` (objects unchanged). -/
theorem removeRunnableOnCore_preserves_donationOwnerUnique
    (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId)
    (h : donationOwnerUnique st) :
    donationOwnerUnique (removeRunnableOnCore st tid c) :=
  donationOwnerUnique_of_readViewAgreement (.of_objectsAgreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _)) h

/-- The cross-core wake of an already-`.ready` thread preserves `donationOwnerUnique`
(object-lookup-invisible re-insert — the §2 keystone — and the invariant reads only
`objects[·.toObjId]?`). -/
theorem wakeThread_preserves_donationOwnerUnique_of_ready
    (st : SystemState) (wtid : SeLe4n.ThreadId) (ec : CoreId) (wtcb : TCB)
    (hWGet : st.getTcb? wtid = some wtcb) (hWReady : wtcb.ipcState = .ready)
    (hObjInv : st.objects.invExt) (hInv : donationOwnerUnique st) :
    donationOwnerUnique (wakeThread st wtid ec).1 :=
  donationOwnerUnique_of_readViewAgreement
    (.of_objectsAgreeOffRunLinks (wakeThread_objectsAgreeOffRunLinks_of_ready st wtid ec wtcb hWGet hWReady hObjInv)) hInv

/-! ### WS-RR RR8.16 (`v0.35.189`) — `wakeThread_sameSchedContextBindings_of_ready` moved

The third frame this cut relocated, for the reason the two above name: it is a
frame over a **production** primitive composing only production lemmas, and the
production `.call` leg's own binding frame reads it.  It lives beside that leg in
`IPC/CrossCore/EndpointCall.lean` — not beside `wakeThread` itself, because the
scheduler layer cannot name `sameSchedContextBindings`. -/

open SeLe4n.Model.SystemState in
/-- D5 (per-core): a `wakeThread` of a `.ready` thread preserves every TCB's `timeoutBudget` (its
state effect is `enqueueRunnableOnCore` — a scheduler-only step leaving the object store
pointwise-unchanged for a `.ready` target). -/
theorem wakeThread_timeoutBudgetFrame_of_ready
    (st : SystemState) (wtid : SeLe4n.ThreadId) (ec : CoreId) (wtcb : TCB)
    (hWGet : st.getTcb? wtid = some wtcb) (hWReady : wtcb.ipcState = .ready)
    (hObjInv : st.objects.invExt) :
    timeoutBudgetFrame st (wakeThread st wtid ec).1 :=
  .of_objectsAgreeOffRunLinks (wakeThread_objectsAgreeOffRunLinks_of_ready st wtid ec wtcb hWGet hWReady hObjInv)

open SeLe4n.Model.SystemState in
/-- D6 (per-core): `wakeThread` frames the SchedContext/owner side forward when the woken thread
is already `.ready` — it then leaves the object map element-wise unchanged. -/
theorem wakeThread_donationOwnerFrame_of_ready
    (st : SystemState) (wtid : SeLe4n.ThreadId) (ec : CoreId) (wtcb : TCB)
    (hWGet : st.getTcb? wtid = some wtcb) (hWReady : wtcb.ipcState = .ready)
    (hObjInv : st.objects.invExt) :
    donationOwnerFrame st (wakeThread st wtid ec).1 :=
  .of_objectsAgreeOffRunLinks (wakeThread_objectsAgreeOffRunLinks_of_ready st wtid ec wtcb hWGet hWReady hObjInv)

/-! ### WS-RR RR8.16 (`v0.35.189`) — `endpointCallOnCore_sameSchedContextBindings` moved

Same rule and same cut as the `invExt` frame above it: a frame over a
**production** transition, composing only production per-step lemmas, that the
production `.call` footprint now has to read — it is the licence that the
narrowed donation member omits no lock (`endpointCallDonatedSc?_some_of_post`).
It lives beside the transition it frames, in `IPC/CrossCore/EndpointCall.lean`,
with its name, namespace and proof unchanged. -/

open SeLe4n.Model.SystemState in
/-- D5 (per-core): `endpointCallOnCore` frames `timeoutBudgetFrame` (the cross-core mirror of
`endpointCall_timeoutBudgetFrame`; `wakeThread`/`removeRunnableOnCore` are scheduler-only, the
store/link ops never write any TCB's `timeoutBudget`). -/
theorem endpointCallOnCore_timeoutBudgetFrame
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hObjInv : st.objects.invExt) :
    timeoutBudgetFrame st (endpointCallOnCore endpointId caller payload executingCore st).1 := by
  unfold endpointCallOnCore
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> exact timeoutBudgetFrame.refl st
  | some ep =>
    simp only
    cases hHead : ep.recvHead with
    | none =>
      simp only
      cases hEnq : endpointQueueEnqueue endpointId false caller st with
      | error e => simp only; exact timeoutBudgetFrame.refl st
      | ok st' =>
        simp only
        have hS1 := endpointQueueEnqueue_timeoutBudgetFrame endpointId false caller st st' hObjInv hEnq
        have hObj1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st' hObjInv hEnq
        cases hMsg : storeTcbIpcStateAndMessage st' caller (.blockedOnCall endpointId) none with
        | error e => simp only; exact timeoutBudgetFrame.refl st
        | ok st'' =>
          simp only
          have hS2 := hS1.trans (storeTcbIpcStateAndMessage_timeoutBudgetFrame st' st'' caller (.blockedOnCall endpointId) none hObj1 hMsg)
          refine (show timeoutBudgetFrame st (removeRunnableOnCore st'' caller executingCore) from ?_).trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _))
          show timeoutBudgetFrame st (removeRunnableOnCore st'' caller executingCore)
          exact hS2.trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks st'' caller executingCore))
    | some rHd =>
      simp only
      by_cases hLk : callRendezvousLinks st rHd payload = true
      rotate_left
      · rw [ite_eq_right hLk]
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp only; exact timeoutBudgetFrame.refl st
        | ok pair =>
          simp only
          have hS1 := endpointQueuePopHead_timeoutBudgetFrame endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hObj1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
          | error e => simp only; exact timeoutBudgetFrame.refl st
          | ok st2 =>
            simp only
            rcases hCl : lookupTcb st caller with _ | _
            · simp only; exact timeoutBudgetFrame.refl st
            simp only
            have hAgNR := endpointCallOnCore_noReply_readView pair.2.2 st2 pair.1 _ caller executingCore payload.rewindsCaller hObj1 hMsg
            exact (hS1.trans (storeTcbReceiveComplete_timeoutBudgetFrame _ st2 pair.1 _ hObj1 hMsg)).trans (timeoutBudgetFrame.of_readViewAgreement hAgNR)
      rw [ite_eq_left hLk]
      cases hPop : endpointQueuePopHead endpointId true st with
      | error e => simp only; exact timeoutBudgetFrame.refl st
      | ok pair =>
        simp only
        have hS1 := endpointQueuePopHead_timeoutBudgetFrame endpointId true st pair.2.2 pair.1 _ hObjInv hPop
        have hObj1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
        cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
        | error e => simp only; exact timeoutBudgetFrame.refl st
        | ok st2 =>
          simp only
          have hS2 := hS1.trans (storeTcbIpcStateAndMessage_timeoutBudgetFrame pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObj1 hMsg)
          have hObj2 := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ _ hObj1 hMsg
          obtain ⟨tr, hTrGet, hTrReady⟩ :=
            storeTcbIpcStateAndMessage_getTcb?_ipcState pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObj1 hMsg
          have hS3 := hS2.trans (wakeThread_timeoutBudgetFrame_of_ready st2 pair.1 executingCore tr hTrGet hTrReady hObj2)
          have hObjW := wakeThread_preserves_objects_invExt st2 pair.1 executingCore hObj2
          cases hCS : storeTcbIpcStateAndMessage (wakeThread st2 pair.1 executingCore).1 caller
              (.blockedOnReply endpointId) none with
          | error e => simp only; exact timeoutBudgetFrame.refl st
          | ok st4 =>
            simp only
            have hS4 := hS3.trans (storeTcbIpcStateAndMessage_timeoutBudgetFrame (wakeThread st2 pair.1 executingCore).1 st4 caller (.blockedOnReply endpointId) none hObjW hCS)
            have hObjInv4 := storeTcbIpcStateAndMessage_preserves_objects_invExt
              (wakeThread st2 pair.1 executingCore).1 st4 caller _ _ hObjW hCS
            cases hLink : SystemState.linkServerStashedReply caller pair.1 st4 with
            | error e => simp only; exact timeoutBudgetFrame.refl st
            | ok pL =>
              obtain ⟨_, st5⟩ := pL
              simp only
              have hS5 := hS4.trans (linkServerStashedReply_timeoutBudgetFrame st4 st5 caller pair.1 hObjInv4 hLink)
              show timeoutBudgetFrame st (removeRunnableOnCore st5 caller executingCore)
              exact hS5.trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks st5 caller executingCore))

open SeLe4n.Model.SystemState in
/-- IPC de-threading D5 (per-core): `endpointCallOnCore` preserves `blockedThreadTimeoutConsistent`
from the pre-state `allTimeoutBudgetsNone`. -/
theorem endpointCallOnCore_preserves_blockedThreadTimeoutConsistent
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hObjInv : st.objects.invExt)
    (hAll : allTimeoutBudgetsNone st) :
    blockedThreadTimeoutConsistent (endpointCallOnCore endpointId caller payload executingCore st).1 :=
  blockedThreadTimeoutConsistent_of_frame
    (endpointCallOnCore_timeoutBudgetFrame endpointId caller payload executingCore st hObjInv) hAll

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.3: `endpointCallOnCore` **establishes**
`blockedThreadsPendingMessageConsistent` from the pre-state — the cross-core
mirror of `endpointCall_preserves_blockedThreadsPendingMessageConsistent`, and
what replaces the bundle's threaded `hWtpmn'`.

Rendezvous: pop the receiver (queue links only) + complete it `.ready` (outside
the conjunct's scope) + `wakeThread` it (invisible off run-queue links on a `.ready` thread) +
set the caller `.blockedOnReply` (also outside scope) + stash the reply (link
fields only) + `removeRunnableOnCore` (scheduler only).  Block: enqueue the
caller + set it `.blockedOnCall` **carrying** the message, which is exactly the
conjunct's obligation for that state, discharged by the `some msg` the
transition stores. -/
theorem endpointCallOnCore_preserves_blockedThreadsPendingMessageConsistent
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hObjInv : st.objects.invExt)
    (hInv : blockedThreadsPendingMessageConsistent st) :
    blockedThreadsPendingMessageConsistent
      (endpointCallOnCore endpointId caller payload executingCore st).1 := by
  unfold endpointCallOnCore
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> exact hInv
  | some ep =>
    simp only
    cases hHead : ep.recvHead with
    | none =>
      simp only
      cases hEnq : endpointQueueEnqueue endpointId false caller st with
      | error e => simp only; exact hInv
      | ok st' =>
        simp only
        have hObj1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st' hObjInv hEnq
        have hInv1 := endpointQueueEnqueue_preserves_blockedThreadsPendingMessageConsistent
          endpointId false caller st st' hObjInv hInv hEnq
        cases hMsg : storeTcbIpcStateAndMessage st' caller (.blockedOnCall endpointId) none with
        | error e => simp only; exact hInv
        | ok st'' =>
          simp only
          refine blockedThreadsPendingMessageConsistent_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) ?_
          show blockedThreadsPendingMessageConsistent (removeRunnableOnCore st'' caller executingCore)
          refine blockedThreadsPendingMessageConsistent_of_readViewAgreement
            (.of_objectsAgreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _)) ?_
          exact storeTcbIpcStateAndMessage_preserves_blockedThreadsPendingMessageConsistent
            st' st'' caller (.blockedOnCall endpointId) none hObj1 hMsg hInv1 (by simp)
    | some rHd =>
      simp only
      by_cases hLk : callRendezvousLinks st rHd payload = true
      rotate_left
      · rw [ite_eq_right hLk]
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp only; exact hInv
        | ok pair =>
          simp only
          have hObj1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hInv1 := endpointQueuePopHead_preserves_blockedThreadsPendingMessageConsistent
            endpointId true st pair.2.2 pair.1 _ hObjInv hInv hPop
          cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
          | error e => simp only; exact hInv
          | ok st2 =>
            simp only
            rcases hCl : lookupTcb st caller with _ | _
            · simp only; exact hInv
            simp only
            have hAgNR := endpointCallOnCore_noReply_readView pair.2.2 st2 pair.1 _ caller executingCore payload.rewindsCaller hObj1 hMsg
            exact blockedThreadsPendingMessageConsistent_of_readViewAgreement hAgNR (storeTcbReceiveComplete_preserves_blockedThreadsPendingMessageConsistent _ st2 pair.1 _ hObj1 hMsg hInv1)
      rw [ite_eq_left hLk]
      cases hPop : endpointQueuePopHead endpointId true st with
      | error e => simp only; exact hInv
      | ok pair =>
        simp only
        have hObj1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
        have hInv1 := endpointQueuePopHead_preserves_blockedThreadsPendingMessageConsistent
          endpointId true st pair.2.2 pair.1 _ hObjInv hInv hPop
        cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
        | error e => simp only; exact hInv
        | ok st2 =>
          simp only
          have hObj2 := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ _ hObj1 hMsg
          have hInv2 := storeTcbIpcStateAndMessage_preserves_blockedThreadsPendingMessageConsistent
            pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObj1 hMsg hInv1 (by simp)
          obtain ⟨tr, hTrGet, hTrReady⟩ :=
            storeTcbIpcStateAndMessage_getTcb?_ipcState pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObj1 hMsg
          have hObjW := wakeThread_preserves_objects_invExt st2 pair.1 executingCore hObj2
          have hInvW : blockedThreadsPendingMessageConsistent
              (wakeThread st2 pair.1 executingCore).1 :=
            blockedThreadsPendingMessageConsistent_of_readViewAgreement
              (.of_objectsAgreeOffRunLinks (wakeThread_objectsAgreeOffRunLinks_of_ready st2 pair.1 executingCore tr
                hTrGet hTrReady hObj2)) hInv2
          cases hCS : storeTcbIpcStateAndMessage (wakeThread st2 pair.1 executingCore).1 caller
              (.blockedOnReply endpointId) none with
          | error e => simp only; exact hInv
          | ok st4 =>
            simp only
            have hObjInv4 := storeTcbIpcStateAndMessage_preserves_objects_invExt
              (wakeThread st2 pair.1 executingCore).1 st4 caller _ _ hObjW hCS
            have hInv4 := storeTcbIpcStateAndMessage_preserves_blockedThreadsPendingMessageConsistent
              (wakeThread st2 pair.1 executingCore).1 st4 caller
              (.blockedOnReply endpointId) none hObjW hCS hInvW (by simp)
            cases hLink : SystemState.linkServerStashedReply caller pair.1 st4 with
            | error e => simp only; exact hInv
            | ok pL =>
              obtain ⟨_, st5⟩ := pL
              simp only
              show blockedThreadsPendingMessageConsistent
                (removeRunnableOnCore st5 caller executingCore)
              refine blockedThreadsPendingMessageConsistent_of_readViewAgreement
                (.of_objectsAgreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _)) ?_
              exact linkServerStashedReply_preserves_blockedThreadsPendingMessageConsistent
                st4 st5 caller pair.1 hObjInv4 hLink hInv4

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.8: `endpointCallOnCore` **establishes** `replyCallerLinkageReciprocal`
from the pre-state — the cross-core mirror of
`endpointCall_preserves_replyCallerLinkageReciprocal`, and what replaces the
bundle's threaded `hRCLRecip'`.

Blocking branch: a pure linkage frame (the caller becomes `.blockedOnCall`, never
linked).  Rendezvous branch: a frame up to the link — pop, ready the receiver (the
`receiveQ` head, hence `.blockedOnReceive` and so unlinked), wake it on its home
core (invisible off run-queue links on a `.ready` thread), block the caller `.blockedOnReply`
(unlinked by `hCallerNotReply`) — then `linkServerStashedReply` creates exactly one
reciprocal edge, its `.blockedOnReply` obligation *derived* from the store that
precedes it. -/
theorem endpointCallOnCore_preserves_replyCallerLinkageReciprocal
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hObjInv : st.objects.invExt)
    (hInv : replyCallerLinkageReciprocal st)
    (hQHBC : queueHeadBlockedConsistent st)
    (hCallerNotReply : ∀ (tcb : TCB), st.objects[caller.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep) :
    replyCallerLinkageReciprocal
      (endpointCallOnCore endpointId caller payload executingCore st).1 := by
  have hCallerUnlinked : ∀ tcb, st.objects[caller.toObjId]? = some (.tcb tcb) →
      tcb.replyObject = none :=
    fun tcb hTcb => hInv.unlinkedOfNotBlockedOnReply hTcb (hCallerNotReply tcb hTcb)
  unfold endpointCallOnCore
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> exact hInv
  | some ep =>
    have hEpRaw : st.objects[endpointId]? = some (.endpoint ep) :=
      (SystemState.getEndpoint?_eq_some_iff st endpointId ep).mp hEp
    simp only
    cases hHead : ep.recvHead with
    | none =>
      simp only
      cases hEnq : endpointQueueEnqueue endpointId false caller st with
      | error e => simp only; exact hInv
      | ok st' =>
        simp only
        have hObj1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st' hObjInv hEnq
        have hF1 := endpointQueueEnqueue_replyLinkageFrame endpointId false caller st st' hObjInv hEnq
        cases hMsg : storeTcbIpcStateAndMessage st' caller (.blockedOnCall endpointId) none with
        | error e => simp only; exact hInv
        | ok st'' =>
          simp only
          refine replyCallerLinkageReciprocal_of_frame (replyLinkageFrame.of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _)) ?_
          show replyCallerLinkageReciprocal (removeRunnableOnCore st'' caller executingCore)
          refine replyCallerLinkageReciprocal_of_frame ?_ hInv
          refine (hF1.trans (storeTcbIpcStateAndMessage_replyLinkageFrame_of_unlinked st' st''
            caller (.blockedOnCall endpointId) none
            (hF1.unlinked_forward hCallerUnlinked) hObj1 hMsg)).trans ?_
          exact replyLinkageFrame.of_objectsAgreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks st'' caller executingCore)
    | some rHd =>
      simp only
      by_cases hLk : callRendezvousLinks st rHd payload = true
      rotate_left
      · rw [ite_eq_right hLk]
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp only; exact hInv
        | ok pair =>
          simp only
          have hObj1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hF1 := endpointQueuePopHead_replyLinkageFrame endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hIsHead : ep.recvHead = some pair.1 :=
            endpointQueuePopHead_returns_head endpointId true st ep pair.1 pair.2.2 hEpRaw hPop
          have hRecvUnlinked : ∀ tcb, st.objects[pair.1.toObjId]? = some (.tcb tcb) →
              tcb.replyObject = none := by
            intro tcb hTcb
            refine hInv.unlinkedOfNotBlockedOnReply hTcb (fun epx hb => ?_)
            have := (hQHBC endpointId ep pair.1 tcb hEpRaw hTcb).1 hIsHead
            rw [this] at hb; cases hb
          cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
          | error e => simp only; exact hInv
          | ok st2 =>
            simp only
            rcases hCl : lookupTcb st caller with _ | _
            · simp only; exact hInv
            simp only
            have hAgNR := endpointCallOnCore_noReply_readView pair.2.2 st2 pair.1 _ caller executingCore payload.rewindsCaller hObj1 hMsg
            exact replyCallerLinkageReciprocal_of_frame ((hF1.trans (storeTcbReceiveComplete_replyLinkageFrame_of_unlinked _ st2 pair.1 _ (hF1.unlinked_forward hRecvUnlinked) hObj1 hMsg)).trans (replyLinkageFrame.of_readViewAgreement hAgNR)) hInv
      rw [ite_eq_left hLk]
      cases hPop : endpointQueuePopHead endpointId true st with
      | error e => simp only; exact hInv
      | ok pair =>
        simp only
        have hObj1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
        have hF1 := endpointQueuePopHead_replyLinkageFrame endpointId true st pair.2.2 pair.1 _ hObjInv hPop
        have hIsHead : ep.recvHead = some pair.1 :=
          endpointQueuePopHead_returns_head endpointId true st ep pair.1 pair.2.2 hEpRaw hPop
        have hRecvUnlinked : ∀ tcb, st.objects[pair.1.toObjId]? = some (.tcb tcb) →
            tcb.replyObject = none := by
          intro tcb hTcb
          refine hInv.unlinkedOfNotBlockedOnReply hTcb (fun epx hb => ?_)
          have := (hQHBC endpointId ep pair.1 tcb hEpRaw hTcb).1 hIsHead
          rw [this] at hb; cases hb
        cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
        | error e => simp only; exact hInv
        | ok st2 =>
          simp only
          have hObj2 := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ _ hObj1 hMsg
          have hF2 := hF1.trans (storeTcbIpcStateAndMessage_replyLinkageFrame_of_unlinked
            pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) (hF1.unlinked_forward hRecvUnlinked) hObj1 hMsg)
          obtain ⟨tr, hTrGet, hTrReady⟩ :=
            storeTcbIpcStateAndMessage_getTcb?_ipcState pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObj1 hMsg
          have hObjW := wakeThread_preserves_objects_invExt st2 pair.1 executingCore hObj2
          have hF3 := hF2.trans (replyLinkageFrame.of_objectsAgreeOffRunLinks
            (wakeThread_objectsAgreeOffRunLinks_of_ready st2 pair.1 executingCore tr
              hTrGet hTrReady hObj2))
          cases hCS : storeTcbIpcStateAndMessage (wakeThread st2 pair.1 executingCore).1 caller
              (.blockedOnReply endpointId) none with
          | error e => simp only; exact hInv
          | ok st4 =>
            simp only
            have hObjInv4 := storeTcbIpcStateAndMessage_preserves_objects_invExt
              (wakeThread st2 pair.1 executingCore).1 st4 caller _ _ hObjW hCS
            have hF4 := hF3.trans (storeTcbIpcStateAndMessage_replyLinkageFrame_of_unlinked
              (wakeThread st2 pair.1 executingCore).1 st4 caller
              (.blockedOnReply endpointId) none
              (hF3.unlinked_forward hCallerUnlinked) hObjW hCS)
            have hRecip4 : replyCallerLinkageReciprocal st4 :=
              replyCallerLinkageReciprocal_of_frame hF4 hInv
            have hCallerBlk4 : ∀ tc, st4.getTcb? caller = some tc →
                ∃ (epx : SeLe4n.ObjId),
                  tc.ipcState = .blockedOnReply epx := by
              intro tc hGet
              exact ⟨endpointId,
                storeTcbIpcStateAndMessage_ipcState_eq (wakeThread st2 pair.1 executingCore).1 st4
                  caller (.blockedOnReply endpointId) none hObjW hCS tc
                  ((getTcb?_eq_some_iff st4 caller tc).mp hGet)⟩
            cases hLink : SystemState.linkServerStashedReply caller pair.1 st4 with
            | error e => simp only; exact hInv
            | ok pL =>
              obtain ⟨_, st5⟩ := pL
              simp only
              show replyCallerLinkageReciprocal (removeRunnableOnCore st5 caller executingCore)
              have hRecip5 : replyCallerLinkageReciprocal st5 :=
                linkServerStashedReply_establishes_replyCallerLinkageReciprocal st4 st5 caller
                  pair.1 (modifyTcb_ok_link_ne hCS) hObjInv4 hRecip4 hCallerBlk4 hLink
              exact replyCallerLinkageReciprocal_of_frame
                (replyLinkageFrame.of_objectsAgreeOffRunLinks
                  (removeRunnableOnCore_objectsAgreeOffRunLinks st5 caller executingCore)) hRecip5

open SeLe4n.Model.SystemState in
/-- D6 (per-core): `endpointCallOnCore` frames the SchedContext/owner side forward (cross-core
mirror of `endpointCall_donationOwnerFrame`).  The rendezvous receiver is the receiveQ **head**
(`.blockedOnReceive` via `hQHBC`) and the caller is running (`hCallerNotReply`); `wakeThread`
(woken thread `.ready`) and `removeRunnableOnCore` leave the object map unchanged. -/
theorem endpointCallOnCore_donationOwnerFrame
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hObjInv : st.objects.invExt)
    (hQHBC : queueHeadBlockedConsistent st)
    (hCallerNotReply : ∀ (tcb : TCB), st.objects[caller.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep) :
    donationOwnerFrame st (endpointCallOnCore endpointId caller payload executingCore st).1 := by
  unfold endpointCallOnCore
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> exact donationOwnerFrame.refl st
  | some ep =>
    simp only
    have hObjEp : st.objects[endpointId]? = some (.endpoint ep) := (getEndpoint?_eq_some_iff st endpointId ep).mp hEp
    cases hHead : ep.recvHead with
    | none =>
      simp only
      cases hEnq : endpointQueueEnqueue endpointId false caller st with
      | error e => simp only; exact donationOwnerFrame.refl st
      | ok st' =>
        simp only
        have hF1 := endpointQueueEnqueue_donationOwnerFrame endpointId false caller st st' hObjInv hEnq
        have hObj1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st' hObjInv hEnq
        cases hMsg : storeTcbIpcStateAndMessage st' caller (.blockedOnCall endpointId) none with
        | error e => simp only; exact donationOwnerFrame.refl st
        | ok st'' =>
          simp only
          refine (show donationOwnerFrame st (removeRunnableOnCore st'' caller executingCore) from ?_).trans (donationOwnerFrame.of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _))
          show donationOwnerFrame st (removeRunnableOnCore st'' caller executingCore)
          refine (hF1.trans (storeTcbIpcStateAndMessage_donationOwnerFrame st' st'' caller (.blockedOnCall endpointId) none
            (fun tcb hTcb_s1 ep' => ?_) hObj1 hMsg)).trans
            (donationOwnerFrame.of_objectsAgreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks st'' caller executingCore))
          obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueueEnqueue_tcb_ipcState_backward endpointId false caller st st'
            caller tcb hObjInv hEnq hTcb_s1
          exact fun hc => hCallerNotReply tcb0 hTcb0 ep' (hIpc0.trans hc)
    | some rHd =>
      simp only
      by_cases hLk : callRendezvousLinks st rHd payload = true
      rotate_left
      · rw [ite_eq_right hLk]
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp only; exact donationOwnerFrame.refl st
        | ok pair =>
          simp only
          have hF1 := endpointQueuePopHead_donationOwnerFrame endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hObj1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hHeadEq := endpointQueuePopHead_returns_head endpointId true st ep pair.1 pair.2.2 hObjEp hPop
          cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
          | error e => simp only; exact donationOwnerFrame.refl st
          | ok st2 =>
            simp only
            rcases hCl : lookupTcb st caller with _ | _
            · simp only; exact donationOwnerFrame.refl st
            simp only
            have hAgNR := endpointCallOnCore_noReply_readView pair.2.2 st2 pair.1 _ caller executingCore payload.rewindsCaller hObj1 hMsg
            exact (hF1.trans (storeTcbReceiveComplete_donationOwnerFrame _ st2 pair.1 _
              (fun tcb hTcb_p ep' => by
                obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId true st
                  pair.2.2 pair.1 pair.1 tcb hObjInv hPop hTcb_p
                have hBlk := (hQHBC endpointId ep pair.1 tcb0 hObjEp hTcb0).1 (by simpa [Endpoint.headOf] using hHeadEq)
                intro hc
                have hRecv : tcb.ipcState = .blockedOnReceive endpointId := hIpc0 ▸ hBlk
                rw [hc] at hRecv; cases hRecv) hObj1 hMsg)).trans
              (donationOwnerFrame.of_readViewAgreement hAgNR)
      rw [ite_eq_left hLk]
      cases hPop : endpointQueuePopHead endpointId true st with
      | error e => simp only; exact donationOwnerFrame.refl st
      | ok pair =>
        simp only
        have hF1 := endpointQueuePopHead_donationOwnerFrame endpointId true st pair.2.2 pair.1 _ hObjInv hPop
        have hObj1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
        have hHeadEq := endpointQueuePopHead_returns_head endpointId true st ep pair.1 pair.2.2 hObjEp hPop
        cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
        | error e => simp only; exact donationOwnerFrame.refl st
        | ok st2 =>
          simp only
          have hObj2 := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ _ hObj1 hMsg
          have hF2 := storeTcbIpcStateAndMessage_donationOwnerFrame pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload))
            (fun tcb hTcb_p ep' => by
              obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId true st
                pair.2.2 pair.1 pair.1 tcb hObjInv hPop hTcb_p
              have hBlk := (hQHBC endpointId ep pair.1 tcb0 hObjEp hTcb0).1 (by simpa [Endpoint.headOf] using hHeadEq)
              intro hc
              have hRecv : tcb.ipcState = .blockedOnReceive endpointId := hIpc0 ▸ hBlk
              rw [hc] at hRecv; cases hRecv) hObj1 hMsg
          obtain ⟨tr, hTrGet, hTrReady⟩ :=
            storeTcbIpcStateAndMessage_getTcb?_ipcState pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObj1 hMsg
          have hF3 := wakeThread_donationOwnerFrame_of_ready st2 pair.1 executingCore tr hTrGet hTrReady hObj2
          have hObjW := wakeThread_preserves_objects_invExt st2 pair.1 executingCore hObj2
          cases hCS : storeTcbIpcStateAndMessage (wakeThread st2 pair.1 executingCore).1 caller
              (.blockedOnReply endpointId) none with
          | error e => simp only; exact donationOwnerFrame.refl st
          | ok st4 =>
            simp only
            have hObjInv4 := storeTcbIpcStateAndMessage_preserves_objects_invExt
              (wakeThread st2 pair.1 executingCore).1 st4 caller _ _ hObjW hCS
            have hF4 := storeTcbIpcStateAndMessage_donationOwnerFrame (wakeThread st2 pair.1 executingCore).1 st4 caller
              (.blockedOnReply endpointId) none
              (fun tcb hTcb_w ep' => by
                run_links_back (wakeThread_objectsAgreeOffRunLinks_of_ready st2 pair.1 executingCore tr hTrGet hTrReady hObj2) at tcb hTcb_w
                by_cases hCR : caller.toObjId = pair.1.toObjId
                · have hReady := storeTcbIpcStateAndMessage_ipcState_eq pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload))
                    hObj1 hMsg tcb (hCR ▸ hTcb_w)
                  intro hc; rw [hReady] at hc; cases hc
                · have hTcbPre := (storeTcbIpcStateAndMessage_preserves_objects_ne pair.2.2 st2 pair.1 .ready
                    (some (sendPayloadMessage st caller payload)) caller.toObjId hCR hObj1 hMsg).symm.trans hTcb_w
                  obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId true st
                    pair.2.2 pair.1 caller tcb hObjInv hPop hTcbPre
                  exact fun hc => hCallerNotReply tcb0 hTcb0 ep' (hIpc0.trans hc)) hObjW hCS
            cases hLink : SystemState.linkServerStashedReply caller pair.1 st4 with
            | error e => simp only; exact donationOwnerFrame.refl st
            | ok pL =>
              obtain ⟨_, st5⟩ := pL
              simp only
              have hF5 := linkServerStashedReply_donationOwnerFrame st4 st5 caller pair.1 hObjInv4 hLink
              show donationOwnerFrame st (removeRunnableOnCore st5 caller executingCore)
              exact ((((hF1.trans hF2).trans hF3).trans hF4).trans hF5).trans
                (donationOwnerFrame.of_objectsAgreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks st5 caller executingCore))

open SeLe4n.Model.SystemState in
-- ============================================================================
-- §4  SM6.A.9 — invariant preservation *through* the 2PL lock bracket
-- ============================================================================

/-- WS-SM SM6.A.9 (atomicity, invariant form; **WS-LS LS2.1**: over the pair):
under its 2PL bracket the cross-core endpoint call preserves object-store
integrity **through the entire bracket**, not merely the bare action.  Composes
the bare-action `endpointCallOnCore_preserves_objects_invExt` with the SM3.C.8
metatheorem `withLockSet_invariant_preserved`.  Before LS2.1 this also took the
lock primitives' `invExt` stability, because the word-level phases rewrote
kernel objects; over the pair the phases write only the lock half, so the
action's own preservation is the whole obligation.  This is the substantive
content behind "atomic under lock-set": no lock-bookkeeping step of the bracket
disturbs the object-store well-formedness the transition relies on. -/
theorem endpointCallOnCore_withLockSet_preserves_objects_invExt
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (cnRoot : SeLe4n.ObjId)
    (receiver? : Option SeLe4n.ThreadId) (donatedSc? : Option SeLe4n.SchedContextId)
    -- WS-SM SM6.D (PR #827 review): the bracket footprint carries the optional
    -- stashed reply lock (`linkServerStashedReply`'s `reply.caller` write); the
    -- preservation fold is generic over the lock set, so this strictly
    -- generalizes the prior `replyId? = none` statement to the runtime footprint.
    (replyId? : Option SeLe4n.ReplyId := none)
    (s : LockedSystemState) (hObjInv : s.kernel.objects.invExt) :
    (withLockSet (lockSet_endpointCall caller cnRoot endpointId receiver? donatedSc? replyId?)
        executingCore (endpointCallOnCore endpointId caller payload executingCore) s).1.kernel.objects.invExt :=
  withLockSet_invariant_preserved _ executingCore _ s (fun st => st.objects.invExt) hObjInv
    (fun s' h => endpointCallOnCore_preserves_objects_invExt endpointId caller payload executingCore s' h)

-- ============================================================================
-- §5  Lookup-congruence for the dual-queue structural invariant
-- ============================================================================

/-! `dualQueueSystemInvariant` and its sub-predicates read the system state
*only* through `objects[·]?` lookups — never the scheduler, machine, or
per-core state.  Hence any two states whose object lookups agree pointwise
satisfy them interchangeably.  These congruences are what let the cross-core
wake (invisible off run-queue links on a `.ready` thread) and `removeRunnableOnCore`
(object-store frame) carry the dual-queue invariant for free: neither touches
an object lookup, so neither can disturb a lookup-only predicate.  (Distinct
from the existing `*_of_objects_eq` family, which needs *structural* object
equality; the cross-core wake's proof delivers pointwise lookup equality, which
is all a lookup-only predicate needs.)

The congruence lemmas themselves (`QueueNextPath_of_getElem_eq` …
`dualQueueSystemInvariant_of_readViewAgreement`, and the full per-conjunct family
covering all twenty-one `ipcInvariantFull` conjuncts) live in the **production**
module `SeLe4n.Kernel.IPC.Invariant.LookupCongruence`; this staged file
consumes them via import. -/

-- ============================================================================
-- §6  SM6.A.1 — `dualQueueSystemInvariant` preservation
-- ============================================================================

-- ============================================================================
-- WS-SM SM6.D / IPC de-threading D8: cross-core RECEIVE bundle establishers.
-- `endpointReceiveDualOnCore` mirrors the single-core `endpointReceiveDual` (the
-- Call-rendezvous leg is identical; the Send-rendezvous swaps `ensureRunnable` →
-- the invisible off run-queue links `wakeThread`, and the block leg swaps `removeRunnable` →
-- `removeRunnableOnCore`).  These reuse the single-core per-step lemmas + the
-- cross-core scheduler-op frames above.
-- ============================================================================

set_option linter.unusedSimpArgs false in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
-- ============================================================================
-- §7  SM6.A.1 — the remaining derivable conjuncts + full `ipcInvariantFull`
-- ============================================================================

/-! `allPendingMessagesBounded` and `badgeWellFormed` are likewise lookup-only,
so the cross-core scheduler steps frame them; the message stores reuse the
single-core per-step lemmas (the payload is bounded by the entry guards).
The pointwise-lookup congruences (`allPendingMessagesBounded_of_readViewAgreement`,
`badgeWellFormed_of_objectsAgreeOffRunLinks`) are imported from the production
`SeLe4n.Kernel.IPC.Invariant.LookupCongruence`. -/

/-- `removeRunnableOnCore` frames pending-message boundedness. -/
theorem removeRunnableOnCore_preserves_allPendingMessagesBounded
    (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId)
    (h : allPendingMessagesBounded st) :
    allPendingMessagesBounded (removeRunnableOnCore st tid c) :=
  allPendingMessagesBounded_of_readViewAgreement
    (.of_objectsAgreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _)) h

/-- `removeRunnableOnCore` frames badge well-formedness. -/
theorem removeRunnableOnCore_preserves_badgeWellFormed
    (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId)
    (h : badgeWellFormed st) :
    badgeWellFormed (removeRunnableOnCore st tid c) :=
  badgeWellFormed_of_objectsAgreeOffRunLinks
    (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _) h

/-- The ready-thread cross-core wake frames pending-message boundedness. -/
theorem wakeThread_preserves_allPendingMessagesBounded_of_ready
    (st : SystemState) (tid : SeLe4n.ThreadId) (ec : CoreId) (tcb : TCB)
    (hTcb : st.getTcb? tid = some tcb) (hReady : tcb.ipcState = .ready)
    (hObjInv : st.objects.invExt)
    (h : allPendingMessagesBounded st) :
    allPendingMessagesBounded (wakeThread st tid ec).1 :=
  allPendingMessagesBounded_of_readViewAgreement
    (.of_objectsAgreeOffRunLinks (wakeThread_objectsAgreeOffRunLinks_of_ready st tid ec tcb hTcb hReady hObjInv)) h

/-- The ready-thread cross-core wake frames badge well-formedness. -/
theorem wakeThread_preserves_badgeWellFormed_of_ready
    (st : SystemState) (tid : SeLe4n.ThreadId) (ec : CoreId) (tcb : TCB)
    (hTcb : st.getTcb? tid = some tcb) (hReady : tcb.ipcState = .ready)
    (hObjInv : st.objects.invExt)
    (h : badgeWellFormed st) :
    badgeWellFormed (wakeThread st tid ec).1 :=
  badgeWellFormed_of_objectsAgreeOffRunLinks
    (wakeThread_objectsAgreeOffRunLinks_of_ready st tid ec tcb hTcb hReady hObjInv) h

/-- WS-SM SM6.A.1: the cross-core endpoint call preserves badge well-formedness.
The message stores write a TCB (never a notification/CNode), so they frame the
badge predicate via the single-core per-step lemmas; the wake/deschedule are
object-lookup frames. -/
theorem endpointCallOnCore_preserves_badgeWellFormed
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hInv : badgeWellFormed st) (hObjInv : st.objects.invExt) :
    badgeWellFormed (endpointCallOnCore endpointId caller payload executingCore st).1 := by
  unfold endpointCallOnCore
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> exact hInv
  | some ep =>
    simp only
    cases hHead : ep.recvHead with
    | none =>
      simp only
      cases hEnq : endpointQueueEnqueue endpointId false caller st with
      | error e => simp only; exact hInv
      | ok st' =>
        simp only
        have hInv1 := endpointQueueEnqueue_preserves_badgeWellFormed
          endpointId false caller st st' hObjInv hEnq hInv
        have hObj1 := endpointQueueEnqueue_preserves_objects_invExt
          endpointId false caller st st' hObjInv hEnq
        cases hMsg : storeTcbIpcStateAndMessage st' caller (.blockedOnCall endpointId) none with
        | error e => simp only; exact hInv
        | ok st'' =>
          simp only
          have hInv2 := storeTcbIpcStateAndMessage_preserves_badgeWellFormed
            st' st'' caller _ _ hInv1 hObj1 hMsg
          refine badgeWellFormed_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) ?_
          show badgeWellFormed (removeRunnableOnCore st'' caller executingCore)
          exact removeRunnableOnCore_preserves_badgeWellFormed st'' caller executingCore hInv2
    | some rHd =>
      simp only
      by_cases hLk : callRendezvousLinks st rHd payload = true
      rotate_left
      · rw [ite_eq_right hLk]
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp only; exact hInv
        | ok pair =>
          simp only
          have hInv1 := endpointQueuePopHead_preserves_badgeWellFormed
            endpointId true st pair.2.2 pair.1 pair.2.1 hObjInv hPop hInv
          have hObj1 := endpointQueuePopHead_preserves_objects_invExt
            endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
          | error e => simp only; exact hInv
          | ok st2 =>
            simp only
            rcases hCl : lookupTcb st caller with _ | _
            · simp only; exact hInv
            simp only
            have hAgNR := endpointCallOnCore_noReply_objectsAgree pair.2.2 st2 pair.1 _ caller executingCore hObj1 hMsg
            exact badgeWellFormed_of_updateTcb_inactiveAfterCall caller payload.rewindsCaller
              (removeRunnableOnCore_objects_invExt _ _ _
                (wakeThread_preserves_objects_invExt st2 pair.1 executingCore
                  (storeTcbReceiveComplete_preserves_objects_invExt _ st2 pair.1 _ hObj1 hMsg)))
              (badgeWellFormed_of_objectsAgreeOffRunLinks hAgNR (storeTcbReceiveComplete_preserves_badgeWellFormed _ st2 pair.1 _ hInv1 hObj1 hMsg))
      rw [ite_eq_left hLk]
      cases hPop : endpointQueuePopHead endpointId true st with
      | error e => simp only; exact hInv
      | ok pair =>
        simp only
        have hInv1 := endpointQueuePopHead_preserves_badgeWellFormed
          endpointId true st pair.2.2 pair.1 pair.2.1 hObjInv hPop hInv
        have hObj1 := endpointQueuePopHead_preserves_objects_invExt
          endpointId true st pair.2.2 pair.1 _ hObjInv hPop
        cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
        | error e => simp only; exact hInv
        | ok st2 =>
          simp only
          have hInv2 := storeTcbIpcStateAndMessage_preserves_badgeWellFormed
            pair.2.2 st2 pair.1 _ _ hInv1 hObj1 hMsg
          have hObj2 := storeTcbIpcStateAndMessage_preserves_objects_invExt
            pair.2.2 st2 pair.1 _ _ hObj1 hMsg
          obtain ⟨tr, hTrGet, hTrReady⟩ :=
            storeTcbIpcStateAndMessage_getTcb?_ipcState pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObj1 hMsg
          have hInvW := wakeThread_preserves_badgeWellFormed_of_ready
            st2 pair.1 executingCore tr hTrGet hTrReady hObj2 hInv2
          have hObjW := wakeThread_preserves_objects_invExt st2 pair.1 executingCore hObj2
          cases hCS : storeTcbIpcStateAndMessage (wakeThread st2 pair.1 executingCore).1 caller
              (.blockedOnReply endpointId) none with
          | error e => simp only; exact hInv
          | ok st4 =>
            simp only
            have hInv4 := storeTcbIpcStateAndMessage_preserves_badgeWellFormed
              (wakeThread st2 pair.1 executingCore).1 st4 caller _ _ hInvW hObjW hCS
            have hObjInv4 := storeTcbIpcStateAndMessage_preserves_objects_invExt
              (wakeThread st2 pair.1 executingCore).1 st4 caller _ _ hObjW hCS
            cases hLink : SystemState.linkServerStashedReply caller pair.1 st4 with
            | error e => simp only; exact hInv
            | ok pL =>
              obtain ⟨_, st5⟩ := pL
              simp only
              have hInv5 := linkServerStashedReply_preserves_badgeWellFormed st4 st5 caller pair.1 hInv4 hObjInv4 hLink
              refine ?_
              show badgeWellFormed (removeRunnableOnCore st5 caller executingCore)
              exact removeRunnableOnCore_preserves_badgeWellFormed st5 caller executingCore hInv5

/-- WS-SM SM6.A.1: the cross-core endpoint call preserves pending-message
boundedness.  The message is read from the caller's frame and is bounded by
construction (`sendPayloadMessage_bounded`), so every store of it lands a bounded message; the
reply-block store lands `none`; the wake/deschedule are object frames. -/
theorem endpointCallOnCore_preserves_allPendingMessagesBounded
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hInv : allPendingMessagesBounded st) (hObjInv : st.objects.invExt) :
    allPendingMessagesBounded (endpointCallOnCore endpointId caller payload executingCore st).1 := by
  unfold endpointCallOnCore
  have hMsgBounded := sendPayloadMessage_bounded st caller payload
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> exact hInv
  | some ep =>
    simp only
    cases hHead : ep.recvHead with
    | none =>
      simp only
      cases hEnq : endpointQueueEnqueue endpointId false caller st with
      | error e => simp only; exact hInv
      | ok st' =>
        simp only
        have hInv1 := endpointQueueEnqueue_preserves_allPendingMessagesBounded
          endpointId false caller st st' hObjInv hEnq hInv
        have hObj1 := endpointQueueEnqueue_preserves_objects_invExt
          endpointId false caller st st' hObjInv hEnq
        cases hMsg : storeTcbIpcStateAndMessage st' caller (.blockedOnCall endpointId) none with
        | error e => simp only; exact hInv
        | ok st'' =>
          simp only
          have hInv2 := storeTcbIpcStateAndMessage_preserves_allPendingMessagesBounded
            st' st'' caller _ _ (fun m hm => by cases hm) hObj1 hMsg hInv1
          refine allPendingMessagesBounded_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) ?_
          show allPendingMessagesBounded (removeRunnableOnCore st'' caller executingCore)
          exact removeRunnableOnCore_preserves_allPendingMessagesBounded st'' caller executingCore hInv2
    | some rHd =>
      simp only
      by_cases hLk : callRendezvousLinks st rHd payload = true
      rotate_left
      · rw [ite_eq_right hLk]
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp only; exact hInv
        | ok pair =>
          simp only
          have hInv1 := endpointQueuePopHead_preserves_allPendingMessagesBounded
            endpointId true st pair.2.2 pair.1 pair.2.1 hObjInv hPop hInv
          have hObj1 := endpointQueuePopHead_preserves_objects_invExt
            endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
          | error e => simp only; exact hInv
          | ok st2 =>
            simp only
            rcases hCl : lookupTcb st caller with _ | _
            · simp only; exact hInv
            simp only
            have hAgNR := endpointCallOnCore_noReply_readView pair.2.2 st2 pair.1 _ caller executingCore payload.rewindsCaller hObj1 hMsg
            exact allPendingMessagesBounded_of_readViewAgreement hAgNR (storeTcbReceiveComplete_preserves_allPendingMessagesBounded _ st2 pair.1 _ (fun m hm => by cases hm; exact hMsgBounded) hObj1 hMsg hInv1)
      rw [ite_eq_left hLk]
      cases hPop : endpointQueuePopHead endpointId true st with
      | error e => simp only; exact hInv
      | ok pair =>
        simp only
        have hInv1 := endpointQueuePopHead_preserves_allPendingMessagesBounded
          endpointId true st pair.2.2 pair.1 pair.2.1 hObjInv hPop hInv
        have hObj1 := endpointQueuePopHead_preserves_objects_invExt
          endpointId true st pair.2.2 pair.1 _ hObjInv hPop
        cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
        | error e => simp only; exact hInv
        | ok st2 =>
          simp only
          have hInv2 := storeTcbIpcStateAndMessage_preserves_allPendingMessagesBounded
            pair.2.2 st2 pair.1 _ _ (fun m hm => by cases hm; exact hMsgBounded) hObj1 hMsg hInv1
          have hObj2 := storeTcbIpcStateAndMessage_preserves_objects_invExt
            pair.2.2 st2 pair.1 _ _ hObj1 hMsg
          obtain ⟨tr, hTrGet, hTrReady⟩ :=
            storeTcbIpcStateAndMessage_getTcb?_ipcState pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObj1 hMsg
          have hInvW := wakeThread_preserves_allPendingMessagesBounded_of_ready
            st2 pair.1 executingCore tr hTrGet hTrReady hObj2 hInv2
          have hObjW := wakeThread_preserves_objects_invExt st2 pair.1 executingCore hObj2
          cases hCS : storeTcbIpcStateAndMessage (wakeThread st2 pair.1 executingCore).1 caller
              (.blockedOnReply endpointId) none with
          | error e => simp only; exact hInv
          | ok st4 =>
            simp only
            have hInv4 := storeTcbIpcStateAndMessage_preserves_allPendingMessagesBounded
              (wakeThread st2 pair.1 executingCore).1 st4 caller _ none
              (fun _ h => by cases h) hObjW hCS hInvW
            have hObjInv4 := storeTcbIpcStateAndMessage_preserves_objects_invExt
              (wakeThread st2 pair.1 executingCore).1 st4 caller _ _ hObjW hCS
            cases hLink : SystemState.linkServerStashedReply caller pair.1 st4 with
            | error e => simp only; exact hInv
            | ok pL =>
              obtain ⟨_, st5⟩ := pL
              simp only
              have hInv5 := linkServerStashedReply_preserves_allPendingMessagesBounded st4 st5 caller pair.1 hObjInv4 hLink hInv4
              show allPendingMessagesBounded (removeRunnableOnCore st5 caller executingCore)
              exact removeRunnableOnCore_preserves_allPendingMessagesBounded st5 caller executingCore hInv5

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.A.1 (D3): the cross-core endpoint call **preserves**
`pendingReceiveReplyWellFormed`.  The cross-core analogue of
`endpointCall_preserves_pendingReceiveReplyWellFormed`: the receiver wake is
invisible off run-queue fields (the receiver is `.ready` post-deliver, so
`wakeThread` writes only run-queue links —
`wakeThread_objectsAgreeOffRunLinks_of_ready`), and the per-core
deschedule frames objects, so the same object-level reasoning carries.  The
server-waiting branch routes through the shared
`linkServerStashedReply_preserves_pendingReceiveReplyWellFormed` crux frame, with
`hC1Other`/`hC2` discharged from the post-pop PRR by framing the deliver/block stores
(stash-preserving) and the invisible off run-queue links wake.  `hCallerNotRecv` prevents the
caller's block-store from stranding a stash. -/
theorem endpointCallOnCore_preserves_pendingReceiveReplyWellFormed
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hObjInv : st.objects.invExt) (hInv : pendingReceiveReplyWellFormed st)
    (hCallerNotRecv : ∀ (tcb : TCB), st.getTcb? caller = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep) :
    pendingReceiveReplyWellFormed (endpointCallOnCore endpointId caller payload executingCore st).1 := by
  unfold endpointCallOnCore
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> exact hInv
  | some ep =>
    simp only
    cases hHead : ep.recvHead with
    | none =>
      -- Blocking branch: caller enqueues then becomes `.blockedOnCall`.
      simp only
      cases hEnq : endpointQueueEnqueue endpointId false caller st with
      | error e => simp only; exact hInv
      | ok st1 =>
        simp only
        have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st1 hObjInv hEnq
        have hP1 := endpointQueueEnqueue_preserves_pendingReceiveReplyWellFormed endpointId false caller st st1 hObjInv hInv hEnq
        cases hMsg : storeTcbIpcStateAndMessage st1 caller (.blockedOnCall endpointId) none with
        | error e => simp only; exact hInv
        | ok st2 =>
          simp only
          have hP2 := storeTcbIpcStateAndMessage_notReceiving_preserves_pendingReceiveReplyWellFormed
            st1 st2 caller (.blockedOnCall endpointId) none hObjInv1 hP1 ?_ hMsg
          · refine pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) ?_
            show pendingReceiveReplyWellFormed (removeRunnableOnCore st2 caller executingCore)
            exact pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks
              (removeRunnableOnCore_objectsAgreeOffRunLinks st2 caller executingCore) hP2
          · intro tcb' hTcb' ep' h
            obtain ⟨tcb0, hTcb0, hIpcEq⟩ := endpointQueueEnqueue_tcb_ipcState_backward
              endpointId false caller st st1 caller tcb' hObjInv hEnq
              ((getTcb?_eq_some_iff st1 caller tcb').mp hTcb')
            exact hCallerNotRecv tcb0 ((getTcb?_eq_some_iff st caller tcb0).mpr hTcb0) ep' (hIpcEq.trans h)
    | some rHd =>
      -- Server-waiting branch.
      simp only
      by_cases hLk : callRendezvousLinks st rHd payload = true
      rotate_left
      · rw [ite_eq_right hLk]
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp only; exact hInv
        | ok pair =>
          simp only
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hP1 : pendingReceiveReplyWellFormed pair.2.2 :=
            endpointQueuePopHead_preserves_pendingReceiveReplyWellFormed endpointId true st pair.2.2 pair.1 _ hObjInv hInv hPop
          have hCallerNotRecv1 : ∀ (tcb : TCB), pair.2.2.getTcb? caller = some tcb →
              ∀ ep', tcb.ipcState ≠ .blockedOnReceive ep' := by
            intro tcb hTcb ep' hBlk
            obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId true st pair.2.2 pair.1 caller tcb hObjInv hPop ((getTcb?_eq_some_iff pair.2.2 caller tcb).mp hTcb)
            exact hCallerNotRecv tcb0 ((getTcb?_eq_some_iff st caller tcb0).mpr hTcb0) ep' (hIpc0 ▸ hBlk)
          cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
          | error e => simp only; exact hInv
          | ok st2 =>
            simp only
            rcases hCl : lookupTcb st caller with _ | _
            · simp only; exact hInv
            simp only
            have hAgNR := endpointCallOnCore_noReply_readView pair.2.2 st2 pair.1 _ caller executingCore payload.rewindsCaller hObjInv1 hMsg
            exact pendingReceiveReplyWellFormed_of_readViewAgreement hAgNR (storeTcbReceiveComplete_preserves_pendingReceiveReplyWellFormed _ st2 pair.1 _ hObjInv1 hP1 hMsg)
      rw [ite_eq_left hLk]
      cases hPop : endpointQueuePopHead endpointId true st with
      | error e => simp only; exact hInv
      | ok pair =>
        simp only
        have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
        have hP1 : pendingReceiveReplyWellFormed pair.2.2 :=
          endpointQueuePopHead_preserves_pendingReceiveReplyWellFormed endpointId true st pair.2.2 pair.1 _ hObjInv hInv hPop
        have hCallerNotRecv1 : ∀ (tcb : TCB), pair.2.2.getTcb? caller = some tcb →
            ∀ ep', tcb.ipcState ≠ .blockedOnReceive ep' := by
          intro tcb hTcb ep' hBlk
          obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId true st pair.2.2 pair.1 caller tcb hObjInv hPop ((getTcb?_eq_some_iff pair.2.2 caller tcb).mp hTcb)
          exact hCallerNotRecv tcb0 ((getTcb?_eq_some_iff st caller tcb0).mpr hTcb0) ep' (hIpc0 ▸ hBlk)
        cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
        | error e => simp only; exact hInv
        | ok st2 =>
          simp only
          have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ _ hObjInv1 hMsg
          -- the receiver is `.ready` at `st2`, so the wake is invisible off run-queue links.
          obtain ⟨tr, hTrGet, hTrReady⟩ :=
            storeTcbIpcStateAndMessage_getTcb?_ipcState pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObjInv1 hMsg
          have hWA := wakeThread_objectsAgreeOffRunLinks_of_ready st2 pair.1 executingCore tr hTrGet
            hTrReady hObjInv2
          have hObjW := wakeThread_preserves_objects_invExt st2 pair.1 executingCore hObjInv2
          cases hCS : storeTcbIpcStateAndMessage (wakeThread st2 pair.1 executingCore).1 caller
              (.blockedOnReply endpointId) none with
          | error e => simp only; exact hInv
          | ok st4 =>
            simp only
            have hObjInv4 := storeTcbIpcStateAndMessage_preserves_objects_invExt
              (wakeThread st2 pair.1 executingCore).1 st4 caller _ _ hObjW hCS
            cases hLink : SystemState.linkServerStashedReply caller pair.1 st4 with
            | error e => simp only; exact hInv
            | ok pL =>
              obtain ⟨_, st5⟩ := pL
              simp only
              -- Back-frame TCB reads from `st4` to the post-pop state `pair.2.2`.
              have hBackTcb : ∀ (y : SeLe4n.ThreadId) (tcY : TCB), st4.getTcb? y = some tcY →
                  ∃ tc0, pair.2.2.getTcb? y = some tc0 ∧
                    tc0.pendingReceiveReply = tcY.pendingReceiveReply ∧
                    (y ≠ pair.1 → y ≠ caller → tc0.ipcState = tcY.ipcState) := by
                intro y tcY hY4
                -- st4 → wakeThread st2 (block store, target `caller`).
                obtain ⟨tcW, hTcW, hStashW, hIpcW⟩ :=
                  storeTcbIpcStateAndMessage_getTcb?_backward (wakeThread st2 pair.1 executingCore).1 st4 caller _ none hObjW hCS y tcY hY4
                -- wakeThread st2 → st2 (objects-invisible).
                obtain ⟨tW2, hTc2, hW2⟩ : ∃ t, st2.getTcb? y = some t ∧
                    tcW.withoutRunLinks = t.withoutRunLinks := by
                  obtain ⟨t, h, e⟩ := hWA.get_tcb' ((getTcb?_eq_some_iff _ _ _).mp hTcW)
                  exact ⟨t, (getTcb?_eq_some_iff _ _ _).mpr h, e⟩
                -- st2 → pair.2.2 (deliver store, target `pair.1`).
                obtain ⟨tc0, hTc0, hStash0, hIpc0⟩ :=
                  storeTcbIpcStateAndMessage_getTcb?_backward pair.2.2 st2 pair.1 _ (some (sendPayloadMessage st caller payload)) hObjInv1 hMsg y tW2 hTc2
                refine ⟨tc0, hTc0, hStash0.trans
                  ((TCB.proj_eq_of_withoutRunLinks_eq TCB.pendingReceiveReply hW2).symm.trans hStashW), ?_⟩
                intro hyP hyC
                rw [hIpc0 hyP, ← TCB.proj_eq_of_withoutRunLinks_eq TCB.ipcState hW2, hIpcW hyC]
              -- The deliver/block stores' target slots each held a TCB pre-store.
              have hDelivTarget : ∃ t, pair.2.2.objects[pair.1.toObjId]? = some (.tcb t) := by
                unfold storeTcbIpcStateAndMessage modifyTcb at hMsg
                cases hL : lookupTcb pair.2.2 pair.1 with
                | none => simp [hL] at hMsg
                | some t => exact ⟨t, lookupTcb_some_objects pair.2.2 pair.1 t hL⟩
              have hBlockTarget : ∃ t, (wakeThread st2 pair.1 executingCore).1.objects[caller.toObjId]? = some (.tcb t) := by
                cases hL : lookupTcb (wakeThread st2 pair.1 executingCore).1 caller with
                | none => rw [storeTcbIpcStateAndMessage, modifyTcb, hL] at hCS; simp at hCS
                | some t => exact ⟨t, lookupTcb_some_objects (wakeThread st2 pair.1 executingCore).1 caller t hL⟩
              -- `getReply?` frames from `pair.2.2` through the deliver/wake/block stores.
              have hReplyFrame : ∀ (r' : SeLe4n.ReplyId) (rr : Reply),
                  pair.2.2.getReply? r' = some rr → st4.getReply? r' = some rr := by
                intro r' rr hR
                have hRobj : pair.2.2.objects[r'.toObjId]? = some (.reply rr) := (getReply?_eq_some_iff pair.2.2 r' rr).mp hR
                have hNe2 : r'.toObjId ≠ pair.1.toObjId := by
                  intro hEq; obtain ⟨t1, ht1⟩ := hDelivTarget; rw [hEq, ht1] at hRobj; cases hRobj
                rw [getReply?_eq_some_iff]
                have hStep1 : st2.objects[r'.toObjId]? = pair.2.2.objects[r'.toObjId]? :=
                  storeTcbIpcStateAndMessage_preserves_objects_ne pair.2.2 st2 pair.1 _ (some (sendPayloadMessage st caller payload)) r'.toObjId hNe2 hObjInv1 hMsg
                have hRobj2 : (wakeThread st2 pair.1 executingCore).1.objects[r'.toObjId]? = some (.reply rr) :=
                  hWA.get_of_not_tcb (fun _ e => KernelObject.noConfusion e) (by rw [hStep1]; exact hRobj)
                have hNe4 : r'.toObjId ≠ caller.toObjId := by
                  intro hEq; obtain ⟨tc0c, hcObj⟩ := hBlockTarget
                  rw [hEq, hcObj] at hRobj2; cases hRobj2
                have hStep3 : st4.objects[r'.toObjId]? = (wakeThread st2 pair.1 executingCore).1.objects[r'.toObjId]? :=
                  storeTcbIpcStateAndMessage_preserves_objects_ne (wakeThread st2 pair.1 executingCore).1 st4 caller _ none r'.toObjId hNe4 hObjW hCS
                rw [hStep3]; exact hRobj2
              -- Apply the shared `linkServerStashedReply` crux frame from the post-pop PRR.
              have hP5 : pendingReceiveReplyWellFormed st5 := by
                refine linkServerStashedReply_preserves_pendingReceiveReplyWellFormed st4 st5 caller pair.1 hObjInv4 ?_ ?_ ?_ hLink
                · intro tid tcb ridX hTNeServer hT4 hStash4
                  obtain ⟨tc0, hTc0, hStash0, hIpc0⟩ := hBackTcb tid tcb hT4
                  have hStashX0 : tc0.pendingReceiveReply = some ridX := hStash0.trans hStash4
                  have hTNeCaller : tid ≠ caller := by
                    intro hEqC; subst hEqC
                    obtain ⟨hBlk0, _⟩ := hP1.1 tid tc0 ridX hTc0 hStashX0
                    obtain ⟨epx, hepx⟩ := hBlk0
                    exact hCallerNotRecv1 tc0 hTc0 epx hepx
                  obtain ⟨hBlk0, hFreeReply0⟩ := hP1.1 tid tc0 ridX hTc0 hStashX0
                  refine ⟨?_, ?_⟩
                  · rw [← hIpc0 hTNeServer hTNeCaller]; exact hBlk0
                  · obtain ⟨rr, hGetRR, hRRfree⟩ := hFreeReply0
                    exact ⟨rr, hReplyFrame ridX rr hGetRR, hRRfree⟩
                · intro tid₁ tid₂ tcb₁ tcb₂ ridX hT4₁ hT4₂ hStash4₁ hStash4₂
                  obtain ⟨tc0₁, hTc0₁, hStash0₁, _⟩ := hBackTcb tid₁ tcb₁ hT4₁
                  obtain ⟨tc0₂, hTc0₂, hStash0₂, _⟩ := hBackTcb tid₂ tcb₂ hT4₂
                  exact hP1.2.1 tid₁ tid₂ tc0₁ tc0₂ ridX hTc0₁ hTc0₂ (hStash0₁.trans hStash4₁) (hStash0₂.trans hStash4₂)
                · -- hC3 at `st4`: the stash records live on Replies, which neither store writes.
                  intro tid tcb ridX hT4 hStash4
                  obtain ⟨tc0, hTc0, hStash0, _⟩ := hBackTcb tid tcb hT4
                  obtain ⟨rr, hGetRR, hRec⟩ := hP1.2.2 tid tc0 ridX hTc0 (hStash0.trans hStash4)
                  exact ⟨rr, hReplyFrame ridX rr hGetRR, hRec⟩
              show pendingReceiveReplyWellFormed (removeRunnableOnCore st5 caller executingCore)
              exact pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks
                (removeRunnableOnCore_objectsAgreeOffRunLinks st5 caller executingCore) hP5

/-- WS-SM SM6.A.1, WS-WQ: the cross-core endpoint call preserves the **full** IPC
invariant bundle, every conjunct established from the pre-state.  The wait
rings (`hRings`) supply the one queue fact the call reads: the receive ring's
head is blocked receiving (`waitRingsConsistent.queueHeadBlockedConsistent`). -/
theorem endpointCallOnCore_preserves_ipcInvariantFull
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st st' : SystemState)
    (hInv : ipcInvariantFull st) (hObjInv : st.objects.invExt)
    (hRings : waitRingsConsistent st)
    (hStep : (endpointCallOnCore endpointId caller payload executingCore st).1 = st')
    (hAllBudgetsNone : allTimeoutBudgetsNone st)
    (hCallerNotRecv : ∀ (tcb : TCB), st.getTcb? caller = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    -- IPC de-threading D6: the syscall caller is running, not awaiting a reply.
    (hCallerNotReply : ∀ (tcb : TCB), st.objects[caller.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep) :
    ipcInvariantFull st' := by
  subst hStep
  have hQHBC := hRings.queueHeadBlockedConsistent
  -- IPC de-threading D6: `donationOwnerValid` **established** from the pre-state via the
  -- backward `sameSchedContextBindings` + forward `donationOwnerFrame` halves.
  have hDOVest := donationOwnerValid_of_frames
    (endpointCallOnCore_sameSchedContextBindings endpointId caller payload executingCore st hObjInv)
    (endpointCallOnCore_donationOwnerFrame endpointId caller payload executingCore st hObjInv
      hQHBC hCallerNotReply)
    hInv.donationOwnerValid
  exact ⟨endpointCallOnCore_preserves_ipcInvariant endpointId caller payload executingCore st hInv.1 hObjInv,
    endpointCallOnCore_preserves_allPendingMessagesBounded endpointId caller payload executingCore st
      hInv.2.1 hObjInv,
    endpointCallOnCore_preserves_badgeWellFormed endpointId caller payload executingCore st
      hInv.2.2.1 hObjInv,
    -- WS-RR RR3.3: `blockedThreadsPendingMessageConsistent` **established** from the pre-state.
    endpointCallOnCore_preserves_blockedThreadsPendingMessageConsistent endpointId caller payload
      executingCore st hObjInv hInv.blockedThreadsPendingMessageConsistent,
    -- IPC de-threading D5: `blockedThreadTimeoutConsistent` **established** from `allTimeoutBudgetsNone`.
    endpointCallOnCore_preserves_blockedThreadTimeoutConsistent endpointId caller payload executingCore st hObjInv hAllBudgetsNone,
    -- IPC de-threading D7: derive `donationChainAcyclic` from the post-state
    -- `donationOwnerValid` via the subsumption lemma; D6: `donationBudgetTransfer` and
    -- `donationOwnerUnique` ride the `sameSchedContextBindings` frame.
    donationOwnerValid_implies_donationChainAcyclic _ hDOVest, hDOVest,
    donationBudgetTransfer_of_sameSchedContextBindings
      (endpointCallOnCore_sameSchedContextBindings endpointId caller payload executingCore st hObjInv)
      hInv.donationBudgetTransfer,
    ⟨endpointCallOnCore_preserves_replyCallerLinkageReciprocal endpointId caller payload executingCore
       st hObjInv hInv.replyCallerLinkage.1 hQHBC hCallerNotReply,
     endpointCallOnCore_establishes_blockedOnReplyHasReplyObject endpointId caller payload
      executingCore st hInv.replyCallerLinkage.2 hObjInv⟩,
    -- IPC de-threading D3: **establish** PRR from the pre-state.
    endpointCallOnCore_preserves_pendingReceiveReplyWellFormed endpointId caller payload executingCore st
      hObjInv hInv.pendingReceiveReplyWellFormed hCallerNotRecv,
    donationOwnerUnique_of_sameSchedContextBindings
      (endpointCallOnCore_sameSchedContextBindings endpointId caller payload executingCore st hObjInv)
      hInv.donationOwnerUnique,
    notificationBindingReciprocal.of_kindPreservingWrite
      (endpointCallOnCore_kindPreservingWrite endpointId caller payload executingCore st hObjInv)
      hInv.notificationBindingReciprocal⟩

-- ============================================================================
-- WS-SM SM6.D: per-core IPC bundle preservation for the cross-core call
-- ============================================================================
--
-- The SMP flagship of SM6.D.2: the live cross-core `.call` transition
-- preserves EVERY core's view of the IPC invariant bundle
-- (`ipcInvariantFull_perCore`, SM6.D.1).  Every conjunct rides the
-- SM6.A whole-bundle theorem (`endpointCallOnCore_preserves_ipcInvariantFull`)
-- through the SM6.D.1 exact-decomposition bridges.  No idle-core assumption
-- anywhere.

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D.2 (cross-core call, the SMP flagship): the live cross-core
`.call` transition preserves EVERY core's view of the IPC invariant
bundle.  From the ∀-core pre-state bundle, the post-state satisfies
`ipcInvariantFull_perCore` on the executing core, the receiver's home
core, and every bystander core alike. -/
theorem endpointCallOnCore_preserves_ipcInvariantFull_perCore
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st st' : SystemState)
    (hInv : ipcInvariantFull_smp st) (hObjInv : st.objects.invExt)
    (hRings : waitRingsConsistent st)
    (hStep : (endpointCallOnCore endpointId caller payload executingCore st).1 = st')
    (hAllBudgetsNone : allTimeoutBudgetsNone st)
    (hCallerNotRecv : ∀ (tcb : TCB), st.getTcb? caller = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    (hCallerNotReply : ∀ (tcb : TCB), st.getTcb? caller = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (c : CoreId) :
    ipcInvariantFull_perCore st' c :=
  ipcInvariantFull_perCore_of_full
    (endpointCallOnCore_preserves_ipcInvariantFull endpointId caller payload executingCore st st'
      (ipcInvariantFull_of_smp hInv) hObjInv hRings hStep hAllBudgetsNone hCallerNotRecv
      (fun tcb hRaw => hCallerNotReply tcb ((getTcb?_eq_some_iff st caller tcb).mpr hRaw)))

-- ============================================================================
-- WS-RR RR7.4: observer atomicity for the call
--
-- The last of the five instantiations register §4 finding 7 names as missing.
-- `endpointCallOnCore_atomic_under_lockSet` is a `rfl` instance of the
-- body-agnostic `lockSet_atomic_under_2pl`, true of any action; this is the
-- substantive form, at the observable the rendezvous actually writes.
-- ============================================================================

/-- **WS-RR RR7.4** (**WS-LS LS2.1**: over the pair, hypothesis-free): under its
declared footprint the cross-core endpoint call is observationally atomic — the
bracketed run shows every thread's IPC state exactly as the transition's own
effect leaves it.  No partially-locked intermediate — a caller already blocked
while the receiver has not yet been woken, say — is ever observable.

Stated for **every** thread, so it covers the receiver (the decisive observer
the finding names), the caller, and any bystander, without a judgement call
about which participant the rendezvous's decisive observable is.

The `invExt` hypothesis and the acquire-fold conjunct (the observer unchanged
by the growing phase) are dropped because the growing phase no longer touches
the kernel state — a strengthening (plan O6). -/
theorem endpointCallOnCore_observer_atomic
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (cnRoot : SeLe4n.ObjId)
    (receiver? : Option SeLe4n.ThreadId) (donatedSc? : Option SeLe4n.SchedContextId)
    (replyId? : Option SeLe4n.ReplyId) (observed : SeLe4n.ThreadId)
    (s : LockedSystemState) :
    threadIpcStateObserver observed
        (withLockSet (lockSet_endpointCall caller cnRoot endpointId receiver? donatedSc?
            replyId?)
          executingCore (endpointCallOnCore endpointId caller payload executingCore) s).1.kernel
      = threadIpcStateObserver observed
          (endpointCallOnCore endpointId caller payload executingCore s.kernel).1 :=
  lockSet_observer_atomic _ executingCore _ s _

end SeLe4n.Kernel
