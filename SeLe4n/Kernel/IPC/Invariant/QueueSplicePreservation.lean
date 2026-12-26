-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Invariant.EndpointPreservation
import SeLe4n.Kernel.IPC.Invariant.Structural.PerOperation
import SeLe4n.Kernel.IPC.Invariant.Structural.DualQueueMembership
import SeLe4n.Kernel.IPC.DualQueue.RemoveInPlace

/-!
# WS-WQ: an endpoint ring write carries the IPC bundle

Every write to an endpoint's wait ring — the rendezvous pop, the enqueue, and
the constant-time removal behind cancellation, timeout and bound-notification
delivery — rewrites the endpoint and the ring links of at most a few threads,
and nothing else (`EndpointRingWrite`).  No conjunct of `ipcInvariantFull`
reads a ring link, so one theorem, `EndpointRingWrite.ipcInvariantFull`, carries
the whole bundle across every such write, and the removal's own statements are
instances of it.

A removal does not touch the removed thread's `ipcState`; the store that follows
it does, and `storeTcbReceiveComplete_preserves_ipcInvariantFull` is that store's
side.  Since the queue-membership conjunct went with the dual queue, the pair
composes through the full bundle with no relaxed intermediate.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **A step that keeps every budget-carrying thread's budget and blocking
state, and every scheduling context, keeps `blockedThreadTimeoutConsistent`.**
The conjunct reads only those: a thread with a budget names a context that
exists, and is blocked. -/
theorem blockedThreadTimeoutConsistent_of_rewrites {st st' : SystemState}
    (hPre : blockedThreadTimeoutConsistent st)
    (hTcb : ∀ (t : SeLe4n.ThreadId) (tcb' : TCB) (scId : SeLe4n.SchedContextId),
      st'.objects[t.toObjId]? = some (.tcb tcb') → tcb'.timeoutBudget = some scId →
      ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb) ∧ tcb.timeoutBudget = some scId ∧
        tcb.ipcState = tcb'.ipcState)
    (hSc : ∀ (o : SeLe4n.ObjId) (sc : SeLe4n.Kernel.SchedContext),
      st.objects[o]? = some (.schedContext sc) →
      ∃ sc', st'.objects[o]? = some (.schedContext sc')) :
    blockedThreadTimeoutConsistent st' := by
  intro t tcb' scId hT hB
  obtain ⟨tcb, h0, hB0, hI⟩ := hTcb t tcb' scId hT hB
  obtain ⟨⟨sc, hSc0⟩, hBlk⟩ := hPre t tcb scId h0 hB0
  exact ⟨hSc _ sc hSc0, hI ▸ hBlk⟩

/-- **The receive-completing store keeps `blockedThreadTimeoutConsistent`** when
the thread it makes `.ready` carries no budget: every other thread is the
pre-state's, and the store writes a thread, not a scheduling context. -/
theorem storeTcbReceiveComplete_preserves_blockedThreadTimeoutConsistent
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hBudget : ∀ (tcb : TCB), st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.timeoutBudget = none)
    (hPre : blockedThreadTimeoutConsistent st)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st') :
    blockedThreadTimeoutConsistent st' := by
  obtain ⟨tcbT, hTcbT⟩ : ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) := by
    unfold storeTcbReceiveComplete modifyTcb at hStep
    cases hL : lookupTcb st tid with
    | none => simp [hL] at hStep
    | some tcb => exact ⟨tcb, lookupTcb_some_objects st tid tcb hL⟩
  refine blockedThreadTimeoutConsistent_of_rewrites hPre ?_ ?_
  · intro t tcb' scId hT hB
    by_cases hk : t.toObjId = tid.toObjId
    · obtain ⟨tcb, h0, hb⟩ :=
        storeTcbReceiveComplete_timeoutBudgetFrame st st' tid msg hObjInv hStep t tcb' hT
      rw [hk] at h0
      rw [hBudget tcb h0] at hb
      rw [← hb] at hB
      cases hB
    · rw [storeTcbReceiveComplete_preserves_objects_ne st st' tid msg _ hk hObjInv hStep] at hT
      exact ⟨tcb', hT, hB, rfl⟩
  · intro o sc hO
    have hk : o ≠ tid.toObjId := by intro h; rw [h, hTcbT] at hO; cases hO
    rw [← storeTcbReceiveComplete_preserves_objects_ne st st' tid msg _ hk hObjInv hStep] at hO
    exact ⟨sc, hO⟩

/-- `storeTcbReceiveComplete_preserves_blockedThreadTimeoutConsistent` for the store of a thread a signal wakes (`storeTcbSignalBoundWoken`). -/
theorem storeTcbSignalBoundWoken_preserves_blockedThreadTimeoutConsistent
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hBudget : ∀ (tcb : TCB), st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.timeoutBudget = none)
    (hPre : blockedThreadTimeoutConsistent st)
    (hStep : storeTcbSignalBoundWoken st tid badge = .ok st') :
    blockedThreadTimeoutConsistent st' := by
  obtain ⟨tcbT, hTcbT⟩ : ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) := by
    unfold storeTcbSignalBoundWoken modifyTcb at hStep
    cases hL : lookupTcb st tid with
    | none => simp [hL] at hStep
    | some tcb => exact ⟨tcb, lookupTcb_some_objects st tid tcb hL⟩
  refine blockedThreadTimeoutConsistent_of_rewrites hPre ?_ ?_
  · intro t tcb' scId hT hB
    by_cases hk : t.toObjId = tid.toObjId
    · obtain ⟨tcb, h0, hb⟩ :=
        storeTcbSignalBoundWoken_timeoutBudgetFrame st st' tid badge hObjInv hStep t tcb' hT
      rw [hk] at h0
      rw [hBudget tcb h0] at hb
      rw [← hb] at hB
      cases hB
    · rw [storeTcbSignalBoundWoken_preserves_objects_ne st st' tid badge _ hk hObjInv hStep] at hT
      exact ⟨tcb', hT, hB, rfl⟩
  · intro o sc hO
    have hk : o ≠ tid.toObjId := by intro h; rw [h, hTcbT] at hO; cases hO
    rw [← storeTcbSignalBoundWoken_preserves_objects_ne st st' tid badge _ hk hObjInv hStep] at hO
    exact ⟨sc, hO⟩

/-- WS-RR RR7.22: every post-state TCB of a splice came from a pre-state TCB
with the same `ipcState`.

The queue-link writes rewrite three fields and the endpoint write is not a TCB
write at all, so no thread's blocking state moves.  Stated as its own relation
because two conjuncts below need it and because it has the `refl`/`trans` shape
`endpointQueueRemoveDual_carry` consumes. -/
def ipcStateFrame (st st' : SystemState) : Prop :=
  ∀ (t : SeLe4n.ThreadId) (tcb' : TCB),
    st'.objects[t.toObjId]? = some (.tcb tcb') →
    ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState

theorem ipcStateFrame.refl (st : SystemState) : ipcStateFrame st st :=
  fun _ tcb' h => ⟨tcb', h, rfl⟩

theorem ipcStateFrame.trans {st st' st'' : SystemState}
    (h1 : ipcStateFrame st st') (h2 : ipcStateFrame st' st'') : ipcStateFrame st st'' := by
  intro t tcb'' h
  obtain ⟨tcb', h', hEq'⟩ := h2 t tcb'' h
  obtain ⟨tcb, hPre, hEq⟩ := h1 t tcb' h'
  exact ⟨tcb, hPre, hEq.trans hEq'⟩

/-- WS-RR RR7.22: an endpoint write is not a TCB write, so it frames every
thread's `ipcState`. -/
theorem storeObject_endpoint_ipcStateFrame
    (st st' : SystemState) (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid (.endpoint ep) st = .ok ((), st')) :
    ipcStateFrame st st' := by
  intro t tcb' hTcb'
  by_cases hEq : t.toObjId = oid
  · rw [hEq, storeObject_objects_eq st st' oid (.endpoint ep) hObjInv hStore] at hTcb'
    exact absurd (Option.some.inj hTcb') (by simp)
  · rw [storeObject_objects_ne st st' oid t.toObjId (.endpoint ep) hEq hObjInv hStore] at hTcb'
    exact ⟨tcb', hTcb', rfl⟩

/-- WS-WQ: an endpoint ring write frames every thread's `ipcState`. -/
theorem EndpointRingWrite.ipcStateFrame {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hObjInv : st.objects.invExt) :
    SeLe4n.Kernel.ipcStateFrame st st' := fun _ _ h =>
  w.tcb_field_backward hObjInv TCB.ipcState (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) h

/-- WS-WQ: an endpoint ring write keeps `blockedThreadTimeoutConsistent`
outright: it keeps every thread's budget and blocking state, and every
scheduling context. -/
theorem EndpointRingWrite.blockedThreadTimeoutConsistent {st st' : SystemState}
    {e : SeLe4n.ObjId} (w : EndpointRingWrite st st' e) (hObjInv : st.objects.invExt)
    (h : SeLe4n.Kernel.blockedThreadTimeoutConsistent st) :
    SeLe4n.Kernel.blockedThreadTimeoutConsistent st' :=
  blockedThreadTimeoutConsistent_of_rewrites h
    (fun _ _ _ hT hB => by
      obtain ⟨t0, h0, he⟩ := w.tcb_field_backward hObjInv (fun t => (t.timeoutBudget, t.ipcState))
        (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) hT
      exact ⟨t0, h0, (congrArg Prod.fst he).trans hB, congrArg Prod.snd he⟩)
    (fun _ sc hO => ⟨sc, (w.other_eq hObjInv (fun _ h => by cases h) (fun _ h => by cases h)).mpr hO⟩)

/-- **WS-WQ: an endpoint ring write carries the whole IPC bundle.**  No conjunct
reads a ring link or an endpoint's head word, so each is the write's frame of
what that conjunct does read. -/
theorem EndpointRingWrite.ipcInvariantFull {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hObjInv : st.objects.invExt)
    (h : SeLe4n.Kernel.ipcInvariantFull st) : SeLe4n.Kernel.ipcInvariantFull st' := by
  have hSame := w.sameSchedContextBindings hObjInv
  have hDOV := donationOwnerValid_of_frames hSame (w.donationOwnerFrame hObjInv)
    h.donationOwnerValid
  exact ⟨fun oid ntfn hN => h.ipcInvariant oid ntfn (w.notification_backward hObjInv hN),
    w.pendingMessagesSatisfy hObjInv h.allPendingMessagesBounded,
    w.badgeWellFormed hObjInv h.badgeWellFormed,
    w.blockedThreadsPendingMessageConsistent hObjInv h.blockedThreadsPendingMessageConsistent,
    w.blockedThreadTimeoutConsistent hObjInv h.blockedThreadTimeoutConsistent,
    donationOwnerValid_implies_donationChainAcyclic st' hDOV, hDOV,
    donationBudgetTransfer_of_sameSchedContextBindings hSame h.donationBudgetTransfer,
    ⟨replyCallerLinkageReciprocal_of_frame (w.replyLinkageFrame hObjInv)
        h.replyCallerLinkage.1,
      w.blockedOnReplyHasReplyObject hObjInv h.replyCallerLinkage.2⟩,
    w.pendingReceiveReplyWellFormed hObjInv h.pendingReceiveReplyWellFormed,
    donationOwnerUnique_of_sameSchedContextBindings hSame h.donationOwnerUnique,
    notificationBindingReciprocal.of_kindPreservingWrite (w.kind hObjInv)
      h.notificationBindingReciprocal⟩

-- ============================================================================
-- The removal
-- ============================================================================

section Removal

variable (st st' : SystemState) (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
  (tid : SeLe4n.ThreadId) (hObjInv : st.objects.invExt)
  (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st'))

include hObjInv hStep

/-- The removal rebinds no SchedContext. -/
theorem endpointQueueRemoveDual_sameSchedContextBindings : sameSchedContextBindings st st' :=
  (endpointQueueRemoveDual_ringWrite hStep).sameSchedContextBindings hObjInv

/-- The removal is a kind-preserving write. -/
theorem endpointQueueRemoveDual_kindPreservingWrite : kindPreservingWrite st st' :=
  (endpointQueueRemoveDual_ringWrite hStep).kind hObjInv

/-- The removal frames the donation-owner reading. -/
theorem endpointQueueRemoveDual_donationOwnerFrame : donationOwnerFrame st st' :=
  (endpointQueueRemoveDual_ringWrite hStep).donationOwnerFrame hObjInv

/-- The removal frames every thread's timeout budget. -/
theorem endpointQueueRemoveDual_timeoutBudgetFrame : timeoutBudgetFrame st st' :=
  (endpointQueueRemoveDual_ringWrite hStep).timeoutBudgetFrame hObjInv

/-- The removal creates, destroys and rewrites no Reply object, and moves no
thread's reply link. -/
theorem endpointQueueRemoveDual_replyLinkageFrame : replyLinkageFrame st st' :=
  (endpointQueueRemoveDual_ringWrite hStep).replyLinkageFrame hObjInv

/-- The removal frames every thread's `ipcState`. -/
theorem endpointQueueRemoveDual_ipcStateFrame : ipcStateFrame st st' :=
  (endpointQueueRemoveDual_ringWrite hStep).ipcStateFrame hObjInv

/-- The removal keeps `blockedThreadTimeoutConsistent` outright. -/
theorem endpointQueueRemoveDual_preserves_blockedThreadTimeoutConsistent
    (hInv : blockedThreadTimeoutConsistent st) : blockedThreadTimeoutConsistent st' :=
  (endpointQueueRemoveDual_ringWrite hStep).blockedThreadTimeoutConsistent hObjInv hInv

/-- The removal keeps `donationOwnerValid`. -/
theorem endpointQueueRemoveDual_preserves_donationOwnerValid
    (hInv : donationOwnerValid st) : donationOwnerValid st' :=
  donationOwnerValid_of_frames
    (endpointQueueRemoveDual_sameSchedContextBindings st st' endpointId isReceiveQ tid hObjInv hStep)
    (endpointQueueRemoveDual_donationOwnerFrame st st' endpointId isReceiveQ tid hObjInv hStep)
    hInv

/-- **The removal carries the whole IPC bundle**, with no hypothesis about the
removed thread's neighbours: the ring closes the gap in place. -/
theorem endpointQueueRemoveDual_preserves_ipcInvariantFull
    (hInv : ipcInvariantFull st) : ipcInvariantFull st' :=
  (endpointQueueRemoveDual_ringWrite hStep).ipcInvariantFull hObjInv hInv

end Removal

/-- The bare removal (the timeout path) carries the bundle the same way. -/
theorem endpointQueueRemove_preserves_ipcInvariantFull
    {st stS : SystemState} {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {tid : SeLe4n.ThreadId}
    (hObjInv : st.objects.invExt) (hInv : ipcInvariantFull st)
    (hStep : endpointQueueRemove endpointId isReceiveQ tid st = .ok stS) :
    ipcInvariantFull stS :=
  (endpointQueueRemove_ringWrite hStep).ipcInvariantFull hObjInv hInv

-- ============================================================================
-- The store that follows a removal
-- ============================================================================

/-- **The receive-completing store keeps the IPC bundle.**

`storeTcbReceiveComplete st tid msg` rewrites exactly `tid`'s TCB (`ipcState :=
.ready`, the delivered message, and the cleared server-first stash), and it is
the step that follows a removal from a wait ring.

* `hMsgBounded`: the delivered message is bounded.
* `hNoBudget`: `tid` carries no timeout budget, so making it `.ready` keeps
  `blockedThreadTimeoutConsistent`'s "is blocked" clause.
* `hNotReply`: `tid` was not `.blockedOnReply`, so no donation owner is made
  `.ready`.

`tid` holding no reply object is derived: the bundle's
`replyCallerLinkageReciprocal` sends a `replyObject` to a Reply whose `caller`
is `.blockedOnReply`, which `hNotReply` forbids. -/
theorem storeTcbReceiveComplete_preserves_ipcInvariantFull
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hMsgBounded : ∀ m, msg = some m → m.bounded)
    (hNoBudget : ∀ (tcb : TCB), st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.timeoutBudget = none)
    (hNotReply : ∀ (tcb : TCB), st.objects[tid.toObjId]? = some (.tcb tcb) →
      ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hInv : ipcInvariantFull st)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st') :
    ipcInvariantFull st' := by
  obtain ⟨hIpc, hBounded, hBadge, hPend, hTimeout, _hAcyc, hOwnerValid, hBudget,
    hReplyLink, hStash, hUnique, hNBR⟩ := hInv
  -- `tid` carries no reply object: a `replyObject` forces a reciprocal `caller`
  -- back-link, and the backward clause makes that caller `.blockedOnReply` —
  -- which `hNotReply` denies.
  have hUnlinked : ∀ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.replyObject = none := by
    intro tcb hTcb
    cases hR : tcb.replyObject with
    | none => rfl
    | some rid =>
      obtain ⟨r, hr, hCaller⟩ := hReplyLink.1.1 tid tcb rid hTcb hR
      obtain ⟨tcb2, hTcb2, _, ep, hBlocked⟩ := hReplyLink.1.2 rid r tid hr hCaller
      rw [hTcb] at hTcb2
      have hEq : tcb2 = tcb := (KernelObject.tcb.inj (Option.some.inj hTcb2)).symm
      exact ((hNotReply tcb hTcb ep) (by rw [← hEq]; exact hBlocked)).elim
  have hSame := storeTcbReceiveComplete_sameSchedContextBindings st st' tid msg hObjInv hStep
  have hOwnerFrame :=
    storeTcbReceiveComplete_donationOwnerFrame st st' tid msg hNotReply hObjInv hStep
  have hOwnerValid' : donationOwnerValid st' :=
    donationOwnerValid_of_frames hSame hOwnerFrame hOwnerValid
  exact ⟨storeTcbReceiveComplete_preserves_ipcInvariant st st' tid msg hIpc hObjInv hStep,
    storeTcbReceiveComplete_preserves_allPendingMessagesBounded st st' tid msg hMsgBounded
      hObjInv hStep hBounded,
    storeTcbReceiveComplete_preserves_badgeWellFormed st st' tid msg hBadge hObjInv hStep,
    storeTcbReceiveComplete_preserves_blockedThreadsPendingMessageConsistent st st' tid msg
      hObjInv hStep hPend,
    storeTcbReceiveComplete_preserves_blockedThreadTimeoutConsistent st st' tid msg hObjInv
      hNoBudget hTimeout hStep,
    donationOwnerValid_implies_donationChainAcyclic st' hOwnerValid',
    hOwnerValid',
    donationBudgetTransfer_of_sameSchedContextBindings hSame hBudget,
    ⟨replyCallerLinkageReciprocal_of_frame
        (storeTcbReceiveComplete_replyLinkageFrame_of_unlinked st st' tid msg hUnlinked
          hObjInv hStep)
        hReplyLink.1,
      storeTcbReceiveComplete_nonBlocked_preserves_blockedOnReplyHasReplyObject st st' tid msg
        hObjInv hReplyLink.2 hStep⟩,
    storeTcbReceiveComplete_preserves_pendingReceiveReplyWellFormed st st' tid msg hObjInv
      hStash hStep,
    donationOwnerUnique_of_sameSchedContextBindings hSame hUnique,
    notificationBindingReciprocal.of_kindPreservingWrite
      (storeTcbReceiveComplete_kindPreservingWrite hObjInv hStep) hNBR⟩

/-- `storeTcbReceiveComplete_preserves_ipcInvariantFull` for the store of a thread a signal wakes (`storeTcbSignalBoundWoken`). -/
theorem storeTcbSignalBoundWoken_preserves_ipcInvariantFull
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hNoBudget : ∀ (tcb : TCB), st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.timeoutBudget = none)
    (hNotReply : ∀ (tcb : TCB), st.objects[tid.toObjId]? = some (.tcb tcb) →
      ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hInv : ipcInvariantFull st)
    (hStep : storeTcbSignalBoundWoken st tid badge = .ok st') :
    ipcInvariantFull st' := by
  obtain ⟨hIpc, hBounded, hBadge, hPend, hTimeout, _hAcyc, hOwnerValid, hBudget,
    hReplyLink, hStash, hUnique, hNBR⟩ := hInv
  -- `tid` carries no reply object: a `replyObject` forces a reciprocal `caller`
  -- back-link, and the backward clause makes that caller `.blockedOnReply` —
  -- which `hNotReply` denies.
  have hUnlinked : ∀ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.replyObject = none := by
    intro tcb hTcb
    cases hR : tcb.replyObject with
    | none => rfl
    | some rid =>
      obtain ⟨r, hr, hCaller⟩ := hReplyLink.1.1 tid tcb rid hTcb hR
      obtain ⟨tcb2, hTcb2, _, ep, hBlocked⟩ := hReplyLink.1.2 rid r tid hr hCaller
      rw [hTcb] at hTcb2
      have hEq : tcb2 = tcb := (KernelObject.tcb.inj (Option.some.inj hTcb2)).symm
      exact ((hNotReply tcb hTcb ep) (by rw [← hEq]; exact hBlocked)).elim
  have hSame := storeTcbSignalBoundWoken_sameSchedContextBindings st st' tid badge hObjInv hStep
  have hOwnerFrame :=
    storeTcbSignalBoundWoken_donationOwnerFrame st st' tid badge hNotReply hObjInv hStep
  have hOwnerValid' : donationOwnerValid st' :=
    donationOwnerValid_of_frames hSame hOwnerFrame hOwnerValid
  exact ⟨storeTcbSignalBoundWoken_preserves_ipcInvariant st st' tid badge hIpc hObjInv hStep,
    storeTcbSignalBoundWoken_preserves_allPendingMessagesBounded st st' tid badge
      hObjInv hStep hBounded,
    storeTcbSignalBoundWoken_preserves_badgeWellFormed st st' tid badge hBadge hObjInv hStep,
    storeTcbSignalBoundWoken_preserves_blockedThreadsPendingMessageConsistent st st' tid badge
      hObjInv hStep hPend,
    storeTcbSignalBoundWoken_preserves_blockedThreadTimeoutConsistent st st' tid badge hObjInv
      hNoBudget hTimeout hStep,
    donationOwnerValid_implies_donationChainAcyclic st' hOwnerValid',
    hOwnerValid',
    donationBudgetTransfer_of_sameSchedContextBindings hSame hBudget,
    ⟨replyCallerLinkageReciprocal_of_frame
        (storeTcbSignalBoundWoken_replyLinkageFrame_of_unlinked st st' tid badge hUnlinked
          hObjInv hStep)
        hReplyLink.1,
      storeTcbSignalBoundWoken_nonBlocked_preserves_blockedOnReplyHasReplyObject st st' tid badge
        hObjInv hReplyLink.2 hStep⟩,
    storeTcbSignalBoundWoken_preserves_pendingReceiveReplyWellFormed st st' tid badge hObjInv
      hStash hStep,
    donationOwnerUnique_of_sameSchedContextBindings hSame hUnique,
    notificationBindingReciprocal.of_kindPreservingWrite
      (storeTcbSignalBoundWoken_kindPreservingWrite hObjInv hStep) hNBR⟩

/-- Notification binding reciprocity reads the object store only. -/
theorem notificationBindingReciprocal_of_storeAgrees {st st' : SystemState}
    (hA : objectStoreAgrees st st')
    (h : notificationBindingReciprocal st) : notificationBindingReciprocal st' :=
  notificationBindingReciprocal.of_codes (.of_getElem_eq hA) h

/-- WS-OD OD1.3: **the whole bundle transfers across pointwise store
agreement.**  Every conjunct reads the object store and nothing else, so the
scheduler may differ. -/
theorem ipcInvariantFull_of_storeAgrees {st st' : SystemState}
    (hA : objectStoreAgrees st st')
    (h : ipcInvariantFull st) : ipcInvariantFull st' :=
  ⟨ipcInvariant_of_storeAgrees hA h.ipcInvariant,
   allPendingMessagesBounded_of_storeAgrees hA h.allPendingMessagesBounded,
   badgeWellFormed_of_storeAgrees hA h.badgeWellFormed,
   blockedThreadsPendingMessageConsistent_of_storeAgrees hA
     h.blockedThreadsPendingMessageConsistent,
   blockedThreadTimeoutConsistent_of_storeAgrees hA h.blockedThreadTimeoutConsistent,
   donationChainAcyclic_of_storeAgrees hA h.donationChainAcyclic,
   donationOwnerValid_of_storeAgrees hA h.donationOwnerValid,
   donationBudgetTransfer_of_storeAgrees hA h.donationBudgetTransfer,
   replyCallerLinkage_of_storeAgrees hA h.replyCallerLinkage,
   pendingReceiveReplyWellFormed_of_storeAgrees hA h.pendingReceiveReplyWellFormed,
   donationOwnerUnique_of_storeAgrees hA h.donationOwnerUnique,
   notificationBindingReciprocal_of_storeAgrees hA h.notificationBindingReciprocal⟩

open SeLe4n.Kernel.RobinHood in
/-- WS-OD OD1.3: `invExt` survives an insert, so a chain of them can be read
one step at a time. -/
theorem objects_insert_invExt {t : ObjectStore}
    (hExt : t.invExt) (k : SeLe4n.ObjId) (v : KernelObject) :
    (t.insert k v).invExt :=
  ObjectStore.invExt_insert t k v hExt

/-- WS-OD OD1.3: the four fields a *timeout* stages on top of a
receive-completing rewrite.

`abortPendingIpcOnEndpoint` clears the aborted thread's IPC state exactly as a
completed receive does — `.ready`, no parked message, no stashed reply — and
then says the four things a timeout means: the budget is gone, the thread is
runnable, the timed-out flag is set, and the return frame carries
`.ipcTimeout`.  It also retires the fault record (WS-ZA ZA6.22), as every
cancellation restore does; no conjunct reads it.

Naming that increment is what lets the abort **reuse**
`storeTcbReceiveComplete_preserves_ipcInvariantFull` rather than re-prove the
bundle conjunct by conjunct: of the four
fields, `timeoutBudget` is the only one any bundle conjunct reads, and this
update sets it to `none`. -/
noncomputable def timeoutStagedTcb (tcb : TCB) : TCB :=
  { tcb.setPendingFault none with
    timeoutBudget := none
    timedOut := true
    registerContext := tcb.registerContext.stageReturnFrame Architecture.timeoutFrame }

@[simp] theorem timeoutStagedTcb_ipcState (tcb : TCB) :
    (timeoutStagedTcb tcb).ipcState = tcb.ipcState := rfl
@[simp] theorem timeoutStagedTcb_pendingMessage (tcb : TCB) :
    (timeoutStagedTcb tcb).pendingMessage = tcb.pendingMessage := rfl
@[simp] theorem timeoutStagedTcb_pendingReceiveReply (tcb : TCB) :
    (timeoutStagedTcb tcb).pendingReceiveReply = tcb.pendingReceiveReply := rfl
@[simp] theorem timeoutStagedTcb_replyObject (tcb : TCB) :
    (timeoutStagedTcb tcb).replyObject = tcb.replyObject := rfl
@[simp] theorem timeoutStagedTcb_schedContextBinding (tcb : TCB) :
    (timeoutStagedTcb tcb).schedContextBinding = tcb.schedContextBinding := rfl
@[simp] theorem timeoutStagedTcb_timeoutBudget (tcb : TCB) :
    (timeoutStagedTcb tcb).timeoutBudget = none := rfl

/-- WS-OD OD1.3: the abort's TCB value **is** the receive-completing value with
the timeout increment staged on top — definitionally, so the split is a way of
reading one record update rather than a second one. -/
theorem abortStagedTcb_eq (tcb : TCB) :
    TCB.withReturnFrame
        ((TCB.setIpcState (TCB.setPendingFault { tcb with
           pendingMessage := none
           timeoutBudget := none
           timedOut := true
           pendingReceiveReplyCode := 0 } none) .ready))
        Architecture.timeoutFrame
      = timeoutStagedTcb
          ((TCB.setIpcState { tcb with
             pendingMessage := none
             pendingReceiveReplyCode := 0 } .ready)) := rfl

/-- **WS-OD OD1.3 — the timeout increment preserves the whole bundle.**

`abortPendingIpcOnEndpoint`'s TCB rewrite is the receive-completing rewrite with
this increment staged on top (`abortStagedTcb_eq`), so this is the second half's
carriage.  No conjunct but one reads the four fields it writes; that one,
`blockedThreadTimeoutConsistent`, reads `timeoutBudget` — the one the
increment sets to `none` — and comes from `allTimeoutBudgetsNone`, the
discipline every bundle theorem in this family already carries.

The pre-state thread is `.ready` because the receive-completing store made it
so.  That is what makes the reply-linkage and donation-owner side conditions
*vacuous* rather than assumed: a `.ready` thread is not `.blockedOnReply`. -/
theorem timeoutStaging_preserves_ipcInvariantFull
    {st st' : SystemState} {tid : SeLe4n.ThreadId} {tcb : TCB}
    (hObjInv : st.objects.invExt)
    (hPre : st.getTcb? tid = some tcb)
    (hReady : tcb.ipcState = .ready)
    (hAllNone : allTimeoutBudgetsNone st)
    (hStore : storeObject tid.toObjId (.tcb (timeoutStagedTcb tcb)) st = .ok ((), st'))
    (h : ipcInvariantFull st) : ipcInvariantFull st' := by
  have hRaw := (SystemState.getTcb?_eq_some_iff st tid tcb).mp hPre
  have hAt := storeObject_objects_eq st st' tid.toObjId
    (.tcb (timeoutStagedTcb tcb)) hObjInv hStore
  have hOff : ∀ k, k ≠ tid.toObjId → st'.objects[k]? = st.objects[k]? :=
    fun k hk => storeObject_objects_ne st st' tid.toObjId k _ hk hObjInv hStore
  have hBudget : tcb.timeoutBudget = none := hAllNone tid tcb hRaw
  -- The staged thread is `.ready`, so it is not `.blockedOnReply`.
  have hStagedReady : (timeoutStagedTcb tcb).ipcState = .ready := by
    rw [timeoutStagedTcb_ipcState]; exact hReady
  -- Backward TCB view: every post-state TCB has a pre-state counterpart whose
  -- bundle-read fields agree.
  have hBwd : ∀ (k : SeLe4n.ObjId) (t : TCB), st'.objects[k]? = some (.tcb t) →
      ∃ t0, st.objects[k]? = some (.tcb t0) ∧ t.ipcState = t0.ipcState ∧
        t.pendingMessage = t0.pendingMessage := by
    intro k t hk
    by_cases hEq : k = tid.toObjId
    · subst hEq; rw [hAt] at hk
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hk)
      exact ⟨tcb, hRaw, rfl, rfl⟩
    · rw [hOff k hEq] at hk; exact ⟨t, hk, rfl, rfl⟩
  -- Every non-TCB kind is untouched: the store writes a TCB at a TCB key.
  have hOtherKind : ∀ (k : SeLe4n.ObjId) (o : KernelObject), (∀ t, o ≠ .tcb t) →
      (st'.objects[k]? = some o ↔ st.objects[k]? = some o) := by
    intro k o hNotTcb
    by_cases hEq : k = tid.toObjId
    · subst hEq; rw [hAt, hRaw]
      constructor <;> · intro hc; cases hc; exact absurd rfl (hNotTcb _)
    · rw [hOff k hEq]
  -- The five reusable `storeObject_modifiedTcb_*` frames, all with `rfl`-shaped
  -- side conditions once the pre-state thread is known `.ready`.
  have hSame := storeObject_modifiedTcb_sameSchedContextBindings st st' tid.toObjId tcb
    (timeoutStagedTcb tcb) hRaw rfl hObjInv hStore
  have hOwnerFrame := storeObject_modifiedTcb_donationOwnerFrame st st' tid.toObjId tcb
    (timeoutStagedTcb tcb) hRaw (fun ep hc => by rw [hReady] at hc; cases hc)
    hObjInv hStore
  have hOwnerValid' : donationOwnerValid st' :=
    donationOwnerValid_of_frames hSame hOwnerFrame h.donationOwnerValid
  have hLinkFrame := storeObject_modifiedTcb_replyLinkageFrame st st' tid.toObjId tcb
    (timeoutStagedTcb tcb) hRaw rfl
    (fun _ ep hc => by rw [hReady] at hc; cases hc) hObjInv hStore
  have hAllNone' : allTimeoutBudgetsNone st' := by
    intro t tcbT hT
    by_cases hEq : t.toObjId = tid.toObjId
    · rw [hEq, hAt] at hT
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hT)
      exact timeoutStagedTcb_timeoutBudget tcb
    · rw [hOff t.toObjId hEq] at hT; exact hAllNone t tcbT hT
  refine ⟨?_, ?_, ?_, ?_,
    blockedThreadTimeoutConsistent_of_all_none st' hAllNone',
    donationOwnerValid_implies_donationChainAcyclic st' hOwnerValid',
    hOwnerValid',
    donationBudgetTransfer_of_sameSchedContextBindings hSame h.donationBudgetTransfer,
    ?_, ?_,
    donationOwnerUnique_of_sameSchedContextBindings hSame h.donationOwnerUnique, ?_⟩
  · exact storeObject_preserves_ipcInvariant_of_ne_notification st st' tid.toObjId _
      (fun _ => by simp) h.ipcInvariant hObjInv hStore
  · intro t tcbT msg hT hMsg
    obtain ⟨t0, h0, _, hM⟩ := hBwd t.toObjId tcbT hT
    exact h.allPendingMessagesBounded t t0 msg h0 (hM ▸ hMsg)
  · exact ⟨fun oid ntfn badge hLk hP =>
      h.badgeWellFormed.1 oid ntfn badge ((hOtherKind oid _ (fun _ => by simp)).mp hLk) hP,
     capabilityBadgesWellFormed_of_slotCap_back h.badgeWellFormed.2
       (slotCap_back_of_storeObject hObjInv hRaw hStore rfl)⟩
  · intro t tcbT hT
    obtain ⟨t0, h0, hI, hM⟩ := hBwd t.toObjId tcbT hT
    have := h.blockedThreadsPendingMessageConsistent t t0 h0
    rw [hI, hM]; exact this
  · exact ⟨replyCallerLinkageReciprocal_of_frame hLinkFrame h.replyCallerLinkage.1,
      storeObject_preserves_blockedOnReplyHasReplyObject st st' tid.toObjId _ hObjInv
        h.replyCallerLinkage.2
        (fun t ep hEq hBlk => by
          cases hEq; rw [hStagedReady] at hBlk; cases hBlk) hStore⟩
  · exact storeObject_tcb_preserves_pendingReceiveReplyWellFormed st st' tid tcb
      (timeoutStagedTcb tcb) hObjInv hPre h.pendingReceiveReplyWellFormed
      (fun rid hRid => by
        have := h.pendingReceiveReplyWellFormed.1 tid tcb rid hPre
          (by rw [← timeoutStagedTcb_pendingReceiveReply tcb]; exact hRid)
        exact this)
      (fun rid hRid t' tcb' hNe hT' hC => by
        exact hNe (h.pendingReceiveReplyWellFormed.2.1 t' tid tcb' tcb rid hT' hPre hC
          (by rw [← timeoutStagedTcb_pendingReceiveReply tcb]; exact hRid)))
      (fun rid hRid => h.pendingReceiveReplyWellFormed.2.2 tid tcb rid hPre
        (by rw [← timeoutStagedTcb_pendingReceiveReply tcb]; exact hRid))
      hStore
  · exact notificationBindingReciprocal.of_codes
      (sameNotificationBindings.of_storeObject_tcb (t' := timeoutStagedTcb tcb) hObjInv hRaw
        rfl hStore)
      h.notificationBindingReciprocal

end SeLe4n.Kernel
