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
the constant-time removal behind cancellation and bound-notification delivery — rewrites the endpoint and the ring links of at most a few threads,
and nothing else (`EndpointRingWrite`).  No conjunct of `ipcInvariantFull`
reads a ring link, so one theorem, `EndpointRingWrite.ipcInvariantFull`, carries
the whole bundle across every such write, and the removal's own statements are
instances of it.

A removal does not touch the removed thread's `ipcState`; the store that follows
it does, and `storeTcbSignalBoundWoken_preserves_ipcInvariantFull` is that
store's side.  Since the queue-membership conjunct went with the dual queue, the pair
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

/-- The store of a thread a signal wakes (`storeTcbSignalBoundWoken`) keeps
`blockedThreadTimeoutConsistent`. -/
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
`endpointQueueRemoveStep_carry` consumes. -/
def ipcStateFrame (st st' : SystemState) : Prop :=
  ∀ (t : SeLe4n.ThreadId) (tcb' : TCB),
    st'.objects[t.toObjId]? = some (.tcb tcb') →
    ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState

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
  (hStep : endpointQueueRemoveStep endpointId isReceiveQ tid st = .ok ((), st'))

include hObjInv hStep

/-- The removal rebinds no SchedContext. -/
theorem endpointQueueRemoveStep_sameSchedContextBindings : sameSchedContextBindings st st' :=
  (endpointQueueRemoveStep_ringWrite hStep).sameSchedContextBindings hObjInv

/-- The removal is a kind-preserving write. -/
theorem endpointQueueRemoveStep_kindPreservingWrite : kindPreservingWrite st st' :=
  (endpointQueueRemoveStep_ringWrite hStep).kind hObjInv

/-- The removal frames the donation-owner reading. -/
theorem endpointQueueRemoveStep_donationOwnerFrame : donationOwnerFrame st st' :=
  (endpointQueueRemoveStep_ringWrite hStep).donationOwnerFrame hObjInv

/-- The removal keeps `blockedThreadTimeoutConsistent` outright. -/
theorem endpointQueueRemoveStep_preserves_blockedThreadTimeoutConsistent
    (hInv : blockedThreadTimeoutConsistent st) : blockedThreadTimeoutConsistent st' :=
  (endpointQueueRemoveStep_ringWrite hStep).blockedThreadTimeoutConsistent hObjInv hInv

/-- The removal keeps `donationOwnerValid`. -/
theorem endpointQueueRemoveStep_preserves_donationOwnerValid
    (hInv : donationOwnerValid st) : donationOwnerValid st' :=
  donationOwnerValid_of_frames
    (endpointQueueRemoveStep_sameSchedContextBindings st st' endpointId isReceiveQ tid hObjInv hStep)
    (endpointQueueRemoveStep_donationOwnerFrame st st' endpointId isReceiveQ tid hObjInv hStep)
    hInv

end Removal

-- ============================================================================
-- The store that follows a removal
-- ============================================================================

/-- The store of a thread a signal wakes (`storeTcbSignalBoundWoken`) keeps the
whole IPC bundle. -/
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

/-- WS-OD OD1.3: `invExt` survives an insert, so a chain of them can be read
one step at a time. -/
theorem objects_insert_invExt {t : ObjectStore}
    (hExt : t.invExt) (k : SeLe4n.ObjId) (v : KernelObject) :
    (t.insert k v).invExt :=
  ObjectStore.invExt_insert t k v hExt

end SeLe4n.Kernel
