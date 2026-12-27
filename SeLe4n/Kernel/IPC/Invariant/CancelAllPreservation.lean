/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.Invariant.DispatchArmPreservation
import SeLe4n.Kernel.IPC.Invariant.CancelAllFrame
import SeLe4n.Kernel.IPC.Invariant.UnheldPopRunQueue
import SeLe4n.Kernel.IPC.Invariant.FinaliseLoanCoherence
import SeLe4n.Kernel.Lifecycle.Invariant.CancellationNotificationShape
import SeLe4n.Kernel.IPC.Invariant.CancellationBundle
import SeLe4n.Kernel.IPC.Invariant.SchedLinkFrame
import SeLe4n.Kernel.SchedContext.Invariant.NotificationLinkIpc

/-!
# The finalisation keeps the IPC invariants

WS-ZA ZA5.4 part 23: `finaliseFinalObject` cancels an endpoint's or a
notification's waiters and unbinds a notification before a final delete's
retire (`IPC/Operations/CancelAll.lean`).  This module proves that each cancel,
and so the whole finalisation, keeps the IPC bundle (`ipcInvariantFull`).

* **An endpoint waiter's cancel** is the pop of its queue's head
  (`endpointQueuePopHead`, which `storePopHead` is under the walk's guard), the
  receive-completing store with no message, the thread set to restart, and
  the wake of the now-`.ready` thread.  The pop leaves the bundle relaxed at the
  popped thread (`endpointQueuePopHead_establishes_ipcInvariantFullExceptMembership`),
  the store closes it (`storeTcbReceiveComplete_closes_exceptMembership`), the
  staging and the wake move nothing the bundle reads.
* **A notification waiter's cancel** is the cancellation's notification arm
  (`cancelIpcBlocking_notificationArm_preserves_ipcInvariantFull`), its one
  premise the walk's own check that the waiter is in no endpoint queue, and
  the wake.
* **The unbind** is `unbindNotification` (`unbindNotification_of_inPlace`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- §1  A waiter's IPC ended
-- ============================================================================

/-- A record whose state word is below `5` is blocked on no reply. -/
theorem TCB.not_blockedOnReply_of_code_lt (t : TCB) (h : t.ipcStateCode < 5)
    (e : SeLe4n.ObjId) : t.ipcState ≠ .blockedOnReply e := by
  intro he
  have := (TCB.ipcState_eq_iff_codes t _).mp he
  simp only [ThreadIpcState.codesAre, Bool.and_eq_true, decide_eq_true_eq] at this
  exact absurd this.1 (UInt64.not_le.mpr h)

/-- **A waiter's IPC ended keeps the bundle**: one thread `v`, held at `x`,
blocked on no reply and holding no timeout budget, rewritten to a `.ready`
record that holds no message and no stashed reply, with its bindings, budget,
reply link, slots and notification binding as they were.  No conjunct reads
anything else of it. -/
theorem updateTcb_endedWaiter_preserves_ipcInvariantFull (s : SystemState) (v : SeLe4n.ThreadId)
    (f : TCB → TCB) (x : TCB) (hInv : s.objects.invExt)
    (hT : s.objects[v.toObjId]? = some (.tcb x))
    (hNotReply : ∀ ep, x.ipcState ≠ .blockedOnReply ep) (hNoBudget : x.timeoutBudget = none)
    (hIpc : (f x).ipcState = .ready) (hStash : (f x).pendingReceiveReply = none)
    (hMsg : (f x).pendingMessage = none)
    (hBind : (f x).schedContextBinding = x.schedContextBinding)
    (hBudget : (f x).timeoutBudget = x.timeoutBudget)
    (hReply : (f x).replyObject = x.replyObject) (hCells : (f x).spaceCells = x.spaceCells)
    (hBnc : (f x).boundNotificationCode = x.boundNotificationCode)
    (h : ipcInvariantFull s) : ipcInvariantFull (s.updateTcb v f) := by
  have hG : s.getTcb? v = some x := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hEq : s.updateTcb v f = { s with objects := s.objects.insert v.toObjId (.tcb (f x)) } :=
    SystemState.updateTcb_eq_of_some hG f
  have hSelf : (s.updateTcb v f).objects[v.toObjId]? = some (.tcb (f x)) := by
    rw [hEq]; exact ObjectStore.getElem?_insert_self _ _ _ hInv
  have hNe : ∀ k, k ≠ v.toObjId → (s.updateTcb v f).objects[k]? = s.objects[k]? := by
    intro k hk; rw [hEq]; exact ObjectStore.getElem?_insert_ne _ _ hk hInv
  have hPull : ∀ (k : SeLe4n.ObjId) (tA : TCB), (s.updateTcb v f).objects[k]? = some (.tcb tA) →
      (k ≠ v.toObjId ∧ s.objects[k]? = some (.tcb tA)) ∨ (k = v.toObjId ∧ tA = f x) := by
    intro k tA hA
    by_cases hk : k = v.toObjId
    · subst hk; rw [hSelf] at hA; cases hA; exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨hk, (hNe k hk).symm.trans hA⟩
  have hOther : ∀ (k : SeLe4n.ObjId) (o : KernelObject), (∀ t, o ≠ .tcb t) →
      ((s.updateTcb v f).objects[k]? = some o ↔ s.objects[k]? = some o) := by
    intro k o hO
    by_cases hk : k = v.toObjId
    · subst hk; rw [hSelf, hT]
      exact ⟨fun e => absurd (Option.some.inj e).symm (hO _),
        fun e => absurd (Option.some.inj e).symm (hO _)⟩
    · rw [hNe k hk]
  have hUnlinked : x.replyObject = none :=
    replyObject_none_of_not_blockedOnReply s h.replyCallerLinkage v x hT hNotReply
  have hBack : ∀ (tid : SeLe4n.ThreadId) (tA : TCB),
      (s.updateTcb v f).objects[tid.toObjId]? = some (.tcb tA) →
      ∃ t0, s.objects[tid.toObjId]? = some (.tcb t0) ∧
        t0.schedContextBinding = tA.schedContextBinding ∧ t0.timeoutBudget = tA.timeoutBudget ∧
        t0.replyObject = tA.replyObject ∧
        (∀ m, tA.pendingMessage = some m → t0.pendingMessage = some m) := by
    intro tid tA hA
    rcases hPull tid.toObjId tA hA with ⟨_, h0⟩ | ⟨hk, rfl⟩
    · exact ⟨tA, h0, rfl, rfl, rfl, fun _ e => e⟩
    · exact ⟨x, hk ▸ hT, hBind.symm, hBudget.symm, hReply.symm,
        fun m e => by rw [hMsg] at e; cases e⟩
  have hFwd : ∀ (tid : SeLe4n.ThreadId) (t0 : TCB), tid.toObjId ≠ v.toObjId →
      s.objects[tid.toObjId]? = some (.tcb t0) →
      (s.updateTcb v f).objects[tid.toObjId]? = some (.tcb t0) := fun tid t0 hk h0 =>
    (hNe _ hk).trans h0
  have hSame : sameSchedContextBindings s (s.updateTcb v f) := fun tid tA hA => by
    obtain ⟨t0, h0, e, -⟩ := hBack tid tA hA
    exact ⟨t0, h0, e⟩
  have hNotV : ∀ (tid : SeLe4n.ThreadId) (t0 : TCB), s.objects[tid.toObjId]? = some (.tcb t0) →
      t0.replyObject ≠ none → tid.toObjId ≠ v.toObjId := by
    intro tid t0 h0 hR e
    rw [e, hT] at h0; cases h0; exact hR hUnlinked
  have hOwner : donationOwnerFrame s (s.updateTcb v f) := by
    refine ⟨fun scId sc hsc => ⟨sc, (hOther _ _ (by simp)).mpr hsc, rfl⟩, ?_⟩
    intro owner ownerTcb hO hUnbound hBlocked
    have hne : owner.toObjId ≠ v.toObjId := by
      intro e
      rw [e, hT] at hO; cases hO
      obtain ⟨ep, hb⟩ := hBlocked
      exact hNotReply ep hb
    exact ⟨ownerTcb, hFwd owner ownerTcb hne hO, hUnbound, hBlocked⟩
  have hDOV := donationOwnerValid_of_frames hSame hOwner h.donationOwnerValid
  refine ⟨fun oid n hN => h.ipcInvariant oid n ((hOther _ _ (by simp)).mp hN), ?_, ?_, ?_,
    ?_, donationOwnerValid_implies_donationChainAcyclic _ hDOV, hDOV,
    donationBudgetTransfer_of_sameSchedContextBindings hSame h.donationBudgetTransfer, ?_, ?_,
    donationOwnerUnique_of_sameSchedContextBindings hSame h.donationOwnerUnique, ?_⟩
  · intro tid tA msg hA hM
    obtain ⟨t0, h0, -, -, -, e⟩ := hBack tid tA hA
    exact h.allPendingMessagesBounded tid t0 msg h0 (e msg hM)
  · refine ⟨fun oid n badge hN hB => h.badgeWellFormed.1 oid n badge
      ((hOther _ _ (by simp)).mp hN) hB, ?_⟩
    intro oid o slot cap badge hC hL hB
    cases o with
    | tcb tA =>
      rcases hPull oid tA hC with ⟨_, h0⟩ | ⟨rfl, rfl⟩
      · exact h.badgeWellFormed.2 oid (.tcb tA) slot cap badge h0 hL hB
      · refine h.badgeWellFormed.2 v.toObjId (.tcb x) slot cap badge hT ?_ hB
        simpa [KernelObject.slotCap, TCB.spaceSlotCap, hCells] using hL
    | _ =>
      exact h.badgeWellFormed.2 oid _ slot cap badge ((hOther _ _ (by simp)).mp hC) hL hB
  · intro tid tA hA
    rcases hPull tid.toObjId tA hA with ⟨_, h0⟩ | ⟨_, rfl⟩
    · exact h.blockedThreadsPendingMessageConsistent tid tA h0
    · rw [hIpc]; simp only
  · refine blockedThreadTimeoutConsistent_of_rewrites h.blockedThreadTimeoutConsistent
      (fun tid tA scId hA hB => ?_) (fun o sc hO => ⟨sc, (hOther _ _ (by simp)).mpr hO⟩)
    rcases hPull tid.toObjId tA hA with ⟨_, h0⟩ | ⟨_, rfl⟩
    · exact ⟨tA, h0, hB, rfl⟩
    · rw [hBudget, hNoBudget] at hB; cases hB
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro tid tA rid hA hRO
      obtain ⟨t0, h0, -, -, e, -⟩ := hBack tid tA hA
      obtain ⟨r, hr, hrc⟩ := h.replyCallerLinkage.1.1 tid t0 rid h0 (e.trans hRO)
      exact ⟨r, (hOther _ _ (by simp)).mpr hr, hrc⟩
    · intro rid r tid hr hrc
      obtain ⟨t0, h0, hRO, hBlk⟩ :=
        h.replyCallerLinkage.1.2 rid r tid ((hOther _ _ (by simp)).mp hr) hrc
      exact ⟨t0, hFwd tid t0 (hNotV tid t0 h0 (by rw [hRO]; simp)) h0, hRO, hBlk⟩
    · intro tid tA ep hA hBlk
      rcases hPull tid.toObjId tA hA with ⟨_, h0⟩ | ⟨_, rfl⟩
      · exact h.replyCallerLinkage.2 tid tA ep h0 hBlk
      · rw [hIpc] at hBlk; cases hBlk
  · have hPRR : ∀ (tid : SeLe4n.ThreadId) (tA : TCB) (rid : SeLe4n.ReplyId),
        (s.updateTcb v f).getTcb? tid = some tA →
        tA.pendingReceiveReply = some rid → s.getTcb? tid = some tA := by
      intro tid tA rid hA hS
      rcases hPull tid.toObjId tA ((SystemState.getTcb?_eq_some_iff _ tid tA).mp hA) with
        ⟨_, h0⟩ | ⟨_, rfl⟩
      · exact (SystemState.getTcb?_eq_some_iff _ tid tA).mpr h0
      · rw [hStash] at hS; cases hS
    have hRep : ∀ rid r, (s.updateTcb v f).getReply? rid = some r ↔ s.getReply? rid = some r :=
      fun rid r => (SystemState.getReply?_eq_some_iff _ rid r).trans
        ((hOther _ _ (by simp)).trans (SystemState.getReply?_eq_some_iff s rid r).symm)
    refine ⟨fun tid tA rid hA hS => ?_, fun t1' t2 u1 u2 rid h1 h2 s1 s2 =>
      h.pendingReceiveReplyWellFormed.2.1 t1' t2 u1 u2 rid (hPRR _ _ _ h1 s1) (hPRR _ _ _ h2 s2)
        s1 s2, fun tid tA rid hA hS => ?_⟩
    · obtain ⟨hEp, r, hr, hrc⟩ := h.pendingReceiveReplyWellFormed.1 tid tA rid (hPRR _ _ _ hA hS) hS
      exact ⟨hEp, r, (hRep rid r).mpr hr, hrc⟩
    · obtain ⟨r, hr, hrc⟩ := h.pendingReceiveReplyWellFormed.2.2 tid tA rid (hPRR _ _ _ hA hS) hS
      exact ⟨r, (hRep rid r).mpr hr, hrc⟩
  · refine notificationBindingReciprocal.of_codes (fun k => ?_) h.notificationBindingReciprocal
    by_cases hk : k = v.toObjId
    · subst hk; rw [hSelf, hT]
      simp only [notificationBindingCodes, KernelObject.bindingCodes, hBnc]
    · rw [hNe k hk]

-- ============================================================================
-- §2  An endpoint waiter's cancel
-- ============================================================================

/-- What the walk's endpoint check admits. -/
theorem endpointWaiterCancellable_parts {st : SystemState} {endpointId : SeLe4n.ObjId}
    {t : SeLe4n.ThreadId} {tcb : TCB} (h : endpointWaiterCancellable st endpointId t tcb = true) :
    cancelledWaiterWakeable st t tcb = true ∧ tcb.timeoutBudget = none ∧
      sendWakesInPlace st endpointId t = true := by
  simp only [endpointWaiterCancellable, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩

/-- **A cancellable endpoint waiter is blocked in an IPC.** -/
theorem endpointWaiterCancellable_blocked {st : SystemState} {endpointId : SeLe4n.ObjId}
    {t : SeLe4n.ThreadId} {tcb : TCB} (h : endpointWaiterCancellable st endpointId t tcb = true) :
    tcb.ipcState ≠ .ready := by
  simp only [endpointWaiterCancellable, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne] at h
  exact fun hR => h.1.2 ((TCB.ipcState_eq_ready_iff tcb).mp hR)

/-- **A cancellable endpoint waiter is blocked on no reply.** -/
theorem endpointWaiterCancellable_notReply {st : SystemState} {endpointId : SeLe4n.ObjId}
    {t : SeLe4n.ThreadId} {tcb : TCB} (h : endpointWaiterCancellable st endpointId t tcb = true) :
    ∀ e, tcb.ipcState ≠ .blockedOnReply e := by
  simp only [endpointWaiterCancellable, Bool.and_eq_true, decide_eq_true_eq] at h
  exact TCB.not_blockedOnReply_of_code_lt tcb h.2

/-- **An endpoint waiter's cancel keeps the bundle**: the pop is an endpoint ring
write (`storePopHead_ringWrite`), which no conjunct reads; the waiter's IPC is
then ended (`updateTcb_endedWaiter_preserves_ipcInvariantFull`), the walk having
admitted it blocked on no reply and with no timeout budget; the wake is of a
`.ready` thread (`enqueueRunnableOnCore_preserves_ipcInvariantFull`). -/
theorem storeEndpointWaiterCancelled_preserves_ipcInvariantFull
    (st : SystemState) (endpointId : SeLe4n.ObjId) (ep : Endpoint)
    (t : SeLe4n.ThreadId) (tcb : TCB)
    (hObjInv : st.objects.invExt) (hInv : ipcInvariantFull st)
    (hE : st.getEndpoint? endpointId = some ep)
    (hT : st.getTcb? t = some tcb)
    (hC : endpointWaiterCancellable st endpointId t tcb = true) (faulted : Bool) :
    ipcInvariantFull (storeEndpointWaiterCancelled st endpointId t faulted) := by
  obtain ⟨-, hNoBudget, -⟩ := endpointWaiterCancellable_parts hC
  have hNotReply := endpointWaiterCancellable_notReply hC
  have hEo := (SystemState.getEndpoint?_eq_some_iff st endpointId ep).mp hE
  have hTo := (SystemState.getTcb?_eq_some_iff st t tcb).mp hT
  have w := storePopHead_ringWrite (st := st) t hEo
  have hFull1 := w.ipcInvariantFull hObjInv hInv
  have hI1 := (w.objects hObjInv).1
  have hNeTE : t.toObjId ≠ endpointId := by
    intro e; rw [e, hEo] at hTo; cases hTo
  obtain ⟨t1, hT1, hr⟩ : ∃ t1, (storePopHead st endpointId t).objects[t.toObjId]? =
      some (.tcb t1) ∧ tcbNtfnLinkRewrite t1 tcb := by
    rcases (w.objects hObjInv).2.2 _ hNeTE with e | ⟨t0, t1, h0, h1, r⟩
    · exact ⟨tcb, e.trans hTo, tcbNtfnLinkRewrite.refl tcb⟩
    · rw [hTo] at h0; cases h0; exact ⟨t1, h1, r⟩
  obtain ⟨np, nn, lp, ln, hEq⟩ := hr
  have hIpc1 : t1.ipcState = tcb.ipcState := by rw [hEq]
  have hBud1 : t1.timeoutBudget = tcb.timeoutBudget := by rw [hEq]
  have hNR1 : ∀ e, t1.ipcState ≠ .blockedOnReply e := fun e => hIpc1 ▸ hNotReply e
  unfold storeEndpointWaiterCancelled storeEndpointWaiterFaulted storeEndpointWaiterRestarted
  generalize storePopHead st endpointId t = s1 at hFull1 hI1 hT1
  split
  · exact updateTcb_endedWaiter_preserves_ipcInvariantFull s1 t faultedEndpointWaiterTcb t1 hI1
      hT1 hNR1 (hBud1.trans hNoBudget) rfl rfl rfl rfl rfl rfl rfl rfl hFull1
  have hFull2 := updateTcb_endedWaiter_preserves_ipcInvariantFull s1 t cancelledEndpointWaiterTcb
    t1 hI1 hT1 hNR1 (hBud1.trans hNoBudget) (by simp [cancelledEndpointWaiterTcb]) rfl rfl rfl rfl
    rfl rfl rfl hFull1
  have hI2 : (s1.updateTcb t cancelledEndpointWaiterTcb).objects.invExt :=
    SystemState.updateTcb_preserves_objects_invExt _ _ _ hI1
  refine enqueueRunnableOnCore_preserves_ipcInvariantFull _ _ t hI2 (fun tcbX hX => ?_) hFull2
  rw [SystemState.updateTcb_getTcb?_self _ _ _ hI1,
    (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT1] at hX
  cases hX
  simp [cancelledEndpointWaiterTcb]

-- ============================================================================
-- §3  A notification waiter's cancel, and the unbind
-- ============================================================================

/-- **A notification waiter's cancel keeps the bundle**: the cancellation's
notification arm (`cancelIpcBlocking_notificationArm_preserves_ipcInvariantFull`),
whose one premise — the waiter is in no endpoint queue — the walk checked, then
the wake of the restored, `.ready` thread. -/
theorem notificationWaiterCancel_preserves_ipcInvariantFull
    (st : SystemState) (notificationId : SeLe4n.ObjId) (t : SeLe4n.ThreadId) (tcb : TCB)
    (hObjInv : st.objects.invExt) (hInv : ipcInvariantFull st)
    (hT : st.getTcb? t = some tcb)
    (hC : notificationWaiterCancellable st notificationId t tcb = true) :
    ipcInvariantFull (wakeCancelledWaiter (Lifecycle.Suspend.cancelIpcBlocking st t tcb) t) := by
  obtain ⟨hNotRes, hB, -⟩ := notificationWaiterCancellable_parts hC
  have hTo := (SystemState.getTcb?_eq_some_iff st t tcb).mp hT
  have hLookup : lookupTcb st t = some tcb := lookupTcb_of_objects_of_not_reserved st t tcb hTo hNotRes
  have h1 := cancelIpcBlocking_notificationArm_preserves_ipcInvariantFull st t tcb notificationId
    hObjInv hLookup hB hInv
  have hI1 := (FinaliseFrame.notificationCancel st t tcb notificationId hObjInv hB).invExt
  refine enqueueRunnableOnCore_preserves_ipcInvariantFull _ _ t hI1 (fun tcbX hX => ?_) h1
  exact cancelIpcBlocking_victim_ready st t tcb hObjInv hLookup tcbX
    ((SystemState.getTcb?_eq_some_iff _ _ _).mp hX)

/-- **The unbind keeps the bundle**: it is `unbindNotification`
(`unbindNotification_of_inPlace`). -/
theorem storeUnbindNotification_preserves_ipcInvariantFull
    (st : SystemState) (notificationId : SeLe4n.ObjId) (t : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt) (hInv : ipcInvariantFull st)
    (hCode : boundNotificationCodeOf st t = notificationId.word)
    (hIn : unbindNotificationInPlace st t = true) :
    ipcInvariantFull (storeUnbindNotification st t notificationId) := by
  have hSpec := unbindNotification_of_inPlace st t hIn
  rw [hCode] at hSpec
  exact unbindNotification_preserves_ipcInvariantFull _ _ _ hObjInv hInv hSpec

/-- **A context's release of its holder keeps the bundle**: the per-core unbind
read through the owner-cleared view
(`cancelBoundDonationOnCore_view_preserves_ipcInvariantFull`), on a thread whose
context — its own or on loan — is bound back to it, the thread finalisation's
unbind among them. -/
theorem finaliseScReleaseStep_keepsIpcInvariantFull :
    FinaliseScReleaseStep (fun s => ipcInvariantFull s ∧ s.objects.invExt) := by
  intro s s' t tcb sc x h hT hS hSc hB hOk
  refine ⟨cancelBoundDonationOnCore_view_preserves_ipcInvariantFull s s' t tcb _ h.2 h.1
    ((SystemState.getTcb?_eq_some_iff s t tcb).mp hT)
    (fun scId hb => ?_) hOk, (FinaliseFrame.cancelBoundDonationOnCore h.2 hOk).invExt⟩
  rw [schedContextBinding_ownerCleared hS] at hb
  cases hb
  refine ⟨sc, (SystemState.getSchedContext?_eq_some_iff s _ sc).mp hSc, ?_⟩
  exact (SeLe4n.ThreadId.ofLinkCode_eq_some_iff _ _).mpr hB

/-- **A context's deschedule of its holder keeps the bundle**: the dequeue
(`descheduleAt_preserves_ipcInvariantFull`) writes only run-queue links. -/
theorem finaliseScDescheduleStep_keepsIpcInvariantFull :
    FinaliseScDescheduleStep (fun s => ipcInvariantFull s ∧ s.objects.invExt) := by
  intro s t _ h _ _ _
  exact ⟨descheduleAt_preserves_ipcInvariantFull s t _ h.1,
    (FinaliseFrame.descheduleAt s t _ h.2).invExt⟩

/-- **A context's reply-stack unlink keeps the bundle**: the head reply's
upward link is a stack link, not its caller
(`storeObject_reply_stackLinks_preserves_ipcInvariantFull`), and the context's
head is content the bundle does not read
(`insertObjects_schedContextContentUpdate_preserves_ipcInvariantFull`). -/
theorem finaliseUnstackStep_keepsIpcInvariantFull :
    FinaliseUnstackStep (fun s => ipcInvariantFull s ∧ s.objects.invExt) := by
  intro s s1 x _ rid r h _ _ hR _ hS _ _ _ _
  have h1 := storeObject_reply_stackLinks_preserves_ipcInvariantFull (a' := { r with nextFrameCode := 0, headOfCode := 0 }) h.2 h.1 hR
    rfl rfl hS
  have hI1 := storeObject_preserves_objects_invExt s s1 _ _ h.2 hS
  cases hG : s1.getSchedContext? ⟨x.word⟩ with
  | none => rw [SystemState.updateSchedContext_eq_self_of_none hG]; exact ⟨h1, hI1⟩
  | some y =>
    rw [SystemState.updateSchedContext_eq_of_some hG]
    exact ⟨insertObjects_schedContextContentUpdate_preserves_ipcInvariantFull s1 _ y _ hI1 h1
      ((SystemState.getSchedContext?_eq_some_iff _ _ _).mp hG) rfl,
      ObjectStore.invExt_insert _ _ _ hI1⟩

/-- **A thread's stash cleared in place keeps the bundle**: the in-place rewrite
agrees, object for object and on the scheduler, with the store of the cleared
thread (`storeObject_stashCleared_preserves_ipcInvariantFull`). -/
theorem updateTcb_stashCleared_preserves_ipcInvariantFull (s : SystemState)
    (tid : SeLe4n.ThreadId) (t : TCB) (hInv : s.objects.invExt) (hFull : ipcInvariantFull s)
    (hT : s.getTcb? tid = some t) :
    ipcInvariantFull (s.updateTcb tid TCB.stashCleared) := by
  obtain ⟨s1, hS⟩ : ∃ s1, storeObject tid.toObjId (.tcb (TCB.stashCleared t)) s = .ok ((), s1) :=
    ⟨_, rfl⟩
  have h1 := storeObject_stashCleared_preserves_ipcInvariantFull s s1 tid t hInv hFull hT hS
  rw [SystemState.updateTcb_eq_of_some hT]
  refine ipcInvariantFull_of_storeAgrees (fun k => ?_) h1
  show (s.objects.insert tid.toObjId _)[k]? = s1.objects[k]?
  by_cases hk : k = tid.toObjId
  · subst hk
    rw [storeObject_objects_eq s s1 _ _ hInv hS,
      ObjectStore.getElem?_insert_self _ _ _ hInv]
  · rw [storeObject_objects_ne s s1 _ k _ hk hInv hS,
      ObjectStore.getElem?_insert_ne _ _ hk hInv]

/-- **A stashed reply's unlink keeps the bundle**: the receiver's stash cleared
in its slot (`updateTcb_stashCleared_preserves_ipcInvariantFull`). -/
theorem finaliseUnstashStep_keepsIpcInvariantFull :
    FinaliseUnstashStep (fun s => ipcInvariantFull s ∧ s.objects.invExt) := by
  intro s s1 _ tid t h hT _ e
  subst e
  exact ⟨updateTcb_stashCleared_preserves_ipcInvariantFull s tid t h.2 h.1 hT,
    SystemState.updateTcb_preserves_objects_invExt _ _ _ h.2⟩

/-- **The bundle the finalising delete carries**: the IPC bundle, the object
table's well-formedness, and the delete's stated lent-context fact
(`lentContextHeadsLenderFrame`), which the reply cancel reads. -/
def finaliseLoanBundle (s : SystemState) : Prop :=
  ipcInvariantFull s ∧ s.objects.invExt ∧ lentContextHeadsLenderFrame s

/-- **What a finalised reply's cancel owes the reply arm**, on the delete's
bundle: the reply-stack resolution answers, the head is held on loan from the
caller, the caller's one loan is that head, and the outer caller is a waiting
donor that nobody holds a loan from.  A reply heading no stack owes nothing:
its caller lends to no one (`replyCaller_lendsNone`).  A head reply's admission
read the first two (`heldPopCommits` on either arm of `reply_pop`, the holder's
binding codes; on the held arm the outer caller is not the caller,
`replyStackOuterCaller_ne_headCaller`); the
third is `donationOwnerUnique`; and a loan from the outer caller would make the
outer caller's frame a head (`lentContextHeadsLenderFrame`), where the reply
stack reads a frame link (`replyStackOuterCaller?_ok_some`, `replyCallerLinkage`). -/
theorem finaliseReply_armPremises {s : SystemState} {x : SeLe4n.ObjId} {r : Reply}
    {c : SeLe4n.ThreadId} {t : TCB} (hInv : s.objects.invExt) (hFull : ipcInvariantFull s)
    (hW : lentContextHeadsLenderFrame s) (hX : s.getObject? x = some (.reply r))
    (hT : s.getTcb? c = some t) (hF : replyCallerFinalisable s x r c t = true) :
    cancelDonationResolves s c t ∧
      (∀ rid, t.replyObject = some rid → replyFrameHeadHolderDonation s rid c) ∧
      donatedContextIsOwnerFrameHead s c ∧ cancelDonationStackValid s c t := by
  obtain ⟨-, hNotRes, -, -, ⟨ep, hB⟩, hRO, -, -, -⟩ := replyCallerFinalisable_parts hF
  have hTo := (SystemState.getTcb?_eq_some_iff s c t).mp hT
  have hLk : lookupTcb s c = some t := lookupTcb_of_objects_of_not_reserved s c t hTo hNotRes
  have hRecAll : ∀ rid, t.replyObject = some rid →
      Lifecycle.Suspend.replyRecordsCaller s rid c = true := fun _ e =>
    Lifecycle.Suspend.replyRecordsCaller_of_linkage hFull.replyCallerLinkage.1 hTo e
  have hCc : SeLe4n.ThreadId.linkIs r.callerCode c = true :=
    Lifecycle.Suspend.callerCode_of_replyRecordsCaller hX (hRecAll _ hRO)
  have hDonEq : Lifecycle.Suspend.cancelledCallerDonation? s c t =
      replyFrameHeadHolder? s ⟨x.word⟩ := by
    unfold Lifecycle.Suspend.cancelledCallerDonation?
    rw [hB]
    simp only [hRO, hRecAll _ hRO, ite_true]
  rcases replyCallerFinalisable_cases hX hF with ⟨hHd, hD⟩ |
    ⟨sd, sc, hd, htd, hRN, hSc, -, hBt, hTd, hBd, hC, hD⟩
  · have hNo := replyCaller_lendsNone hW hX hT hHd hRO
    refine ⟨fun _ _ e => (by rw [hD] at e; cases e), fun rid e => ?_,
      fun _ _ holder ht sd hH hBd => absurd hBd (hNo holder ht sd hH),
      fun _ _ e => (by rw [hD] at e; cases e)⟩
    rw [hRO] at e
    cases e
    exact replyFrameHeadHolderDonation_of_no_head _ _ _ (hDonEq.symm.trans hD)
  · replace hD := hD hCc
    have hTdO := (SystemState.getTcb?_eq_some_iff _ _ _).mp hTd
    have hLkOf : ∀ t', lookupTcb s hd = some t' → lookupTcb s hd = some htd := by
      intro t' ht'
      rw [ht']
      have := lookupTcb_some_objects s hd t' ht'
      rw [hTdO] at this
      rw [KernelObject.tcb.inj (Option.some.inj this)]
    -- seL4-MCS `reply_pop` on either arm: the stack resolves, the outer caller
    -- passes the donation return's check, and the holder resolves.  On the held
    -- arm (the caller holds a context of its own) the pop checks the outer
    -- caller against the holder alone, and the outer caller waits on the frame
    -- below the caller's own, so it is not the caller.
    obtain ⟨n, hResN, hOut, hLkd⟩ : ∃ n, replyStackOuterCaller? s sd = .ok n ∧
        outerCallerAcceptable s hd c n = true ∧ lookupTcb s hd = some htd := by
      cases hA : donationRecipientAcceptable s c with
      | true =>
        obtain ⟨n, -, hResN, -, -⟩ := replyHeadPop_commits_return hInv hT hD hA hC
        have hC' := hC
        rw [heldPopCommits_of_acceptable hA] at hC'
        unfold donatedReturnCommits at hC'
        rw [hResN, hSc] at hC'
        simp only [Bool.and_eq_true] at hC'
        obtain ⟨⟨⟨⟨-, hOut⟩, -⟩, -⟩, hSv⟩ := hC'
        obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hSv
        exact ⟨n, hResN, hOut, hLkOf t' ht'⟩
      | false =>
        obtain ⟨n, -, hResN, -, -⟩ := replyHeadPop_commits_kept hInv hT hD hA hC
        have hC' := hC
        rw [heldPopCommits_of_not_acceptable hA] at hC'
        unfold keptPopCommits at hC'
        rw [hResN, hSc] at hC'
        simp only [Bool.and_eq_true] at hC'
        obtain ⟨⟨-, hOutS⟩, hL⟩ := hC'
        -- The holder has the head on loan, so the pop checks the stack's answer.
        rw [heldPopOuter?_of_donated hTdO hBd] at hOutS
        refine ⟨n, hResN, outerCallerAcceptable_of_self hOutS (fun o hn => ?_), ?_⟩
        · subst hn
          exact replyStackOuterCaller_ne_headCaller hFull.replyCallerLinkage.1 hX hRN hT hRO hResN
        · cases hLk : lookupTcb s hd with
          | none => rw [hLk] at hL; cases hL
          | some t' => exact hLk.symm.trans (hLkOf t' hLk)
    refine ⟨fun sd' hd' e _ _ => ?_, fun rid e => ?_, fun ot hLkc holder ht sd' hH hBd' => ?_,
      fun sd' hd' e n' hRes' => ?_⟩
    · rw [hD] at e
      obtain ⟨e1, -⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨n, e1 ▸ hResN⟩
    · rw [hRO] at e
      cases e
      intro sd' hd' e'
      rw [← hDonEq, hD] at e'
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj e')
      subst e1 e2
      unfold replyDonationReturn?
      rw [hLkd]
      simp only [hBd]
    · have eH : holder = hd := hFull.donationOwnerUnique holder hd ht htd sd' sd c hH hTdO hBd' hBd
      subst eH
      have eT : ht = htd := KernelObject.tcb.inj (Option.some.inj (hH.symm.trans hTdO))
      subst eT
      rw [hBd] at hBd'
      have eS : sd = sd' := (SchedContextBinding.donated.inj hBd').1
      subst eS
      have eO : ot = t := Option.some.inj (hLkc.symm.trans hLk)
      subst eO
      exact ⟨by rw [← Lifecycle.Suspend.cancelledCallerDonation?_eq_answeredFrameHeadContext? s c ot
        hLkc ep hB hRecAll, hD], hLkd⟩
    · rw [hD] at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj e)
      subst e1 e2
      rw [hResN] at hRes'
      have eN : n = n' := Except.ok.inj hRes'
      subst eN
      refine ⟨hOut, fun outer hn tid tcb scIdx hTid hBindO => ?_⟩
      subst hn
      obtain ⟨-, ridH, -, below, b, -, -, -, hBelow, hBN, hBC⟩ :=
        replyStackOuterCaller?_ok_some s sd outer hResN
      have hBo := (SystemState.getReply?_eq_some_iff _ _ _).mp hBelow
      obtain ⟨tcbO, hTO, hROO, -⟩ := hFull.replyCallerLinkage.1.2 below b outer hBo hBC
      obtain ⟨rid', r', hRO', hR', hN'⟩ := hW tid tcb scIdx outer tcbO hTid hBindO hTO
      rw [hROO] at hRO'
      cases hRO'
      rw [hBo] at hR'
      have eB : b = r' := KernelObject.reply.inj (Option.some.inj hR')
      rw [← eB, hBN] at hN'
      cases hN'

/-- **A reply's caller cancel keeps the bundle**: the reply arm of the cancel
(`cancelIpcBlocking_replyArm_preserves_ipcInvariantFull`, its premises from the
admission: `finaliseReply_armPremises`), carried across the head reply's
replenishment migration and holder deschedule, which agree with the cancel off
the run links (`cancelIpcBlockingReclaimed_objectsAgreeOffRunLinks`); and the lent-context
fact itself (`finaliseReplyStep_keepsLentContextHeads`). -/
theorem finaliseReplyStep_keepsIpcInvariantFull : FinaliseReplyStep finaliseLoanBundle := by
  intro s x r c t h hX _ hT hF
  obtain ⟨-, hNotRes, -, -, ⟨ep, hB⟩, -, -, -, hBud⟩ := replyCallerFinalisable_parts hF
  obtain ⟨hResolves, hOwed, hHolder, hStack⟩ :=
    finaliseReply_armPremises h.2.1 h.1 h.2.2 hX hT hF
  have hTo := (SystemState.getTcb?_eq_some_iff s c t).mp hT
  have hLk : lookupTcb s c = some t := lookupTcb_of_objects_of_not_reserved s c t hTo hNotRes
  have h0 := cancelIpcBlocking_replyArm_preserves_ipcInvariantFull s c t ep h.2.1 hLk hB h.1
    hResolves hBud hOwed hHolder hStack
  have h1 := ipcInvariantFull_of_objectsAgreeOffRunLinks
    (cancelIpcBlockingReclaimed_objectsAgreeOffRunLinks c t s)
    (ipcInvariantFull_of_objectsAgreeOffSchedulerLinks
      (.of_releaseLinks (cancelIpcBlockingMigrated_agree c t s)) h0)
  have hI1 := (FinaliseFrameAny.cancelIpcBlockingReclaimed s c t h.2.1 hB).invExt
  exact ⟨h1, hI1, finaliseReplyStep_keepsLentContextHeads h.2.1 h.1 h.2.2 hX hT hF⟩

/-- **A thread's notification cancel, without the wake, keeps the bundle**
(`cancelIpcBlocking_notificationArm_preserves_ipcInvariantFull`), wherever the
thread waits in the queue. -/
theorem finaliseNotificationCancelStep_keepsIpcInvariantFull :
    FinaliseNotificationCancelStep (fun s => ipcInvariantFull s ∧ s.objects.invExt) := by
  intro s n t tcb _ h hT hI _ hC
  obtain ⟨hNotRes, -, -⟩ := notificationWaiterCancellable_parts hC
  have hTo := (SystemState.getTcb?_eq_some_iff s t tcb).mp hT
  have hLookup : lookupTcb s t = some tcb := lookupTcb_of_objects_of_not_reserved s t tcb hTo hNotRes
  exact ⟨cancelIpcBlocking_notificationArm_preserves_ipcInvariantFull s t tcb n h.2 hLookup hI h.1,
    (FinaliseFrame.notificationCancel s t tcb n h.2 hI).invExt⟩

-- ============================================================================
-- §4  A thread's endpoint cancel
-- ============================================================================

/-- What the endpoint cancel's check admits. -/
theorem endpointBlockedCancellable_parts {st : SystemState} {e : SeLe4n.ObjId} {q : Bool}
    {t : SeLe4n.ThreadId} {ep : Endpoint} {tcb : TCB}
    (h : endpointBlockedCancellable st e q t ep tcb = true) :
    blockedOnQueueSide q e tcb = true ∧ tcb.timeoutBudget = none ∧
      queueRemoveInPlace st e q t ep tcb = true := by
  simp only [endpointBlockedCancellable, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- A thread blocked on a side of an endpoint waits on the endpoint's ring. -/
theorem ringWait?_of_blockedOnQueueSide {q : Bool} {e : SeLe4n.ObjId} {u : TCB}
    (h : blockedOnQueueSide q e u = true) : u.ipcState.ringWait? = some e := by
  have hS := blockedOnQueueSide_ipcState h
  cases q with
  | true => rw [hS.1 rfl]; rfl
  | false => rcases hS.2 rfl with hs | hs <;> rw [hs] <;> rfl

/-- **A thread's endpoint cancel keeps the bundle**, wherever the thread waits
in its ring.  The removal is an endpoint ring write (`storeQueueRemove_ringWrite`),
which no conjunct reads; the thread, blocked sending, calling or receiving and
holding no timeout budget, then has its IPC ended
(`updateTcb_endedWaiter_preserves_ipcInvariantFull`). -/
theorem storeEndpointBlockedCancelled_preserves_ipcInvariantFull
    (st : SystemState) (e : SeLe4n.ObjId) (q : Bool) (t : SeLe4n.ThreadId) (ep : Endpoint)
    (tcb : TCB) (hObjInv : st.objects.invExt) (hInv : ipcInvariantFull st)
    (hT : st.getTcb? t = some tcb) (hE : st.getEndpoint? e = some ep)
    (hC : endpointBlockedCancellable st e q t ep tcb = true) :
    ipcInvariantFull (storeEndpointBlockedCancelled st e q t ep) := by
  obtain ⟨hSide, hNoBudget, -⟩ := endpointBlockedCancellable_parts hC
  have hEo := (SystemState.getEndpoint?_eq_some_iff st e ep).mp hE
  have hTo := (SystemState.getTcb?_eq_some_iff st t tcb).mp hT
  have w := storeQueueRemove_ringWrite (st := st) (isReceiveQ := q) (tid := t) hEo
  have hFull1 := w.ipcInvariantFull hObjInv hInv
  have hI1 := (w.objects hObjInv).1
  have hNeTE : t.toObjId ≠ e := by
    intro h; rw [h, hEo] at hTo; cases hTo
  obtain ⟨t1, hT1, hr⟩ : ∃ t1, (storeQueueRemove st e q t ep).objects[t.toObjId]? =
      some (.tcb t1) ∧ tcbNtfnLinkRewrite t1 tcb := by
    rcases (w.objects hObjInv).2.2 _ hNeTE with h | ⟨t0, t1, h0, h1, r⟩
    · exact ⟨tcb, h.trans hTo, tcbNtfnLinkRewrite.refl tcb⟩
    · rw [hTo] at h0; cases h0; exact ⟨t1, h1, r⟩
  obtain ⟨np, nn, lp, ln, hEq⟩ := hr
  have hIpc1 : t1.ipcState = tcb.ipcState := by rw [hEq]
  have hBud1 : t1.timeoutBudget = tcb.timeoutBudget := by rw [hEq]
  have hSideS := blockedOnQueueSide_ipcState hSide
  have hNR1 : ∀ e', t1.ipcState ≠ .blockedOnReply e' := by
    intro e' hEq; rw [hIpc1] at hEq
    cases q
    · rcases hSideS.2 rfl with h | h <;> rw [h] at hEq <;> cases hEq
    · rw [hSideS.1 rfl] at hEq; cases hEq
  unfold storeEndpointBlockedCancelled
  exact updateTcb_endedWaiter_preserves_ipcInvariantFull _ t cancelledEndpointWaiterTcb t1 hI1
    hT1 hNR1 (hBud1.trans hNoBudget) (by simp [cancelledEndpointWaiterTcb]) rfl rfl rfl rfl rfl
    rfl rfl hFull1

/-- **A thread's endpoint cancel keeps the bundle and the table's
well-formedness**, as the closure asks it. -/
theorem finaliseEndpointCancelStep_keepsIpcInvariantFull :
    FinaliseEndpointCancelStep (fun s => ipcInvariantFull s ∧ s.objects.invExt) :=
  fun s e q t ep tcb h hT hE hC =>
    ⟨storeEndpointBlockedCancelled_preserves_ipcInvariantFull s e q t ep tcb h.2 h.1 hT hE hC,
      (FinaliseFrame.storeEndpointBlockedCancelled s e q t ep h.2).invExt⟩

/-- **The suspend's mark keeps the bundle**: `threadState` is a field the bundle
does not read, and the message of a ready thread is one it asks nothing of
(`pendingMessageReadAgrees_ready_none`), so the mark is a field update the bundle
agrees with (`ipcInvariantFull_of_tcbFieldUpdateAgree`). -/
theorem finalisedSuspendMark_keepsIpcInvariantFull (s : SystemState) (t : SeLe4n.ThreadId)
    (h : ipcInvariantFull s ∧ s.objects.invExt)
    (hReady : ∀ x : TCB, s.getTcb? t = some x → x.ipcState = .ready) :
    ipcInvariantFull (s.updateTcb t finalisedSuspendMark) ∧
      (s.updateTcb t finalisedSuspendMark).objects.invExt := by
  cases hT : s.getTcb? t with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact h
  | some tcb =>
    have hPre := (SystemState.getTcb?_eq_some_iff s t tcb).mp hT
    have hAt := updateTcb_objects_self_of_tcb finalisedSuspendMark h.2 hPre
    have hFrame : ∀ oid : SeLe4n.ObjId, oid ≠ t.toObjId →
        (s.updateTcb t finalisedSuspendMark).objects[oid]? = s.objects[oid]? :=
      fun oid hNe => SystemState.updateTcb_objects_ne _ _ _ _ (Ne.symm hNe) h.2
    have hSched : (s.updateTcb t finalisedSuspendMark).scheduler = s.scheduler := by
      rw [SystemState.updateTcb_eq_objects_update]
    have hMsg : pendingMessageReadAgrees tcb.ipcState (finalisedSuspendMark tcb).pendingMessage
        tcb.pendingMessage := by
      rw [hReady tcb hT]; exact pendingMessageReadAgrees_ready_none _
    exact ⟨ipcInvariantFull_of_tcbFieldUpdateAgree s _ t.toObjId tcb (finalisedSuspendMark tcb)
        h.1 hPre hAt hFrame rfl hMsg rfl rfl rfl rfl
        ,
      SystemState.updateTcb_preserves_objects_invExt s t _ h.2⟩

/-- **The suspend keeps the bundle**: the deschedule of a ready thread
(`descheduleAt_preserves_ipcInvariantFull`), which keeps it ready, then the
mark. -/
theorem finaliseSuspendStep_keepsIpcInvariantFull :
    FinaliseSuspendStep (fun s => ipcInvariantFull s ∧ s.objects.invExt) := by
  intro s t tcb h hT hS _ _
  have hReady : ∀ x : TCB, s.getTcb? t = some x → x.ipcState = .ready := by
    intro x hx; rw [hT] at hx; cases hx
    exact (TCB.ipcState_eq_ready_iff _).mpr hS
  have hReadyD : ∀ x : TCB, (descheduleAtPlacement s t).getTcb? t = some x →
      x.ipcState = .ready := by
    intro x hx
    have hxo := (SystemState.getTcb?_eq_some_iff _ _ _).mp hx
    run_links_back (descheduleAtPlacement_objectsAgreeOffRunLinks s t) at x hxo
    exact hReady x ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hxo)
  exact finalisedSuspendMark_keepsIpcInvariantFull _ t
    ⟨descheduleAt_preserves_ipcInvariantFull s t _ h.1,
      (FinaliseFrame.descheduleAt s t _ h.2).invExt⟩ hReadyD

/-- **The release keeps the bundle**: it writes neither the objects nor the
scheduler. -/
theorem finaliseReleaseStep_keepsIpcInvariantFull :
    FinaliseReleaseStep (fun s => ipcInvariantFull s ∧ s.objects.invExt) := by
  intro s t h
  refine ⟨ipcInvariantFull_of_storeAgrees (fun k => ?_) h.1,
    (FinaliseFrame.releaseCores s t h.2).invExt⟩
  rw [finaliseThreadReleaseCores_objects]

-- ============================================================================
-- §4  The finalisation
-- ============================================================================

/-- **A reply's pop off a context no thread holds keeps the bundle** (seL4-MCS's
`reply_pop` after the holder's `schedContext_unbindTCB`): the IPC bundle across
the pop (`returnUnheldSchedContext_preserves_ipcInvariantFull`), from three
pre-state facts.  No thread names the context in its binding: one holding it as
its own would be the thread the context is bound to (the binding pair,
`schedContextBindingConsistent`), one holding it on loan likewise
(`donationOwnerValid`), and the context is bound to none.  No loan names the
caller: its lender's frame — the caller's reply — would head the lent context
(`lentContextHeadsLenderFrame`), which is then the popped context, bound to no
thread.  None names the outer caller: its frame is the frame below the head,
which links to the head and heads nothing.  The lent-context fact itself is
`returnUnheldSchedContext_keepsLentContextHeads`; the settle after the pop
writes release fields and queues alone.  A caller that holds a context of its
own is handed nothing: the sever writes no thread and keeps the bundle and the
lender frames outright (`severUnheldSchedContext_preserves_ipcInvariantFull`,
`severUnheldSchedContext_keepsLentContextHeads`). -/
theorem finaliseUnheldStep_keepsFinaliseLoanBundle (s : SystemState) (x : SeLe4n.ObjId)
    (r : Reply) (c : SeLe4n.ThreadId) (t : TCB) (h : finaliseLoanBundle s)
    (hL : schedContextLinkInvariant s) (hX : s.getObject? x = some (.reply r))
    (hT : s.getTcb? c = some t) (hA : replyUnheldPopAdmitted s x r c t = true) :
    finaliseLoanBundle (finaliseReplyUnheldPop s r c) := by
  obtain ⟨sId, hN, hRO⟩ := replyUnheldPopAdmitted_parts hA
  rcases finaliseReplyUnheldPop_cases s r c with e | ⟨sId', n, st', hN', hRes, hOk, e⟩ |
      ⟨sId', n, st', hN', -, hRes, hOk, e⟩ <;> rw [e]
  · exact h
  rotate_left
  · rw [hN] at hN'; cases hN'
    exact ⟨severUnheldSchedContext_preserves_ipcInvariantFull h.2.1 h.1 hOk,
      (FinaliseFrameAny.severUnheldSchedContext h.2.1 hOk).invExt,
      severUnheldSchedContext_keepsLentContextHeads h.2.1 h.2.2 h.1.donationOwnerValid hRes hOk⟩
  rw [hN] at hN'; cases hN'
  obtain ⟨sc, -, -, hSc, hB0, -, -, -, -, -, -, -, -, -, -⟩ :=
    returnUnheldSchedContext_objects h.2.1 hOk
  have hUnheld : ∀ (X : SeLe4n.ThreadId) (sc1 : SchedContext),
      s.objects[sId.toObjId]? = some (.schedContext sc1) → sc1.boundThread ≠ some X := by
    intro X sc1 h1 e
    rw [hSc] at h1; cases h1
    unfold SchedContext.boundThread at e; rw [hB0] at e; cases e
  have hTo := (SystemState.getTcb?_eq_some_iff s c t).mp hT
  have hFree : ∀ (X : SeLe4n.ThreadId) (tX : TCB), s.objects[X.toObjId]? = some (.tcb tX) →
      tX.schedContextBinding.scId? ≠ some sId := by
    intro X tX hX' e
    cases hb : tX.schedContextBinding with
    | unbound => rw [hb] at e; cases e
    | bound s' =>
      rw [hb] at e; cases e
      obtain ⟨sc1, h1, hbt⟩ := hL.binding.1 X tX hX' _ hb
      exact hUnheld X sc1 h1 hbt
    | donated s' o =>
      rw [hb] at e; cases e
      obtain ⟨⟨sc1, h1, hbt⟩, -⟩ := h.1.donationOwnerValid X tX _ o hX' hb
      exact hUnheld X sc1 h1 hbt
  have hNoOwner : ∀ (X : SeLe4n.ThreadId) (tX : TCB) (s' : SeLe4n.SchedContextId),
      s.objects[X.toObjId]? = some (.tcb tX) → tX.schedContextBinding ≠ .donated s' c := by
    intro X tX s' hX' hb
    obtain ⟨rid, r', hRO', hR', hN'⟩ := h.2.2 X tX s' c t hX' hb hTo
    rw [hRO] at hRO'; cases hRO'
    rw [show (⟨x.word⟩ : SeLe4n.ReplyId).toObjId = x from rfl, ← SystemState.getObject?_eq_getElem,
      hX] at hR'
    cases hR'
    rw [hN] at hN'
    cases hN'
    obtain ⟨⟨sc1, h1, hbt⟩, -⟩ := h.1.donationOwnerValid X tX _ c hX' hb
    exact hUnheld X sc1 h1 hbt
  have hOuterFree : ∀ outer, n = some outer → ∀ (X : SeLe4n.ThreadId) (tX : TCB)
      (s' : SeLe4n.SchedContextId),
      s.objects[X.toObjId]? = some (.tcb tX) → tX.schedContextBinding ≠ .donated s' outer := by
    intro outer hn X tX s' hX' hBindO
    subst hn
    obtain ⟨-, ridH, -, below, b, -, -, -, hBelow, hBN, hBC⟩ :=
      replyStackOuterCaller?_ok_some s sId outer hRes
    have hBo := (SystemState.getReply?_eq_some_iff _ _ _).mp hBelow
    obtain ⟨tcbO, hTO, hROO, -⟩ := h.1.replyCallerLinkage.1.2 below b outer hBo hBC
    obtain ⟨rid', r', hRO', hR', hN'⟩ := h.2.2 X tX s' outer tcbO hX' hBindO hTO
    rw [hROO] at hRO'
    cases hRO'
    rw [hBo] at hR'
    have eB : b = r' := KernelObject.reply.inj (Option.some.inj hR')
    rw [← eB, hBN] at hN'
    cases hN'
  have hInv1 := (FinaliseFrameAny.returnUnheldSchedContext h.2.1 hOk).invExt
  have F := FinaliseFrame.of_releaseOnlyWrite
    (SchedContextOps.settleReturnedContext_releaseOnlyWrite st' (determineTargetCore st' c) sId)
    (SchedContextOps.settleReturnedContext_agree _ _ _)
    (SchedContextOps.settleReturnedContext_objects_invExt _ _ _ hInv1)
  exact ⟨settleReturnedContext_preserves_ipcInvariantFull _ _ _
      (returnUnheldSchedContext_preserves_ipcInvariantFull h.2.1 h.1 hFree hNoOwner
        hOuterFree hOk), F.invExt,
    (returnUnheldSchedContext_keepsLentContextHeads h.2.1 h.2.2 h.1.donationOwnerValid
      h.1.replyCallerLinkage.1 hRes hOk).of_loanWrite F.loan⟩

/-- **A holder's loan made its own keeps the bundle** (WS-ZA ZA6.34, the
thread-side cut's last write): the holder's owner code cleared, so its binding
`.donated scId o` becomes `.bound scId`, every other field kept.  The fourteen
binding-free conjuncts ride `donationReadAgreement`; of the donation conjuncts,
every post-state loan is a pre-state loan of another thread (the holder holds
none after), a loan's owner is never the holder (an owner is unbound, the
holder is not), and the holder's context is the one it held. -/
theorem updateTcb_ownerCleared_preserves_ipcInvariantFull (st : SystemState)
    (h : SeLe4n.ThreadId) (ht : TCB) (scId : SeLe4n.SchedContextId) (o : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt) (hInv : ipcInvariantFull st) (hT : st.getTcb? h = some ht)
    (hB : ht.schedContextBinding = .donated scId o) :
    ipcInvariantFull (st.updateTcb h fun t => { t with scBindingOwnerCode := 0 }) := by
  rw [SystemState.updateTcb_eq_of_some hT]
  have hPre := (SystemState.getTcb?_eq_some_iff st h ht).mp hT
  have hAt := insertObjects_getElem_self st h.toObjId
    (.tcb { ht with scBindingOwnerCode := 0 }) hObjInv
  have hFrame : ∀ oid : SeLe4n.ObjId, oid ≠ h.toObjId →
      ({ st with objects := (st.objects.insert h.toObjId
          (.tcb { ht with scBindingOwnerCode := 0 })) } : SystemState).objects[oid]? =
        st.objects[oid]? :=
    fun oid hne => insertObjects_getElem_ne st h.toObjId _ oid hne hObjInv
  have hAgree := donationReadAgreement_of_tcbFieldUpdateAgree st _ h.toObjId ht
    { ht with scBindingOwnerCode := 0 } hPre hAt hFrame rfl (pendingMessageReadAgrees_refl _)
    rfl rfl rfl rfl
  have hNoLoan : ∀ s' o', ({ ht with scBindingOwnerCode := 0 } : TCB).schedContextBinding ≠
      .donated s' o' := TCB.ownerCleared_not_donated ht
  -- A post-state loan is a pre-state loan of another thread.
  have hBwd : ∀ (t : SeLe4n.ThreadId) (tx : TCB) (s' : SeLe4n.SchedContextId)
      (o' : SeLe4n.ThreadId),
      ({ st with objects := (st.objects.insert h.toObjId
          (.tcb { ht with scBindingOwnerCode := 0 })) } : SystemState).objects[t.toObjId]? =
        some (.tcb tx) → tx.schedContextBinding = .donated s' o' →
      t.toObjId ≠ h.toObjId ∧ st.objects[t.toObjId]? = some (.tcb tx) := by
    intro t tx s' o' hx hd
    by_cases hk : t.toObjId = h.toObjId
    · rw [hk, hAt] at hx; cases hx; exact absurd hd (hNoLoan s' o')
    · exact ⟨hk, (hFrame _ hk) ▸ hx⟩
  refine ipcInvariantFull_of_donationReadAgreement st _ hInv hAgree ?_ ?_ ?_ ?_
  · intro t1 t2 tcb1 tcb2 s1 s2 h1 h2 hB1 hB2
    exact hInv.donationChainAcyclic t1 t2 tcb1 tcb2 s1 s2 (hBwd _ _ _ _ h1 hB1).2
      (hBwd _ _ _ _ h2 hB2).2 hB1 hB2
  · intro t tx s' owner hx hd
    obtain ⟨-, hx0⟩ := hBwd _ _ _ _ hx hd
    obtain ⟨⟨sc, hScAt, hBound⟩, ownerTcb, hOwner, hOwnerUnbound, hOwnerBlk⟩ :=
      hInv.donationOwnerValid t tx s' owner hx0 hd
    have hOk : owner.toObjId ≠ h.toObjId := by
      intro e; rw [e, hPre] at hOwner; cases hOwner; rw [hB] at hOwnerUnbound; cases hOwnerUnbound
    have hSk : s'.toObjId ≠ h.toObjId := by
      intro e; rw [e, hPre] at hScAt; cases hScAt
    exact ⟨⟨sc, by rw [hFrame _ hSk]; exact hScAt, hBound⟩, ownerTcb,
      by rw [hFrame _ hOk]; exact hOwner, hOwnerUnbound, hOwnerBlk⟩
  · intro t1 t2 tcb1 tcb2 s h1 h2 hNe hS1 hS2
    have back : ∀ (t : SeLe4n.ThreadId) (tx : TCB),
        ({ st with objects := (st.objects.insert h.toObjId
            (.tcb { ht with scBindingOwnerCode := 0 })) } : SystemState).objects[t.toObjId]? =
          some (.tcb tx) → tx.schedContextBinding.scId? = some s →
        ∃ ty, st.objects[t.toObjId]? = some (.tcb ty) ∧ ty.schedContextBinding.scId? = some s := by
      intro t tx hx hs
      by_cases hk : t.toObjId = h.toObjId
      · rw [hk, hAt] at hx; cases hx
        refine ⟨ht, hk ▸ hPre, ?_⟩
        rw [hB]
        have e : ({ ht with scBindingOwnerCode := 0 } : TCB).schedContextBinding = .bound scId := by
          unfold TCB.schedContextBinding SchedContextBinding.ofCodes
          have hb := hB
          unfold TCB.schedContextBinding SchedContextBinding.ofCodes at hb
          split at hb
          · cases hb
          · split at hb
            · cases hb
            · cases hb; simp_all
        rw [e] at hs; exact hs
      · exact ⟨tx, (hFrame _ hk) ▸ hx, hs⟩
    obtain ⟨y1, hy1, e1⟩ := back t1 tcb1 h1 hS1
    obtain ⟨y2, hy2, e2⟩ := back t2 tcb2 h2 hS2
    exact hInv.donationBudgetTransfer t1 t2 y1 y2 s hy1 hy2 hNe e1 e2
  · intro t1 t2 tcb1 tcb2 s1 s2 owner h1 h2 hB1 hB2
    exact hInv.donationOwnerUnique t1 t2 tcb1 tcb2 s1 s2 owner (hBwd _ _ _ _ h1 hB1).2
      (hBwd _ _ _ _ h2 hB2).2 hB1 hB2

/-- **The thread-side cut keeps the bundle the delete carries** (WS-ZA ZA6.34):
the head reply's upward link is a stack link
(`storeObject_reply_stackLinks_preserves_ipcInvariantFull`), the context's head is
content the bundle does not read
(`insertObjects_schedContextContentUpdate_preserves_ipcInvariantFull`), and a
holder's loan made its own is `updateTcb_ownerCleared_preserves_ipcInvariantFull`.
The lent-context fact loses the cut frame's head (`of_headLetGo`): after the cut
no thread holds the context on loan — its bound thread is the holder, whose loan
the cut made its own, or holds it as its own already. -/
theorem cutHeadFrameKeepingContext_preserves_finaliseLoanBundle (s : SystemState)
    (rid : SeLe4n.ReplyId) (h : finaliseLoanBundle s) :
    finaliseLoanBundle (Lifecycle.Suspend.cutHeadFrameKeepingContext s rid) := by
  obtain ⟨hFull, hInv, hW⟩ := h
  unfold Lifecycle.Suspend.cutHeadFrameKeepingContext
  cases hH : replyFrameHeadContext? s rid with
  | none => exact ⟨hFull, hInv, hW⟩
  | some scId =>
  obtain ⟨r0, sc0, hR0, hN0, hSc0, -⟩ := replyFrameHeadContext?_eq_some hH
  cases hR : s.getReply? rid with
  | none => rw [hR0] at hR; cases hR
  | some r =>
  rw [hR0] at hR; cases hR
  dsimp only
  cases hS : storeObject rid.toObjId (.reply { r0 with nextFrameCode := 0, headOfCode := 0 }) s with
  | error => exact ⟨hFull, hInv, hW⟩
  | ok p =>
  obtain ⟨⟨⟩, s1⟩ := p
  dsimp only
  have hRo := (SystemState.getReply?_eq_some_iff _ _ _).mp hR0
  have hI1 := storeObject_preserves_objects_invExt s s1 _ _ hInv hS
  have hFull1 := storeObject_reply_stackLinks_preserves_ipcInvariantFull
    (a' := { r0 with nextFrameCode := 0, headOfCode := 0 }) hInv hFull hR0 rfl rfl hS
  have hSco := (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc0
  have hSk : scId.toObjId ≠ rid.toObjId := by intro e; rw [e, hRo] at hSco; cases hSco
  have hSc1 : s1.objects[scId.toObjId]? = some (.schedContext sc0) := by
    rw [storeObject_objects_ne s s1 _ _ _ hSk hInv hS]; exact hSco
  let f : SchedContext → SchedContext := fun sc => { sc with scReplyCode := 0 }
  have hSc1' : s1.getSchedContext? scId = some sc0 := (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hSc1
  have e2 : s1.updateSchedContext scId f =
      { s1 with objects := s1.objects.insert scId.toObjId (.schedContext (f sc0)) } :=
    SystemState.updateSchedContext_eq_of_some hSc1' f
  have hFull2 : ipcInvariantFull (s1.updateSchedContext scId f) := by
    rw [e2]
    exact insertObjects_schedContextContentUpdate_preserves_ipcInvariantFull s1 _ sc0 _ hI1 hFull1
      hSc1 rfl
  have hI2 : (s1.updateSchedContext scId f).objects.invExt :=
    SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hI1
  -- Objects of the second state: the reply cut, the context rewritten, the rest kept.
  have hO2 : ∀ k : SeLe4n.ObjId, k ≠ rid.toObjId → k ≠ scId.toObjId →
      (s1.updateSchedContext scId f).objects[k]? = s.objects[k]? := by
    intro k h1 h2
    rw [e2, insertObjects_getElem_ne s1 _ _ k h2 hI1,
      storeObject_objects_ne s s1 _ _ _ h1 hInv hS]
  have hSc2 : (s1.updateSchedContext scId f).getSchedContext? scId = some (f sc0) := by
    rw [e2, SystemState.getSchedContext?_eq_some_iff]
    exact insertObjects_getElem_self s1 _ _ hI1
  have hRid2 : (s1.updateSchedContext scId f).objects[rid.toObjId]? =
      some (.reply { r0 with nextFrameCode := 0, headOfCode := 0 }) := by
    rw [e2, insertObjects_getElem_ne s1 _ _ _ (Ne.symm hSk) hI1]
    exact storeObject_objects_eq s s1 _ _ hInv hS
  have hN : ∀ r, s.objects[rid.toObjId]? = some (.reply r) → r.next = some (.head scId) := by
    intro r hr; rw [hRo] at hr; cases hr; exact hN0
  -- The frame from `s` up to the second state, off the cut reply.
  have F2 : ∀ oid : SeLe4n.ObjId, oid ≠ rid.toObjId →
      (s1.updateSchedContext scId f).objects[oid]? = s.objects[oid]? ∨
      ∃ pre post : KernelObject, s.objects[oid]? = some pre ∧
        (s1.updateSchedContext scId f).objects[oid]? = some post ∧ objectLoanKept post pre := by
    intro oid hne
    by_cases hk : oid = scId.toObjId
    · subst hk
      refine .inr ⟨.schedContext sc0, .schedContext (f sc0), hSco, ?_,
        objectLoanKept_of_inert (fun _ e => by cases e) (fun _ e => by cases e)⟩
      exact (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc2
    · exact .inl (hO2 oid hne hk)
  generalize hs2 : s1.updateSchedContext scId f = s2 at hFull2 hI2 hO2 hSc2 hRid2 F2 ⊢
  -- A loan of the context in the second state is held by its bound thread.
  have hLoanBound : ∀ (th : SeLe4n.ThreadId) (tx : TCB) (o : SeLe4n.ThreadId),
      s2.objects[th.toObjId]? = some (.tcb tx) → tx.schedContextBinding = .donated scId o →
      (s2.getSchedContext? scId).bind (·.boundThread) = some th := by
    intro th tx o hx hd
    obtain ⟨⟨sc, hs, hb⟩, -⟩ := hFull2.donationOwnerValid th tx scId o hx hd
    rw [(SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hs]; exact hb
  have hRidNoTcb2 : ∀ tx, s2.objects[rid.toObjId]? ≠ some (.tcb tx) := by
    intro tx e; rw [hRid2] at e; cases e
  -- The case with no write after the second state.
  have keep : (∀ (th : SeLe4n.ThreadId) (tx : TCB) (o : SeLe4n.ThreadId),
      s2.objects[th.toObjId]? = some (.tcb tx) → tx.schedContextBinding ≠ .donated scId o) →
      finaliseLoanBundle s2 :=
    fun hNo => ⟨hFull2, hI2, hW.of_headLetGo hN hNo hRidNoTcb2 F2⟩
  cases hB : (s2.getSchedContext? scId).bind (·.boundThread) with
  | none =>
    exact keep fun th tx o hx hd => by rw [hLoanBound th tx o hx hd] at hB; cases hB
  | some holder =>
  dsimp only
  cases hT : s2.getTcb? holder with
  | none =>
    refine keep fun th tx o hx hd => ?_
    have e := hLoanBound th tx o hx hd
    rw [hB] at e; cases e
    rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr hx] at hT; cases hT
  | some ht =>
  dsimp only
  have notLoan : (∀ s' o', ht.schedContextBinding = .donated s' o' → s' ≠ scId) →
      finaliseLoanBundle s2 := by
    intro hne
    refine keep fun th tx o hx hd => ?_
    have e := hLoanBound th tx o hx hd
    rw [hB] at e; cases e
    rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr hx] at hT; cases hT
    exact hne scId o hd rfl
  split
  · rename_i s' o hb
    split
    · rename_i hs
      rw [hs] at hb
      have hTo := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
      have hFull3 := updateTcb_ownerCleared_preserves_ipcInvariantFull s2 holder ht scId o hI2 hFull2 hT hb
      have hI3 := SystemState.updateTcb_preserves_objects_invExt s2 holder
        (fun t => { t with scBindingOwnerCode := 0 }) hI2
      rw [SystemState.updateTcb_eq_of_some hT] at hFull3 hI3 ⊢
      have hAt : (s2.objects.insert holder.toObjId (.tcb { ht with scBindingOwnerCode := 0 }))[holder.toObjId]? =
          some (.tcb { ht with scBindingOwnerCode := 0 }) :=
        ObjectStore.getElem?_insert_self s2.objects _ _ hI2
      have hNe3 : ∀ k : SeLe4n.ObjId, k ≠ holder.toObjId →
          (s2.objects.insert holder.toObjId (.tcb { ht with scBindingOwnerCode := 0 }))[k]? =
            s2.objects[k]? :=
        fun k hk => ObjectStore.getElem?_insert_ne s2.objects _ hk hI2
      have hHk : holder.toObjId ≠ rid.toObjId := by
        intro e; rw [e, hRid2] at hTo; cases hTo
      have hHs : holder.toObjId ≠ scId.toObjId := by
        intro e
        rw [e, (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc2] at hTo; cases hTo
      have hE : ∀ k : SeLe4n.ObjId, (markKeyChangeFrom s2 { s2 with objects := (s2.objects.insert holder.toObjId
          (.tcb { ht with scBindingOwnerCode := 0 })) } holder).objects[k]? =
          (s2.objects.insert holder.toObjId (.tcb { ht with scBindingOwnerCode := 0 }))[k]? :=
        fun k => by rw [markKeyChangeFrom_objects]
      refine ⟨ipcInvariantFull_of_objects_eq (markKeyChangeFrom_objects _ _ _) hFull3,
        by rw [markKeyChangeFrom_objects]; exact hI3, hW.of_headLetGo hN ?_ ?_ ?_⟩
      · intro th tx o' hx hd
        rw [hE] at hx
        by_cases hk : th.toObjId = holder.toObjId
        · rw [hk, hAt] at hx; cases hx; exact TCB.ownerCleared_not_donated ht _ _ hd
        · rw [hNe3 _ hk] at hx
          have e := hLoanBound th tx o' hx hd
          rw [hB] at e; cases e; exact hk rfl
      · intro tx
        rw [hE, hNe3 _ (Ne.symm hHk)]; exact hRidNoTcb2 tx
      · intro oid hne
        rw [hE]
        by_cases hk : oid = holder.toObjId
        · subst hk
          rw [hAt]
          refine .inr ⟨.tcb ht, _, ?_, rfl,
            objectLoanKept_tcb ⟨rfl, fun _ _ e => absurd e (TCB.ownerCleared_not_donated ht _ _)⟩⟩
          rw [← hO2 _ hHk hHs]; exact hTo
        · rw [hNe3 _ hk]; exact F2 oid hne
    · rename_i hs
      exact notLoan (fun a b e => by rw [hb] at e; cases e; exact hs)
  · rename_i hnd
    exact notLoan (fun a b e => absurd e (hnd a b))

/-- **The thread-side cut, as the closure asks it, keeps the bundle**
(`cutHeadFrameKeepingContext_preserves_finaliseLoanBundle`, at the reply the
cancelled caller waits on). -/
theorem cutCancelledCallerHead_preserves_finaliseLoanBundle (s : SystemState) (t : TCB)
    (h : finaliseLoanBundle s) :
    finaliseLoanBundle (Lifecycle.Suspend.cutCancelledCallerHead s t) := by
  unfold Lifecycle.Suspend.cutCancelledCallerHead
  split
  · unfold Lifecycle.Suspend.cutThreadHeadFrameKeepingContext
    split
    · exact h
    · exact cutHeadFrameKeepingContext_preserves_finaliseLoanBundle _ _ h
  · exact h

theorem finaliseCutStep_keepsFinaliseLoanBundle : FinaliseCutStep finaliseLoanBundle :=
  fun s _ _ _ t h _ _ _ _ => cutCancelledCallerHead_preserves_finaliseLoanBundle s t h

/-- A step whose frame is a `FinaliseFrame` keeps the bundle the delete carries
once it keeps the IPC bundle: the frame keeps the table well formed and every
lent context headed by its lender. -/
theorem finaliseLoanBundle.of_frame {s s' : SystemState} (h : finaliseLoanBundle s)
    (hI : ipcInvariantFull s') (F : FinaliseFrame s s') : finaliseLoanBundle s' :=
  ⟨hI, F.invExt, h.2.2.of_loanWrite F.loan⟩

/-- **The finalisation keeps the bundle the delete carries**, every step of it
(`finaliseFinalObject_closed_linked`, on a state whose scheduling links hold):
each step's IPC theorem, its frame for the table and the lent-context fact, the
two steps that read the fact — the unstack
(`finaliseUnstack_keepsLentContextHeads`, on a context its holder's unbind left
bound to no thread, `finaliseSchedContextUnbind_unbound`) and the reply cancel
(`finaliseReplyStep_keepsIpcInvariantFull`) — and the pop off an unheld
context, which reads the binding pair as well
(`finaliseUnheldStep_keepsFinaliseLoanBundle`). -/
theorem finaliseFinalObject_preserves_finaliseLoanBundle (target : UInt64) (st : SystemState)
    (h : finaliseLoanBundle st) (hL : schedContextLinkInvariant st) :
    finaliseLoanBundle (finaliseFinalObject target st) :=
  (finaliseFinalObject_closed_linked finaliseLoanBundle
    (fun e s ep t tcb h hE _ hT hC =>
      h.of_frame (storeEndpointWaiterCancelled_preserves_ipcInvariantFull s e ep t tcb h.2.1 h.1
        hE hT hC _) (FinaliseFrame.storeEndpointWaiterCancelled s e t _ h.2.1))
    (fun n s _ t tcb h _ _ hT hC =>
      have F := FinaliseFrame.notificationCancel s t tcb n h.2.1
        (notificationWaiterCancellable_blocked hC)
      h.of_frame (notificationWaiterCancel_preserves_ipcInvariantFull s n t tcb h.2.1 h.1 hT hC)
        (F.trans (FinaliseFrame.wakeCancelledWaiter _ t F.invExt)))
    (fun n s _ t h _ _ hCode hIn =>
      h.of_frame (storeUnbindNotification_preserves_ipcInvariantFull s n t h.2.1 h.1 hCode hIn)
        (FinaliseFrame.storeUnbindNotification s t n h.2.1))
    (fun s t tcb h hT hS hId =>
      h.of_frame (finaliseScDescheduleStep_keepsIpcInvariantFull s t tcb ⟨h.1, h.2.1⟩ hT hS hId).1
        (FinaliseFrame.descheduleAt s t _ h.2.1))
    (fun s s' t tcb sc x h hT hS hSc hB hOk =>
      h.of_frame (finaliseScReleaseStep_keepsIpcInvariantFull s s' t tcb sc x ⟨h.1, h.2.1⟩ hT hS
        hSc hB hOk).1 (FinaliseFrame.cancelBoundDonationOnCore h.2.1 hOk))
    (fun s n t tcb nt h hT hI hN hC =>
      h.of_frame (finaliseNotificationCancelStep_keepsIpcInvariantFull s n t tcb nt ⟨h.1, h.2.1⟩ hT
        hI hN hC).1 (FinaliseFrame.notificationCancel s t tcb n h.2.1 hI))
    (fun s e q t ep tcb h hT hE hC =>
      h.of_frame (finaliseEndpointCancelStep_keepsIpcInvariantFull s e q t ep tcb ⟨h.1, h.2.1⟩ hT hE
        hC).1 (FinaliseFrame.storeEndpointBlockedCancelled s e q t ep h.2.1))
    (fun s t tcb h hT hS hI hId =>
      h.of_frame (finaliseSuspendStep_keepsIpcInvariantFull s t tcb ⟨h.1, h.2.1⟩ hT hS hI hId).1
        (FinaliseFrame.suspend s t h.2.1))
    (fun s t h =>
      h.of_frame (finaliseReleaseStep_keepsIpcInvariantFull s t ⟨h.1, h.2.1⟩).1
        (FinaliseFrame.releaseCores s t h.2.1))
    (fun s s1 x sc rid r h hSc hRep hR hN hS s₀ h₀ hA hS₀ =>
      have hI := finaliseUnstackStep_keepsIpcInvariantFull s s1 x sc rid r ⟨h.1, h.2.1⟩ hSc hRep hR
        hN hS s₀ ⟨h₀.1, h₀.2.1⟩ hA hS₀
      ⟨hI.1, hI.2, finaliseUnstack_keepsLentContextHeads h.2.1 h.1.donationOwnerValid h.2.2 hSc
        (finaliseSchedContextUnbind_released h₀.2.1 hA (hS₀ ▸ hSc)) hR hN hS⟩)
    finaliseReplyStep_keepsIpcInvariantFull
    (fun s s1 x tid t h hT hC e =>
      have hI := finaliseUnstashStep_keepsIpcInvariantFull s s1 x tid t ⟨h.1, h.2.1⟩ hT hC e
      ⟨hI.1, hI.2, h.2.2.of_loanWrite (e ▸ (FinaliseFrame.updateTcb s tid _ h.2.1).loan)⟩)
    ⟨fun s t h => h.of_frame (cancelYieldTo_preserves_ipcInvariantFull s t h.2.1 h.1)
        (FinaliseFrame.cancelYieldTo s t h.2.1),
     fun s c h => h.of_frame (completeYieldFrom_preserves_ipcInvariantFull s c h.2.1 h.1)
        (FinaliseFrame.completeYieldFrom s c h.2.1)⟩
    (fun s x r c t h _ hL hX _ hT hA => finaliseUnheldStep_keepsFinaliseLoanBundle s x r c t h hL hX hT hA)
    finaliseCutStep_keepsFinaliseLoanBundle
    (fun s c h => h.of_frame (unbindSchedContextNotification_preserves_ipcInvariantFull s c h.2.1 h.1)
      (FinaliseFrame.unbindSchedContextNotification s c h.2.1))
    target st h h.2.1 hL).1

/-- **The finalisation keeps the IPC bundle**, on a state where every lent
context is headed by its lender and the scheduling links hold
(`finaliseFinalObject_preserves_finaliseLoanBundle`). -/
theorem finaliseFinalObject_preserves_ipcInvariantFull (target : UInt64) (st : SystemState)
    (hObjInv : st.objects.invExt) (hInv : ipcInvariantFull st)
    (hW : lentContextHeadsLenderFrame st) (hL : schedContextLinkInvariant st) :
    ipcInvariantFull (finaliseFinalObject target st) :=
  (finaliseFinalObject_preserves_finaliseLoanBundle target st ⟨hInv, hObjInv, hW⟩ hL).1

/-- **The bundle the finalising delete carries along its whole chain**: the
finalisation's bundle (`finaliseLoanBundle`) and the scheduling links the
context retire reads its own links against (`schedContextLinkInvariant`). -/
def finalisingDeleteBundle (s : SystemState) : Prop :=
  finaliseLoanBundle s ∧ schedContextLinkInvariant s

/-- The thread-side half of the binding pair, on the bundle the delete carries
(`schedContextBindingBidirectional_of_consistent`). -/
theorem finalisingDeleteBundle.bidirectional {s : SystemState} (h : finalisingDeleteBundle s) :
    schedContextBindingBidirectional s :=
  schedContextBindingBidirectional_of_consistent h.2.binding h.1.1.donationOwnerValid

/-- The bundle reads the objects and the scheduler alone. -/
theorem finalisingDeleteBundle.of_objects_scheduler_eq {s s' : SystemState}
    (hO : s'.objects = s.objects) (hS : s'.scheduler = s.scheduler)
    (h : finalisingDeleteBundle s) : finalisingDeleteBundle s' := by
  refine ⟨⟨ipcInvariantFull_of_objects_eq hO h.1.1, by rw [hO]; exact h.1.2.1, ?_⟩,
    (SchedLinkFrame.of_objects_eq hO (by rw [hS])).preserves h.2⟩
  have := h.1.2.2
  unfold lentContextHeadsLenderFrame at this ⊢
  rw [hO]; exact this

/-- **The finalisation keeps the bundle the delete carries**: its own bundle
(`finaliseFinalObject_preserves_finaliseLoanBundle`) and the scheduling links
(`finaliseFinalObject_preserves_schedContextLinkInvariant`). -/
theorem finaliseFinalObject_preserves_finalisingDeleteBundle (target : UInt64) (st : SystemState)
    (h : finalisingDeleteBundle st) : finalisingDeleteBundle (finaliseFinalObject target st) :=
  ⟨finaliseFinalObject_preserves_finaliseLoanBundle target st h.1 h.2,
    finaliseFinalObject_preserves_schedContextLinkInvariant target st h.1.2.1 h.2⟩

/-- **The retire after the finalisation keeps the bundle the delete carries**:
the finalisation's (`finaliseFinalObject_preserves_finalisingDeleteBundle`), then
the retire's (`retireFinalObject_preserves_ipcInvariantFull`,
`retireFinalObject_keepsLentContextHeads`,
`retireFinalObject_preserves_schedContextLinkInvariant`). -/
theorem retireFinalisedObject_preserves_finalisingDeleteBundle (ec : Concurrency.CoreId)
    (target finalWord : UInt64) (st : SystemState) (h : finalisingDeleteBundle st) :
    finalisingDeleteBundle (retireFinalisedObject ec target finalWord st) := by
  rcases retireFinalisedObject_cases ec target finalWord st with ⟨_, hR⟩ | ⟨_, hR⟩ <;> rw [hR]
  · -- WS-ZA ZA6.32: an interrupt node's retire writes no object and no
    -- scheduler field.
    have hO := retireIrqNode_objects st (⟨target⟩ : SeLe4n.ObjId)
    have hS := retireIrqNode_scheduler st (⟨target⟩ : SeLe4n.ObjId)
    obtain ⟨⟨hI, hX, hH⟩, hL⟩ := h
    refine ⟨⟨ipcInvariantFull_of_objects_eq hO hI, by rw [hO]; exact hX, ?_⟩,
      SchedLinkFrame.preserves ⟨fun o => by rw [hO], fun o => by rw [hO], fun o => by rw [hO],
        by rw [hS]⟩ hL⟩
    unfold lentContextHeadsLenderFrame at hH ⊢
    rw [hO]; exact hH
  obtain ⟨h1, hL⟩ := finaliseFinalObject_preserves_finalisingDeleteBundle target _ h
  have h2 := retireFinalObject_preserves_ipcInvariantFull ec target finalWord _ h1.2.1 h1.1
    hL.budgets
  exact ⟨⟨h2.1, h2.2, retireFinalObject_keepsLentContextHeads ec target finalWord _ h1.2.1 h1.2.2⟩,
    retireFinalObject_preserves_schedContextLinkInvariant ec target finalWord _ h1.2.1 hL⟩

-- ============================================================================
-- §5  The finalising delete and revocation
-- ============================================================================

/-- **The slot delete and the page teardown keep the bundle the delete
carries** — the state the finalisation then runs on. -/
theorem cspaceDeleteSlotTeardown_preserves_finalisingDeleteBundle {ec : Concurrency.CoreId}
    {addr : CSpaceAddr} {named : List SeLe4n.ObjId} {pages : List MappedPage}
    {st st1 st2 : SystemState} (h : finalisingDeleteBundle st)
    (hD : cspaceDeleteSlot addr st = .ok ((), st1))
    (hF : finaliseDestroyedCapabilities ec named pages st1 = .ok ((), st2)) :
    finalisingDeleteBundle st2 := by
  have hI1 := cspaceDeleteSlot_preserves_objects_invExt st st1 addr h.1.2.1 hD
  have h2 := finaliseDestroyedCapabilities_preserves_ipcInvariantFull ec _ _ st1 st2 hI1
    (cspaceDeleteSlot_preserves_ipcInvariantFull st st1 addr h.1.2.1 h.1.1 hD) hF
  exact ⟨⟨h2.1, h2.2, finaliseDestroyedCapabilities_keepsLentContextHeads ec _ _ st1 st2 hI1
      (cspaceDeleteSlot_keepsLentContextHeads st st1 addr h.1.2.1 h.1.2.2 hD) hF⟩,
    finaliseDestroyedCapabilities_preserves_schedContextLinkInvariant hI1
      (cspaceDeleteSlot_preserves_schedContextLinkInvariant h.1.2.1 h.2 hD) hF⟩

/-- **An exchange of two slots keeps the bundle the delete carries.** -/
theorem exchangeSlots_preserves_finalisingDeleteBundle {st : SystemState}
    (h : finalisingDeleteBundle st) (a b : SlotRef) :
    finalisingDeleteBundle (st.exchangeSlots a b) :=
  ⟨⟨exchangeSlots_preserves_ipcInvariantFull h.1.2.1 h.1.1 a b,
      SystemState.exchangeSlots_invExt h.1.2.1 a b,
      exchangeSlots_keepsLentContextHeads h.1.2.1 h.1.2.2 a b⟩,
    (SchedLinkFrame.exchangeSlots h.1.2.1 a b).preserves h.2⟩

/-- `.cspaceDelete`: the finalising delete keeps the bundle it carries — the
delete's own theorems, then the teardown's, then the finalisation's and the
retire's. -/
theorem cspaceDeleteSlotFinalising_preserves_finalisingDeleteBundle
    (ec : Concurrency.CoreId) (addr : CSpaceAddr) (st st' : SystemState)
    (h : finalisingDeleteBundle st)
    (hStep : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    finalisingDeleteBundle st' := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' hStep
  exact retireFinalisedObject_preserves_finalisingDeleteBundle ec _ _ st2
    (cspaceDeleteSlotTeardown_preserves_finalisingDeleteBundle h hD hF)

/-- `.cspaceDelete`: the finalising delete preserves the IPC bundle, on a state
where every lent context is headed by its lender and the scheduling links hold. -/
theorem cspaceDeleteSlotFinalising_preserves_ipcInvariantFull
    (ec : Concurrency.CoreId) (addr : CSpaceAddr) (st st' : SystemState)
    (hObjInv : st.objects.invExt) (hInv : ipcInvariantFull st)
    (hW : lentContextHeadsLenderFrame st) (hL : schedContextLinkInvariant st)
    (hStep : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    ipcInvariantFull st' :=
  (cspaceDeleteSlotFinalising_preserves_finalisingDeleteBundle ec addr st st'
    ⟨⟨hInv, hObjInv, hW⟩, hL⟩ hStep).1.1

/-- `.cspaceRevoke`: the finalising revocation keeps the bundle the delete
carries — through every delete it runs and every finalisation. -/
theorem cspaceRevokeCdtFinalising_preserves_finalisingDeleteBundle
    (ec : Concurrency.CoreId) (addr : CSpaceAddr) (st st' : SystemState)
    (h : finalisingDeleteBundle st)
    (hStep : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    finalisingDeleteBundle st' :=
  cspaceRevokeCdtFinalising_closed finalisingDeleteBundle
    (fun c s s' hQ hD => cspaceDeleteSlotFinalising_preserves_finalisingDeleteBundle ec c s s' hQ hD)
    (fun d s hQ => finaliseFinalObject_preserves_finalisingDeleteBundle d s hQ)
    (fun a b _ hQ _ _ => exchangeSlots_preserves_finalisingDeleteBundle hQ a b)
    h hStep

/-- `.cspaceRevoke`: the finalising revocation preserves the IPC bundle. -/
theorem cspaceRevokeCdtFinalising_preserves_ipcInvariantFull
    (ec : Concurrency.CoreId) (addr : CSpaceAddr) (st st' : SystemState)
    (hObjInv : st.objects.invExt) (hInv : ipcInvariantFull st)
    (hW : lentContextHeadsLenderFrame st) (hL : schedContextLinkInvariant st)
    (hStep : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    ipcInvariantFull st' :=
  (cspaceRevokeCdtFinalising_preserves_finalisingDeleteBundle ec addr st st'
    ⟨⟨hInv, hObjInv, hW⟩, hL⟩ hStep).1.1

/-- `.tcbSetSpace` through the zombie delete preserves the IPC bundle: the loop's
passes are a chain of finalising deletes and finalisations carrying the bundle
the delete carries, and the plain space change after them preserves it
(`copyThreadSpaces_preserves_ipcInvariantFull`). -/
theorem copyThreadSpacesZombie_preserves_ipcInvariantFull (ec : Concurrency.CoreId)
    (st st' : SystemState) (vtid : SeLe4n.ValidThreadId) (cnSrc vrSrc : CSpaceAddr) (cnData : UInt64)
    (fhSrc : CSpaceAddr) (hObjInv : st.objects.invExt) (hInv : ipcInvariantFull st)
    (hW : lentContextHeadsLenderFrame st) (hL : schedContextLinkInvariant st)
    (hStep : copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    ipcInvariantFull st' := by
  have hChain : ∀ s, FinalisingDeleteChain ec st s → finalisingDeleteBundle s := fun _ hR =>
    hR.closed finalisingDeleteBundle
      (fun c s s' hQ hD => cspaceDeleteSlotFinalising_preserves_finalisingDeleteBundle ec c s s' hQ hD)
      (fun d s hQ => finaliseFinalObject_preserves_finalisingDeleteBundle d s hQ)
      (fun a b _ hQ _ _ => exchangeSlots_preserves_finalisingDeleteBundle hQ a b)
      ⟨⟨hInv, hObjInv, hW⟩, hL⟩
  rcases copyThreadSpacesZombie_cases hStep with h1 | ⟨s, hR, rfl | h2⟩
  · exact copyThreadSpaces_preserves_ipcInvariantFull ec st st' vtid cnSrc vrSrc cnData fhSrc hObjInv hInv
      hL.budgets h1
  · exact (hChain _ hR).1.1
  · obtain ⟨⟨hI, hO, -⟩, hL'⟩ := hChain s hR
    exact copyThreadSpaces_preserves_ipcInvariantFull ec s st' vtid cnSrc vrSrc cnData fhSrc hO hI
      hL'.budgets h2

/-- `.cspaceDelete`: the zombie delete keeps the bundle the delete carries — a
chain of finalising deletes, finalisations and exchanges (`cspaceDeleteSlotZombie_closed`). -/
theorem cspaceDeleteSlotZombie_preserves_finalisingDeleteBundle
    (ec : Concurrency.CoreId) (addr : CSpaceAddr) (st st' : SystemState)
    (h : finalisingDeleteBundle st)
    (hStep : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    finalisingDeleteBundle st' :=
  cspaceDeleteSlotZombie_closed finalisingDeleteBundle
    (fun c s s' hQ hD => cspaceDeleteSlotFinalising_preserves_finalisingDeleteBundle ec c s s' hQ hD)
    (fun d s hQ => finaliseFinalObject_preserves_finalisingDeleteBundle d s hQ)
    (fun a b _ hQ _ _ => exchangeSlots_preserves_finalisingDeleteBundle hQ a b)
    h hStep

/-- `.cspaceDelete`: the zombie delete preserves the IPC bundle. -/
theorem cspaceDeleteSlotZombie_preserves_ipcInvariantFull
    (ec : Concurrency.CoreId) (addr : CSpaceAddr) (st st' : SystemState)
    (hObjInv : st.objects.invExt) (hInv : ipcInvariantFull st)
    (hW : lentContextHeadsLenderFrame st) (hL : schedContextLinkInvariant st)
    (hStep : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    ipcInvariantFull st' :=
  (cspaceDeleteSlotZombie_preserves_finalisingDeleteBundle ec addr st st'
    ⟨⟨hInv, hObjInv, hW⟩, hL⟩ hStep).1.1

/-- **`seL4_IRQHandler_SetNotification` preserves `ipcInvariantFull`**, as the
delete and the copy each do. -/
theorem irqHandlerSetNotification_preserves_ipcInvariantFull {ec : Concurrency.CoreId}
    {line : Nat} {src : CSpaceAddr} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hInv : ipcInvariantFull st)
    (hW : lentContextHeadsLenderFrame st) (hL : schedContextLinkInvariant st)
    (h : irqHandlerSetNotification ec line src st = .ok ((), st')) :
    ipcInvariantFull st' := by
  obtain ⟨-, st1, -, -, -, hD, hC⟩ := irqHandlerSetNotification_ok hObjInv h
  have hB := cspaceDeleteSlotZombie_preserves_finalisingDeleteBundle ec _ st st1
    ⟨⟨hInv, hObjInv, hW⟩, hL⟩ hD
  exact cspaceCopy_preserves_ipcInvariantFull st1 st' src _ _ hB.1.2.1 hB.1.1 hC

end SeLe4n.Kernel
