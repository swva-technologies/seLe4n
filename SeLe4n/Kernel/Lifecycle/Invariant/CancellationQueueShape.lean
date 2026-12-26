-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Invariant.SuspendPreservation

/-!
# The cancellation's endpoint arm

`cancelIpcBlocking`'s blocked-on-endpoint arm is
`restoreToReadyCancelled (removeFromBlockingEndpoint st v e) v`: seL4's
`tcbEPDequeue` on the one ring the thread's state names, then the restore.

WS-WQ: the dequeue is a constant-time ring removal (`WaitRing.removeLinks` and
the endpoint's head word), an `EndpointRingWrite`
(`removeFromBlockingEndpoint_ringWrite`), so every carriage stated for ring
writes covers it, `ipcInvariantFull` included.  The restore rewrites the one
thread; `restoreToReadyStaging_preserves_ipcInvariantFull` carries the bundle
across it.  The sweep-coherence hypotheses the dual queue needed (a promoted
head or tail, a promoted successor's membership witness) have no counterpart:
the ring holds no boundary to promote.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.RobinHood

-- ============================================================================
-- §1  What the restore installs
-- ============================================================================
/-- **WS-RR RR7.22 (residual)**: the TCB `restoreToReadyStaging` installs, named
so proofs can quantify over it. -/
noncomputable def restoredTcb (tcb : TCB) (restart : Bool) : TCB :=
  if restart then tcb.restoredToRestart else tcb.restoredToReady

/-- The restore *is* that store — the lookup-then-write reading of the in-place
rewrite `SystemState.updateTcb` the restore is spelled with (the rewrite's
proof argument is what the raw spelling lacks, and it is erased here). -/
theorem restoreToReadyStaging_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (restart : Bool) :
    Lifecycle.Suspend.restoreToReadyStaging st tid restart =
      (match st.getTcb? tid with
       | some tcb =>
         { st with objects := st.objects.insert tid.toObjId (.tcb (restoredTcb tcb restart)) }
       | none => st) := by
  unfold Lifecycle.Suspend.restoreToReadyStaging
  cases hT : st.getTcb? tid with
  | some tcb => rw [SystemState.updateTcb_eq_of_some hT]; try rfl
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]

/-- **The complete description**: the restored TCB is the original with exactly
five fields rewritten — the three the clear names (WS-ZA ZA6.22 added the fault
record), and the two a restart writes (WS-SX SX4): `registerContext`, whose PC
moves back to the restart PC, and `threadState`, set to `.Restart`.  No
invariant conjunct reads either.  Stated as one record
update rather than as a list of fields that agree, so a field added to `TCB` is
covered by construction. -/
theorem restoredTcb_eq (tcb : TCB) (restart : Bool) :
    restoredTcb tcb restart =
      (TCB.setIpcState
        { TCB.setPendingFault { tcb with
            pendingReceiveReplyCode := 0 } none with
          registerContext := (restoredTcb tcb restart).registerContext
          threadState := (restoredTcb tcb restart).threadState } .ready) := by
  unfold restoredTcb; cases restart <;> rfl

@[simp] theorem restoredTcb_ipcState (tcb : TCB)
    (restart : Bool) :
    (restoredTcb tcb restart).ipcState = .ready := by
  unfold restoredTcb; cases restart <;> rfl

@[simp] theorem restoredTcb_pendingReceiveReply (tcb : TCB)
    (restart : Bool) :
    (restoredTcb tcb restart).pendingReceiveReply = none := by
  unfold restoredTcb; cases restart <;> rfl

/-- **WS-RR RR8.7**: the restore leaves the reply link alone.  The sibling of the
five clears above, for the one field of the six the restore does *not* write and
that the reply-linkage conjunct reads. -/
@[simp] theorem restoredTcb_replyObject (tcb : TCB)
    (restart : Bool) :
    (restoredTcb tcb restart).replyObject = tcb.replyObject := by
  unfold restoredTcb; cases restart <;> rfl

theorem restoreToReadyStaging_objects_self (st : SystemState) (tid : SeLe4n.ThreadId)
    (restart : Bool) (tcb : TCB)
    (hInv : st.objects.invExt) (hTcb : st.getTcb? tid = some tcb) :
    (Lifecycle.Suspend.restoreToReadyStaging st tid restart).objects[tid.toObjId]?
      = some (.tcb (restoredTcb tcb restart)) := by
  rw [restoreToReadyStaging_eq, hTcb]
  exact ObjectStore.getElem?_insert_self st.objects tid.toObjId _ hInv

theorem restoreToReadyStaging_objects_ne (st : SystemState) (tid : SeLe4n.ThreadId)
    (restart : Bool) (k : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (hNe : k ≠ tid.toObjId) :
    (Lifecycle.Suspend.restoreToReadyStaging st tid restart).objects[k]? = st.objects[k]? := by
  rw [restoreToReadyStaging_eq]
  cases hTcb : st.getTcb? tid with
  | none => rfl
  | some tcb =>
    show (st.objects.insert tid.toObjId (KernelObject.tcb (restoredTcb tcb restart)))[k]?
        = st.objects[k]?
    exact ObjectStore.getElem?_insert_ne st.objects _ hNe hInv
/-- **The restore's TCB pullback**: away from the restored thread a TCB is the
pre-state's, and at it the restored record. -/
theorem restoreToReadyStaging_tcb_pullback (s : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (t1 : TCB) (hInv : s.objects.invExt)
    (hT : s.objects[v.toObjId]? = some (.tcb t1)) (k : SeLe4n.ObjId) (tA : TCB)
    (h : (Lifecycle.Suspend.restoreToReadyStaging s v restart).objects[k]? = some (.tcb tA)) :
    (k ≠ v.toObjId ∧ s.objects[k]? = some (.tcb tA)) ∨
      (k = v.toObjId ∧ tA = restoredTcb t1 restart) := by
  by_cases hk : k = v.toObjId
  · subst hk
    rw [restoreToReadyStaging_objects_self s v restart t1 hInv
      ((SystemState.getTcb?_eq_some_iff s v t1).mpr hT)] at h
    exact Or.inr ⟨rfl, (KernelObject.tcb.inj (Option.some.inj h)).symm⟩
  · exact Or.inl ⟨hk, (restoreToReadyStaging_objects_ne s v restart k hInv hk).symm.trans h⟩

/-- A slot holding no TCB is untouched by the restore. -/
theorem restoreToReadyStaging_nonTcb (s : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (t1 : TCB) (hInv : s.objects.invExt)
    (hT : s.objects[v.toObjId]? = some (.tcb t1)) (k : SeLe4n.ObjId) (o : KernelObject)
    (hNotTcb : ∀ t, o ≠ .tcb t) :
    (Lifecycle.Suspend.restoreToReadyStaging s v restart).objects[k]? = some o ↔
      s.objects[k]? = some o := by
  by_cases hk : k = v.toObjId
  · subst hk
    rw [restoreToReadyStaging_objects_self s v restart t1 hInv
      ((SystemState.getTcb?_eq_some_iff s v t1).mpr hT), hT]
    exact ⟨fun x => absurd (Option.some.inj x).symm (hNotTcb _),
      fun x => absurd (Option.some.inj x).symm (hNotTcb _)⟩
  · rw [restoreToReadyStaging_objects_ne s v restart k hInv hk]

/-- **The restore keeps the whole IPC bundle** for a thread that is not blocked
on a reply (the reply arm returns its donation first) and carries no timeout
budget: it writes one TCB, moving it to `.ready` with no stashed reply and its
message, slots, bindings and reply link as they were. -/
theorem restoreToReadyStaging_preserves_ipcInvariantFull (s : SystemState)
    (v : SeLe4n.ThreadId) (restart : Bool) (t1 : TCB) (hInv : s.objects.invExt)
    (hT : s.objects[v.toObjId]? = some (.tcb t1))
    (hNotReply : ∀ ep, t1.ipcState ≠ .blockedOnReply ep)
    (hBudgets : allTimeoutBudgetsNone s) (h : ipcInvariantFull s) :
    ipcInvariantFull (Lifecycle.Suspend.restoreToReadyStaging s v restart) := by
  have hPull := restoreToReadyStaging_tcb_pullback s v restart t1 hInv hT
  have hOther := restoreToReadyStaging_nonTcb s v restart t1 hInv hT
  have hUnlinked : t1.replyObject = none :=
    replyObject_none_of_not_blockedOnReply s h.replyCallerLinkage v t1 hT hNotReply
  -- Every field but the five the restore names reads through.
  have hBack : ∀ (tid : SeLe4n.ThreadId) (tA : TCB),
      (Lifecycle.Suspend.restoreToReadyStaging s v restart).objects[tid.toObjId]? =
        some (.tcb tA) →
      ∃ t0, s.objects[tid.toObjId]? = some (.tcb t0) ∧
        t0.schedContextBinding = tA.schedContextBinding ∧ t0.timeoutBudget = tA.timeoutBudget ∧
        t0.replyObject = tA.replyObject ∧ t0.pendingMessage = tA.pendingMessage ∧
        t0.spaceCells = tA.spaceCells ∧ t0.boundNotificationCode = tA.boundNotificationCode ∧
        (tA = t0 ∨ (tA.ipcState = .ready ∧ tA.pendingReceiveReply = none)) := by
    intro tid tA hA
    rcases hPull tid.toObjId tA hA with ⟨_, h0⟩ | ⟨hk, rfl⟩
    · exact ⟨tA, h0, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
    · refine ⟨t1, hk ▸ hT, ?_⟩
      unfold restoredTcb; cases restart <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hFwd : ∀ (tid : SeLe4n.ThreadId) (t0 : TCB), tid.toObjId ≠ v.toObjId →
      s.objects[tid.toObjId]? = some (.tcb t0) →
      (Lifecycle.Suspend.restoreToReadyStaging s v restart).objects[tid.toObjId]? =
        some (.tcb t0) := fun tid t0 hk h0 =>
    (restoreToReadyStaging_objects_ne s v restart _ hInv hk).trans h0
  have hBind : sameSchedContextBindings s (Lifecycle.Suspend.restoreToReadyStaging s v restart) :=
    fun tid tA hA => by
      obtain ⟨t0, h0, e, -⟩ := hBack tid tA hA
      exact ⟨t0, h0, e⟩
  have hNotV : ∀ (tid : SeLe4n.ThreadId) (t0 : TCB), s.objects[tid.toObjId]? = some (.tcb t0) →
      t0.replyObject ≠ none → tid.toObjId ≠ v.toObjId := by
    intro tid t0 h0 hR hEq
    rw [hEq, hT] at h0; cases h0; exact hR hUnlinked
  have hOwner : donationOwnerFrame s (Lifecycle.Suspend.restoreToReadyStaging s v restart) := by
    refine ⟨fun scId sc hsc => ⟨sc, (hOther _ _ (by simp)).mpr hsc, rfl⟩, ?_⟩
    intro owner ownerTcb hO hUnbound hBlocked
    have hne : owner.toObjId ≠ v.toObjId := by
      intro hEq
      rw [hEq, hT] at hO; cases hO
      obtain ⟨ep, hb⟩ := hBlocked
      exact hNotReply ep hb
    exact ⟨ownerTcb, hFwd owner ownerTcb hne hO, hUnbound, hBlocked⟩
  refine ⟨fun oid n hN => h.ipcInvariant oid n ((hOther _ _ (by simp)).mp hN), ?_, ?_, ?_,
    ?_, ?_, donationOwnerValid_of_frames hBind hOwner h.donationOwnerValid,
    donationBudgetTransfer_of_sameSchedContextBindings hBind h.donationBudgetTransfer, ?_, ?_,
    donationOwnerUnique_of_sameSchedContextBindings hBind h.donationOwnerUnique, ?_⟩
  · intro tid tA msg hA hMsg
    obtain ⟨t0, h0, -, -, -, e, -⟩ := hBack tid tA hA
    exact h.allPendingMessagesBounded tid t0 msg h0 (e.trans hMsg)
  · refine ⟨fun oid n badge hN hB => h.badgeWellFormed.1 oid n badge
      ((hOther _ _ (by simp)).mp hN) hB, ?_⟩
    intro oid o slot cap badge hC hL hB
    cases o with
    | tcb tA =>
      rcases hPull oid tA hC with ⟨_, h0⟩ | ⟨rfl, rfl⟩
      · exact h.badgeWellFormed.2 oid (.tcb tA) slot cap badge h0 hL hB
      · refine h.badgeWellFormed.2 v.toObjId (.tcb t1) slot cap badge hT ?_ hB
        have hCells : (restoredTcb t1 restart).spaceCells = t1.spaceCells := by
          unfold restoredTcb; cases restart <;> rfl
        simpa [KernelObject.slotCap, TCB.spaceSlotCap, hCells] using hL
    | _ =>
      exact h.badgeWellFormed.2 oid _ slot cap badge ((hOther _ _ (by simp)).mp hC) hL hB
  · intro tid tA hA
    rcases hPull tid.toObjId tA hA with ⟨_, h0⟩ | ⟨_, rfl⟩
    · exact h.blockedThreadsPendingMessageConsistent tid tA h0
    · rw [restoredTcb_eq]
      simp only [TCB.ipcState_setIpcState]
  · exact blockedThreadTimeoutConsistent_of_frame
      (fun tid tA hA => by
        obtain ⟨t0, h0, -, e, -⟩ := hBack tid tA hA
        exact ⟨t0, h0, e⟩) hBudgets
  · exact donationOwnerValid_implies_donationChainAcyclic _
      (donationOwnerValid_of_frames hBind hOwner h.donationOwnerValid)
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
      · rw [restoredTcb_ipcState] at hBlk; cases hBlk
  · have hPRR : ∀ (tid : SeLe4n.ThreadId) (tA : TCB) (rid : SeLe4n.ReplyId),
        (Lifecycle.Suspend.restoreToReadyStaging s v restart).getTcb? tid = some tA →
        tA.pendingReceiveReply = some rid → s.getTcb? tid = some tA := by
      intro tid tA rid hA hS
      rcases hPull tid.toObjId tA ((SystemState.getTcb?_eq_some_iff _ tid tA).mp hA) with
        ⟨_, h0⟩ | ⟨_, rfl⟩
      · exact (SystemState.getTcb?_eq_some_iff _ tid tA).mpr h0
      · rw [restoredTcb_pendingReceiveReply] at hS; cases hS
    have hRep : ∀ rid r, (Lifecycle.Suspend.restoreToReadyStaging s v restart).getReply? rid =
        some r ↔ s.getReply? rid = some r := fun rid r =>
      (SystemState.getReply?_eq_some_iff _ rid r).trans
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
    · subst hk
      rw [restoreToReadyStaging_objects_self s v restart t1 hInv
        ((SystemState.getTcb?_eq_some_iff s v t1).mpr hT), hT]
      cases restart <;> rfl
    · rw [restoreToReadyStaging_objects_ne s v restart k hInv hk]

/-- **A thread that is not blocked on an endpoint heads no endpoint ring**: a
ring's head is blocked on that ring's own endpoint
(`queueHeadBlockedConsistent`), and a thread has one IPC state. -/
theorem notQueueBlocked_bounds_no_endpoint_queue
    (st : SystemState) (v : SeLe4n.ThreadId) (tcbV : TCB)
    (hLookup : lookupTcb st v = some tcbV)
    (hNotRecv : ∀ ep, tcbV.ipcState ≠ .blockedOnReceive ep)
    (hNotSend : ∀ ep, tcbV.ipcState ≠ .blockedOnSend ep)
    (hNotCall : ∀ ep, tcbV.ipcState ≠ .blockedOnCall ep)
    (hHead : queueHeadBlockedConsistent st)
    (epId : SeLe4n.ObjId) (ep : Endpoint) (hEp : st.objects[epId]? = some (.endpoint ep)) :
    ep.sendHead ≠ some v ∧ ep.recvHead ≠ some v := by
  have hVObj : st.objects[v.toObjId]? = some (.tcb tcbV) :=
    lookupTcb_some_objects st v tcbV hLookup
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rcases (hHead epId ep v tcbV hEp hVObj).2 hx with h | h
    · exact hNotSend epId h
    · exact hNotCall epId h
  · exact hNotRecv epId ((hHead epId ep v tcbV hEp hVObj).1 hx)

-- ============================================================================
-- §2  The dequeue's frames
-- ============================================================================

/-- The destroy path's dequeue writes ring links and an endpoint's head word, so
a slot holding neither an endpoint nor a TCB reads as before. -/
theorem removeFromEndpointWaitQueue_nonEndpoint (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (k : SeLe4n.ObjId) (o : KernelObject)
    (hNotEp : ∀ e, o ≠ .endpoint e) (hNotTcb : ∀ t, o ≠ .tcb t) :
    ((removeFromEndpointWaitQueue st tid).objects[k]? = some o) ↔ (st.objects[k]? = some o) :=
  (removeFromEndpointWaitQueue_reach st tid hInv).other_slot k o hNotEp hNotTcb

/-- **`v0.35.166`: the endpoint dequeue writes no scheduling context.** -/
theorem removeFromEndpointWaitQueue_getSchedContext?_eq (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) (scId : SeLe4n.SchedContextId) :
    (removeFromEndpointWaitQueue st tid).getSchedContext? scId
      = st.getSchedContext? scId :=
  SystemState.getSchedContext?_eq_of_kind_iff fun sc =>
    removeFromEndpointWaitQueue_nonEndpoint st tid hInv scId.toObjId (.schedContext sc)
      (fun _ hc => KernelObject.noConfusion hc) (fun _ hc => KernelObject.noConfusion hc)

/-- **`v0.35.166`: the endpoint dequeue frames every thread's home core.** -/
theorem removeFromEndpointWaitQueue_placement_frame (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) (x : SeLe4n.ThreadId) :
    ((removeFromEndpointWaitQueue st tid).getTcb? x).map TCB.placement
      = (st.getTcb? x).map TCB.placement :=
  (removeFromEndpointWaitQueue_reach st tid hInv).tcbField_frame _ (fun _ _ _ _ _ => rfl) x

/-- **`v0.35.183` (register row 63): the endpoint dequeue frames every thread's
scheduling-context binding.** -/
theorem removeFromEndpointWaitQueue_binding_frame (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) (x : SeLe4n.ThreadId) :
    ((removeFromEndpointWaitQueue st tid).getTcb? x).map (·.schedContextBinding)
      = (st.getTcb? x).map (·.schedContextBinding) :=
  (removeFromEndpointWaitQueue_reach st tid hInv).tcbField_frame _ (fun _ _ _ _ _ => rfl) x

/-- **WS-ZA ZA6.33: the targeted dequeue leaves every slot holding neither an
endpoint nor a TCB as it was.** -/
theorem removeFromBlockingEndpoint_nonEndpoint (st : SystemState) (tid : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) (hInv : st.objects.invExt) (k : SeLe4n.ObjId) (o : KernelObject)
    (hNotEp : ∀ e, o ≠ .endpoint e) (hNotTcb : ∀ t, o ≠ .tcb t) :
    ((removeFromBlockingEndpoint st tid e).objects[k]? = some o) ↔ (st.objects[k]? = some o) :=
  (removeFromBlockingEndpoint_reach st tid e hInv).other_slot k o hNotEp hNotTcb

theorem removeFromBlockingEndpoint_getSchedContext?_eq (st : SystemState)
    (tid : SeLe4n.ThreadId) (e : SeLe4n.ObjId) (hInv : st.objects.invExt)
    (scId : SeLe4n.SchedContextId) :
    (removeFromBlockingEndpoint st tid e).getSchedContext? scId
      = st.getSchedContext? scId :=
  SystemState.getSchedContext?_eq_of_kind_iff fun sc =>
    removeFromBlockingEndpoint_nonEndpoint st tid e hInv scId.toObjId (.schedContext sc)
      (fun _ hc => KernelObject.noConfusion hc) (fun _ hc => KernelObject.noConfusion hc)

theorem removeFromBlockingEndpoint_placement_frame (st : SystemState)
    (tid : SeLe4n.ThreadId) (e : SeLe4n.ObjId) (hInv : st.objects.invExt) (x : SeLe4n.ThreadId) :
    ((removeFromBlockingEndpoint st tid e).getTcb? x).map TCB.placement
      = (st.getTcb? x).map TCB.placement :=
  (removeFromBlockingEndpoint_reach st tid e hInv).tcbField_frame _ (fun _ _ _ _ _ => rfl) x

theorem removeFromBlockingEndpoint_binding_frame (st : SystemState)
    (tid : SeLe4n.ThreadId) (e : SeLe4n.ObjId) (hInv : st.objects.invExt) (x : SeLe4n.ThreadId) :
    ((removeFromBlockingEndpoint st tid e).getTcb? x).map (·.schedContextBinding)
      = (st.getTcb? x).map (·.schedContextBinding) :=
  (removeFromBlockingEndpoint_reach st tid e hInv).tcbField_frame _ (fun _ _ _ _ _ => rfl) x

/-- **The targeted dequeue keeps every slot's binding words** (WS-SX SX15.1). -/
theorem removeFromBlockingEndpoint_objBindingWords (st : SystemState)
    (tid : SeLe4n.ThreadId) (e : SeLe4n.ObjId) (hInv : st.objects.invExt) (k : SeLe4n.ObjId) :
    objBindingWords (removeFromBlockingEndpoint st tid e).objects[k]? =
      objBindingWords st.objects[k]? :=
  (removeFromBlockingEndpoint_reach st tid e hInv).objBindingWords k

/-- **The targeted dequeue keeps the whole IPC bundle**: on an endpoint it is a
ring write, and anywhere else it writes nothing. -/
theorem removeFromBlockingEndpoint_preserves_ipcInvariantFull (st : SystemState)
    (tid : SeLe4n.ThreadId) (e : SeLe4n.ObjId) (hInv : st.objects.invExt)
    (h : ipcInvariantFull st) : ipcInvariantFull (removeFromBlockingEndpoint st tid e) := by
  cases hE : st.getEndpoint? e with
  | some ep =>
    exact (removeFromBlockingEndpoint_ringWrite st tid e
      ((SystemState.getEndpoint?_eq_some_iff st e ep).mp hE)).ipcInvariantFull hInv h
  | none =>
    have hW : st.getEndpointWitnessed? e = none := SystemState.getEndpointWitnessed?_eq_none hE
    unfold removeFromBlockingEndpoint
    rw [hW]
    exact h

-- ============================================================================
-- §3  The live operation: `cancelIpcBlocking`'s endpoint arm
-- ============================================================================

/-- The cancellation's endpoint arm **is** the targeted dequeue followed by the
restore, restarting the thread's system call (WS-SX SX4). -/
theorem cancelIpcBlocking_endpoint_arm_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (epId : SeLe4n.ObjId)
    (hBlocked : tcb.ipcState = .blockedOnSend epId ∨ tcb.ipcState = .blockedOnReceive epId ∨
      tcb.ipcState = .blockedOnCall epId) :
    Lifecycle.Suspend.cancelIpcBlocking st tid tcb =
      Lifecycle.Suspend.restoreToReadyStaging (removeFromBlockingEndpoint st tid epId) tid true := by
  unfold Lifecycle.Suspend.cancelIpcBlocking
  rcases hBlocked with h | h | h <;> rw [h] <;> rfl

/-- **WS-RR RR7.22 (residual), WS-WQ**: the cancellation's endpoint arm preserves
`ipcInvariantFull` from the bundle alone.  `hNotReply` is discharged here — a
thread blocked on an endpoint is not blocked on a reply. -/
theorem cancelIpcBlocking_endpointArm_preserves_ipcInvariantFull
    (st : SystemState) (v : SeLe4n.ThreadId) (tcbV : TCB) (epId : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV)
    (hBlocked : tcbV.ipcState = .blockedOnSend epId ∨ tcbV.ipcState = .blockedOnReceive epId ∨
      tcbV.ipcState = .blockedOnCall epId)
    (hBundle : ipcInvariantFull st)
    (hAllBudgetsNone : allTimeoutBudgetsNone st) :
    ipcInvariantFull (Lifecycle.Suspend.cancelIpcBlocking st v tcbV) := by
  rw [cancelIpcBlocking_endpoint_arm_eq st v tcbV epId hBlocked]
  have hR := removeFromBlockingEndpoint_reach st v epId hInv
  obtain ⟨t1, hT1, np, nn, lp, ln, rfl⟩ := hR.tcb_forward (lookupTcb_some_objects st v tcbV hLookup)
  refine restoreToReadyStaging_preserves_ipcInvariantFull _ v true _ hR.1 hT1 ?_ ?_
    (removeFromBlockingEndpoint_preserves_ipcInvariantFull st v epId hInv hBundle)
  · intro ep hEq
    rcases hBlocked with h | h | h <;> rw [h] at hEq <;> cases hEq
  · intro tid t hT
    obtain ⟨t0, h0, _, _, _, _, rfl⟩ := hR.tcb_backward hT
    exact hAllBudgetsNone tid t0 h0

end SeLe4n.Kernel
