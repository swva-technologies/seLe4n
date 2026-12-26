-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Invariant.CancellationQueueShape

/-!
# WS-RR RR7.22 (residual) — the cancellation's notification arm

`cancelIpcBlocking`'s blocked-on-notification arm is
`restoreToReadyCancelled (removeFromNotificationWaitQueue st v) v`: the
constant-time ring unlink (WS-WQ), then the restore.  The unlink rewrites ring
links and the notification's head word, so away from the swept thread every
TCB is the pre-state's up to its ring links (`tcbNtfnLinkRewrite`), and the
composite's readings below follow from that pullback.  The swept thread bounds
nothing once it is off the ring, so the arm needs no hypothesis beyond the
bundle; "holds no Reply object" is derived from the bundle's own reciprocity
(`replyObject_none_of_not_blockedOnReply`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.RobinHood

-- ============================================================================
-- §1  The purge's pointwise readings
-- ============================================================================

/-- **`v0.35.166`: the notification unlink writes no scheduling context.**

Beside the unlink's other pointwise readings for the reason the endpoint
sweep's twin sits beside its own: WS-RR RR8.11 wrote both `private` in
`IPC/Invariant/CancellationBundle.lean`, downstream of the destroy path and of
the retype wrapper, so neither could state a reservation theorem over this
sweep. -/
theorem removeFromNotificationWaitQueue_getSchedContext?_eq (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) (scId : SeLe4n.SchedContextId) :
    (removeFromNotificationWaitQueue st tid).getSchedContext? scId
      = st.getSchedContext? scId := by
  refine SystemState.getSchedContext?_eq_of_kind_iff (fun sc => ?_)
  exact removeFromNotificationWaitQueue_other_slot st tid hInv
    scId.toObjId (.schedContext sc) (fun n => fun hc => KernelObject.noConfusion hc)
    (fun t => fun hc => KernelObject.noConfusion hc)

/-- **`v0.35.166`: the notification unlink frames every thread's home core.**

The unlink rewrites a waiter's neighbours' notification-queue links and nothing
else of any TCB, so every TCB's placement (home core and run-queue links) is
unchanged. -/
theorem removeFromNotificationWaitQueue_placement_frame (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) (x : SeLe4n.ThreadId) :
    ((removeFromNotificationWaitQueue st tid).getTcb? x).map TCB.placement
      = (st.getTcb? x).map TCB.placement :=
  removeFromNotificationWaitQueue_tcbField_frame TCB.placement
    (fun _ _ _ _ _ => rfl) st tid hInv x

/-- A notification reading after the unlink came from one at the same key, with
its `pendingBadge` untouched — the unlink rewrites only the queue ends and the
state derived from them. -/
theorem removeFromNotificationWaitQueue_notification_badge (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt)
    (k : SeLe4n.ObjId) (n : Notification)
    (h : (removeFromNotificationWaitQueue st tid).objects[k]? = some (.notification n)) :
    ∃ n0, st.objects[k]? = some (.notification n0) ∧ n.pendingBadge = n0.pendingBadge := by
  rcases (removeFromNotificationWaitQueue_reach st tid hInv).2 k with
    hEq | ⟨n0, n', hn, hn', hB, _, _⟩ | ⟨t, t', _, ht', _⟩
  · exact ⟨n, hEq ▸ h, rfl⟩
  · rw [h] at hn'; cases hn'; exact ⟨n0, hn, hB⟩
  · rw [h] at ht'; cases ht'

-- ============================================================================
-- §2  The purge-then-restore composite
-- ============================================================================

noncomputable def purgedAndRestored (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) : SystemState :=
  Lifecycle.Suspend.restoreToReadyStaging (removeFromNotificationWaitQueue st v) v restart

/-- Away from the swept thread, the composite's TCB readings are the pre-state's
up to the notification-queue links of the swept thread's neighbours, which the
unlink rewrites to close the gap it leaves. -/
theorem purgedAndRestored_tcb_backward (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool)
    (hInv : st.objects.invExt) (k : SeLe4n.ObjId) (t : TCB) (hNe : k ≠ v.toObjId)
    (h : (purgedAndRestored st v restart).objects[k]? = some (.tcb t)) :
    ∃ t0, st.objects[k]? = some (.tcb t0) ∧ tcbNtfnLinkRewrite t t0 := by
  have hExt : (removeFromNotificationWaitQueue st v).objects.invExt :=
    removeFromNotificationWaitQueue_preserves_objects_invExt st v hInv
  unfold purgedAndRestored at h
  rw [restoreToReadyStaging_objects_ne _ v restart k hExt hNe] at h
  exact removeFromNotificationWaitQueue_tcb_backward st v k t hInv h

/-- At the swept thread, the composite holds the restored TCB — restored from
the record the unlink left, which is the pre-state's up to its own
notification-queue links (the restore leaves those dead links alone, as seL4's
dequeue does). -/
theorem purgedAndRestored_victim_tcb (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV) :
    ∃ t1, tcbNtfnLinkRewrite t1 tcbV ∧
      (purgedAndRestored st v restart).objects[v.toObjId]? = some (.tcb (restoredTcb t1 restart)) := by
  have hExt : (removeFromNotificationWaitQueue st v).objects.invExt :=
    removeFromNotificationWaitQueue_preserves_objects_invExt st v hInv
  obtain ⟨t1, h1, hR⟩ := removeFromNotificationWaitQueue_tcb_forward st v v.toObjId tcbV hInv
    (lookupTcb_some_objects st v tcbV hLookup)
  exact ⟨t1, hR, restoreToReadyStaging_objects_self _ v restart t1 hExt
    ((SystemState.getTcb?_eq_some_iff _ v t1).mpr h1)⟩

/-- Objects that are neither notifications nor the swept thread's TCB are
untouched. -/
theorem purgedAndRestored_nonNotification (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV)
    (k : SeLe4n.ObjId) (o : KernelObject)
    (hNotN : ∀ n, o ≠ .notification n) (hNotTcb : ∀ t, o ≠ .tcb t) :
    ((purgedAndRestored st v restart).objects[k]? = some o) ↔ (st.objects[k]? = some o) := by
  have hExt : (removeFromNotificationWaitQueue st v).objects.invExt :=
    removeFromNotificationWaitQueue_preserves_objects_invExt st v hInv
  by_cases hkv : k = v.toObjId
  · subst hkv
    obtain ⟨t1, -, hV⟩ := purgedAndRestored_victim_tcb st v restart tcbV hInv hLookup
    constructor
    · intro hx
      rw [hV] at hx
      exact absurd (Option.some.inj hx).symm (hNotTcb _)
    · intro hx
      rw [lookupTcb_some_objects st v tcbV hLookup] at hx
      exact absurd (Option.some.inj hx).symm (hNotTcb tcbV)
  · unfold purgedAndRestored
    rw [restoreToReadyStaging_objects_ne _ v restart k hExt hkv]
    exact removeFromNotificationWaitQueue_other_slot st v hInv k o hNotN hNotTcb

/-- A notification reading after the composite has the pre-state's badge. -/
theorem purgedAndRestored_notification_badge (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV)
    (k : SeLe4n.ObjId) (n : Notification)
    (h : (purgedAndRestored st v restart).objects[k]? = some (.notification n)) :
    ∃ n0, st.objects[k]? = some (.notification n0) ∧ n.pendingBadge = n0.pendingBadge := by
  have hExt : (removeFromNotificationWaitQueue st v).objects.invExt :=
    removeFromNotificationWaitQueue_preserves_objects_invExt st v hInv
  have hkv : k ≠ v.toObjId := by
    intro hEq
    obtain ⟨t1, -, hV⟩ := purgedAndRestored_victim_tcb st v restart tcbV hInv hLookup
    rw [hEq, hV] at h
    cases h
  unfold purgedAndRestored at h
  rw [restoreToReadyStaging_objects_ne _ v restart k hExt hkv] at h
  exact removeFromNotificationWaitQueue_notification_badge st v hInv k n h

/-- The composite touches no scheduler state. -/
theorem purgedAndRestored_scheduler_eq (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) :
    (purgedAndRestored st v restart).scheduler = st.scheduler := by
  unfold purgedAndRestored
  rw [Lifecycle.Suspend.restoreToReadyStaging_scheduler_eq,
    removeFromNotificationWaitQueue_scheduler_eq]

-- ============================================================================
-- §3  The TCB pullback
-- ============================================================================

/-- The composite's TCB pullback: away from the swept thread the pre-state's TCB
up to its notification-queue links, at the swept thread the restored one. -/
theorem purgedAndRestored_tcb_pullback (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV)
    (k : SeLe4n.ObjId) (tA : TCB)
    (h : (purgedAndRestored st v restart).objects[k]? = some (.tcb tA)) :
    (k ≠ v.toObjId ∧ ∃ t0, st.objects[k]? = some (.tcb t0) ∧ tcbNtfnLinkRewrite tA t0) ∨
      (k = v.toObjId ∧ ∃ t1, tcbNtfnLinkRewrite t1 tcbV ∧ tA = restoredTcb t1 restart) := by
  by_cases hk : k = v.toObjId
  · subst hk
    obtain ⟨t1, hR, hV⟩ := purgedAndRestored_victim_tcb st v restart tcbV hInv hLookup
    rw [hV] at h
    exact Or.inr ⟨rfl, t1, hR, (KernelObject.tcb.inj (Option.some.inj h)).symm⟩
  · exact Or.inl ⟨hk, purgedAndRestored_tcb_backward st v restart hInv k tA hk h⟩

/-- The composite's TCB, read forwards away from the swept thread. -/
theorem purgedAndRestored_tcb_forward (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool)
    (hInv : st.objects.invExt) (k : SeLe4n.ObjId) (t0 : TCB) (hkv : k ≠ v.toObjId)
    (h : st.objects[k]? = some (.tcb t0)) :
    ∃ tA, (purgedAndRestored st v restart).objects[k]? = some (.tcb tA) ∧
      tcbNtfnLinkRewrite tA t0 := by
  have hExt : (removeFromNotificationWaitQueue st v).objects.invExt :=
    removeFromNotificationWaitQueue_preserves_objects_invExt st v hInv
  unfold purgedAndRestored
  rw [restoreToReadyStaging_objects_ne _ v restart k hExt hkv]
  exact removeFromNotificationWaitQueue_tcb_forward st v k t0 hInv h

/-- A notification-queue unlink keeps every slot's binding codes: it rewrites a
notification's queue and a thread's notification links, never a binding. -/
theorem ntfnUnlinkSlotRel_bindingCodes {o o' : Option KernelObject}
    (h : ntfnUnlinkSlotRel o o') : notificationBindingCodes o' = notificationBindingCodes o := by
  rcases h with rfl | ⟨n, n', rfl, rfl, -, hT, -⟩ | ⟨t, t', rfl, rfl, np, nn, lp, ln, rfl⟩
  · rfl
  · simp only [notificationBindingCodes, KernelObject.bindingCodes, hT]
  · rfl

/-- The composite moves no notification-binding code. -/
theorem purgedAndRestored_sameNotificationBindings
    (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV) :
    sameNotificationBindings st (purgedAndRestored st v restart) := by
  have hExt : (removeFromNotificationWaitQueue st v).objects.invExt :=
    removeFromNotificationWaitQueue_preserves_objects_invExt st v hInv
  intro k
  by_cases hkv : k = v.toObjId
  · subst hkv
    obtain ⟨t1, ⟨np, nn, lp, ln, rfl⟩, hV⟩ := purgedAndRestored_victim_tcb st v restart tcbV hInv hLookup
    rw [hV, lookupTcb_some_objects st v tcbV hLookup]
    cases restart <;> rfl
  · have hNe : (purgedAndRestored st v restart).objects[k]? =
        (removeFromNotificationWaitQueue st v).objects[k]? := by
      unfold purgedAndRestored
      exact restoreToReadyStaging_objects_ne _ v restart k hExt hkv
    rw [hNe]
    exact ntfnUnlinkSlotRel_bindingCodes ((removeFromNotificationWaitQueue_reach st v hInv).2 k)

-- ============================================================================
-- §5  The reusable frames
-- ============================================================================

theorem purgedAndRestored_sameSchedContextBindings
    (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV) :
    sameSchedContextBindings st (purgedAndRestored st v restart) := by
  intro tid tcb' hTcb'
  rcases purgedAndRestored_tcb_pullback st v restart tcbV hInv hLookup tid.toObjId tcb' hTcb' with
    ⟨_, t0, h0, _, _, _, _, rfl⟩ | ⟨hk, t1, ⟨_, _, _, _, rfl⟩, rfl⟩
  · exact ⟨t0, h0, rfl⟩
  · exact ⟨tcbV, by rw [hk]; exact lookupTcb_some_objects st v tcbV hLookup,
      by rw [restoredTcb_eq]⟩

theorem purgedAndRestored_timeoutBudgetFrame
    (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV) :
    timeoutBudgetFrame st (purgedAndRestored st v restart) := by
  intro tid tcb' hTcb'
  rcases purgedAndRestored_tcb_pullback st v restart tcbV hInv hLookup tid.toObjId tcb' hTcb' with
    ⟨_, t0, h0, _, _, _, _, rfl⟩ | ⟨hk, t1, ⟨_, _, _, _, rfl⟩, rfl⟩
  · exact ⟨t0, h0, rfl⟩
  · exact ⟨tcbV, by rw [hk]; exact lookupTcb_some_objects st v tcbV hLookup,
      by rw [restoredTcb_eq]⟩

theorem purgedAndRestored_donationOwnerFrame
    (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV)
    (hNotReply : ∀ ep, tcbV.ipcState ≠ .blockedOnReply ep) :
    donationOwnerFrame st (purgedAndRestored st v restart) := by
  have hVObj : st.objects[v.toObjId]? = some (.tcb tcbV) := lookupTcb_some_objects st v tcbV hLookup
  refine ⟨?_, ?_⟩
  · intro scId sc hsc
    exact ⟨sc, (purgedAndRestored_nonNotification st v restart tcbV hInv hLookup
      scId.toObjId (.schedContext sc) (by simp) (by simp)).mpr hsc, rfl⟩
  · intro owner ownerTcb hOwner hUnbound hBlocked
    have hne : owner.toObjId ≠ v.toObjId := by
      intro hEq
      rw [hEq, hVObj] at hOwner
      have hx : ownerTcb = tcbV := (KernelObject.tcb.inj (Option.some.inj hOwner)).symm
      obtain ⟨ep, hb⟩ := hBlocked
      rw [hx] at hb
      exact hNotReply ep hb
    obtain ⟨tA, hA, _, _, _, _, rfl⟩ :=
      purgedAndRestored_tcb_forward st v restart hInv owner.toObjId ownerTcb hne hOwner
    exact ⟨_, hA, hUnbound, hBlocked⟩

theorem purgedAndRestored_replyLinkageFrame
    (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV)
    (hUnlinked : tcbV.replyObject = none) :
    replyLinkageFrame st (purgedAndRestored st v restart) := by
  have hVObj : st.objects[v.toObjId]? = some (.tcb tcbV) := lookupTcb_some_objects st v tcbV hLookup
  refine ⟨replyLinkageFrame.callerAgree_of_objectAgree (fun rid r => ?_), ?_, ?_⟩
  · exact purgedAndRestored_nonNotification st v restart tcbV hInv hLookup
      rid.toObjId (.reply r) (by simp) (by simp)
  · intro tid tcb' hTcb'
    rcases purgedAndRestored_tcb_pullback st v restart tcbV hInv hLookup tid.toObjId tcb' hTcb' with
      ⟨_, t0, h0, _, _, _, _, rfl⟩ | ⟨hk, t1, ⟨_, _, _, _, rfl⟩, rfl⟩
    · exact ⟨t0, h0, rfl⟩
    · exact ⟨tcbV, by rw [hk]; exact hVObj, by rw [restoredTcb_eq]⟩
  · intro tid tcb rid hTcb hRO
    have hne : tid.toObjId ≠ v.toObjId := by
      intro hEq
      rw [hEq, hVObj] at hTcb
      have hx : tcb = tcbV := (KernelObject.tcb.inj (Option.some.inj hTcb)).symm
      rw [hx, hUnlinked] at hRO
      cases hRO
    obtain ⟨tA, hA, _, _, _, _, rfl⟩ :=
      purgedAndRestored_tcb_forward st v restart hInv tid.toObjId tcb hne hTcb
    exact ⟨_, hA, rfl, fun ep hb => ⟨ep, hb⟩⟩

-- ============================================================================
-- §6  The conjuncts of `ipcInvariantFull`, one at a time
-- ============================================================================

theorem purgedAndRestored_ipcInvariant
    (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV)
    (h : ipcInvariant st) : ipcInvariant (purgedAndRestored st v restart) := by
  have hExt : (removeFromNotificationWaitQueue st v).objects.invExt :=
    removeFromNotificationWaitQueue_preserves_objects_invExt st v hInv
  intro oid ntfn hN
  have hkv : oid ≠ v.toObjId := by
    intro hEq
    obtain ⟨_, -, hV⟩ := purgedAndRestored_victim_tcb st v restart tcbV hInv hLookup
    rw [hEq, hV] at hN
    cases hN
  unfold purgedAndRestored at hN
  rw [restoreToReadyStaging_objects_ne _ v restart oid hExt hkv] at hN
  exact removeFromNotificationWaitQueue_preserves_ipcInvariant st v hInv h oid ntfn hN

theorem purgedAndRestored_badgeWellFormed
    (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV)
    (h : badgeWellFormed st) : badgeWellFormed (purgedAndRestored st v restart) := by
  refine ⟨?_, ?_⟩
  · intro oid ntfn badge hN hB
    obtain ⟨n0, h0, hEq⟩ :=
      purgedAndRestored_notification_badge st v restart tcbV hInv hLookup oid ntfn hN
    exact h.1 oid n0 badge h0 (by rw [← hEq]; exact hB)
  · intro oid o slot cap badge hC hL hB
    cases o with
    | tcb tA =>
      rcases purgedAndRestored_tcb_pullback st v restart tcbV hInv hLookup oid tA hC with
        ⟨_, t0, h0, np, nn, lp, ln, rfl⟩ | ⟨rfl, t1, ⟨np, nn, lp, ln, rfl⟩, rfl⟩
      · exact h.2 oid (.tcb t0) slot cap badge h0 hL hB
      · refine h.2 v.toObjId (.tcb tcbV) slot cap badge (lookupTcb_some_objects st v tcbV hLookup) ?_ hB
        have hCells : (restoredTcb { tcbV with waitPrevCode := np, waitNextCode := nn, runLeadPrevCode := lp, runLeadNextCode := ln } restart).spaceCells
            = tcbV.spaceCells := by unfold restoredTcb; cases restart <;> rfl
        simpa [KernelObject.slotCap, TCB.spaceSlotCap, hCells] using hL
    | notification _ => simp [KernelObject.slotCap] at hL
    | _ =>
      exact h.2 oid _ slot cap badge
        ((purgedAndRestored_nonNotification st v restart tcbV hInv hLookup
          oid _ (by simp) (by simp)).mp hC) hL hB

theorem purgedAndRestored_allPendingMessagesBounded
    (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV)
    (h : allPendingMessagesBounded st) :
    allPendingMessagesBounded (purgedAndRestored st v restart) := by
  intro tid tcb' msg hTcb' hMsg
  rcases purgedAndRestored_tcb_pullback st v restart tcbV hInv hLookup tid.toObjId tcb' hTcb' with
    ⟨_, t0, h0, _, _, _, _, rfl⟩ | ⟨hk, t1, ⟨_, _, _, _, rfl⟩, rfl⟩
  · exact h tid t0 msg h0 hMsg
  · exact h tid tcbV msg (by rw [hk]; exact lookupTcb_some_objects st v tcbV hLookup)
      (by rw [restoredTcb_eq] at hMsg; exact hMsg)

theorem purgedAndRestored_blockedThreadsPendingMessageConsistent
    (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV)
    (h : blockedThreadsPendingMessageConsistent st) :
    blockedThreadsPendingMessageConsistent (purgedAndRestored st v restart) := by
  intro tid tcb' hTcb'
  rcases purgedAndRestored_tcb_pullback st v restart tcbV hInv hLookup tid.toObjId tcb' hTcb' with
    ⟨_, t0, h0, _, _, _, _, rfl⟩ | ⟨_, t1, ⟨_, _, _, _, rfl⟩, rfl⟩
  · exact h tid t0 h0
  · rw [restoredTcb_eq]
    simp only [TCB.ipcState_setIpcState]

theorem purgedAndRestored_donationChainAcyclic
    (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV)
    (h : donationChainAcyclic st) :
    donationChainAcyclic (purgedAndRestored st v restart) := by
  have hBind := purgedAndRestored_sameSchedContextBindings st v restart tcbV hInv hLookup
  intro tid1 tid2 tcb1 tcb2 scId1 scId2 h1 h2 hB1 hB2
  obtain ⟨tc1, hP1, hEq1⟩ := hBind tid1 tcb1 h1
  obtain ⟨tc2, hP2, hEq2⟩ := hBind tid2 tcb2 h2
  exact h tid1 tid2 tc1 tc2 scId1 scId2 hP1 hP2
    (by rw [hEq1]; exact hB1) (by rw [hEq2]; exact hB2)

theorem purgedAndRestored_pendingReceiveReplyWellFormed
    (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV)
    (h : pendingReceiveReplyWellFormed st) :
    pendingReceiveReplyWellFormed (purgedAndRestored st v restart) := by
  have hPull : ∀ (tid : SeLe4n.ThreadId) (tcb' : TCB) (rid : SeLe4n.ReplyId),
      (purgedAndRestored st v restart).getTcb? tid = some tcb' →
      tcb'.pendingReceiveReply = some rid →
      ∃ t0, st.getTcb? tid = some t0 ∧ tcbNtfnLinkRewrite tcb' t0 := by
    intro tid tcb' rid hTcb' hStash
    have hObj : (purgedAndRestored st v restart).objects[tid.toObjId]? = some (.tcb tcb') :=
      (SystemState.getTcb?_eq_some_iff _ tid tcb').mp hTcb'
    rcases purgedAndRestored_tcb_pullback st v restart tcbV hInv hLookup tid.toObjId tcb' hObj with
      ⟨_, t0, h0, hR⟩ | ⟨_, t1, ⟨_, _, _, _, rfl⟩, rfl⟩
    · exact ⟨t0, (SystemState.getTcb?_eq_some_iff _ tid t0).mpr h0, hR⟩
    · rw [restoredTcb_pendingReceiveReply] at hStash
      cases hStash
  refine ⟨?_, ?_, ?_⟩
  · intro tid tcb' rid hTcb' hStash
    obtain ⟨t0, hP, _, _, _, _, rfl⟩ := hPull tid tcb' rid hTcb' hStash
    obtain ⟨hEp, r, hr, hrc⟩ := h.1 tid t0 rid hP hStash
    refine ⟨hEp, r, ?_, hrc⟩
    exact (SystemState.getReply?_eq_some_iff (purgedAndRestored st v restart) rid r).mpr
      ((purgedAndRestored_nonNotification st v restart tcbV hInv hLookup
        rid.toObjId (.reply r) (by simp) (by simp)).mpr
        ((SystemState.getReply?_eq_some_iff st rid r).mp hr))
  · intro tid₁ tid₂ tcb₁ tcb₂ rid h1 h2 hs1 hs2
    obtain ⟨u1, hP1, _, _, _, _, rfl⟩ := hPull tid₁ tcb₁ rid h1 hs1
    obtain ⟨u2, hP2, _, _, _, _, rfl⟩ := hPull tid₂ tcb₂ rid h2 hs2
    exact h.2.1 tid₁ tid₂ u1 u2 rid hP1 hP2 hs1 hs2
  · intro tid tcb' rid hTcb' hStash
    obtain ⟨t0, hP, _, _, _, _, rfl⟩ := hPull tid tcb' rid hTcb' hStash
    obtain ⟨r, hr, hrc⟩ := h.2.2 tid t0 rid hP hStash
    refine ⟨r, ?_, hrc⟩
    exact (SystemState.getReply?_eq_some_iff (purgedAndRestored st v restart) rid r).mpr
      ((purgedAndRestored_nonNotification st v restart tcbV hInv hLookup
        rid.toObjId (.reply r) (by simp) (by simp)).mpr
        ((SystemState.getReply?_eq_some_iff st rid r).mp hr))

theorem purgedAndRestored_replyCallerLinkage
    (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV)
    (hNotReply : ∀ ep, tcbV.ipcState ≠ .blockedOnReply ep)
    (h : replyCallerLinkage st) :
    replyCallerLinkage (purgedAndRestored st v restart) := by
  have hVObj : st.objects[v.toObjId]? = some (.tcb tcbV) := lookupTcb_some_objects st v tcbV hLookup
  have hUnlinked : tcbV.replyObject = none :=
    replyObject_none_of_not_blockedOnReply st h v tcbV hVObj hNotReply
  have hRep : ∀ (rid : SeLe4n.ReplyId) (r : Reply),
      ((purgedAndRestored st v restart).objects[rid.toObjId]? = some (.reply r)) ↔
        (st.objects[rid.toObjId]? = some (.reply r)) :=
    fun rid r => purgedAndRestored_nonNotification st v restart tcbV hInv hLookup
      rid.toObjId (.reply r) (by simp) (by simp)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro tid tcb' rid hTcb' hRO
    have hPre : ∃ t0, st.objects[tid.toObjId]? = some (.tcb t0) ∧ tcbNtfnLinkRewrite tcb' t0 := by
      rcases purgedAndRestored_tcb_pullback st v restart tcbV hInv hLookup tid.toObjId tcb' hTcb' with
        ⟨_, h0⟩ | ⟨hk, t1, ⟨_, _, _, _, rfl⟩, hEqT⟩
      · exact h0
      · exfalso
        rw [hEqT, restoredTcb_eq] at hRO
        rw [hUnlinked] at hRO
        cases hRO
    obtain ⟨t0, hPre, _, _, _, _, rfl⟩ := hPre
    obtain ⟨r, hr, hrc⟩ := h.1.1 tid t0 rid hPre hRO
    exact ⟨r, (hRep rid r).mpr hr, hrc⟩
  · intro rid r tid hr hrc
    obtain ⟨t0, h0, hRO, ep, hBlk⟩ := h.1.2 rid r tid ((hRep rid r).mp hr) hrc
    have hidv : tid.toObjId ≠ v.toObjId := by
      intro hEq
      rw [hEq, hVObj] at h0
      have hx : t0 = tcbV := (KernelObject.tcb.inj (Option.some.inj h0)).symm
      rw [hx, hUnlinked] at hRO
      cases hRO
    obtain ⟨tA, hA, _, _, _, _, rfl⟩ :=
      purgedAndRestored_tcb_forward st v restart hInv tid.toObjId t0 hidv h0
    exact ⟨_, hA, hRO, ep, hBlk⟩
  · intro tid tcb' ep hTcb' hBlk
    rcases purgedAndRestored_tcb_pullback st v restart tcbV hInv hLookup tid.toObjId tcb' hTcb' with
      ⟨_, t0, h0, _, _, _, _, rfl⟩ | ⟨_, t1, ⟨_, _, _, _, rfl⟩, rfl⟩
    · exact h.2 tid t0 ep h0 hBlk
    · rw [restoredTcb_ipcState] at hBlk
      cases hBlk

-- ============================================================================
-- §7  The keystone, and the live arm it covers
-- ============================================================================

/-- **WS-RR RR7.22 (residual) — the notification arm's keystone**: the
purge-then-restore composite preserves the whole of `ipcInvariantFull`, from the
bundle alone.

The operation makes a thread `.ready`, which would falsify
`blockedThreadTimeoutConsistent` for a thread with a timeout budget; a thread
blocked on a notification carries none (the conjunct's own blocked states omit
`.blockedOnNotification`), so the conjunct carries from the pre-state
(`blockedThreadTimeoutConsistent_of_rewrites`) with no budget premise.
`hNotReply` — which the reply-linkage and donation-owner frames need — is
*derived* from the blocking state, not taken. -/
theorem purgedAndRestored_preserves_ipcInvariantFull
    (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB) (nId : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV)
    (hBlocked : tcbV.ipcState = .blockedOnNotification nId)
    (hBundle : ipcInvariantFull st) :
    ipcInvariantFull (purgedAndRestored st v restart) := by
  obtain ⟨hIpc, hBnd, hBadge, hBlkMsg, hTimeout, hDonAcyc, hDonOwner, hDonBudget, hReplyLink,
    hStash, hDonUnique, hNBR⟩ := hBundle
  have hNotReply : ∀ ep, tcbV.ipcState ≠ .blockedOnReply ep := by
    intro ep hEq
    rw [hBlocked] at hEq
    cases hEq
  have hBind := purgedAndRestored_sameSchedContextBindings st v restart tcbV hInv hLookup
  -- The victim carries no budget: it is blocked on a notification, a state the
  -- timeout conjunct does not admit a budget in.
  have hVBudget : tcbV.timeoutBudget = none := by
    cases hb : tcbV.timeoutBudget with
    | none => rfl
    | some sc =>
      have hBlk := (hTimeout v tcbV sc (lookupTcb_some_objects st v tcbV hLookup) hb).2
      simp [hBlocked] at hBlk
  have hTimeout' : blockedThreadTimeoutConsistent (purgedAndRestored st v restart) := by
    refine blockedThreadTimeoutConsistent_of_rewrites hTimeout ?_ ?_
    · intro t tcb' scId hT hB
      rcases purgedAndRestored_tcb_pullback st v restart tcbV hInv hLookup t.toObjId tcb' hT with
        ⟨_, t0, h0, _, _, _, _, rfl⟩ | ⟨_, t1, ⟨np, nn, lp, ln, rfl⟩, rfl⟩
      · exact ⟨t0, h0, hB, rfl⟩
      · have e : tcbV.timeoutBudget =
            (restoredTcb { tcbV with waitPrevCode := np, waitNextCode := nn, runLeadPrevCode := lp, runLeadNextCode := ln } restart).timeoutBudget := by
          rw [restoredTcb_eq]
        rw [← e, hVBudget] at hB
        cases hB
    · intro o sc hO
      exact ⟨sc, (purgedAndRestored_nonNotification st v restart tcbV hInv hLookup o _
        (by simp) (by simp)).mpr hO⟩
  exact ⟨purgedAndRestored_ipcInvariant st v restart tcbV hInv hLookup hIpc,
    purgedAndRestored_allPendingMessagesBounded st v restart tcbV hInv hLookup hBnd,
    purgedAndRestored_badgeWellFormed st v restart tcbV hInv hLookup hBadge,
    purgedAndRestored_blockedThreadsPendingMessageConsistent st v restart tcbV hInv hLookup hBlkMsg,
    hTimeout',
    purgedAndRestored_donationChainAcyclic st v restart tcbV hInv hLookup hDonAcyc,
    donationOwnerValid_of_frames hBind
      (purgedAndRestored_donationOwnerFrame st v restart tcbV hInv hLookup hNotReply) hDonOwner,
    donationBudgetTransfer_of_sameSchedContextBindings hBind hDonBudget,
    purgedAndRestored_replyCallerLinkage st v restart tcbV hInv hLookup hNotReply hReplyLink,
    purgedAndRestored_pendingReceiveReplyWellFormed st v restart tcbV hInv hLookup hStash,
    donationOwnerUnique_of_sameSchedContextBindings hBind hDonUnique,
    notificationBindingReciprocal.of_codes
      (purgedAndRestored_sameNotificationBindings st v restart tcbV hInv hLookup) hNBR⟩

/-- The cancellation's notification arm **is** the purge-then-restore composite —
`rfl` up to the branch, so the two cannot drift. -/
theorem cancelIpcBlocking_notification_arm_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (nId : SeLe4n.ObjId) (hBlocked : tcb.ipcState = .blockedOnNotification nId) :
    Lifecycle.Suspend.cancelIpcBlocking st tid tcb =
      purgedAndRestored st tid true := by
  unfold Lifecycle.Suspend.cancelIpcBlocking purgedAndRestored
  rw [hBlocked]
  rfl

/-- **WS-OD OD3.5, WS-ZA ZA4.4, WS-WQ: the notification arm's write set** is
the victim, the notification it waits on, the victim's two ring neighbours,
whose links the unlink closes over the gap (seL4's `tcbEPDequeue`), and its two
run-leader neighbours, which a leaving run leader hands its place to.  Every
other slot reads as the pre-state's **verbatim**, which is what licenses the
arm-selected cancellation footprint (`cancelArmRingNeighbours`) to declare
exactly those TCB locks on this arm and no endpoint-queue neighbour. -/
theorem cancelIpcBlocking_notificationArm_objects_off (st : SystemState)
    (v : SeLe4n.ThreadId) (tcbV : TCB) (nId : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (hLookup : st.getTcb? v = some tcbV) (h0 : v.word ≠ 0)
    (hBlocked : tcbV.ipcState = .blockedOnNotification nId)
    (k : SeLe4n.ObjId) (hNe : k ≠ v.toObjId) (hNtfn : k ≠ nId)
    (hLinks : ∀ w ∈ [tcbV.waitPrevCode, tcbV.waitNextCode, tcbV.runLeadPrevCode,
      tcbV.runLeadNextCode], (⟨w⟩ : SeLe4n.ObjId) ≠ k) :
    (Lifecycle.Suspend.cancelIpcBlocking st v tcbV).objects[k]? = st.objects[k]? := by
  rw [cancelIpcBlocking_notification_arm_eq st v tcbV nId hBlocked]
  unfold purgedAndRestored
  rw [restoreToReadyStaging_objects_ne _ v _ k
    (removeFromNotificationWaitQueue_preserves_objects_invExt st v hInv) hNe]
  exact removeFromNotificationWaitQueue_objects_off st v hInv tcbV hLookup h0 k
    (fun oid h => by rw [hBlocked] at h; cases h; exact fun h' => hNtfn h'.symm)
    (fun h' => hNe h'.symm) hLinks

/-- **WS-RR RR7.22 (residual)**: the cancellation's notification arm preserves
`ipcInvariantFull`. -/
theorem cancelIpcBlocking_notificationArm_preserves_ipcInvariantFull
    (st : SystemState) (v : SeLe4n.ThreadId) (tcbV : TCB) (nId : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV)
    (hBlocked : tcbV.ipcState = .blockedOnNotification nId)
    (hBundle : ipcInvariantFull st) :
    ipcInvariantFull (Lifecycle.Suspend.cancelIpcBlocking st v tcbV) := by
  rw [cancelIpcBlocking_notification_arm_eq st v tcbV nId hBlocked]
  exact purgedAndRestored_preserves_ipcInvariantFull st v _ tcbV nId hInv hLookup hBlocked
    hBundle

end SeLe4n.Kernel
