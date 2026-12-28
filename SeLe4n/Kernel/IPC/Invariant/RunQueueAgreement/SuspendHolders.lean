-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Scheduling
import SeLe4n.Kernel.IPC.Invariant.SchedLinkFrame
import SeLe4n.Kernel.IPC.Invariant.DonationPreservation
import SeLe4n.Kernel.Lifecycle.Invariant.CancellationQueueShape
import SeLe4n.Kernel.Lifecycle.Invariant.SuspendPreservation

/-!
# A suspend keeps every context named by its holder

The restart of an IPC-blocked thread runs the suspend's cancel and then the
resume (`restartThreadOnCore`), and the resume's context settle reads, on the
state the suspend leaves, that every context a thread holds is the one its
binding names (`holdersNameTheirContexts`).  This module carries that fact
across every step of `suspendThreadOnCore`: most steps write no binding code
and no context's holder (`bindingLinksAgree`); the head cut clears a holder's
owner code and keeps the context it names; the donation return of a
reply-blocked caller moves one context from its holder to the caller, which
held none.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- A binding read off its codes names the context its context code names. -/
theorem schedContextBinding_scId?_of_codes {x y : TCB}
    (h : x.scBindingScCode = y.scBindingScCode) :
    x.schedContextBinding.scId? = y.schedContextBinding.scId? := by
  simp only [TCB.schedContextBinding, h]
  generalize y.scBindingScCode = k
  by_cases hk : k = 0
  · simp [SchedContextBinding.ofCodes, hk]
  · rw [SchedContextBinding.scId?_ofCodes_of_ne_zero _ hk,
      SchedContextBinding.scId?_ofCodes_of_ne_zero _ hk]

/-- **A step whose contexts are contexts before it, held by the same thread, and
whose threads are threads before it, naming the same context, keeps every
context named by its holder.** -/
theorem holdersNameTheirContexts.of_back {st st' : SystemState}
    (hS : ∀ s sc', st'.getSchedContext? s = some sc' →
      ∃ sc, st.getSchedContext? s = some sc ∧ sc.boundThread = sc'.boundThread)
    (hT : ∀ t x', st'.getTcb? t = some x' →
      ∃ x, st.getTcb? t = some x ∧ x.schedContextBinding.scId? = x'.schedContextBinding.scId?)
    (h : holdersNameTheirContexts st) : holdersNameTheirContexts st' := by
  intro s sc' t hs hb x' hx
  obtain ⟨sc, hsc, e⟩ := hS s sc' hs
  obtain ⟨x, hx0, ex⟩ := hT t x' hx
  rw [← ex]
  exact h s sc t hsc (by rw [e]; exact hb) x hx0

/-- A step agreeing on every binding code keeps every context named by its holder. -/
theorem holdersNameTheirContexts.of_binding {st st' : SystemState}
    (hA : bindingLinksAgree st st') (h : holdersNameTheirContexts st) :
    holdersNameTheirContexts st' :=
  holdersNameTheirContexts.of_back (fun _ _ hs => hA.getSchedContext?_back hs)
    (fun _ _ hx => by
      obtain ⟨x, hx0, e1, -⟩ := hA.getTcb?_back hx
      exact ⟨x, hx0, schedContextBinding_scId?_of_codes e1.symm⟩) h

/-- A step that writes no scheduling context and keeps every thread's binding. -/
theorem holdersNameTheirContexts.of_maps {st st' : SystemState}
    (hS : ∀ s, st'.getSchedContext? s = st.getSchedContext? s)
    (hT : ∀ t, (st'.getTcb? t).map (·.schedContextBinding) =
      (st.getTcb? t).map (·.schedContextBinding))
    (h : holdersNameTheirContexts st) : holdersNameTheirContexts st' :=
  holdersNameTheirContexts.of_back (fun s sc' hs => ⟨sc', by rw [← hS s]; exact hs, rfl⟩)
    (fun t x' hx => by
      have e := hT t
      rw [hx] at e
      obtain ⟨x, hx0, ex⟩ := Option.map_eq_some_iff.mp e.symm
      exact ⟨x, hx0, by rw [ex]⟩) h

/-- **The donation return keeps every context named by its holder**: the
returned context goes to the recipient, whose binding the return writes to name
it; the holder's binding is cleared, and it held no other context, since its
binding named the returned one; the recipient held none, since the return
accepts only an unbound recipient; every other thread and context is as it was. -/
theorem returnDonatedSchedContext_holdersNameTheirContexts {st st' : SystemState}
    {serverTid : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId}
    {originalOwner : SeLe4n.ThreadId} {newOwner? : Option SeLe4n.ThreadId}
    (hObjInv : st.objects.invExt) (hH : holdersNameTheirContexts st)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st') :
    holdersNameTheirContexts st' := by
  obtain ⟨scPre, hScPre, hScPreBound⟩ :=
    returnDonatedSchedContext_ok_implies_sc_bound st st' serverTid scId originalOwner
      newOwner? h
  obtain ⟨scPost, hScPost, hScPostBound⟩ :=
    returnDonatedSchedContext_post_boundThread st st' serverTid scId originalOwner hObjInv
      newOwner? h
  have hNotResOwn : ¬ originalOwner.isReserved :=
    returnDonatedSchedContext_ok_recipient_not_reserved st st' serverTid scId originalOwner
      newOwner? h
  -- A thread the step leaves was a thread before it.
  have back : ∀ y x', st'.getTcb? y = some x' → ∃ t0, st.getTcb? y = some t0 := by
    intro y x' hx'
    obtain ⟨t0, ht0, -⟩ := returnDonatedSchedContext_tcb_rewrite_backward st st' serverTid scId
      originalOwner newOwner? hObjInv h y.toObjId x'
      ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx')
    exact ⟨t0, (SystemState.getTcb?_eq_some_iff _ _ _).mpr ht0⟩
  -- The holder's binding names the returned context.
  have hSrv : ∀ t0, st.getTcb? serverTid = some t0 → t0.schedContextBinding.scId? = some scId :=
    hH scId scPre serverTid hScPre hScPreBound
  -- The recipient held no binding.
  have hOwn : ∀ t0, st.getTcb? originalOwner = some t0 → t0.schedContextBinding.scId? = none :=
    fun t0 ht0 => by
      rw [returnDonatedSchedContext_ok_recipient_unbound st st' serverTid scId originalOwner
        newOwner? h t0 (by unfold lookupTcb; rw [ite_eq_right hNotResOwn]; exact ht0)]
      rfl
  -- The returned context is named by the server's binding, so it is no reserved id.
  have hScNz : scId.val ≠ 0 := by
    obtain ⟨tcb', hT', -⟩ := returnDonatedSchedContext_server_unbound st st' serverTid scId
      originalOwner hObjInv newOwner? h
    obtain ⟨t0, ht0⟩ := back serverTid tcb' ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hT')
    exact SeLe4n.Kernel.SchedContextBinding.scId?_ofCodes_val_ne_zero (hSrv t0 ht0)
  intro s sc' y hs hb x' hx'
  have hC := returnDonatedSchedContext_tcb_binding_cases st st' serverTid scId originalOwner
    newOwner? hObjInv h y.toObjId x' ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx')
  obtain ⟨t0, ht0⟩ := back y x' hx'
  by_cases hSS : s = scId
  · subst hSS
    rw [hScPost] at hs
    cases hs
    rw [hScPostBound] at hb
    cases hb
    by_cases hKS : originalOwner.toObjId = serverTid.toObjId
    · have e := SeLe4n.ThreadId.toObjId_injective _ _ hKS
      have := hSrv t0 (by rw [← e]; exact ht0)
      rw [hOwn t0 ht0] at this
      cases this
    · rw [hC.2.1 hKS rfl, ite_eq_right ((not_congr (SeLe4n.SchedContextId.val_eq_zero_iff _)).mp hScNz)]
      cases SeLe4n.ThreadId.linkNorm newOwner? <;> rfl
  · rw [returnDonatedSchedContext_getSchedContext?_ne st st' serverTid scId s originalOwner hSS
      hObjInv newOwner? h] at hs
    have hy := hH s sc' y hs hb
    by_cases hKS : y.toObjId = serverTid.toObjId
    · have e := SeLe4n.ThreadId.toObjId_injective _ _ hKS
      subst e
      have h1 := hy t0 ht0
      rw [hSrv t0 ht0] at h1
      exact absurd (Option.some.inj h1).symm hSS
    · by_cases hKO : y.toObjId = originalOwner.toObjId
      · have e := SeLe4n.ThreadId.toObjId_injective _ _ hKO
        subst e
        have h1 := hy t0 ht0
        rw [hOwn t0 ht0] at h1
        cases h1
      · obtain ⟨u, hu, hub⟩ := hC.2.2 hKS hKO
        rw [← hub]
        exact hy u ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hu)

/-- **WS-SX SX8: the held pop keeps holders naming their contexts**: the popped
context stays bound to its holder, whose binding still names it, and no other
context or thread moves. -/
theorem keepDonatedSchedContext_holdersNameTheirContexts {st st' : SystemState}
    {holder : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId} {newOwner? : Option SeLe4n.ThreadId}
    (hInv : st.objects.invExt) (hH : holdersNameTheirContexts st)
    (h : keepDonatedSchedContext st holder scId newOwner? = .ok st') :
    holdersNameTheirContexts st' := by
  obtain ⟨sc0, _, ht, hSc, hBt, _, _, hHt, _, hSc', hHt', tBwd, _, _, _⟩ :=
    keepDonatedSchedContext_objects hInv h
  obtain ⟨ht0, h0, hG, _⟩ := keepDonatedSchedContext_holder hInv h
  rw [hHt] at h0; cases h0
  intro s sc t hs hb x hx
  have hx' := (SystemState.getTcb?_eq_some_iff _ _ _).mp hx
  by_cases es : s = scId
  · subst es
    rw [(SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hSc'] at hs; cases hs
    have hb' : sc0.boundThread = some t := hb
    rw [hBt] at hb'; cases hb'
    rw [hHt'] at hx'; cases hx'
    exact (congrArg SchedContextBinding.scId?
      (ofCodes_donationReturnBinding s (heldPopOwner? ht.schedContextBinding newOwner?)
        (keepDonatedSchedContext_ok_scId_ne_zero h))).trans
      (donationReturnBinding_scId? s _)
  · rw [keepDonatedSchedContext_getSchedContext?_ne hInv h s es] at hs
    by_cases et : t.toObjId = holder.toObjId
    · exfalso; apply es
      have := hH s sc t hs hb ht ((SystemState.getTcb?_eq_some_iff _ _ _).mpr
        (by rw [et]; exact hHt))
      rw [hG] at this; cases this; rfl
    · exact hH s sc t hs hb x ((SystemState.getTcb?_eq_some_iff _ _ _).mpr (tBwd _ _ et hx'))

/-- ...and so does a cancelled caller's donation return, or its refusal. -/
theorem returnDonationToCancelledCaller_holdersNameTheirContexts (st : SystemState)
    (c : SeLe4n.ThreadId) (t : TCB) (hInv : st.objects.invExt) (hH : holdersNameTheirContexts st) :
    holdersNameTheirContexts (Lifecycle.Suspend.returnDonationToCancelledCaller st c t) :=
  Lifecycle.Suspend.returnDonationToCancelledCaller_elimPops hH
    (fun _ _ _ _ _ hPop => returnDonatedSchedContext_holdersNameTheirContexts hInv hH hPop)
    (fun _ _ _ _ _ hK => keepDonatedSchedContext_holdersNameTheirContexts hInv hH hK)

-- ============================================================================
-- The scheduling point: a register save, run-queue links and the scheduler
-- ============================================================================

theorem bindingLinksAgree.of_agreeOffRunLinks {st st' : SystemState}
    (h : st'.objectsAgreeOffRunLinks st) : bindingLinksAgree st st' :=
  fun o => proj_eq_of_map_eq _ _ schedBindingLinksOf_withoutRunLinks (h o)

-- ============================================================================
-- The IPC cancel
-- ============================================================================

/-- **The head cut keeps every context named by its holder**: the reply stored
over itself and the context's head cleared write no binding, and a
holder's owner code cleared keeps the context its binding names. -/
theorem cutCancelledCallerHead_holdersNameTheirContexts (st : SystemState) (tcb : TCB)
    (hInv : st.objects.invExt) (hH : holdersNameTheirContexts st) :
    holdersNameTheirContexts (Lifecycle.Suspend.cutCancelledCallerHead st tcb) :=
  (Lifecycle.Suspend.cutCancelledCallerHead_closed
    (fun s => s.objects.invExt ∧ holdersNameTheirContexts s)
    (fun s0 s1 _ r scId h0 _ hR hS => by
      have hRo := (SystemState.getReply?_eq_some_iff _ _ _).mp hR
      have F1 := SchedLinkFrame.storeObject h0.1 hS (by rw [hRo]; rfl) (by rw [hRo]; rfl)
        (by rw [hRo]; rfl)
      have hI1 := storeObject_preserves_objects_invExt s0 s1 _ _ h0.1 hS
      have F2 := SchedLinkFrame.updateSchedContext s1 scId
        (fun sc => { sc with scReplyCode := 0 }) hI1 (fun _ => rfl)
      exact ⟨SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hI1,
        holdersNameTheirContexts.of_binding (F1.trans F2).binding h0.2⟩)
    (fun s0 _ holder ht _ h0 _ hT _ => by
      have hI1 := SystemState.updateTcb_preserves_objects_invExt s0 holder
        (fun t => { t with scBindingOwnerCode := 0 }) h0.1
      refine ⟨by rw [markKeyChangeFrom_objects]; exact hI1, ?_⟩
      refine holdersNameTheirContexts.of_back (fun k sc' hk => ⟨sc', ?_, rfl⟩)
        (fun t x' hx => ?_) h0.2
      · rw [markKeyChangeFrom_getSchedContext?,
          SystemState.updateTcb_getSchedContext? _ _ _ h0.1 k] at hk
        exact hk
      · rw [markKeyChangeFrom_getTcb?] at hx
        by_cases hE : holder.toObjId = t.toObjId
        · have e := SeLe4n.ThreadId.toObjId_injective _ _ hE
          subst e
          rw [SystemState.updateTcb_getTcb?_self _ _ _ h0.1] at hx
          obtain ⟨x, hx0, rfl⟩ := Option.map_eq_some_iff.mp hx
          exact ⟨x, hx0, schedContextBinding_scId?_of_codes rfl⟩
        · rw [SystemState.updateTcb_getTcb?_ne _ _ _ h0.1 _ hE] at hx
          exact ⟨x', hx, rfl⟩)
    st tcb ⟨hInv, hH⟩).2

/-- **The IPC cancel keeps every context named by its holder**: an endpoint or
notification waiter's dequeue and restore write no binding, and a reply-blocked
caller's donation return moves one context to the caller that held none. -/
theorem cancelIpcBlocking_holdersNameTheirContexts (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (hInv : st.objects.invExt) (hH : holdersNameTheirContexts st) :
    holdersNameTheirContexts (Lifecycle.Suspend.cancelIpcBlocking st tid tcb) := by
  have endpointArm : ∀ ep, holdersNameTheirContexts (Lifecycle.Suspend.restoreToReadyCancelled
      (removeFromBlockingEndpoint st tid ep) tid) := fun ep => by
    have h1 := holdersNameTheirContexts.of_maps
      (removeFromBlockingEndpoint_getSchedContext?_eq st tid ep hInv)
      (removeFromBlockingEndpoint_binding_frame st tid ep hInv) hH
    have hI1 := removeFromBlockingEndpoint_preserves_objects_invExt st tid ep hInv
    unfold Lifecycle.Suspend.restoreToReadyCancelled Lifecycle.Suspend.restoreToReadyStaging
    exact holdersNameTheirContexts.of_binding (SchedLinkFrame.updateTcb _ tid _ hI1).binding h1
  cases hIp : tcb.ipcState with
  | ready =>
    rw [show Lifecycle.Suspend.cancelIpcBlocking st tid tcb = st by
      unfold Lifecycle.Suspend.cancelIpcBlocking; rw [hIp]]
    exact hH
  | blockedOnSend ep =>
    rw [show Lifecycle.Suspend.cancelIpcBlocking st tid tcb = _ by
      unfold Lifecycle.Suspend.cancelIpcBlocking; rw [hIp]]
    exact endpointArm ep
  | blockedOnReceive ep =>
    rw [show Lifecycle.Suspend.cancelIpcBlocking st tid tcb = _ by
      unfold Lifecycle.Suspend.cancelIpcBlocking; rw [hIp]]
    exact endpointArm ep
  | blockedOnCall ep =>
    rw [show Lifecycle.Suspend.cancelIpcBlocking st tid tcb = _ by
      unfold Lifecycle.Suspend.cancelIpcBlocking; rw [hIp]]
    exact endpointArm ep
  | blockedOnNotification n =>
    exact holdersNameTheirContexts.of_binding
      (SchedLinkFrame.notificationCancel st tid tcb n hInv hIp).binding hH
  | blockedOnReply ep =>
    rw [cancelIpcBlocking_replyArm_unfold st tid tcb hIp]
    have h1 := returnDonationToCancelledCaller_holdersNameTheirContexts st tid tcb hInv hH
    have hI1 := (FinaliseFrameAny.returnDonationToCancelledCaller st tid tcb hInv).invExt
    exact holdersNameTheirContexts.of_binding (SchedLinkFrame.replyCancelTail _ tid tcb hI1).binding h1

-- ============================================================================
-- The suspend
-- ============================================================================

/-- A thread rewritten in its slot keeping its binding codes. -/
theorem bindingLinksAgree.updateTcb (st : SystemState) (t : SeLe4n.ThreadId) (f : TCB → TCB)
    (hInv : st.objects.invExt)
    (hf : ∀ x, (f x).scBindingScCode = x.scBindingScCode ∧
      (f x).scBindingOwnerCode = x.scBindingOwnerCode) :
    bindingLinksAgree st (st.updateTcb t f) := by
  cases hG : st.getTcb? t with
  | none => rw [SystemState.updateTcb_eq_self_of_none hG]; exact fun _ => rfl
  | some x =>
    rw [SystemState.updateTcb_eq_of_some hG]
    have hPre := (SystemState.getTcb?_eq_some_iff st t x).mp hG
    obtain ⟨h1, h2⟩ := hf x
    exact proj_insert_eq _ hInv (by rw [hPre]; simp [schedBindingLinksOf, h1, h2])

/-- WS-SX SX4: the restart's cancel keeps every context's holder naming it:
the suspend's cancel, then two writes that move no binding. -/
theorem restartCancel_holdersNameTheirContexts {st : SystemState}
    {vtid : SeLe4n.ValidThreadId} {tcb : TCB}
    (hInv : st.objects.invExt) (hH : holdersNameTheirContexts st) :
    holdersNameTheirContexts (Lifecycle.Suspend.restartCancel st vtid tcb) := by
  have hI0 := Lifecycle.Suspend.cutCancelledCallerHead_preserves_objects_invExt st tcb hInv
  have hI1 := Lifecycle.Suspend.cancelIpcKeepingContexts_preserves_objects_invExt st vtid.val tcb hInv
  have hH1 : holdersNameTheirContexts (Lifecycle.Suspend.cancelIpcKeepingContexts st vtid.val tcb) :=
    cancelIpcBlocking_holdersNameTheirContexts _ vtid.val tcb hI0
      (cutCancelledCallerHead_holdersNameTheirContexts st tcb hInv hH)
  unfold Lifecycle.Suspend.restartCancel Lifecycle.Suspend.clearPendingStateValid
    Lifecycle.Suspend.clearPendingState
  have hI2 := SystemState.updateTcb_preserves_objects_invExt _ vtid.val
    (fun tcb => { tcb with pendingMessage := none, timeoutBudget := none }) hI1
  exact holdersNameTheirContexts.of_binding
    (bindingLinksAgree.updateTcb _ _ _ hI2 (fun _ => ⟨rfl, rfl⟩))
    (holdersNameTheirContexts.of_binding (bindingLinksAgree.updateTcb _ _ _ hI1 (fun _ => ⟨rfl, rfl⟩))
      hH1)

end SeLe4n.Kernel
