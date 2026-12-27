-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.QueueLabels.IpcNotification
import SeLe4n.Kernel.KernelRecords.Finalise

/-! # The finalisation: frames

WS-SX SX11.2.  Finalising an object takes every thread blocked on it off its
queue and makes it `.ready` (or `.Inactive` and `.ready`, a faulted waiter);
a finalised thread is
suspended.  So no step moves a thread onto an endpoint.  The proofs follow the
records' own (`KernelRecords/Finalise.lean`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- WS-WQ: **an endpoint's word rewritten in its cell to a thread of its
label** keeps the first-waiter labels. -/
theorem endpointQueueLabelsAgree.modifyObject_popEndpoint {ctx : LabelingContext} {st : SystemState}
    {e : SeLe4n.ObjId} {w : UInt64} (hInv : st.objects.invExt) (H : endpointQueueLabelsAgree ctx st)
    (hw : ∀ u, SeLe4n.ThreadId.ofLinkCode w = some u → ctx.threadLabelOf u = ctx.endpointLabelOf e) :
    endpointQueueLabelsAgree ctx (st.modifyObject e (popEndpoint w)) := fun x o hO => by
  rw [modifyObject_objects_getElem hInv] at hO
  split at hO
  · rename_i hkx
    subst hkx
    cases hG : st.objects[e]? with
    | none => rw [hG] at hO; cases hO
    | some o0 =>
      simp only [hG, Option.map_some, Option.some.injEq] at hO
      subst hO
      cases o0 with
      | endpoint ep => exact hw
      | _ => exact H _ _ hG
  · exact H x o hO

/-- WS-WQ WQ3.3: an endpoint's word rewritten in its cell writes no thread, so
a pair a ring held stays held. -/
theorem WaitRing.HeldAt.modifyObject_popEndpoint {st : SystemState} {e : SeLe4n.ObjId}
    {v : UInt64} {w : WaitRing.Word} (hInv : st.objects.invExt) (h : WaitRing.HeldAt st.objects w) :
    WaitRing.HeldAt (st.modifyObject e (popEndpoint v)).objects w := fun x hx => by
  have hx' : (st.modifyObject e (popEndpoint v)).objects[WaitRing.keyOf w]? = some (.tcb x) := hx
  rw [modifyObject_objects_getElem hInv] at hx'
  split at hx'
  · rename_i hk
    cases hG : st.objects[e]? with
    | none => rw [hG] at hx'; cases hx'
    | some o =>
      rw [hG] at hx'
      cases o <;> simp [popEndpoint] at hx'
      subst hx'
      exact h _ (by first | (rw [← hk]; exact hG) | (rw [hk]; exact hG))
  · exact h x hx'

/-- WS-WQ WQ3.3: an endpoint's first waiter has its pair held by the ring. -/
theorem epHead_heldAt {st : SystemState} (hRings : waitRingsConsistent st)
    {e : SeLe4n.ObjId} {ep : Endpoint} {w : SeLe4n.ThreadId}
    (hE : st.getEndpoint? e = some ep) (hH : ep.waitHead = some w) :
    WaitRing.HeldAt st.objects w.word := by
  obtain ⟨q, hq⟩ := hRings.2.2.2.1 e ep ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE)
  simp only [Endpoint.waitHead, SeLe4n.ThreadId.ofLinkCode] at hH
  split at hH
  · cases hH
  · rename_i h0; cases hH; exact hRings.heldAt_head hq h0

namespace NtfnLabelsKept

/-- An endpoint's word rewritten in its cell: no notification share reads it. -/
theorem modifyObject_popEndpoint (st : SystemState) (e : SeLe4n.ObjId) (w : UInt64)
    (hInv : st.objects.invExt)
    (hw : ∀ x : Endpoint, st.objects[e]? = some (.endpoint x) → WaitRing.Fits x.waitHeadCode →
      WaitRing.Fits w) : NtfnLabelsKept st (st.modifyObject e (popEndpoint w)) :=
  modifyObject_endpoint hInv fun o hO => by
    cases o with
    | endpoint x => exact Or.inr ⟨x, _, rfl, rfl, hw x hO⟩
    | _ => exact Or.inl rfl

/-- **The pop in place**: the endpoint's word, then the first waiter's detach. -/
theorem storePopHead (st : SystemState) (e : SeLe4n.ObjId) (t : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (hH : WaitRing.HeldAt st.objects t.word) :
    NtfnLabelsKept st (SeLe4n.Kernel.storePopHead st e t) :=
  (modifyObject_popEndpoint st e _ hInv fun _ _ _ => WaitRing.removeHead_self_fits _ _).trans
    (detachNtfnHead _ t (WaitRing.HeldAt.modifyObject_popEndpoint hInv hH))

/-- **The removal in place**: the endpoint's word, then the rings closed over
the thread. -/
theorem storeQueueRemove (st : SystemState) (e : SeLe4n.ObjId) (q : Bool) (t : SeLe4n.ThreadId)
    (ep : Endpoint) (hInv : st.objects.invExt) (hE : st.objects[e]? = some (.endpoint ep))
    (hH : WaitRing.HeldAt st.objects t.word) :
    NtfnLabelsKept st (SeLe4n.Kernel.storeQueueRemove st e q t ep) := by
  unfold SeLe4n.Kernel.storeQueueRemove
  have hw : ∀ x : Endpoint, st.objects[e]? = some (.endpoint x) → WaitRing.Fits x.waitHeadCode →
      WaitRing.Fits (WaitRing.removeHead st.objects (ep.headCodeOf q) t.word) := by
    intro x hx hF
    rw [hE] at hx; cases hx
    refine WaitRing.removeHead_fits _ _ ?_
    unfold Endpoint.headCodeOf; split
    · exact hF
    · exact WaitRing.fits_zero
  exact (modifyObject_popEndpoint st e _ hInv hw).trans fun _ H =>
    notificationLabelsAgree.of_linkRewrite H (WaitRing.LinkRewrite.removeLinks _ _ _)
      (H.linksLabelled.removeLinks _ _ (WaitRing.HeldAt.modifyObject_popEndpoint hInv hH))

/-- **The unbind's two in-place writes**, each clearing a binding. -/
theorem storeUnbindNotification (s : SystemState) (t : SeLe4n.ThreadId) (n : SeLe4n.ObjId)
    (hInv : s.objects.invExt) : NtfnLabelsKept s (SeLe4n.Kernel.storeUnbindNotification s t n) := by
  unfold SeLe4n.Kernel.storeUnbindNotification
  exact (updateTcb s t (f := fun t => { t with boundNotificationCode := 0 }) hInv
    fun _ _ => TcbNtfnKept.of_fields rfl rfl rfl).trans
    (modifyObject (k := n) (f := mapNotificationObject fun n => { n with boundTCBCode := 0 })
      (SystemState.updateTcb_preserves_objects_invExt _ _ _ hInv) fun _ o h => by
      cases o with
      | notification x =>
        exact ⟨fun _ hb => by simp [Notification.boundTCB] at hb, h.2⟩
      | _ => exact h)

end NtfnLabelsKept

namespace EndpointHeadLabelsKept

open endpointQueueLabelsAgree

/-- **The pop in place** of the endpoint's first waiter: its successor, of its
label, heads the ring. -/
theorem storePopHead {st : SystemState} {e : SeLe4n.ObjId} {ep : Endpoint} {t : SeLe4n.ThreadId}
    (hInv : st.objects.invExt) (hE : st.getEndpoint? e = some ep) (hH : ep.waitHead = some t)
    (hHt : WaitRing.HeldAt st.objects t.word) :
    EndpointHeadLabelsKept st (SeLe4n.Kernel.storePopHead st e t) := fun ctx HN HQ => by
  have hEo := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
  have ht : ctx.threadLabelOf t = ctx.endpointLabelOf e := HQ _ _ hEo t hH
  unfold SeLe4n.Kernel.storePopHead
  refine EndpointQueueLabelsKept.of_linkRewrite (WaitRing.LinkRewrite.removeLinks _ _ _) ctx
    (modifyObject_popEndpoint hInv HQ fun u hu => removeHead_label HN (fun v hv => ?_)
      (fun _ => hHt) hu)
  unfold SeLe4n.ThreadId.ofLinkCode at hv
  split at hv
  · cases hv
  · cases hv; exact ht

/-- **The removal in place**: the ring's first waiter afterwards is the
removed thread's successor when it was the first waiter, and the old first
waiter otherwise. -/
theorem storeQueueRemove {st : SystemState} {e : SeLe4n.ObjId} {q : Bool} {t : SeLe4n.ThreadId}
    {ep : Endpoint} (hInv : st.objects.invExt) (hE : st.getEndpoint? e = some ep)
    (hRings : waitRingsConsistent st) :
    EndpointHeadLabelsKept st (SeLe4n.Kernel.storeQueueRemove st e q t ep) := fun ctx HN HQ => by
  have hEo := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
  obtain ⟨r, hr⟩ := hRings.2.2.2.1 e ep hEo
  have hHh : ep.headCodeOf q ≠ 0 → WaitRing.HeldAt st.objects (ep.headCodeOf q) := fun h0 => by
    unfold Endpoint.headCodeOf at h0 ⊢
    split
    · exact hRings.heldAt_head hr (by simpa only [*, ↓reduceIte] using h0)
    · simp only [*] at h0; exact absurd rfl h0
  unfold SeLe4n.Kernel.storeQueueRemove
  exact EndpointQueueLabelsKept.of_linkRewrite (WaitRing.LinkRewrite.removeLinks _ _ _) ctx
    (modifyObject_popEndpoint hInv HQ fun u hu => removeHead_label HN (headCode HQ hEo q) hHh hu)

end EndpointHeadLabelsKept

namespace QueueLabelsFrame

/-- **The pop in place**, a queue-label frame. -/
theorem storePopHead {st : SystemState} {e : SeLe4n.ObjId} {ep : Endpoint} {t : SeLe4n.ThreadId}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) (hE : st.getEndpoint? e = some ep)
    (hH : ep.waitHead = some t) :
    QueueLabelsFrame st (SeLe4n.Kernel.storePopHead st e t) :=
  have hHt := epHead_heldAt hRings hE hH
  of_coreFrame (RecordsCoreFrame.of_endpointRingWrite
    (storePopHead_ringWrite t ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE)) hInv)
    (NtfnLabelsKept.storePopHead st e t hInv hHt) (EndpointHeadLabelsKept.storePopHead hInv hE hH hHt)

/-- **The removal in place**, a queue-label frame. -/
theorem storeQueueRemove {st : SystemState} {e : SeLe4n.ObjId} {q : Bool} {t : SeLe4n.ThreadId}
    {ep : Endpoint} (hInv : st.objects.invExt) (hE : st.getEndpoint? e = some ep)
    (hRings : waitRingsConsistent st) (hHt : WaitRing.HeldAt st.objects t.word) :
    QueueLabelsFrame st (SeLe4n.Kernel.storeQueueRemove st e q t ep) :=
  of_coreFrame (RecordsCoreFrame.of_endpointRingWrite (storeQueueRemove_ringWrite (isReceiveQ := q)
    (tid := t) ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE)) hInv)
    (NtfnLabelsKept.storeQueueRemove st e q t ep hInv
      ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE) hHt)
    (EndpointHeadLabelsKept.storeQueueRemove hInv hE hRings)

/-- **An endpoint waiter's cancel**: the pop, the restore or the fault mark,
and the wake. -/
theorem storeEndpointWaiterCancelled {st : SystemState} {e : SeLe4n.ObjId} {ep : Endpoint}
    {t : SeLe4n.ThreadId} {tcb : TCB} (faulted : Bool) (hInv : st.objects.invExt)
    (hRings : waitRingsConsistent st) (hR : st.runQueueRefined)
    (hE : st.getEndpoint? e = some ep) (hH : ep.waitHead = some t) (hT : st.getTcb? t = some tcb)
    (hC : endpointWaiterCancellable st e t tcb = true) :
    QueueLabelsFrame st (SeLe4n.Kernel.storeEndpointWaiterCancelled st e t faulted) := by
  have F1 := storePopHead hInv hRings hE hH
  have hR1 := ((storePopHead_runQueueStage_of_cancellable st e ep t tcb hE hH hT hC hRings).1.links
    hInv hR).2
  unfold SeLe4n.Kernel.storeEndpointWaiterCancelled
  split
  · unfold SeLe4n.Kernel.storeEndpointWaiterFaulted
    exact F1.trans (updateTcb _ t (f := faultedEndpointWaiterTcb) F1.invExt
      (fun _ => TcbWaitsKept.of_noWait (by simp))
      fun _ _ => TcbNtfnKept.of_notBlocked (by simp [faultedEndpointWaiterTcb, ThreadIpcState.ringWait?]))
  unfold SeLe4n.Kernel.storeEndpointWaiterRestarted wakeCancelledWaiter
  have S2 := F1.trans (updateTcb _ t (f := cancelledEndpointWaiterTcb) F1.invExt
    (fun _ => TcbWaitsKept.of_noWait (by simp [cancelledEndpointWaiterTcb]))
    fun _ _ => TcbNtfnKept.of_notBlocked (by simp [cancelledEndpointWaiterTcb, ThreadIpcState.ringWait?]))
  have hR2 := ((SystemState.RunQueueLinkStage.updateTcb _ t (f := cancelledEndpointWaiterTcb)
    (fun _ _ => rfl) (hA := fun x h => (TCB.restartState_ne_inactive_iff x).1 h)).links
    F1.invExt hR1).2
  refine S2.trans (of_frame (RecordsFrame.enqueueRunnableOnCore _ _ t S2.invExt hR2 fun x hx => ?_))
  rw [SystemState.updateTcb_getTcb?_self _ _ _ F1.invExt] at hx
  cases hT' : (SeLe4n.Kernel.storePopHead st e t).getTcb? t with
  | none => rw [hT'] at hx; cases hx
  | some y =>
    rw [hT'] at hx; cases hx
    simp [cancelledEndpointWaiterTcb]

/-- **A notification waiter's cancel and wake.** -/
theorem notificationWaiterCancelled (s : SystemState) (n : SeLe4n.ObjId) (t : SeLe4n.ThreadId)
    (tcb : TCB) (hInv : s.objects.invExt) (hRings : waitRingsConsistent s) (hR : s.runQueueRefined)
    (hT : s.getTcb? t = some tcb)
    (hC : notificationWaiterCancellable s n t tcb = true) :
    QueueLabelsFrame s (wakeCancelledWaiter (Lifecycle.Suspend.cancelIpcBlocking s t tcb) t) := by
  have S1 := cancelIpcBlocking s t tcb hInv hRings (cancelVictimWaits.of_getTcb hT)
  obtain ⟨-, hB, -⟩ := notificationWaiterCancellable_parts hC
  have hR1 := ((cancelIpcBlocking_runQueueStage s t tcb hRings (cancelVictimWaits.of_getTcb hT)
    (by unfold Lifecycle.Suspend.cancelledCallerDonation?; rw [hB])).1.links hInv hR).2
  exact S1.trans (of_frame (RecordsFrame.enqueueRunnableOnCore _ _ t S1.invExt hR1 fun x hx =>
    cancelIpcBlocking_victim_ready_of_ipcState s t tcb tcb hInv
      ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) (notificationWaiterCancellable_parts hC).1 rfl
      x ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx)))

/-- **A finalised thread's suspend**: off the scheduler, then `.Inactive`. -/
theorem finaliseSuspend (s : SystemState) (t : SeLe4n.ThreadId) (hInv : s.objects.invExt)
    (hR : s.runQueueRefined) :
    QueueLabelsFrame s ((descheduleAtPlacement s t).updateTcb t finalisedSuspendMark) := by
  have F := RecordsFrame.descheduleAtPlacement s t hR hInv
  exact (of_frame F).trans (updateTcb _ t F.invExt fun _ => TcbWaitsKept.of_ipc rfl)

/-- **An endpoint-blocked thread's cancel**: off the ring, restored. -/
theorem storeEndpointBlockedCancelled (s : SystemState) (e : SeLe4n.ObjId) (q : Bool)
    (t : SeLe4n.ThreadId) (ep : Endpoint) {tcb : TCB} (hInv : s.objects.invExt)
    (hRings : waitRingsConsistent s) (hT : s.getTcb? t = some tcb)
    (hE : s.getEndpoint? e = some ep) (hC : endpointBlockedCancellable s e q t ep tcb = true) :
    QueueLabelsFrame s (SeLe4n.Kernel.storeEndpointBlockedCancelled s e q t ep) := by
  obtain ⟨hSide, -, -⟩ := endpointBlockedCancellable_parts hC
  have hS := blockedOnQueueSide_ipcState hSide
  have hW : tcb.ipcState.ringWait? = some e := by
    cases q
    · rcases hS.2 rfl with h | h <;> rw [h] <;> rfl
    · rw [hS.1 rfl]; rfl
  have F1 := storeQueueRemove (q := q) (t := t) hInv hE hRings
    (hRings.heldAt_of_waits ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hW)
  unfold SeLe4n.Kernel.storeEndpointBlockedCancelled
  exact F1.trans (updateTcb _ t (f := cancelledEndpointWaiterTcb) F1.invExt
    (fun _ => TcbWaitsKept.of_noWait (by simp [cancelledEndpointWaiterTcb]))
    fun _ _ => TcbNtfnKept.of_notBlocked (by simp [cancelledEndpointWaiterTcb, ThreadIpcState.ringWait?]))

/-- **A reply-blocked caller's cancel**, its lent context handed back and its
holder descheduled. -/
theorem finaliseReplyCancel (s : SystemState) (c : SeLe4n.ThreadId) (t : TCB)
    (hInv : s.objects.invExt) (hRings : waitRingsConsistent s) (hR : s.runQueueRefined)
    (hT : s.getTcb? c = some t) :
    QueueLabelsFrame s
      (cancelIpcBlockingReclaimed c t s) := by
  have hR1 := ((cancelIpcBlockingMigrated_runQueueStage s c t hRings
    (cancelVictimWaits.of_getTcb hT)).1.links hInv hR).2
  have S1 : QueueLabelsFrame s (cancelIpcBlockingMigrated c t s) := by
    have S := cancelIpcBlocking s c t hInv hRings (cancelVictimWaits.of_getTcb hT)
    rcases cancelIpcBlockingMigrated_cases c t s with h | ⟨_, _, _, _, h⟩ <;> rw [h]
    · exact S
    · exact S.trans (of_frame (RecordsFrame.settleReturnedContext _ _ _ S.invExt))
  unfold cancelIpcBlockingReclaimed descheduleUnboundHolder
  split
  · exact S1
  · exact S1.trans (of_frame (RecordsFrame.descheduleAtPlacement _ _ hR1 S1.invExt))

/-- **The finalisation moves no thread onto an endpoint.**  WS-WQ WQ3.3: the
walk carries the wait rings and the run-queue stage beside the frame
(`finaliseRingsStage_cases`): a cancel's ring removal reads the shared pair the
ring holds, and a wake or a deschedule rewrites run links, both of which the
frame reads through what the rings and the run queues say. -/
theorem finaliseFinalObject (target : UInt64) (st : SystemState) (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) (hRings : waitRingsConsistent st) :
    QueueLabelsFrame st (SeLe4n.Kernel.finaliseFinalObject target st) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩ :=
    finaliseRingsStage_cases st hInv hR
  have rq : ∀ s, FinaliseRingsStage st s → s.runQueueRefined := fun _ h => (h.2.1.links hInv hR).2
  refine (finaliseFinalObject_closed (fun s => QueueLabelsFrame st s ∧ FinaliseRingsStage st s)
    (fun e s ep t tcb h hE hH hT hC =>
      ⟨h.1.trans (storeEndpointWaiterCancelled _ h.1.invExt h.2.1 (rq s h.2) hE hH hT hC),
        c1 e s ep t tcb h.2 hE hH hT hC⟩)
    (fun n s nt t tcb h hN hH hT hC =>
      ⟨h.1.trans (notificationWaiterCancelled s n t tcb h.1.invExt h.2.1 (rq s h.2) hT hC),
        c2 n s nt t tcb h.2 hN hH hT hC⟩)
    (fun n s nt t h a b c d => ⟨h.1.trans (of_ipcKept
      (FinaliseFrame.storeUnbindNotification s t n h.1.invExt).invExt
      (tcbProjKept.storeUnbindNotification s t n h.1.invExt fun _ => rfl)
      (NtfnLabelsKept.storeUnbindNotification s t n h.1.invExt)
      (by
        unfold SeLe4n.Kernel.storeUnbindNotification
        exact (EndpointQueueLabelsKept.updateTcb s t h.1.invExt).trans
          (EndpointQueueLabelsKept.modifyObject
            (SystemState.updateTcb_preserves_objects_invExt _ _ _ h.1.invExt) fun _ o h => by
              cases o <;> first | exact h | exact trivial))
      (FinaliseFrame.storeUnbindNotification s t n h.1.invExt).bindingsSub),
      c3 n s nt t h.2 a b c d⟩)
    (fun s t tcb h a b c => ⟨h.1.trans (of_frame (RecordsFrame.descheduleAtPlacement s t
      (rq s h.2) h.1.invExt)), c4 s t tcb h.2 a b c⟩)
    (fun s s' t tcb sc x h hT hS hSc hB hOk =>
      ⟨h.1.trans (of_frame (RecordsFrame.cancelBoundDonationOnCore h.1.invExt hOk)),
        c5 s s' t tcb sc x h.2 hT hS hSc hB hOk⟩)
    (fun s n t tcb nt h hT hI hN hC =>
      ⟨h.1.trans (cancelIpcBlocking s t tcb h.1.invExt h.2.1 (cancelVictimWaits.of_getTcb hT)),
        c6 s n t tcb nt h.2 hT hI hN hC⟩)
    (fun s e q t ep tcb h hT hE hC =>
      ⟨h.1.trans (storeEndpointBlockedCancelled s e q t ep h.1.invExt h.2.1 hT hE hC),
        c7 s e q t ep tcb h.2 hT hE hC⟩)
    (fun s t tcb h hT hS hI hId =>
      ⟨h.1.trans (finaliseSuspend s t h.1.invExt (rq s h.2)), c8 s t tcb h.2 hT hS hI hId⟩)
    (fun s t h => ⟨h.1.trans (of_ipcKept (FinaliseFrame.releaseCores s t h.1.invExt).invExt
      (tcbProjKept.of_objects (finaliseThreadReleaseCores_objects s t))
      (NtfnLabelsKept.of_objects_eq (finaliseThreadReleaseCores_objects s t))
      (EndpointQueueLabelsKept.of_objects_eq (finaliseThreadReleaseCores_objects s t))
      (FinaliseFrame.releaseCores s t h.1.invExt).bindingsSub), c9 s t h.2⟩)
    (fun s s1 x a1 rid r h a2 a3 hRp a4 hS a5 a6 a7 a8 => by
      have F := RecordsFrame.storeReply h.1.invExt
        ((SystemState.getReply?_eq_some_iff _ _ _).mp hRp) hS
      exact ⟨h.1.trans (of_frame (F.trans (RecordsFrame.updateSchedContext _ _ _ F.invExt))),
        c10 s s1 x a1 rid r h.2 a2 a3 hRp a4 hS a5 a6.2 a7 a8⟩)
    (fun s a b c t h x y hT hF =>
      ⟨h.1.trans (finaliseReplyCancel s c t h.1.invExt h.2.1 (rq s h.2) hT),
        c11 s a b c t h.2 x y hT hF⟩)
    (fun s s1 a tid b h x y hEq =>
      ⟨by subst hEq; exact h.1.trans (of_frame (RecordsFrame.updateTcb s tid h.1.invExt fun _ => rfl)),
        c12 s s1 a tid b h.2 x y hEq⟩)
    ⟨fun s t h => ⟨h.1.trans (of_frame (RecordsFrame.cancelYieldTo s t h.1.invExt)), c13.1 s t h.2⟩,
     fun s c h => ⟨h.1.trans (of_frame (RecordsFrame.completeYieldFrom s c h.1.invExt)),
       c13.2 s c h.2⟩⟩
    (fun s a r c b h x y z w =>
      ⟨h.1.trans (of_frame (RecordsFrame.finaliseReplyUnheldPop s r c h.1.invExt)),
        c14 s a r c b h.2 x y z w⟩)
    (fun s a b c t h x y z w =>
      ⟨h.1.trans (of_frame (RecordsFrame.cutCancelledCallerHead s t h.1.invExt)),
        c15 s a b c t h.2 x y z w⟩)
    (fun s c h => ⟨h.1.trans (of_frame (RecordsFrame.unbindSchedContextNotification s c h.1.invExt)),
      c16 s c h.2⟩)
    target st ⟨refl hInv, hRings, SystemState.RunQueueLinkStage.refl st, fun _ _ _ d => d⟩).1

end QueueLabelsFrame

end SeLe4n.Kernel
