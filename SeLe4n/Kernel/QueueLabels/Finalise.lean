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
    (hInv : st.objects.invExt) : NtfnLabelsKept st (SeLe4n.Kernel.storePopHead st e t) :=
  (modifyObject_popEndpoint st e _ hInv fun _ _ _ => WaitRing.removeHead_self_fits _ _).trans
    (detachNtfnHead _ t)

/-- **The removal in place**: the endpoint's word, then the rings closed over
the thread. -/
theorem storeQueueRemove (st : SystemState) (e : SeLe4n.ObjId) (q : Bool) (t : SeLe4n.ThreadId)
    (ep : Endpoint) (hInv : st.objects.invExt) (hE : st.objects[e]? = some (.endpoint ep)) :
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
      (H.linksLabelled.removeLinks _ _)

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
    (hInv : st.objects.invExt) (hE : st.getEndpoint? e = some ep) (hH : ep.waitHead = some t) :
    EndpointHeadLabelsKept st (SeLe4n.Kernel.storePopHead st e t) := fun ctx HN HQ => by
  have hEo := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
  have ht : ctx.threadLabelOf t = ctx.endpointLabelOf e := HQ _ _ hEo t hH
  unfold SeLe4n.Kernel.storePopHead
  refine EndpointQueueLabelsKept.of_linkRewrite (WaitRing.LinkRewrite.removeLinks _ _ _) ctx
    (modifyObject_popEndpoint hInv HQ fun u hu => removeHead_label HN (fun v hv => ?_) hu)
  unfold SeLe4n.ThreadId.ofLinkCode at hv
  split at hv
  · cases hv
  · cases hv; exact ht

/-- **The removal in place**: the ring's first waiter afterwards is the
removed thread's successor when it was the first waiter, and the old first
waiter otherwise. -/
theorem storeQueueRemove {st : SystemState} {e : SeLe4n.ObjId} {q : Bool} {t : SeLe4n.ThreadId}
    {ep : Endpoint} (hInv : st.objects.invExt) (hE : st.getEndpoint? e = some ep) :
    EndpointHeadLabelsKept st (SeLe4n.Kernel.storeQueueRemove st e q t ep) := fun ctx HN HQ => by
  have hEo := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
  unfold SeLe4n.Kernel.storeQueueRemove
  exact EndpointQueueLabelsKept.of_linkRewrite (WaitRing.LinkRewrite.removeLinks _ _ _) ctx
    (modifyObject_popEndpoint hInv HQ fun u hu => removeHead_label HN (headCode HQ hEo q) hu)

end EndpointHeadLabelsKept

namespace QueueLabelsFrame

/-- **The pop in place**, a queue-label frame. -/
theorem storePopHead {st : SystemState} {e : SeLe4n.ObjId} {ep : Endpoint} {t : SeLe4n.ThreadId}
    (hInv : st.objects.invExt) (hE : st.getEndpoint? e = some ep) (hH : ep.waitHead = some t) :
    QueueLabelsFrame st (SeLe4n.Kernel.storePopHead st e t) :=
  of_coreFrame (RecordsCoreFrame.of_endpointRingWrite
    (storePopHead_ringWrite t ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE)) hInv)
    (NtfnLabelsKept.storePopHead st e t hInv) (EndpointHeadLabelsKept.storePopHead hInv hE hH)

/-- **The removal in place**, a queue-label frame. -/
theorem storeQueueRemove {st : SystemState} {e : SeLe4n.ObjId} {q : Bool} {t : SeLe4n.ThreadId}
    {ep : Endpoint} (hInv : st.objects.invExt) (hE : st.getEndpoint? e = some ep) :
    QueueLabelsFrame st (SeLe4n.Kernel.storeQueueRemove st e q t ep) :=
  of_coreFrame (RecordsCoreFrame.of_endpointRingWrite (storeQueueRemove_ringWrite (isReceiveQ := q)
    (tid := t) ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE)) hInv)
    (NtfnLabelsKept.storeQueueRemove st e q t ep hInv
      ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE))
    (EndpointHeadLabelsKept.storeQueueRemove hInv hE)

/-- **An endpoint waiter's cancel**: the pop, the restore or the fault mark,
and the wake. -/
theorem storeEndpointWaiterCancelled {st : SystemState} {e : SeLe4n.ObjId} {ep : Endpoint}
    {t : SeLe4n.ThreadId} (faulted : Bool) (hInv : st.objects.invExt)
    (hE : st.getEndpoint? e = some ep) (hH : ep.waitHead = some t) :
    QueueLabelsFrame st (SeLe4n.Kernel.storeEndpointWaiterCancelled st e t faulted) := by
  have F1 := storePopHead hInv hE hH
  unfold SeLe4n.Kernel.storeEndpointWaiterCancelled
  split
  · unfold SeLe4n.Kernel.storeEndpointWaiterFaulted
    exact F1.trans (updateTcb _ t (f := faultedEndpointWaiterTcb) F1.invExt
      (fun _ => TcbWaitsKept.of_noWait (by simp))
      fun _ _ => TcbNtfnKept.of_notBlocked (fun _ h => by simp [faultedEndpointWaiterTcb] at h))
  unfold SeLe4n.Kernel.storeEndpointWaiterRestarted wakeCancelledWaiter
  have S2 := F1.trans (updateTcb _ t (f := cancelledEndpointWaiterTcb) F1.invExt
    (fun _ => TcbWaitsKept.of_noWait (by simp [cancelledEndpointWaiterTcb]))
    fun _ _ => TcbNtfnKept.of_notBlocked (fun _ h => by simp [cancelledEndpointWaiterTcb] at h))
  refine S2.trans (of_frame (RecordsFrame.enqueueRunnableOnCore _ _ t S2.invExt fun x hx => ?_))
  rw [SystemState.updateTcb_getTcb?_self _ _ _ F1.invExt] at hx
  cases hT' : (SeLe4n.Kernel.storePopHead st e t).getTcb? t with
  | none => rw [hT'] at hx; cases hx
  | some y =>
    rw [hT'] at hx; cases hx
    simp [cancelledEndpointWaiterTcb]

/-- **A notification waiter's cancel and wake.** -/
theorem notificationWaiterCancelled (s : SystemState) (n : SeLe4n.ObjId) (t : SeLe4n.ThreadId)
    (tcb : TCB) (hInv : s.objects.invExt) (hT : s.getTcb? t = some tcb)
    (hC : notificationWaiterCancellable s n t tcb = true) :
    QueueLabelsFrame s (wakeCancelledWaiter (Lifecycle.Suspend.cancelIpcBlocking s t tcb) t) := by
  have S1 := cancelIpcBlocking s t tcb hInv
  exact S1.trans (of_frame (RecordsFrame.enqueueRunnableOnCore _ _ t S1.invExt fun x hx =>
    cancelIpcBlocking_victim_ready_of_ipcState s t tcb tcb hInv
      ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) (notificationWaiterCancellable_parts hC).1 rfl
      x ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx)))

/-- **A finalised thread's suspend**: off the scheduler, then `.Inactive`. -/
theorem finaliseSuspend (s : SystemState) (t : SeLe4n.ThreadId) (hInv : s.objects.invExt) :
    QueueLabelsFrame s ((descheduleAtPlacement s t).updateTcb t finalisedSuspendMark) := by
  have F := RecordsFrame.descheduleAtPlacement s t hInv
  exact (of_frame F).trans (updateTcb _ t F.invExt fun _ => TcbWaitsKept.of_ipc rfl)

/-- **An endpoint-blocked thread's cancel**: off the ring, restored. -/
theorem storeEndpointBlockedCancelled (s : SystemState) (e : SeLe4n.ObjId) (q : Bool)
    (t : SeLe4n.ThreadId) (ep : Endpoint) (hInv : s.objects.invExt)
    (hE : s.getEndpoint? e = some ep) :
    QueueLabelsFrame s (SeLe4n.Kernel.storeEndpointBlockedCancelled s e q t ep) := by
  have F1 := storeQueueRemove (q := q) (t := t) hInv hE
  unfold SeLe4n.Kernel.storeEndpointBlockedCancelled
  exact F1.trans (updateTcb _ t (f := cancelledEndpointWaiterTcb) F1.invExt
    (fun _ => TcbWaitsKept.of_noWait (by simp [cancelledEndpointWaiterTcb]))
    fun _ _ => TcbNtfnKept.of_notBlocked (fun _ h => by simp [cancelledEndpointWaiterTcb] at h))

/-- **A reply-blocked caller's cancel**, its lent context handed back and its
holder descheduled. -/
theorem finaliseReplyCancel (s : SystemState) (c : SeLe4n.ThreadId) (t : TCB)
    (hInv : s.objects.invExt) :
    QueueLabelsFrame s
      (cancelIpcBlockingReclaimed c t s) := by
  have S1 : QueueLabelsFrame s (cancelIpcBlockingMigrated c t s) := by
    have S := cancelIpcBlocking s c t hInv
    rcases cancelIpcBlockingMigrated_cases c t s with h | ⟨_, _, _, _, h⟩ <;> rw [h]
    · exact S
    · exact S.trans (of_frame (RecordsFrame.settleReturnedContext _ _ _ S.invExt))
  unfold cancelIpcBlockingReclaimed descheduleUnboundHolder
  split
  · exact S1
  · exact S1.trans (of_frame (RecordsFrame.descheduleAtPlacement _ _ S1.invExt))

/-- **The finalisation moves no thread onto an endpoint.** -/
theorem finaliseFinalObject (target : UInt64) (st : SystemState) (hInv : st.objects.invExt) :
    QueueLabelsFrame st (SeLe4n.Kernel.finaliseFinalObject target st) :=
  finaliseFinalObject_closed (QueueLabelsFrame st)
    (fun e s _ t _ h hE hH _ _ => h.trans (storeEndpointWaiterCancelled _ h.invExt hE hH))
    (fun n s _ t tcb h _ _ hT hC => h.trans (notificationWaiterCancelled s n t tcb h.invExt hT hC))
    (fun n s _ t h _ _ _ _ => h.trans (of_ipcKept
      (FinaliseFrame.storeUnbindNotification s t n h.invExt).invExt
      (tcbProjKept.storeUnbindNotification s t n h.invExt fun _ => rfl)
      (NtfnLabelsKept.storeUnbindNotification s t n h.invExt)
      (by
        unfold SeLe4n.Kernel.storeUnbindNotification
        exact (EndpointQueueLabelsKept.updateTcb s t h.invExt).trans
          (EndpointQueueLabelsKept.modifyObject
            (SystemState.updateTcb_preserves_objects_invExt _ _ _ h.invExt) fun _ o h => by
              cases o <;> first | exact h | exact trivial))
      (FinaliseFrame.storeUnbindNotification s t n h.invExt).bindingsSub))
    (fun s t _ h _ _ _ => h.trans (of_frame (RecordsFrame.descheduleAtPlacement s t h.invExt)))
    (fun _ _ _ _ _ _ h _ _ _ _ hOk =>
      h.trans (of_frame (RecordsFrame.cancelBoundDonationOnCore h.invExt hOk)))
    (fun s _ t tcb _ h _ _ _ _ => h.trans (cancelIpcBlocking s t tcb h.invExt))
    (fun s e q t ep _ h _ hE _ => h.trans (storeEndpointBlockedCancelled s e q t ep h.invExt hE))
    (fun s t _ h _ _ _ _ => h.trans (finaliseSuspend s t h.invExt))
    (fun s t h => h.trans (of_ipcKept (FinaliseFrame.releaseCores s t h.invExt).invExt
      (tcbProjKept.of_objects (finaliseThreadReleaseCores_objects s t))
      (NtfnLabelsKept.of_objects_eq (finaliseThreadReleaseCores_objects s t))
      (EndpointQueueLabelsKept.of_objects_eq (finaliseThreadReleaseCores_objects s t))
      (FinaliseFrame.releaseCores s t h.invExt).bindingsSub))
    (fun s s1 x _ rid r h _ _ hR _ hS _ _ _ _ => by
      have F := RecordsFrame.storeReply h.invExt
        ((SystemState.getReply?_eq_some_iff _ _ _).mp hR) hS
      exact h.trans (of_frame (F.trans (RecordsFrame.updateSchedContext _ _ _ F.invExt))))
    (fun s _ _ c t h _ _ _ _ => h.trans (finaliseReplyCancel s c t h.invExt))
    (fun s s1 _ tid _ h _ _ hEq => by
      subst hEq
      exact h.trans (of_frame (RecordsFrame.updateTcb s tid h.invExt fun _ => rfl)))
    ⟨fun s t h => h.trans (of_frame (RecordsFrame.cancelYieldTo s t h.invExt)),
     fun s c h => h.trans (of_frame (RecordsFrame.completeYieldFrom s c h.invExt))⟩
    (fun s _ r c _ h _ _ _ _ =>
      h.trans (of_frame (RecordsFrame.finaliseReplyUnheldPop s r c h.invExt)))
    (fun s _ _ _ t h _ _ _ _ => h.trans (of_frame (RecordsFrame.cutCancelledCallerHead s t h.invExt)))
    (fun s c h => h.trans (of_frame (RecordsFrame.unbindSchedContextNotification s c h.invExt)))
    target st (refl hInv)

end QueueLabelsFrame

end SeLe4n.Kernel
