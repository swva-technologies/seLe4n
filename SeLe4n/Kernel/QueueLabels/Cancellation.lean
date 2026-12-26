-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.QueueLabels.IpcReplyRecv
import SeLe4n.Kernel.KernelRecords.Cancellation

/-! # The cancellation: shrinks

WS-SX SX11.2.  The IPC teardown takes a thread off its endpoint's queue and
restores it `.ready` (its restart record), so it removes a waiter and adds
none; the dequeue, the donation return and the reply-link consume write queue
links, binding codes and reply codes, not an IPC state.  The proofs follow the
records' own (`KernelRecords/Cancellation.lean`), with the thread projection
`TCB.ipcState` in place of the fault fields.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **A step keeping every thread's IPC state moves no thread onto an
endpoint.** -/
theorem EndpointWaitersShrink.of_ipcKept {st st' : SystemState}
    (hK : tcbProjKept TCB.ipcState st' st) : EndpointWaitersShrink st st' := fun u t' e hT hW => by
  have h := hK u
  rw [hT] at h
  cases hs : st.getTcb? u with
  | none => rw [hs] at h; cases h
  | some x =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨x, rfl, h ▸ hW⟩

namespace NtfnLabelsKept

/-- **One object rewritten in its slot** by an update that keeps its share. -/
theorem modifyObject {st : SystemState} {k : SeLe4n.ObjId} {f : KernelObject → KernelObject}
    (hInv : st.objects.invExt)
    (hf : ∀ ctx o, notificationEntryLabelsAgree ctx k o → notificationEntryLabelsAgree ctx k (f o)) :
    NtfnLabelsKept st (st.modifyObject k f) := fun ctx H x o hO => by
  rw [modifyObject_objects_getElem hInv] at hO
  split at hO
  · rename_i hkx
    subst hkx
    cases hG : st.objects[k]? with
    | none => rw [hG] at hO; cases hO
    | some o0 =>
      simp only [hG, Option.map_some, Option.some.injEq] at hO
      subst hO
      exact hf ctx o0 (H _ _ hG)
  · exact H x o hO

/-- **One object rewritten in its slot** by an update that keeps the share of
the object stored there. -/
theorem modifyObject_at {st : SystemState} {k : SeLe4n.ObjId} {f : KernelObject → KernelObject}
    (hInv : st.objects.invExt)
    (hf : ∀ ctx o, st.objects[k]? = some o → notificationEntryLabelsAgree ctx k o →
      notificationEntryLabelsAgree ctx k (f o)) :
    NtfnLabelsKept st (st.modifyObject k f) := fun ctx H x o hO => by
  rw [modifyObject_objects_getElem hInv] at hO
  split at hO
  · rename_i hkx
    subst hkx
    cases hG : st.objects[k]? with
    | none => rw [hG] at hO; cases hO
    | some o0 =>
      simp only [hG, Option.map_some, Option.some.injEq] at hO
      subst hO
      exact hf ctx o0 hG (H _ _ hG)
  · exact H x o hO

/-- An update that rewrites an endpoint, if anything, to a first waiter that
fits a ring link when the stored one does. -/
theorem modifyObject_endpoint {st : SystemState} {k : SeLe4n.ObjId} {f : KernelObject → KernelObject}
    (hInv : st.objects.invExt)
    (hf : ∀ o, st.objects[k]? = some o → f o = o ∨ ∃ ep ep', o = .endpoint ep ∧
      f o = .endpoint ep' ∧ (WaitRing.Fits ep.waitHeadCode → WaitRing.Fits ep'.waitHeadCode)) :
    NtfnLabelsKept st (st.modifyObject k f) :=
  modifyObject_at hInv fun _ o hO h => by
    rcases hf o hO with e | ⟨_, _, rfl, e, hF⟩
    · rw [e]; exact h
    · rw [e]; exact hF h

/-- **The targeted dequeue**: the rings closed over the thread, then the
endpoint's word. -/
theorem removeFromBlockingEndpoint (st : SystemState) (t : SeLe4n.ThreadId) (e : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (hH : WaitRing.HeldAt st.objects t.word) :
    NtfnLabelsKept st (SeLe4n.Kernel.removeFromBlockingEndpoint st t e) := fun ctx H => by
  unfold SeLe4n.Kernel.removeFromBlockingEndpoint
  split
  · rename_i ep _ _
    dsimp only
    have hL := WaitRing.LinkRewrite.removeLinks st.objects ep.waitHeadCode t.word
    have H1 := notificationLabelsAgree.of_linkRewrite H hL (H.linksLabelled.removeLinks _ _ hH)
    exact notificationLabelsAgree.of_slot H1
      (fun j hj => SystemState.rewriteObject_objects_ne _ _ _ _ _ (Ne.symm hj) (hL.1 hInv))
      fun o' hO => by
        rw [SystemState.rewriteObject_objects_self _ _ _ _ (hL.1 hInv)] at hO
        cases hO
        exact WaitRing.removeHead_fits _ _
          (H.fits_epHead ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp ‹_›))
  · exact H

/-- **The donation return** pops a reply stack: a records' frame. -/
theorem returnDonationToCancelledCaller (st : SystemState) (c : SeLe4n.ThreadId) (t : TCB)
    (hInv : st.objects.invExt) :
    NtfnLabelsKept st (Lifecycle.Suspend.returnDonationToCancelledCaller st c t) :=
  Lifecycle.Suspend.returnDonationToCancelledCaller_elimPops (P := NtfnLabelsKept st) (refl _)
    (fun _ _ _ _ _ hPop => of_frame (RecordsFrame.returnDonatedSchedContext hInv hPop))
    (fun _ _ _ _ _ hK => of_frame (RecordsFrame.keepDonatedSchedContext hInv hK))

/-- **The reply frame's cut** writes replies alone. -/
theorem cutThreadReplyFrameOut (st : SystemState) (t : TCB) (hInv : st.objects.invExt) :
    NtfnLabelsKept st (SeLe4n.Kernel.cutThreadReplyFrameOut st t) := by
  unfold SeLe4n.Kernel.cutThreadReplyFrameOut
  split
  · exact refl _
  · exact of_frame (RecordsFrame.cutReplyFrameOutOrSelf st _ hInv)

/-- **The reply link's consume**: the reply path's own teardown. -/
theorem consumeReplyLink (st : SystemState) (c : SeLe4n.ThreadId) (t : TCB)
    (hInv : st.objects.invExt) : NtfnLabelsKept st (Lifecycle.Suspend.consumeReplyLink st c t) := by
  unfold Lifecycle.Suspend.consumeReplyLink
  split
  · exact refl _
  · exact of_frame (RecordsFrame.consumeCallerReply hInv (SystemState.consumeCallerReply_eq_link _ _ _))

end NtfnLabelsKept

namespace EndpointQueueLabelsKept

/-- **One object rewritten in its slot** by an update that keeps its share. -/
theorem modifyObject {st : SystemState} {k : SeLe4n.ObjId} {f : KernelObject → KernelObject}
    (hInv : st.objects.invExt)
    (hf : ∀ ctx o, endpointQueueEntryLabelsAgree ctx k o → endpointQueueEntryLabelsAgree ctx k (f o)) :
    EndpointQueueLabelsKept st (st.modifyObject k f) := fun ctx H x o hO => by
  rw [modifyObject_objects_getElem hInv] at hO
  split at hO
  · rename_i hkx
    subst hkx
    cases hG : st.objects[k]? with
    | none => rw [hG] at hO; cases hO
    | some o0 =>
      simp only [hG, Option.map_some, Option.some.injEq] at hO
      subst hO
      exact hf ctx o0 (H _ _ hG)
  · exact H x o hO

/-- **A thread taken out of its notification ring** writes ring links and the
notification alone. -/
theorem removeFromNotificationWaitQueue (st : SystemState) (t : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) :
    EndpointQueueLabelsKept st (SeLe4n.Kernel.removeFromNotificationWaitQueue st t) := by
  unfold SeLe4n.Kernel.removeFromNotificationWaitQueue
  split
  · split
    · split
      · dsimp only
        rename_i notif _ _
        have hL := WaitRing.LinkRewrite.removeLinks st.objects notif.waitHeadCode t.word
        exact (of_linkRewrite hL).trans (insert (o := .notification _) (hL.1 hInv) fun _ _ => trivial)
      · exact refl _
    · exact refl _
  · exact refl _

end EndpointQueueLabelsKept

open endpointQueueLabelsAgree in
/-- **The targeted dequeue keeps the first-waiter labels**: the rings closed over
the thread, then the endpoint's word naming the thread's successor when it was
the first waiter, and the old first waiter otherwise. -/
theorem EndpointHeadLabelsKept.removeFromBlockingEndpoint (st : SystemState) (t : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) :
    EndpointHeadLabelsKept st (SeLe4n.Kernel.removeFromBlockingEndpoint st t e) := fun ctx HN HQ => by
  unfold SeLe4n.Kernel.removeFromBlockingEndpoint
  split
  · rename_i ep hEp _
    dsimp only
    have hL := WaitRing.LinkRewrite.removeLinks st.objects ep.waitHeadCode t.word
    have H1 := EndpointQueueLabelsKept.of_linkRewrite hL ctx HQ
    exact endpointQueueLabelsAgree.of_slot H1
      (fun j hj => SystemState.rewriteObject_objects_ne _ _ _ _ _ (Ne.symm hj) (hL.1 hInv))
      fun o' hO => by
        rw [SystemState.rewriteObject_objects_self _ _ _ _ (hL.1 hInv)] at hO
        cases hO
        have hEo := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp
        obtain ⟨q, hq⟩ := hRings.2.2.2.1 e ep hEo
        exact endpoint_entry fun u hu => removeHead_label (h := ep.waitHeadCode) HN
          (fun u' hu' => (HQ e (.endpoint ep) hEo : ∀ v, ep.waitHead = some v → _) u' hu')
          (fun h0 => hRings.heldAt_head hq h0) hu
  · exact HQ

namespace QueueLabelsFrame

theorem of_ipcKept {st st' : SystemState} (hI : st'.objects.invExt)
    (hK : tcbProjKept TCB.ipcState st' st) (hN : NtfnLabelsKept st st')
    (hQ : EndpointQueueLabelsKept st st') (hB : SystemState.asidBindingsSub st st') :
    QueueLabelsFrame st st' :=
  ⟨.of_ipcKept hK, hN, hQ.linked, hI, hB⟩

/-- **The restore** makes the thread `.ready`. -/
theorem restoreToReadyStaging (st : SystemState) (t : SeLe4n.ThreadId)
    (restart : Bool) (hInv : st.objects.invExt) :
    QueueLabelsFrame st (Lifecycle.Suspend.restoreToReadyStaging st t restart) := by
  unfold Lifecycle.Suspend.restoreToReadyStaging
  exact updateTcb st t hInv (fun x => TcbWaitsKept.of_noWait (by
    cases restart <;> simp [TCB.restoredToReady, TCB.restoredToRestart]))
    (fun x _ => by
      cases restart <;> exact TcbNtfnKept.of_notBlocked (by simp [TCB.restoredToReady,
        TCB.restoredToRestart, ThreadIpcState.ringWait?]))

theorem restoreToReadyCancelled (st : SystemState) (t : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) :
    QueueLabelsFrame st (Lifecycle.Suspend.restoreToReadyCancelled st t) :=
  restoreToReadyStaging st t _ hInv

theorem restoreToReady (st : SystemState) (t : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    QueueLabelsFrame st (Lifecycle.Suspend.restoreToReady st t) :=
  restoreToReadyStaging st t _ hInv

/-- The targeted dequeue writes ring links and an endpoint. -/
theorem removeFromBlockingEndpoint (st : SystemState) (t : SeLe4n.ThreadId) (e : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hH : WaitRing.HeldAt st.objects t.word) :
    QueueLabelsFrame st (SeLe4n.Kernel.removeFromBlockingEndpoint st t e) := by
  cases hE : st.getEndpoint? e with
  | some ep =>
    exact of_coreFrame (RecordsCoreFrame.of_endpointRingWrite (removeFromBlockingEndpoint_ringWrite
      st t e ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE)) hInv)
      (NtfnLabelsKept.removeFromBlockingEndpoint st t e hInv hH)
      (EndpointHeadLabelsKept.removeFromBlockingEndpoint st t e hInv hRings)
  | none =>
    unfold SeLe4n.Kernel.removeFromBlockingEndpoint
    rw [SystemState.getEndpointWitnessed?_eq_none hE]
    exact refl hInv

theorem removeFromNotificationWaitQueue (st : SystemState) (t : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) :
    QueueLabelsFrame st (SeLe4n.Kernel.removeFromNotificationWaitQueue st t) :=
  of_ipcKept (removeFromNotificationWaitQueue_preserves_objects_invExt st t hInv)
    (removeFromNotificationWaitQueue_tcbField_frame TCB.ipcState (fun _ _ _ _ _ => rfl) st t hInv)
    (NtfnLabelsKept.removeFromNotificationWaitQueue st t hInv hRings)
    (EndpointQueueLabelsKept.removeFromNotificationWaitQueue st t hInv)
    (FinaliseFrame.removeFromNotificationWaitQueue st t hInv).bindingsSub

/-- **The IPC teardown** restores the thread `.ready` and writes no other IPC
state.  WS-WQ WQ3.3: a ring removal reads the thread's shared pair, which the
ring holds while the thread waits there (`waitRingsConsistent.heldAt_of_waits`);
`hW` says the stored record waits on the ring the passed one names. -/
theorem cancelIpcBlocking (st : SystemState) (t : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hW : cancelVictimWaits st t tcb) :
    QueueLabelsFrame st (Lifecycle.Suspend.cancelIpcBlocking st t tcb) := by
  have hH : ∀ e, tcb.ipcState.ringWait? = some e → WaitRing.HeldAt st.objects t.word :=
    fun e h => by
      obtain ⟨_, hT', hW'⟩ := hW e h
      exact hRings.heldAt_of_waits hT' hW'
  cases hB : tcb.ipcState with
  | ready => unfold Lifecycle.Suspend.cancelIpcBlocking; rw [hB]; exact refl hInv
  | blockedOnSend e | blockedOnReceive e | blockedOnCall e =>
    unfold Lifecycle.Suspend.cancelIpcBlocking; rw [hB]
    exact (removeFromBlockingEndpoint st t e hInv hRings
      (hH e (by rw [hB]; rfl))).andThen fun h => restoreToReadyCancelled _ t h
  | blockedOnReply ep =>
    rw [cancelIpcBlocking_replyArm_unfold st t tcb hB]
    have F0 := FinaliseFrameAny.returnDonationToCancelledCaller st t tcb hInv
    have S0 := of_ipcKept F0.invExt
      (tcbProjKept.returnDonationToCancelledCaller st t tcb hInv fun _ _ _ => rfl)
      (NtfnLabelsKept.returnDonationToCancelledCaller st t tcb hInv)
      (Lifecycle.Suspend.returnDonationToCancelledCaller_elimPops
        (P := EndpointQueueLabelsKept st) (EndpointQueueLabelsKept.refl _)
        (fun _ _ _ _ _ hPop => .of_frame (RecordsFrame.returnDonatedSchedContext hInv hPop))
        (fun _ _ _ _ _ hK => .of_frame (RecordsFrame.keepDonatedSchedContext hInv hK)))
      F0.bindingsSub
    have F1 := FinaliseFrameAny.cutThreadReplyFrameOut _ tcb S0.invExt
    have S1 := S0.trans (of_ipcKept F1.invExt (tcbProjKept.of_fwd_bwd
      (fun k t0 hk => ⟨t0, cutThreadReplyFrameOut_tcb_eq _ tcb S0.invExt k t0 hk, rfl⟩)
      (fun k t' hk => ⟨t', cutThreadReplyFrameOut_tcb_backward _ tcb S0.invExt k t' hk⟩))
      (NtfnLabelsKept.cutThreadReplyFrameOut _ tcb S0.invExt)
      (by
        unfold SeLe4n.Kernel.cutThreadReplyFrameOut
        split
        · exact .refl _
        · exact .of_frame (RecordsFrame.cutReplyFrameOutOrSelf _ _ S0.invExt)) F1.bindingsSub)
    have S2 := S1.trans (restoreToReadyCancelled _ t S1.invExt)
    have F3 := FinaliseFrameAny.consumeReplyLink _ t tcb S2.invExt
    have S3 := S2.trans (of_ipcKept F3.invExt
      (tcbProjKept.consumeReplyLink _ t tcb S2.invExt fun _ => rfl)
      (NtfnLabelsKept.consumeReplyLink _ t tcb S2.invExt)
      (by
        unfold Lifecycle.Suspend.consumeReplyLink
        split
        · exact .refl _
        · exact .of_frame (RecordsFrame.consumeCallerReply S2.invExt
            (SystemState.consumeCallerReply_eq_link _ _ _))) F3.bindingsSub)
    exact S3
  | blockedOnNotification n =>
    have hEq : Lifecycle.Suspend.cancelIpcBlocking st t tcb =
        Lifecycle.Suspend.restoreToReadyCancelled
          (SeLe4n.Kernel.removeFromNotificationWaitQueue st t) t := by
      unfold Lifecycle.Suspend.cancelIpcBlocking; rw [hB]
    rw [hEq]
    exact (removeFromNotificationWaitQueue st t hInv hRings).andThen
      fun h => restoreToReadyCancelled _ t h

end QueueLabelsFrame

end SeLe4n.Kernel
