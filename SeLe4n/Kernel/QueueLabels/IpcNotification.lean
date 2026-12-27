-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.QueueLabels.ThreadLifecycle
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Ipc
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Capability

/-! # The notification arms: frames

WS-SX SX11.2.  A signal makes the thread it wakes `.ready` (a bound receiver
taken off its endpoint's queue, so a waiter removed); a wait blocks its waiter
on the notification, not on an endpoint.  So neither moves a thread onto an
endpoint.  The proofs follow the records' own
(`KernelRecords/IpcNotification.lean`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

namespace EndpointQueueLabelsKept

/-- A notification stored over its slot. -/
theorem storeNotification {st st' : SystemState} {nid : SeLe4n.ObjId} {n' : Notification}
    (hInv : st.objects.invExt)
    (h : SeLe4n.Model.storeObject nid (.notification n') st = .ok ((), st')) :
    EndpointQueueLabelsKept st st' :=
  storeObject hInv h fun _ _ => trivial

/-- The first waiter's detach rewrites ring links alone. -/
theorem detachNtfnHead (st : SystemState) (head : SeLe4n.ThreadId) :
    EndpointQueueLabelsKept st (_root_.SeLe4n.Kernel.detachNtfnHead st head) :=
  of_linkRewrite (WaitRing.LinkRewrite.removeLinks _ _ _)

/-- The waiter's link-in rewrites ring links alone. -/
theorem linkNtfnWaiter (st : SystemState) (w : SeLe4n.ThreadId) (headCode : UInt64) :
    EndpointQueueLabelsKept st (_root_.SeLe4n.Kernel.linkNtfnWaiter st w headCode) :=
  of_linkRewrite (WaitRing.LinkRewrite.insertLinks _ _ _ _)

end EndpointQueueLabelsKept

/-- WS-WQ WQ3.3: a notification's first waiter has its pair held by the ring. -/
theorem ntfnHead_heldAt {st : SystemState} (hRings : waitRingsConsistent st)
    {nid : SeLe4n.ObjId} {ntfn : Notification} {w : SeLe4n.ThreadId}
    (hG : st.getNotification? nid = some ntfn) (hH : ntfn.waitHead = some w) :
    WaitRing.HeldAt st.objects w.word := by
  obtain ⟨q, hq⟩ := hRings.1 nid ntfn ((SystemState.getNotification?_eq_some_iff _ _ _).mp hG)
  simp only [Notification.waitHead, SeLe4n.ThreadId.ofLinkCode] at hH
  split at hH
  · cases hH
  · rename_i h0; cases hH; exact hRings.heldAt_head hq h0

/-- **The first waiter's detach, then the notification's store**: its successor
heads the queue, of the first waiter's label (its link was labelled before the
detach cleared it), which is the notification's. -/
theorem NtfnLabelsKept.detachStoreHeadPopped {st st1 : SystemState} {nid : SeLe4n.ObjId}
    {ntfn : Notification} {w : SeLe4n.ThreadId} (hInv : st.objects.invExt)
    (hRings : waitRingsConsistent st)
    (hG : st.getNotification? nid = some ntfn) (hH : ntfn.waitHead = some w)
    (hS : SeLe4n.Model.storeObject nid (.notification (ntfn.withHeadPopped (ntfnSuccessor? st w)))
      (_root_.SeLe4n.Kernel.detachNtfnHead st w) = .ok ((), st1)) :
    NtfnLabelsKept st st1 := fun ctx H => by
  obtain ⟨hB, hHd⟩ := notificationLabelsAgree_notification H hG
  have hHw := ntfnHead_heldAt hRings hG hH
  have HD := NtfnLabelsKept.detachNtfnHead st w hHw ctx H
  have ID := (detachNtfnHead_linksRewritten st w hInv).2.1
  have hF : WaitRing.Fits (SeLe4n.ThreadId.linkCode (ntfnSuccessor? st w)) := by
    unfold ntfnSuccessor?
    split
    · split
      · exact WaitRing.fits_zero
      · exact notificationLabelsAgree.fits_linkCode_ofLinkCode (WaitRing.waitNextCode_lt _)
    · exact WaitRing.fits_zero
  refine notificationLabelsAgree.storeObject ID hS HD
    (notificationLabelsAgree.ntfn_entry (fun u hu => hB u (by simpa using hu)) (fun u hu => ?_) hF)
  change SeLe4n.ThreadId.ofLinkCode (SeLe4n.ThreadId.linkCode (ntfnSuccessor? st w)) = some u at hu
  unfold ntfnSuccessor? at hu
  split at hu
  · rename_i tcb hL
    split at hu
    · simp [SeLe4n.ThreadId.linkCode, SeLe4n.ThreadId.ofLinkCode] at hu
    · change SeLe4n.ThreadId.ofLinkCode (SeLe4n.ThreadId.linkCode
        (SeLe4n.ThreadId.ofLinkCode tcb.waitNextCode)) = some u at hu
      rw [SeLe4n.ThreadId.ofLinkCode_linkCode _ (SeLe4n.ThreadId.ofLinkCode_ne_reserved _)] at hu
      change SeLe4n.ThreadId.ofLinkCode tcb.waitNextCode = some u at hu
      have hO := lookupTcb_some_objects _ _ _ hL
      have hu' : SeLe4n.ThreadId.ofLinkCode tcb.ringHeld.waitNextCode = some u := by
        rw [TCB.ringHeld_of_holds (hHw tcb hO)]; exact hu
      exact notificationLabelsAgree.gate_of_label (hHd w hH)
        (LinkIn.label (H _ _ hO).2.1.1 hu')
  · simp [SeLe4n.ThreadId.linkCode, SeLe4n.ThreadId.ofLinkCode] at hu

/-- A store of a notification whose queue is empty and whose binding is kept. -/
theorem NtfnLabelsKept.storeQueueEmptied {st st1 : SystemState} {nid : SeLe4n.ObjId}
    {ntfn n' : Notification} (hInv : st.objects.invExt) (hG : st.getNotification? nid = some ntfn)
    (hS : SeLe4n.Model.storeObject nid (.notification n') st = .ok ((), st1))
    (hB : n'.boundTCBCode = ntfn.boundTCBCode) (hHd : n'.waitHeadCode = 0) :
    NtfnLabelsKept st st1 := fun ctx H => by
  obtain ⟨hB0, -⟩ := notificationLabelsAgree_notification H hG
  exact notificationLabelsAgree.storeObject hInv hS H (notificationLabelsAgree.ntfn_entry
    (fun u hu => hB0 u (by simpa [Notification.boundTCB, hB] using hu))
    (fun u hu => by simp [Notification.waitHead, hHd] at hu) (hHd ▸ WaitRing.fits_zero))

namespace QueueLabelsFrame

theorem storeTcbSignalWoken {st st' : SystemState} {t : SeLe4n.ThreadId} {b : SeLe4n.Badge}
    (hInv : st.objects.invExt) (h : _root_.SeLe4n.Kernel.storeTcbSignalWoken st t b = .ok st') :
    QueueLabelsFrame st st' :=
  modifyTcb hInv h fun _ => TcbWaitsKept.of_noWait (by simp [TCB.signalWoken])

theorem storeTcbSignalBoundWoken {st st' : SystemState} {t : SeLe4n.ThreadId} {b : SeLe4n.Badge}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.storeTcbSignalBoundWoken st t b = .ok st') :
    QueueLabelsFrame st st' :=
  modifyTcb hInv h fun _ => TcbWaitsKept.of_noWait (by simp [TCB.signalBoundWoken])

theorem notificationSignalOnCore {nid : SeLe4n.ObjId} {badge : SeLe4n.Badge} {c : CoreId}
    {st : SystemState} (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hRQ : st.runQueueRefined) :
    QueueLabelsFrame st (_root_.SeLe4n.Kernel.notificationSignalOnCore nid badge c st).1 := by
  unfold _root_.SeLe4n.Kernel.notificationSignalOnCore
  split
  · rename_i ntfn hG
    split
    · rename_i w hH
      dsimp only
      have F0 := RecordsCoreFrame.detachNtfnHead st w hInv
      have hG0 : (_root_.SeLe4n.Kernel.detachNtfnHead st w).getNotification? nid = some ntfn :=
        (detachNtfnHead_getNotification? st w nid).trans hG
      cases hS : SeLe4n.Model.storeObject nid _ (_root_.SeLe4n.Kernel.detachNtfnHead st w) with
      | error _ => exact refl hInv
      | ok p =>
        obtain ⟨⟨⟩, st1⟩ := p
        have F1 := RecordsCoreFrame.storeNotificationAt F0.invExt hG0 hS
        dsimp only
        split
        · exact refl hInv
        · rename_i st2 hT
          have S2 := storeTcbSignalWoken F1.invExt hT
          obtain ⟨x, -, hx⟩ := modifyTcb_getTcb?_self F1.invExt hT
          have hR2 := ((((detachNtfnHead_runQueueStage hRings hG hH).trans
            (storeObject_notificationOver_runQueueStage hG0 hS)).trans
            (storeTcbSignalWoken_runQueueStage hT)).1.links hInv hRQ).2
          have F4 := RecordsFrame.wakeThread _ w c S2.invExt hR2 (fun y hy => by
            rw [hx] at hy; cases hy; simp [TCB.signalWoken])
          exact (of_coreFrame (F0.trans F1) (NtfnLabelsKept.detachStoreHeadPopped hInv hRings hG hH hS)
            ((EndpointQueueLabelsKept.detachNtfnHead st w).trans
              (EndpointQueueLabelsKept.storeNotification F0.invExt hS)).linked).trans
            (S2.trans (of_frame F4))
    · dsimp only
      cases hS : SeLe4n.Model.storeObject nid _ st with
      | error _ => exact refl hInv
      | ok p =>
        obtain ⟨⟨⟩, st1⟩ := p
        exact of_coreFrame (RecordsCoreFrame.storeNotificationAt hInv hG hS)
          (NtfnLabelsKept.storeQueueEmptied hInv hG hS rfl rfl)
          (EndpointQueueLabelsKept.storeNotification hInv hS).linked
  · split <;> exact refl hInv

theorem notificationSignalBoundOnCore {nid : SeLe4n.ObjId} {badge : SeLe4n.Badge} {c : CoreId}
    {st : SystemState} (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hRQ : st.runQueueRefined) :
    QueueLabelsFrame st (_root_.SeLe4n.Kernel.notificationSignalBoundOnCore nid badge c st).1 := by
  unfold _root_.SeLe4n.Kernel.notificationSignalBoundOnCore
  split
  · rename_i t epId hB
    split
    · exact refl hInv
    · rename_i st1 hRm
      have hW := boundDeliveryTarget?_ringWait hB
      have hHt : WaitRing.HeldAt st.objects t.word := fun x hx =>
        ⟨by rw [hW x hx]; rfl, hRings.unqueued hx (hW x hx)⟩
      have F1 := QueueLabelsFrame.endpointQueueRemoveStep hInv hRings hHt hRm
      split
      · exact refl hInv
      · rename_i st2 hC
        have S2 := storeTcbSignalBoundWoken F1.invExt hC
        obtain ⟨x, -, hx⟩ := modifyTcb_getTcb?_self F1.invExt hC
        have hR2 := (((endpointQueueRemoveStep_runQueueStage hRm hRings hW).trans
          (storeTcbSignalBoundWoken_runQueueStage hC)).1.links hInv hRQ).2
        have F3 := RecordsFrame.wakeThread st2 t c S2.invExt hR2 (fun y hy => by
          rw [hx] at hy; cases hy; simp [TCB.signalBoundWoken])
        exact F1.trans (S2.trans (of_frame F3))
  · exact notificationSignalOnCore hInv hRings hRQ

theorem notificationSignalDeclassifiedOnCore {ctx : GenericLabelingContext}
    {declPolicy : DeclassificationPolicy} {nid : SeLe4n.ObjId} {badge : SeLe4n.Badge} {c : CoreId}
    {st : SystemState} (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hRQ : st.runQueueRefined) :
    QueueLabelsFrame st (_root_.SeLe4n.Kernel.notificationSignalDeclassifiedOnCore ctx declPolicy
      nid badge c st).1 := by
  unfold _root_.SeLe4n.Kernel.notificationSignalDeclassifiedOnCore
  have S := notificationSignalBoundOnCore (badge := badge) (c := c) hInv hRings hRQ (nid := nid)
  generalize _root_.SeLe4n.Kernel.notificationSignalBoundOnCore nid badge c st = r at S
  obtain ⟨st1, res⟩ := r
  cases res <;> dsimp only at S ⊢ <;> repeat' split
  all_goals first
    | exact refl hInv
    | (rename_i hRec
       have hEq := recordDeclassifiedHops_frame _ _ _ _ _ hRec
       exact S.trans (of_frame (RecordsFrame.of_objects_eq S.invExt (by rw [hEq]) (by rw [hEq])
         (by rw [hEq]))))

end QueueLabelsFrame

namespace QueueLabelsNtfnGrowFrame

open notificationLabelsAgree in
/-- **The wait** blocks its waiter on the notification, not on an endpoint, and
adds at most the waiter to the notification's queue: the waiter heads it or
follows the old tail, which carries the notification's label. -/
theorem notificationWaitOnCore {nid : SeLe4n.ObjId} {waiter : SeLe4n.ThreadId} {c : CoreId}
    {st : SystemState} (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hNB : ∀ x, st.objects[waiter.toObjId]? = some (.tcb x) → x.ipcState.ringWait? = none)
    (hU : ∀ x, st.objects[waiter.toObjId]? = some (.tcb x) →
      Concurrency.numCores ≤ x.runCoreCode) :
    QueueLabelsNtfnGrowFrame waiter nid st
      (_root_.SeLe4n.Kernel.notificationWaitOnCore nid waiter c st).1 := by
  unfold _root_.SeLe4n.Kernel.notificationWaitOnCore
  split
  · rename_i ntfn hG
    split
    · dsimp only
      split
      · exact refl hInv
      · rename_i st1 hS
        have F1 := RecordsCoreFrame.storeNotificationAt hInv hG hS
        split
        · exact refl hInv
        · rename_i st2 hT
          exact ((QueueLabelsFrame.of_coreFrame F1
            (NtfnLabelsKept.storeQueueEmptied hInv hG hS rfl rfl)
            (EndpointQueueLabelsKept.storeNotification hInv hS).linked).trans
            (QueueLabelsFrame.storeTcbIpcState F1.invExt hT)).ntfnGrowAt _ _
    · split
      · exact refl hInv
      · rename_i tcb hL
        split
        · exact refl hInv
        · try dsimp only
          split
          · exact refl hInv
          · rename_i st1 hS
            have F1 := RecordsCoreFrame.storeNotificationAt hInv hG hS
            split
            · exact refl hInv
            · rename_i st2 hT
              unfold storeTcbIpcStateAndMessage_fromTcb at hT
              revert hT
              cases hSt : SeLe4n.Model.storeObject waiter.toObjId _ st1 with
              | error _ => intro h; cases h
              | ok p =>
                obtain ⟨⟨⟩, s⟩ := p
                intro h
                have he := Except.ok.inj h
                subst he
                have hO := lookupTcb_some_objects _ _ _ hL
                have hO1 : st1.objects[waiter.toObjId]? = some (.tcb tcb) := by
                  have := (SeLe4n.Model.storeObject_objects_ne st st1 nid waiter.toObjId _
                    (fun e => by rw [e, (SystemState.getNotification?_eq_some_iff _ _ _).mp hG] at hO
                                 cases hO) hInv hS)
                  rw [this]; exact hO
                have I2 := storeObject_preserves_objects_invExt _ _ _ _ F1.invExt hSt
                have F3 := RecordsCoreFrame.linkNtfnWaiter s waiter ntfn.waitHeadCode I2
                have hXs := SeLe4n.Model.storeObject_objects_eq _ _ _ _ F1.invExt hSt
                have hU3 : ∀ x, (_root_.SeLe4n.Kernel.linkNtfnWaiter s waiter ntfn.waitHeadCode).getTcb?
                    waiter = some x → Concurrency.numCores ≤ x.runCoreCode := fun x hx => by
                  obtain ⟨t, ht, he⟩ := (linkNtfnWaiter_linksRewritten s waiter ntfn.waitHeadCode
                    I2).field_bwd TCB.runCoreCode (fun _ _ _ _ _ => rfl)
                    ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx)
                  rw [hXs] at ht; cases ht; rw [he]; exact hU tcb hO
                have F4 := RecordsFrame.removeRunnableOnCoreUnqueued _ waiter c F3.invExt hU3
                refine ⟨?_, fun ctx hGate H => ?_, fun ctx _ _ => ((EndpointQueueLabelsKept.storeNotification
                  hInv hS).trans ((EndpointQueueLabelsKept.storeObject_tcb F1.invExt hSt).trans ((EndpointQueueLabelsKept.linkNtfnWaiter _ _
                  _).trans (.of_frame F4)))) ctx, F4.invExt,
                  F1.bindingsSub.trans ((SystemState.asidBindingsSub.of_pools_eq
                    (SeLe4n.Model.storeObject_asidPools hSt)
                    (SeLe4n.Model.storeObject_asidPoolView hSt F1.invExt
                      (SystemState.asidPoolAt?_of_kind hO1))).trans
                    (F3.bindingsSub.trans F4.bindingsSub))⟩
                · exact ((EndpointWaitersShrink.of_coreFrame F1).trans
                    (EndpointWaitersShrink.storeObject_tcb F1.invExt hO1 hSt
                      (TcbWaitsKept.of_noWait (by simp)))).trans
                    ((EndpointWaitersShrink.of_coreFrame F3).trans (EndpointWaitersShrink.of_frame F4))
                · obtain ⟨hB, hHd⟩ := notificationLabelsAgree_notification H hG
                  have hv : waiter.word ≠ 0 := fun e =>
                    lookupTcb_some_link_ne hL (by cases waiter; simp_all)
                  have hwF := notificationLabelsAgree.fits_of_lookupTcb H hL
                  have hhF := H.fits_ntfnHead ((SystemState.getNotification?_eq_some_iff _ _ _).mp hG)
                  have H1 : notificationLabelsAgree ctx st1 := notificationLabelsAgree.storeObject hInv hS H
                    (notificationLabelsAgree.ntfn_entry
                    (fun u hu => hB u (by simpa using hu))
                    (fun u hu => by
                      simp only [Notification.withWaitHead_waitHead, WaitRing.headAfterInsert] at hu
                      split at hu
                      · simp only [SeLe4n.ThreadId.ofLinkCode, hv, ite_false, Option.some.injEq] at hu
                        subst hu; exact hGate
                      · exact hHd u hu)
                    (WaitRing.headAfterInsert_fits _ hhF hwF))
                  -- WS-WQ WQ3.3: the waiter waited on no ring and runs, so its pair is
                  -- clear (`waitRingsConsistent`), and stays clear as the ring holds it.
                  have hP0 := hRings.2.2.1 waiter tcb hO (hNB tcb hO) (hU tcb hO)
                  have hTL : WaitRing.TcbLinksIn (threadWordLabel ctx) waiter.toObjId.word tcb :=
                    ⟨.inl hP0.2, .inl hP0.1, (H1 _ _ hO1).2.1.2.2.1, (H1 _ _ hO1).2.1.2.2.2⟩
                  have H2 : notificationLabelsAgree ctx s := notificationLabelsAgree.storeObject F1.invExt hSt H1
                    ⟨fun n hn => by
                      simp only [TCB.ipcState_setIpcState, ThreadIpcState.blockedOnNotification.injEq] at hn
                      subst hn; exact hGate,
                     WaitRing.TcbLinksIn.ringHeld (x := TCB.setIpcState { tcb with pendingMessage := _ } _)
                       hTL, (H1 _ _ hO1).2.2⟩
                  have hNe : nid ≠ waiter.toObjId := fun e => by
                    rw [← e, (SystemState.getNotification?_eq_some_iff _ _ _).mp hG] at hO; cases hO
                  have lift : ∀ k, WaitRing.HeldAt st.objects k → WaitRing.HeldAt s.objects k :=
                    fun k h => by
                      have h1 := WaitRing.HeldAt.storeObject_nonTcb (fun _ e => by cases e) hInv hS h
                      intro x hx
                      by_cases hk : WaitRing.keyOf k = waiter.toObjId
                      · rw [hk, hXs] at hx; cases hx
                        exact ⟨by simp [ThreadIpcState.ringWait?], hU tcb hO⟩
                      · rw [SeLe4n.Model.storeObject_objects_ne _ _ _ _ _ hk F1.invExt hSt] at hx
                        exact h1 x hx
                  have hA1 := ringFieldsAgree_of_storeObject_nonTcb
                    (by rw [(SystemState.getNotification?_eq_some_iff _ _ _).mp hG]; intro _ e; cases e)
                    (fun _ e => by cases e) hInv hS
                  have hA2 : WaitRing.RingFieldsAgree st1.objects s.objects :=
                    ringFieldsAgree_of_tcbFwdBack
                      (fun k t ht => by
                        by_cases hk : k = waiter.toObjId
                        · subst hk; rw [hO1] at ht; cases ht
                          refine ⟨_, hXs, rfl, rfl, rfl, fun hr => ?_⟩
                          have := hNB tcb hO
                          revert hr this
                          cases tcb.ipcState <;> simp [WaitRing.OnRing, ThreadIpcState.ringWait?]
                        · exact ⟨t, by rw [SeLe4n.Model.storeObject_objects_ne _ _ _ _ _ hk
                            F1.invExt hSt]; exact ht, WaitRing.RingFieldsKept.refl t⟩)
                      (fun k t' ht' => by
                        by_cases hk : k = waiter.toObjId
                        · subst hk; exact ⟨tcb, hO1⟩
                        · rw [SeLe4n.Model.storeObject_objects_ne _ _ _ _ _ hk F1.invExt hSt] at ht'
                          exact ⟨t', ht'⟩)
                  obtain ⟨q, hq⟩ := hRings.1 nid ntfn ((SystemState.getNotification?_eq_some_iff _ _ _).mp hG)
                  have H3 := notificationLabelsAgree.linkNtfnWaiter (st := s) (w := waiter)
                    (headCode := ntfn.waitHeadCode) H2 (fun h0 => by
                      have hw : ntfn.waitHead = some ⟨ntfn.waitHeadCode⟩ := by
                        simp [Notification.waitHead, SeLe4n.ThreadId.ofLinkCode, h0]
                      exact notificationLabelsAgree.label_of_gates hGate (hHd _ hw))
                    (fun h0 => lift _ (hRings.heldAt_head hq h0))
                    (fun h0 hb => by
                      rw [hA2.insertPoint, hA1.insertPoint] at hb ⊢
                      exact lift _ (hRings.heldAt_insertPoint hq h0 _ hb))
                  exact NtfnLabelsKept.of_frame F4 ctx (H3 hwF hhF)
  · split <;> exact refl hInv

end QueueLabelsNtfnGrowFrame

namespace QueueLabelsGatedFrame

/-- **The checked wait**: its gate admits the waiter under the labelling it checks. -/
theorem notificationWaitCrossCoreDispatchChecked {ctx : LabelingContext} {nid : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} {c : CoreId} {st : SystemState} (hInv : st.objects.invExt)
    (hRings : waitRingsConsistent st)
    (hNB : ∀ x, st.objects[waiter.toObjId]? = some (.tcb x) → x.ipcState.ringWait? = none)
    (hU : ∀ x, st.objects[waiter.toObjId]? = some (.tcb x) →
      Concurrency.numCores ≤ x.runCoreCode) :
    QueueLabelsGatedFrame ctx st (_root_.SeLe4n.Kernel.notificationWaitCrossCoreDispatchChecked ctx nid
      waiter c st).1 := by
  unfold _root_.SeLe4n.Kernel.notificationWaitCrossCoreDispatchChecked
  split
  · rename_i hGate
    split
    · exact refl hInv
    · exact (QueueLabelsNtfnGrowFrame.notificationWaitOnCore hInv hRings hNB hU).gated (by simpa using hGate)
  · exact refl hInv

end QueueLabelsGatedFrame


end SeLe4n.Kernel
