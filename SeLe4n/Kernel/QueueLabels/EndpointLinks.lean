-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.QueueLabels.NotificationLinks

/-! # The endpoint rings' writes and their labels

WS-SX SX24 (D46, D47), WS-WQ WQ2.1.  An endpoint's first waiter carries the
endpoint's label (`endpointQueueLabelsAgree`), and every thread's ring links
name threads of its own label (`notificationLabelsAgree`'s thread share,
`WaitRing.TcbLinksIn`).  The ring's writes keep both: a pop or a removal makes
the first waiter's successor, of the first waiter's label by its link, the
first waiter (`EndpointHeadLabelsKept`); a block links a thread of the
endpoint's label (`EndpointHeadLabelsGrowAt`, `EndpointNtfnLabelsGrowAt`) in
after the first waiter or ahead of it.  Each proof reads labels only, never the
ring's shape.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

namespace endpointQueueLabelsAgree

variable {ctx : LabelingContext}

/-- **One slot rewritten**, the others kept. -/
theorem of_slot {st st' : SystemState} {k : SeLe4n.ObjId} (H : endpointQueueLabelsAgree ctx st)
    (hNe : ∀ j, j ≠ k → st'.objects[j]? = st.objects[j]?)
    (hSelf : ∀ o', st'.objects[k]? = some o' → endpointQueueEntryLabelsAgree ctx k o') :
    endpointQueueLabelsAgree ctx st' := fun oid obj' hO => by
  by_cases hk : oid = k
  · subst hk; exact hSelf obj' hO
  · rw [hNe _ hk] at hO; exact H oid obj' hO

/-- A raw insert. -/
theorem insert {st : SystemState} {k : SeLe4n.ObjId} {o : KernelObject} (hInv : st.objects.invExt)
    (H : endpointQueueLabelsAgree ctx st) (hSelf : endpointQueueEntryLabelsAgree ctx k o) :
    endpointQueueLabelsAgree ctx { st with objects := st.objects.insert k o } :=
  of_slot H (fun j hj => by
      show (st.objects.insert k o)[j]? = _
      exact ObjectStore.getElem?_insert_ne _ _ hj hInv)
    fun o' hO => by
      have : (st.objects.insert k o)[k]? = some o := by
        exact ObjectStore.getElem?_insert_self _ _ _ hInv
      rw [show ({ st with objects := st.objects.insert k o } : SystemState).objects[k]? = _ from this] at hO
      cases hO; exact hSelf

/-- A store. -/
theorem storeObject {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (h : SeLe4n.Model.storeObject k o st = .ok ((), st'))
    (H : endpointQueueLabelsAgree ctx st) (hSelf : endpointQueueEntryLabelsAgree ctx k o) :
    endpointQueueLabelsAgree ctx st' :=
  of_slot H (fun j hj => storeObject_objects_ne st st' k j o hj hInv h) fun o' hO => by
    rw [storeObject_objects_eq st st' k o hInv h] at hO
    cases hO; exact hSelf

/-- **The unchecked TCB write.** -/
theorem updateTcb {st : SystemState} {t : SeLe4n.ThreadId} {f : TCB → TCB}
    (hInv : st.objects.invExt) (H : endpointQueueLabelsAgree ctx st)
    (hSelf : ∀ x, st.objects[t.toObjId]? = some (.tcb x) →
      endpointQueueEntryLabelsAgree ctx t.toObjId (.tcb (f x))) :
    endpointQueueLabelsAgree ctx (st.updateTcb t f) := by
  cases hT : st.getTcb? t with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact H
  | some x =>
    rw [SystemState.updateTcb_eq_of_some hT]
    exact insert hInv H (hSelf x ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT))

/-- **An endpoint's share, its first waiter labelled.** -/
theorem endpoint_entry {e : SeLe4n.ObjId} {ep : Endpoint}
    (h : ∀ t, ep.waitHead = some t → ctx.threadLabelOf t = ctx.endpointLabelOf e) :
    endpointQueueEntryLabelsAgree ctx e (.endpoint ep) := h

/-- What the agreement says of one side's first-waiter word: the thread it names
carries the endpoint's label. -/
theorem headCode {st : SystemState} (H : endpointQueueLabelsAgree ctx st) {e : SeLe4n.ObjId}
    {ep : Endpoint} (hO : st.objects[e]? = some (.endpoint ep)) (isReceiveQ : Bool) :
    ∀ u, SeLe4n.ThreadId.ofLinkCode (ep.headCodeOf isReceiveQ) = some u →
      ctx.threadLabelOf u = ctx.endpointLabelOf e := fun u hu => by
  unfold Endpoint.headCodeOf at hu
  split at hu
  · exact H _ _ hO u hu
  · simp [SeLe4n.ThreadId.ofLinkCode] at hu

end endpointQueueLabelsAgree

/-- WS-WQ: **the first waiter after a removal is labelled**: `removeHead` names
the removed thread's successor when the removed thread was the first waiter (of
its label by its link, `TcbLinksIn`) and otherwise the old first waiter. -/
theorem removeHead_label {ctx : LabelingContext} {st : SystemState}
    (H : notificationLabelsAgree ctx st) {h : UInt64} {t : SeLe4n.ThreadId} {l : SecurityLabel}
    (hh : ∀ u, SeLe4n.ThreadId.ofLinkCode h = some u → ctx.threadLabelOf u = l)
    (hHh : h ≠ 0 → WaitRing.HeldAt st.objects h) {u : SeLe4n.ThreadId}
    (hu : SeLe4n.ThreadId.ofLinkCode (WaitRing.removeHead st.objects h t.word) = some u) :
    ctx.threadLabelOf u = l := by
  unfold WaitRing.removeHead at hu
  by_cases h0 : h = 0
  · simp [h0, SeLe4n.ThreadId.ofLinkCode] at hu
  · by_cases ht : t.word = h
    · have h0' : ¬ t.word = 0 := ht ▸ h0
      have htl : ctx.threadLabelOf t = l :=
        hh t (by rw [← ht]; simp [SeLe4n.ThreadId.ofLinkCode, h0'])
      rw [← ht] at hu
      by_cases hn : WaitRing.tcbWordAt st.objects TCB.waitNextCode t.word = t.word
      · simp [hn, SeLe4n.ThreadId.ofLinkCode] at hu
      · simp only [h0', hn, ↓reduceIte] at hu
        unfold WaitRing.tcbWordAt at hu
        split at hu
        · rename_i x hT
          obtain ⟨-, hL, -⟩ := H _ _ hT
          have hHt : WaitRing.HeldAt st.objects t.word := ht ▸ hHh h0
          rw [TCB.ringHeld_of_holds (hHt x hT)] at hL
          exact (LinkIn.label hL.1 hu).trans htl
        · simp [SeLe4n.ThreadId.ofLinkCode] at hu
    · simp only [h0, ht, ↓reduceIte] at hu
      exact hh u hu

/-! ### The ring writes -/

namespace NtfnLabelsKept

/-- An endpoint stored over its slot: no notification share reads it. -/
theorem storeEndpoint {st st' : SystemState} {e : SeLe4n.ObjId} {ep : Endpoint}
    (hInv : st.objects.invExt)
    (h : SeLe4n.Model.storeObject e (.endpoint ep) st = .ok ((), st'))
    (hF : ∀ ctx, notificationLabelsAgree ctx st → WaitRing.Fits ep.waitHeadCode) :
    NtfnLabelsKept st st' :=
  fun ctx H => notificationLabelsAgree.storeObject hInv h H (hF ctx H)

/-- **The pop**: the endpoint's word, then the first waiter's detach. -/
theorem endpointQueuePopHead {eid : SeLe4n.ObjId} {isRecv : Bool} {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB} (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hStep : _root_.SeLe4n.Kernel.endpointQueuePopHead eid isRecv st = .ok (tid, tcb, st')) :
    NtfnLabelsKept st st' := by
  unfold _root_.SeLe4n.Kernel.endpointQueuePopHead SystemState.getObject? at hStep
  split at hStep <;> try (cases hStep; done)
  rename_i ep hE
  split at hStep <;> try (cases hStep; done)
  rename_i t hH
  split at hStep <;> try (cases hStep; done)
  try dsimp only at hStep
  split at hStep
  · cases hStep
  · rename_i st1 hS
    cases hStep
    obtain ⟨hw, h0, -⟩ := Endpoint.headOf_some hH
    obtain ⟨q, hq⟩ := hRings.2.2.2.1 eid ep hE
    exact (storeEndpoint hInv hS fun _ H => WaitRing.removeHead_fits _ _
      (hw ▸ H.fits_epHead hE)).trans (detachNtfnHead st1 _
        (WaitRing.HeldAt.storeObject_nonTcb (fun _ e => by cases e) hInv hS
          (by rw [← hw]; exact hRings.heldAt_head hq (hw ▸ h0))))

/-- **The removal**: the endpoint's word, then the rings closed over the
removed thread. -/
theorem endpointQueueRemove {eid : SeLe4n.ObjId} {isRecv : Bool} {tid : SeLe4n.ThreadId}
    {st st' : SystemState} (hInv : st.objects.invExt) (hH : WaitRing.HeldAt st.objects tid.word)
    (hStep : _root_.SeLe4n.Kernel.endpointQueueRemove eid isRecv tid st = .ok st') :
    NtfnLabelsKept st st' := by
  unfold _root_.SeLe4n.Kernel.endpointQueueRemove SystemState.getObject? at hStep
  split at hStep <;> try (cases hStep; done)
  rename_i ep hE
  split at hStep <;> try (cases hStep; done)
  try dsimp only at hStep
  split at hStep
  · cases hStep
  try dsimp only at hStep
  split at hStep
  · cases hStep
  · rename_i st1 hS
    cases hStep
    exact (storeEndpoint hInv hS fun _ H => WaitRing.removeHead_fits _ _
      (by unfold Endpoint.headCodeOf; split
          · exact H.fits_epHead hE
          · exact WaitRing.fits_zero)).trans fun _ H =>
      notificationLabelsAgree.of_linkRewrite H (WaitRing.LinkRewrite.removeLinks _ _ _)
        (H.linksLabelled.removeLinks _ _
          (WaitRing.HeldAt.storeObject_nonTcb (fun _ e => by cases e) hInv hS hH))

end NtfnLabelsKept

namespace EndpointHeadLabelsKept

open endpointQueueLabelsAgree

/-- **The pop keeps the first-waiter labels**: the popped thread's successor,
of its label and so the endpoint's, heads the ring. -/
theorem endpointQueuePopHead {eid : SeLe4n.ObjId} {isRecv : Bool} {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB} (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hStep : _root_.SeLe4n.Kernel.endpointQueuePopHead eid isRecv st = .ok (tid, tcb, st')) :
    EndpointHeadLabelsKept st st' := fun ctx HN HQ => by
  unfold _root_.SeLe4n.Kernel.endpointQueuePopHead SystemState.getObject? at hStep
  split at hStep <;> try (cases hStep; done)
  rename_i ep hE
  split at hStep <;> try (cases hStep; done)
  rename_i t hH
  split at hStep <;> try (cases hStep; done)
  rename_i x hL
  try dsimp only at hStep
  split at hStep
  · cases hStep
  · rename_i st1 hS
    simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
    obtain ⟨rfl, rfl, rfl⟩ := hStep
    obtain ⟨hw, -, hr⟩ := Endpoint.headOf_some hH
    have hh : ∀ u, SeLe4n.ThreadId.ofLinkCode t.word = some u →
        ctx.threadLabelOf u = ctx.endpointLabelOf eid := fun u hu => by
      rw [← hw] at hu
      exact HQ _ _ hE u hu
    refine EndpointQueueLabelsKept.of_linkRewrite (WaitRing.LinkRewrite.removeLinks _ _ _) ctx
      (endpointQueueLabelsAgree.storeObject hInv hS HQ (endpoint_entry fun u hu => ?_))
    obtain ⟨q, hq⟩ := hRings.2.2.2.1 eid ep hE
    exact removeHead_label HN hh (fun h0 => by rw [← hw] at h0 ⊢; exact hRings.heldAt_head hq h0) hu

/-- **The removal keeps the first-waiter labels**: the ring's first waiter
afterwards is the removed thread's successor when it was the first waiter, and
the old first waiter otherwise. -/
theorem endpointQueueRemove {eid : SeLe4n.ObjId} {isRecv : Bool} {tid : SeLe4n.ThreadId}
    {st st' : SystemState} (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hStep : _root_.SeLe4n.Kernel.endpointQueueRemove eid isRecv tid st = .ok st') :
    EndpointHeadLabelsKept st st' := fun ctx HN HQ => by
  unfold _root_.SeLe4n.Kernel.endpointQueueRemove SystemState.getObject? at hStep
  split at hStep <;> try (cases hStep; done)
  rename_i ep hE
  split at hStep <;> try (cases hStep; done)
  rename_i x hL
  try dsimp only at hStep
  split at hStep
  · cases hStep
  try dsimp only at hStep
  split at hStep
  · cases hStep
  · rename_i st1 hS
    cases hStep
    refine EndpointQueueLabelsKept.of_linkRewrite (WaitRing.LinkRewrite.removeLinks _ _ _) ctx
      (endpointQueueLabelsAgree.storeObject hInv hS HQ (endpoint_entry fun u hu => ?_))
    obtain ⟨q, hq⟩ := hRings.2.2.2.1 eid ep hE
    refine removeHead_label HN (headCode HQ hE isRecv) (fun h0 => ?_) hu
    unfold Endpoint.headCodeOf at h0 ⊢
    split
    · exact hRings.heldAt_head hq (by rename_i hc; simpa only [hc, ↓reduceIte] using h0)
    · rename_i hc; simp only [hc] at h0; exact absurd rfl h0

end EndpointHeadLabelsKept

namespace NtfnLabelsKept

end NtfnLabelsKept

/-- **The block keeps both label facts under a labelling that gives the blocked
thread the endpoint's label**: the new first waiter is the blocked thread or the
old one, and the walk links it beside threads of the old first waiter's label
(`notificationLabelsAgree.linkNtfnWaiter`). -/
theorem endpointQueueEnqueue_labels {eid : SeLe4n.ObjId} {isRecv : Bool} {tid : SeLe4n.ThreadId}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.endpointQueueEnqueue eid isRecv tid st = .ok st')
    (hRings : waitRingsConsistent st)
    {ctx : LabelingContext} (hW : ctx.threadLabelOf tid = ctx.endpointLabelOf eid)
    (HN : notificationLabelsAgree ctx st) (HQ : endpointQueueLabelsAgree ctx st) :
    notificationLabelsAgree ctx st' ∧ endpointQueueLabelsAgree ctx st' ∧
      ∀ x, st'.objects[tid.toObjId]? = some (.tcb x) →
        WaitRing.TcbLinksIn (threadWordLabel ctx) tid.toObjId.word x := by
  unfold _root_.SeLe4n.Kernel.endpointQueueEnqueue SystemState.getObject? at h
  split at h <;> try (cases h; done)
  rename_i ep hE
  split at h <;> try (cases h; done)
  rename_i tcb hL
  try dsimp only at h
  split at h
  · cases h
  try dsimp only at h
  split at h
  · cases h
  try dsimp only at h
  split at h
  · cases h
  · rename_i st1 hS
    cases h
    have hh : ∀ u, SeLe4n.ThreadId.ofLinkCode ep.waitHeadCode = some u →
        ctx.threadLabelOf u = ctx.endpointLabelOf eid := HQ _ _ hE
    have hwF := notificationLabelsAgree.fits_of_lookupTcb HN hL
    have hhF := HN.fits_epHead hE
    obtain ⟨q, hq⟩ := hRings.2.2.2.1 eid ep hE
    have hA := ringFieldsAgree_of_storeObject_nonTcb (by rw [hE]; intro _ e; cases e)
      (fun _ e => by cases e) hInv hS
    have HN1 := notificationLabelsAgree.storeObject hInv hS HN
      (WaitRing.headAfterInsert_fits _ hhF hwF)
    have hhl : ep.waitHeadCode ≠ 0 → threadWordLabel ctx ep.waitHeadCode = ctx.threadLabelOf tid :=
      fun h0 => (hh ⟨ep.waitHeadCode⟩ (by simp [SeLe4n.ThreadId.ofLinkCode, h0])).trans hW.symm
    have hhH : ep.waitHeadCode ≠ 0 → WaitRing.HeldAt st1.objects ep.waitHeadCode := fun h0 =>
      WaitRing.HeldAt.storeObject_nonTcb (fun _ e => by cases e) hInv hS (hRings.heldAt_head hq h0)
    have hbH : ep.waitHeadCode ≠ 0 → WaitRing.insertPoint st1.objects ep.waitHeadCode tid.word ≠ 0 →
        WaitRing.HeldAt st1.objects (WaitRing.insertPoint st1.objects ep.waitHeadCode tid.word) :=
      fun h0 hb => by
        rw [hA.insertPoint] at hb ⊢
        exact WaitRing.HeldAt.storeObject_nonTcb (fun _ e => by cases e) hInv hS
          (hRings.heldAt_insertPoint hq h0 _ hb)
    have hw0 : tid.word ≠ 0 := fun e => lookupTcb_some_link_ne hL (by cases tid; cases e; rfl)
    refine ⟨notificationLabelsAgree.linkNtfnWaiter HN1 hhl hhH hbH hwF hhF, ?_,
      notificationLabelsAgree.linkNtfnWaiter_own HN1 hw0 hhl hhH hbH hwF hhF⟩
    refine EndpointQueueLabelsKept.of_linkRewrite (WaitRing.LinkRewrite.insertLinks _ _ _ _) ctx
      (endpointQueueLabelsAgree.storeObject hInv hS HQ fun u hu => ?_)
    change SeLe4n.ThreadId.ofLinkCode (WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word)
      = some u at hu
    unfold WaitRing.headAfterInsert at hu
    split at hu
    · have hl := lookupTcb_some_link_ne (by assumption)
      simp only [SeLe4n.ThreadId.ofLinkCode] at hu
      split at hu
      · cases hu
      · cases hu; exact hW
    · exact hh u hu

/-! ### The ring writes as queue-label frames -/

/-- **The pop**: no new waiter, the notification queues kept, the first-waiter
labels kept. -/
theorem QueueLabelsFrame.endpointQueuePopHead {eid : SeLe4n.ObjId} {isRecv : Bool}
    {st st' : SystemState} {tid : SeLe4n.ThreadId} {tcb : TCB} (hInv : st.objects.invExt)
    (hRings : waitRingsConsistent st)
    (hStep : _root_.SeLe4n.Kernel.endpointQueuePopHead eid isRecv st = .ok (tid, tcb, st')) :
    QueueLabelsFrame st st' :=
  .of_coreFrame (RecordsCoreFrame.of_endpointRingWrite (endpointQueuePopHead_ringWrite hStep) hInv)
    (NtfnLabelsKept.endpointQueuePopHead hInv hRings hStep)
    (EndpointHeadLabelsKept.endpointQueuePopHead hInv hRings hStep)

/-- **The removal**, likewise. -/
theorem QueueLabelsFrame.endpointQueueRemove {eid : SeLe4n.ObjId} {isRecv : Bool}
    {tid : SeLe4n.ThreadId} {st st' : SystemState} (hInv : st.objects.invExt)
    (hRings : waitRingsConsistent st) (hH : WaitRing.HeldAt st.objects tid.word)
    (hStep : _root_.SeLe4n.Kernel.endpointQueueRemove eid isRecv tid st = .ok st') :
    QueueLabelsFrame st st' :=
  .of_coreFrame (RecordsCoreFrame.of_endpointRingWrite (endpointQueueRemove_ringWrite hStep) hInv)
    (NtfnLabelsKept.endpointQueueRemove hInv hH hStep)
    (EndpointHeadLabelsKept.endpointQueueRemove hInv hRings hStep)

/-- The removal as a kernel step. -/
theorem QueueLabelsFrame.endpointQueueRemoveStep {eid : SeLe4n.ObjId} {isRecv : Bool}
    {tid : SeLe4n.ThreadId} {st st' : SystemState} (hInv : st.objects.invExt)
    (hRings : waitRingsConsistent st) (hH : WaitRing.HeldAt st.objects tid.word)
    (hStep : _root_.SeLe4n.Kernel.endpointQueueRemoveStep eid isRecv tid st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  unfold _root_.SeLe4n.Kernel.endpointQueueRemoveStep at hStep
  cases hR : _root_.SeLe4n.Kernel.endpointQueueRemove eid isRecv tid st with
  | error e => rw [hR] at hStep; cases hStep
  | ok s => rw [hR] at hStep; cases hStep; exact endpointQueueRemove hInv hRings hH hR

/-- **The block**: a growth at the blocked thread and its endpoint. -/
theorem QueueLabelsGrowFrame.endpointQueueEnqueue {eid : SeLe4n.ObjId} {isRecv : Bool}
    {tid : SeLe4n.ThreadId} {st st' : SystemState} (hInv : st.objects.invExt)
    (hRings : waitRingsConsistent st)
    (h : _root_.SeLe4n.Kernel.endpointQueueEnqueue eid isRecv tid st = .ok st') :
    QueueLabelsGrowFrame tid eid st st' :=
  have F := RecordsCoreFrame.of_endpointRingWrite (endpointQueueEnqueue_ringWrite h) hInv
  ⟨(EndpointWaitersShrink.of_coreFrame F).growAt tid eid,
    fun _ hW HQ HN => (endpointQueueEnqueue_labels hInv h hRings hW HN HQ).1,
    fun _ hW HN HQ => (endpointQueueEnqueue_labels hInv h hRings hW HN HQ).2.1, F.invExt,
    F.bindingsSub⟩

/-- **The block as one step**: the link into the ring, then the IPC-state store
that makes the ring hold the thread's pair.  Between the two the coherence
reads the pair as cleared (the thread waits on nothing yet), so the store
needs what the link itself establishes: the thread's own links name threads of
its label (`endpointQueueEnqueue_labels`). -/
theorem QueueLabelsGrowFrame.endpointEnqueueBlock {eid : SeLe4n.ObjId} {isRecv : Bool}
    {tid : SeLe4n.ThreadId} {st st1 st2 : SystemState} {s : ThreadIpcState}
    {m : Option IpcMessage} (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hEnq : _root_.SeLe4n.Kernel.endpointQueueEnqueue eid isRecv tid st = .ok st1)
    (hBlk : _root_.SeLe4n.Kernel.storeTcbIpcStateAndMessage st1 tid s m = .ok st2)
    (hs : ∀ e, ipcWaitsOnEndpoint s e → e = eid)
    (hsN : ∀ nid, s ≠ .blockedOnNotification nid := by intro _ h; cases h) :
    QueueLabelsGrowFrame tid eid st st2 := by
  have F1 := QueueLabelsGrowFrame.endpointQueueEnqueue hInv hRings hEnq
  obtain ⟨tcb, hL, hSt⟩ := modifyTcb_ok_decompose hBlk
  have hO := lookupTcb_some_objects st1 tid tcb hL
  have hI1 := F1.invExt
  have hNe := fun k (hk : k ≠ tid.toObjId) => storeObject_objects_ne st1 st2 _ k _ hk hI1 hSt
  have hEq := storeObject_objects_eq st1 st2 _ _ hI1 hSt
  refine ⟨F1.grow.trans (EndpointWaitersGrowAt.of_slot hNe fun y hy e hW => ?_),
    fun ctx hW HQ HN => ?_,
    fun ctx hW hN H => EndpointQueueLabelsKept.storeObject_tcb hI1 hSt ctx
      (F1.endpointQueue ctx hW hN H),
    storeObject_preserves_objects_invExt st1 st2 _ _ hI1 hSt, F1.asid.trans (by asid_bindings_kept)⟩
  · rw [hEq] at hy; cases hy
    exact .inr (hs e (by simpa using hW))
  · obtain ⟨HN1, -, own⟩ := endpointQueueEnqueue_labels hInv hEnq hRings hW HN HQ
    intro oid obj' hO'
    by_cases hk : oid = tid.toObjId
    · subst hk
      rw [hEq] at hO'; cases hO'
      obtain ⟨-, -, hF⟩ := HN1 _ _ hO
      refine ⟨fun nid hn => absurd (by simpa using hn) (hsN nid), ?_, hF⟩
      exact WaitRing.TcbLinksIn.ringHeld (x := TCB.setIpcState { tcb with pendingMessage := m } s)
        (own tcb hO)
    · rw [hNe _ hk] at hO'; exact HN1 oid obj' hO'

/-- An endpoint ring write keeps every thread's run core. -/
theorem EndpointRingWrite.runCoreCode_back {st st' : SystemState} {eid : SeLe4n.ObjId}
    (hW : EndpointRingWrite st st' eid) (hInv : st.objects.invExt) {k : SeLe4n.ObjId} {x' : TCB}
    (hx : st'.objects[k]? = some (.tcb x')) :
    ∃ x, st.objects[k]? = some (.tcb x) ∧ x'.runCoreCode = x.runCoreCode := by
  obtain ⟨-, ⟨ep', hE'⟩, hR⟩ := hW.objects hInv
  by_cases hk : k = eid
  · subst hk; rw [hE'] at hx; cases hx
  · rcases hR k hk with e | ⟨t, t', ht, ht', hr⟩
    · exact ⟨x', by rw [← e]; exact hx, rfl⟩
    · rw [ht'] at hx; cases hx; obtain ⟨_, _, _, _, rfl⟩ := hr; exact ⟨t, ht, rfl⟩

/-- **A removal of a thread on no run queue** writes nothing: the records are
kept whatever the run queues hold. -/
theorem RecordsFrame.removeRunnableOnCoreUnqueued (st : SystemState) (t : SeLe4n.ThreadId)
    (c : CoreId) (hInv : st.objects.invExt)
    (hU : ∀ x, st.getTcb? t = some x → Concurrency.numCores ≤ x.runCoreCode) :
    RecordsFrame st (_root_.SeLe4n.Kernel.removeRunnableOnCore st t c) :=
  have C := RecordsCoreFrame.removeRunnableOnCore st t c hInv
  RecordsFrame.of_objects_eq hInv (runDescheduleOnCore_objects_of_unqueued c hU) C.asid C.width

end SeLe4n.Kernel
