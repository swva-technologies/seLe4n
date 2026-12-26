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

/-- **The checked TCB write.** -/
theorem modifyTcb {st st' : SystemState} {t : SeLe4n.ThreadId} {f : TCB → TCB}
    (hInv : st.objects.invExt) (h : _root_.SeLe4n.Kernel.modifyTcb st t f = .ok st')
    (H : endpointQueueLabelsAgree ctx st)
    (hSelf : ∀ x, st.objects[t.toObjId]? = some (.tcb x) →
      endpointQueueEntryLabelsAgree ctx t.toObjId (.tcb (f x))) :
    endpointQueueLabelsAgree ctx st' := by
  obtain ⟨tcb, hL, hSt⟩ := modifyTcb_ok_decompose h
  exact storeObject hInv hSt H (hSelf tcb (lookupTcb_some_objects st t tcb hL))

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
    (hh : ∀ u, SeLe4n.ThreadId.ofLinkCode h = some u → ctx.threadLabelOf u = l) {u : SeLe4n.ThreadId}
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
          obtain ⟨-, hNx, -, -, -⟩ := H _ _ hT
          exact (LinkIn.label hNx hu).trans htl
        · simp [SeLe4n.ThreadId.ofLinkCode] at hu
    · simp only [h0, ht, ↓reduceIte] at hu
      exact hh u hu

/-! ### The ring writes -/

namespace NtfnLabelsKept

/-- An endpoint stored over its slot: no notification share reads it. -/
theorem storeEndpoint {st st' : SystemState} {e : SeLe4n.ObjId} {ep : Endpoint}
    (hInv : st.objects.invExt)
    (h : SeLe4n.Model.storeObject e (.endpoint ep) st = .ok ((), st')) : NtfnLabelsKept st st' :=
  fun _ H => notificationLabelsAgree.storeObject hInv h H trivial

/-- **The pop**: the endpoint's word, then the first waiter's detach. -/
theorem endpointQueuePopHead {eid : SeLe4n.ObjId} {isRecv : Bool} {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB} (hInv : st.objects.invExt)
    (hStep : _root_.SeLe4n.Kernel.endpointQueuePopHead eid isRecv st = .ok (tid, tcb, st')) :
    NtfnLabelsKept st st' := by
  unfold _root_.SeLe4n.Kernel.endpointQueuePopHead SystemState.getObject? at hStep
  split at hStep <;> try (cases hStep; done)
  split at hStep <;> try (cases hStep; done)
  split at hStep <;> try (cases hStep; done)
  try dsimp only at hStep
  split at hStep
  · cases hStep
  · rename_i st1 hS
    cases hStep
    exact (storeEndpoint hInv hS).trans (detachNtfnHead st1 _)

/-- **The removal**: the endpoint's word, then the rings closed over the
removed thread. -/
theorem endpointQueueRemove {eid : SeLe4n.ObjId} {isRecv : Bool} {tid : SeLe4n.ThreadId}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (hStep : _root_.SeLe4n.Kernel.endpointQueueRemove eid isRecv tid st = .ok st') :
    NtfnLabelsKept st st' := by
  unfold _root_.SeLe4n.Kernel.endpointQueueRemove SystemState.getObject? at hStep
  split at hStep <;> try (cases hStep; done)
  split at hStep <;> try (cases hStep; done)
  try dsimp only at hStep
  split at hStep
  · cases hStep
  try dsimp only at hStep
  split at hStep
  · cases hStep
  · rename_i st1 hS
    cases hStep
    exact (storeEndpoint hInv hS).trans fun _ H =>
      notificationLabelsAgree.of_linkRewrite H (WaitRing.LinkRewrite.removeLinks _ _ _)
        (H.linksLabelled.removeLinks _ _)

end NtfnLabelsKept

namespace EndpointHeadLabelsKept

open endpointQueueLabelsAgree

/-- **The pop keeps the first-waiter labels**: the popped thread's successor,
of its label and so the endpoint's, heads the ring. -/
theorem endpointQueuePopHead {eid : SeLe4n.ObjId} {isRecv : Bool} {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB} (hInv : st.objects.invExt)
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
    exact removeHead_label HN hh hu

/-- **The removal keeps the first-waiter labels**: the ring's first waiter
afterwards is the removed thread's successor when it was the first waiter, and
the old first waiter otherwise. -/
theorem endpointQueueRemove {eid : SeLe4n.ObjId} {isRecv : Bool} {tid : SeLe4n.ThreadId}
    {st st' : SystemState} (hInv : st.objects.invExt)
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
    exact removeHead_label HN (headCode HQ hE isRecv) hu

/-- The removal as a kernel step. -/
theorem endpointQueueRemoveStep {eid : SeLe4n.ObjId} {isRecv : Bool} {tid : SeLe4n.ThreadId}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (hStep : _root_.SeLe4n.Kernel.endpointQueueRemoveStep eid isRecv tid st = .ok ((), st')) :
    EndpointHeadLabelsKept st st' := by
  unfold _root_.SeLe4n.Kernel.endpointQueueRemoveStep at hStep
  cases hR : _root_.SeLe4n.Kernel.endpointQueueRemove eid isRecv tid st with
  | error e => rw [hR] at hStep; cases hStep
  | ok s => rw [hR] at hStep; cases hStep; exact endpointQueueRemove hInv hR

end EndpointHeadLabelsKept

namespace NtfnLabelsKept

/-- The removal as a kernel step. -/
theorem endpointQueueRemoveStep {eid : SeLe4n.ObjId} {isRecv : Bool} {tid : SeLe4n.ThreadId}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (hStep : _root_.SeLe4n.Kernel.endpointQueueRemoveStep eid isRecv tid st = .ok ((), st')) :
    NtfnLabelsKept st st' := by
  unfold _root_.SeLe4n.Kernel.endpointQueueRemoveStep at hStep
  cases hR : _root_.SeLe4n.Kernel.endpointQueueRemove eid isRecv tid st with
  | error e => rw [hR] at hStep; cases hStep
  | ok s => rw [hR] at hStep; cases hStep; exact endpointQueueRemove hInv hR

end NtfnLabelsKept

/-- **The block keeps both label facts under a labelling that gives the blocked
thread the endpoint's label**: the new first waiter is the blocked thread or the
old one, and the walk links it beside threads of the old first waiter's label
(`notificationLabelsAgree.linkNtfnWaiter`). -/
theorem endpointQueueEnqueue_labels {eid : SeLe4n.ObjId} {isRecv : Bool} {tid : SeLe4n.ThreadId}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.endpointQueueEnqueue eid isRecv tid st = .ok st')
    {ctx : LabelingContext} (hW : ctx.threadLabelOf tid = ctx.endpointLabelOf eid)
    (HN : notificationLabelsAgree ctx st) (HQ : endpointQueueLabelsAgree ctx st) :
    notificationLabelsAgree ctx st' ∧ endpointQueueLabelsAgree ctx st' := by
  unfold _root_.SeLe4n.Kernel.endpointQueueEnqueue SystemState.getObject? at h
  split at h <;> try (cases h; done)
  rename_i ep hE
  split at h <;> try (cases h; done)
  try dsimp only at h
  split at h
  · cases h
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
    refine ⟨notificationLabelsAgree.linkNtfnWaiter (notificationLabelsAgree.storeObject hInv hS HN trivial)
      fun h0 => (hh ⟨ep.waitHeadCode⟩ (by simp [SeLe4n.ThreadId.ofLinkCode, h0])).trans hW.symm, ?_⟩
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
    (hStep : _root_.SeLe4n.Kernel.endpointQueuePopHead eid isRecv st = .ok (tid, tcb, st')) :
    QueueLabelsFrame st st' :=
  .of_coreFrame (RecordsCoreFrame.of_endpointRingWrite (endpointQueuePopHead_ringWrite hStep) hInv)
    (NtfnLabelsKept.endpointQueuePopHead hInv hStep)
    (EndpointHeadLabelsKept.endpointQueuePopHead hInv hStep)

/-- **The removal**, likewise. -/
theorem QueueLabelsFrame.endpointQueueRemove {eid : SeLe4n.ObjId} {isRecv : Bool}
    {tid : SeLe4n.ThreadId} {st st' : SystemState} (hInv : st.objects.invExt)
    (hStep : _root_.SeLe4n.Kernel.endpointQueueRemove eid isRecv tid st = .ok st') :
    QueueLabelsFrame st st' :=
  .of_coreFrame (RecordsCoreFrame.of_endpointRingWrite (endpointQueueRemove_ringWrite hStep) hInv)
    (NtfnLabelsKept.endpointQueueRemove hInv hStep)
    (EndpointHeadLabelsKept.endpointQueueRemove hInv hStep)

/-- The removal as a kernel step. -/
theorem QueueLabelsFrame.endpointQueueRemoveStep {eid : SeLe4n.ObjId} {isRecv : Bool}
    {tid : SeLe4n.ThreadId} {st st' : SystemState} (hInv : st.objects.invExt)
    (hStep : _root_.SeLe4n.Kernel.endpointQueueRemoveStep eid isRecv tid st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  unfold _root_.SeLe4n.Kernel.endpointQueueRemoveStep at hStep
  cases hR : _root_.SeLe4n.Kernel.endpointQueueRemove eid isRecv tid st with
  | error e => rw [hR] at hStep; cases hStep
  | ok s => rw [hR] at hStep; cases hStep; exact endpointQueueRemove hInv hR

/-- **The block**: a growth at the blocked thread and its endpoint. -/
theorem QueueLabelsGrowFrame.endpointQueueEnqueue {eid : SeLe4n.ObjId} {isRecv : Bool}
    {tid : SeLe4n.ThreadId} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.endpointQueueEnqueue eid isRecv tid st = .ok st') :
    QueueLabelsGrowFrame tid eid st st' :=
  have F := RecordsCoreFrame.of_endpointRingWrite (endpointQueueEnqueue_ringWrite h) hInv
  ⟨(EndpointWaitersShrink.of_coreFrame F).growAt tid eid,
    fun _ hW HQ HN => (endpointQueueEnqueue_labels hInv h hW HN HQ).1,
    fun _ hW HN HQ => (endpointQueueEnqueue_labels hInv h hW HN HQ).2, F.invExt, F.bindingsSub⟩

end SeLe4n.Kernel
