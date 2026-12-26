-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.DualQueue.Core

/-!
# A thread parked on an endpoint's ring, in place

WS-ZA ZA4.7, WS-WQ.  A blocking receive parks the receiver on the endpoint's
ring on the receive side, a blocking send parks the sender on the send side;
both are `endpointQueueEnqueue`.  When the endpoint's store stays in its slot
(`enqueuesInPlace`), the enqueue is one in-place store of the endpoint's word
and side (`enqueueEndpoint`) and the ring's link writes (`linkNtfnWaiter`),
each a code written in its cell (`storeEndpointEnqueue`,
`endpointEnqueue_inPlace_eq`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- An endpoint's waiting side rewritten, kept out of line.  An endpoint is two
scalar fields, so an update that rewrote both in one step would keep nothing of
the old record and the compiler would build a fresh one; split into two updates
across this call, each keeps the other field and rewrites its record in place. -/
@[noinline] def Endpoint.withSide (b : Bool) (e : Endpoint) : Endpoint :=
  { e with receiversWait := b }

/-- The endpoint an enqueue leaves: its first waiter `w` and the side that
waits, rewritten in its cell (the side through `Endpoint.withSide`). -/
@[inline] def enqueueEndpoint (isReceiveQ : Bool) (w : UInt64) : KernelObject → KernelObject
  | .endpoint e => .endpoint (Endpoint.withSide isReceiveQ { e with waitHeadCode := w })
  | o => o

/-- The enqueue's writes, each in its slot: the endpoint's word and side, then
the ring's links, given the ring's first waiter `h` read before the writes. -/
@[inline] def storeEndpointEnqueue (st : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (h : UInt64) : SystemState :=
  linkNtfnWaiter
    (st.modifyObject endpointId
      (enqueueEndpoint isReceiveQ (WaitRing.headAfterInsert st.objects h tid.word)))
    tid h

/-- **An enqueue writes the endpoint in its slot**: the thread an unreserved
id, the endpoint's store changing only `objects` (`storeLeavesIndexAndTypes`)
and rewriting it where it stands (`ObjectStore.findsKey`).  The ring's writes
need no guard: each maps one TCB cell where it stands. -/
@[inline] def enqueuesInPlace (st : SystemState) (endpointId : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) : Bool :=
  !tid.isReserved &&
  storeLeavesIndexAndTypes st endpointId .endpoint &&
  st.objects.findsKey endpointId

/-- The thread may be enqueued: it is ready and on no ring
(`endpointQueueEnqueue`'s own checks of the thread). -/
@[inline] def enqueueAdmits (t : TCB) : Bool :=
  decide (t.ipcState = .ready) && t.waitNextCode == 0

/-- The side may be joined: the ring is empty or its waiters wait on that side
(`endpointQueueEnqueue`'s own check of the endpoint). -/
@[inline] def enqueueSideAdmits (ep : Endpoint) (isReceiveQ : Bool) : Bool :=
  ep.waitHeadCode == 0 || ep.receiversWait == isReceiveQ

/-- No sender waits, so a receiver may join (`enqueueSideAdmits` on the receive
side). -/
theorem enqueueSideAdmits_receive_of_sendHead_none {ep : Endpoint}
    (hS : ep.sendHead = none) : enqueueSideAdmits ep true = true := by
  unfold Endpoint.sendHead at hS
  simp only [enqueueSideAdmits, Bool.or_eq_true, beq_iff_eq]
  cases hr : ep.receiversWait with
  | true => exact Or.inr rfl
  | false =>
    simp only [hr, Bool.false_eq_true, ↓reduceIte, Endpoint.waitHead] at hS
    exact Or.inl ((SeLe4n.ThreadId.ofLinkCode_eq_none_iff _).mp hS)

/-- No receiver waits, so a sender may join (`enqueueSideAdmits` on the send
side). -/
theorem enqueueSideAdmits_send_of_recvHead_none {ep : Endpoint}
    (hS : ep.recvHead = none) : enqueueSideAdmits ep false = true := by
  unfold Endpoint.recvHead at hS
  simp only [enqueueSideAdmits, Bool.or_eq_true, beq_iff_eq]
  cases hr : ep.receiversWait with
  | false => exact Or.inr rfl
  | true =>
    simp only [hr, ↓reduceIte, Endpoint.waitHead] at hS
    exact Or.inl ((SeLe4n.ThreadId.ofLinkCode_eq_none_iff _).mp hS)

/-- **What a guarded enqueue leaves of the thread**: whatever the ring's first
waiter `h`, the thread is still a thread differing only in its ring links, its
key found as before and every store check passing as before. -/
theorem storeEndpointEnqueue_tcbFrame (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (rt : TCB) (h : UInt64)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hR : st.objects[tid.toObjId]? = some (.tcb rt))
    (hG : enqueuesInPlace st endpointId tid = true) :
    (∃ rt', (storeEndpointEnqueue st endpointId isReceiveQ tid h).getTcb? tid =
        some rt' ∧ tcbNtfnLinkRewrite rt' rt) ∧
      (storeEndpointEnqueue st endpointId isReceiveQ tid h).objects.findsKey
        tid.toObjId = st.objects.findsKey tid.toObjId ∧
      (∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
        storeLeavesIndexAndTypes (storeEndpointEnqueue st endpointId isReceiveQ tid h) id ty =
          true) := by
  simp only [enqueuesInPlace, Bool.and_eq_true, Bool.not_eq_true'] at hG
  obtain ⟨⟨_, _⟩, hFE⟩ := hG
  have hNeER : endpointId ≠ tid.toObjId := by
    intro e; rw [e, hR] at hE; cases hE
  obtain ⟨-, hF1, hG1, -, hL1⟩ := modifyObject_inPlace
    (enqueueEndpoint isReceiveQ (WaitRing.headAfterInsert st.objects h tid.word)) hE hFE rfl
  unfold storeEndpointEnqueue
  generalize st.modifyObject endpointId
    (enqueueEndpoint isReceiveQ (WaitRing.headAfterInsert st.objects h tid.word)) = S1 at *
  have hIL := WaitRing.LinkRewrite.insertLinks S1.objects h tid.word
    (WaitRing.insertPoint S1.objects h tid.word)
  refine ⟨?_, ?_, ?_⟩
  · unfold linkNtfnWaiter
    dsimp only
    rcases hIL.2.2 tid.toObjId with e | ⟨t, t', h1, h2, r⟩
    · refine ⟨rt, (SystemState.getTcb?_eq_some_iff _ _ _).mpr ?_, .refl rt⟩
      exact e.trans ((hG1 _ hNeER).trans hR)
    · rw [hG1 _ hNeER, hR] at h1; cases h1
      exact ⟨t', (SystemState.getTcb?_eq_some_iff _ _ _).mpr h2, r⟩
  · unfold linkNtfnWaiter; dsimp only
    rw [hIL.findsKey]; exact hF1 _
  · intro id ty h
    unfold linkNtfnWaiter
    rw [storeLeavesIndexAndTypes_of_linkRewrite hIL]; exact hL1 h

/-- **The guarded enqueue is the specification's**, and leaves the appended
thread resolving, in its slot, to its TCB with only its ring links rewritten. -/
theorem endpointEnqueue_inPlace_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (rt : TCB)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hR : st.objects[tid.toObjId]? = some (.tcb rt))
    (hA : enqueueAdmits rt = true)
    (hSide : enqueueSideAdmits ep isReceiveQ = true)
    (hG : enqueuesInPlace st endpointId tid = true) :
    endpointQueueEnqueue endpointId isReceiveQ tid st =
        .ok (storeEndpointEnqueue st endpointId isReceiveQ tid ep.waitHeadCode) ∧
      (∃ rt', (storeEndpointEnqueue st endpointId isReceiveQ tid ep.waitHeadCode).getTcb? tid =
        some rt' ∧ tcbNtfnLinkRewrite rt' rt) ∧
      (storeEndpointEnqueue st endpointId isReceiveQ tid ep.waitHeadCode).objects.findsKey
        tid.toObjId = st.objects.findsKey tid.toObjId ∧
      (∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
        storeLeavesIndexAndTypes (storeEndpointEnqueue st endpointId isReceiveQ tid
          ep.waitHeadCode) id ty = true) := by
  have hG0 := hG
  simp only [enqueuesInPlace, Bool.and_eq_true, Bool.not_eq_true'] at hG
  obtain ⟨⟨hRes, hLE⟩, hFE⟩ := hG
  simp only [enqueueAdmits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hA
  obtain ⟨hReady, hNx⟩ := hA
  have hLook : lookupTcb st tid = some rt := by
    simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte]
    exact (SystemState.getTcb?_eq_some_iff _ _ _).mpr hR
  have hSide' : ¬ (ep.waitHeadCode ≠ 0 ∧ ep.receiversWait ≠ isReceiveQ) := by
    simp only [enqueueSideAdmits, Bool.or_eq_true, beq_iff_eq] at hSide
    rintro ⟨h1, h2⟩
    rcases hSide with h | h
    · exact h1 h
    · exact h2 h
  let w := WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word
  have hLE' : storeLeavesIndexAndTypes st endpointId .endpoint = true := hLE
  obtain ⟨hMoEq, -⟩ := modifyObject_inPlace (enqueueEndpoint isReceiveQ w) hE hFE rfl
  generalize hS1 : st.modifyObject endpointId (enqueueEndpoint isReceiveQ w) = S1 at *
  have hSt : storeObject endpointId
      (.endpoint { waitHeadCode := w, receiversWait := isReceiveQ }) st = .ok ((), S1) := by
    rw [storeObject_eq_of_leaves (by simpa only [KernelObject.objectType] using hLE'), hMoEq]
    rfl
  refine ⟨?_, storeEndpointEnqueue_tcbFrame st endpointId ep isReceiveQ tid rt _ hE hR hG0⟩
  have hEqS : storeEndpointEnqueue st endpointId isReceiveQ tid ep.waitHeadCode =
      linkNtfnWaiter S1 tid ep.waitHeadCode := by
    unfold storeEndpointEnqueue; rw [hS1]
  rw [hEqS]
  unfold endpointQueueEnqueue
  simp only [SystemState.getObject?, hE, hLook, hReady, hNx, hSide', ne_eq, not_true_eq_false,
    ↓reduceIte]
  rw [hSt]

/-- **A guarded enqueue leaves a Reply's slot**: it writes the endpoint in place
and ring links, and the Reply's key holds neither. -/
theorem storeEndpointEnqueue_replySlotInPlace (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (h : UInt64)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hG : enqueuesInPlace st endpointId tid = true)
    {rk : SeLe4n.ObjId} {r : Reply} (hRp : replySlotInPlace st rk r) :
    replySlotInPlace (storeEndpointEnqueue st endpointId isReceiveQ tid h) rk r := by
  simp only [enqueuesInPlace, Bool.and_eq_true, Bool.not_eq_true'] at hG
  obtain ⟨⟨_, _⟩, hFE⟩ := hG
  obtain ⟨h1, h2, h3⟩ := hRp
  have hNeE : endpointId ≠ rk := by intro he; rw [he, h3] at hE; cases hE
  let f := enqueueEndpoint isReceiveQ (WaitRing.headAfterInsert st.objects h tid.word)
  have hMo : st.modifyObject endpointId f =
      { st with objects := st.objects.insert endpointId (f (.endpoint ep)) } := by
    unfold SystemState.modifyObject
    rw [ObjectStore.modify_of_getElem? hE]
  have hS1 : replySlotInPlace (st.modifyObject endpointId f) rk r := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hMo]; exact (ObjectStore.findsKey_insert_of_findsKey rk _ hFE).trans h1
    · rw [hMo]
      exact storeLeavesIndexAndTypes_insert_inPlace hFE
        (fun o ho => by rw [hE] at ho; cases ho; rfl) h2
    · rw [hMo]
      exact (ObjectStore.getElem?_insert_ne_of_findsKey rk _ hFE hNeE).trans h3
  obtain ⟨g1, g2, g3⟩ := hS1
  have hIL := WaitRing.LinkRewrite.insertLinks (st.modifyObject endpointId f).objects h tid.word
    (WaitRing.insertPoint (st.modifyObject endpointId f).objects h tid.word)
  unfold storeEndpointEnqueue linkNtfnWaiter
  refine ⟨?_, ?_, ?_⟩
  · dsimp only; rw [hIL.findsKey]; exact g1
  · rw [storeLeavesIndexAndTypes_of_linkRewrite hIL]; exact g2
  · dsimp only; rw [hIL.non_tcb (fun t e => by rw [g3] at e; cases e)]; exact g3

/-- **An enqueue that succeeds is the written enqueue**: the endpoint and the
thread it appends were found, the thread and the side were admissible, and the
state is `storeEndpointEnqueue`'s, with no in-place guard asked. -/
theorem endpointQueueEnqueue_ok_eq {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {tid : SeLe4n.ThreadId} {st S : SystemState}
    (h : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok S) :
    ∃ ep rt, st.objects[endpointId]? = some (.endpoint ep) ∧ lookupTcb st tid = some rt ∧
      enqueueAdmits rt = true ∧ enqueueSideAdmits ep isReceiveQ = true ∧
      S = storeEndpointEnqueue st endpointId isReceiveQ tid ep.waitHeadCode := by
  unfold endpointQueueEnqueue at h
  cases hO : st.getObject? endpointId with
  | none => rw [hO] at h; cases h
  | some o =>
    rw [hO] at h
    cases o with
    | endpoint ep =>
      simp only [] at h
      cases hL : lookupTcb st tid with
      | none => rw [hL] at h; cases h
      | some rt =>
        rw [hL] at h
        simp only [] at h
        by_cases h1 : rt.ipcState ≠ .ready
        · rw [ite_eq_left h1] at h; cases h
        rw [ite_eq_right h1] at h
        by_cases h2 : rt.waitNextCode ≠ 0
        · rw [ite_eq_left h2] at h; cases h
        rw [ite_eq_right h2] at h
        by_cases h3 : ep.waitHeadCode ≠ 0 ∧ ep.receiversWait ≠ isReceiveQ
        · rw [ite_eq_left h3] at h; cases h
        rw [ite_eq_right h3] at h
        have hE : st.objects[endpointId]? = some (.endpoint ep) := hO
        have hLE : ∀ e : Endpoint, storeLeavesIndexAndTypes st endpointId
            (KernelObject.endpoint e).objectType = true := fun _ => by
          unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hE]; rfl
        rw [storeObject_eq_of_leaves (hLE _)] at h
        cases h
        refine ⟨ep, rt, hE, rfl, ?_, ?_, ?_⟩
        · simp only [enqueueAdmits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨Classical.not_not.mp h1, Classical.not_not.mp h2⟩
        · simp only [enqueueSideAdmits, Bool.or_eq_true, beq_iff_eq]
          by_cases hw : ep.waitHeadCode = 0
          · exact Or.inl hw
          · exact Or.inr (Classical.not_not.mp fun hr => h3 ⟨hw, hr⟩)
        · unfold storeEndpointEnqueue SystemState.modifyObject
          rw [ObjectStore.modify_of_getElem? hE]
          rfl
    | _ => cases h

end SeLe4n.Kernel
