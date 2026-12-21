/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.CrossCore.EndpointSend

/-!
# A send, decided on the state it is handed

The compiled send arm runs no part of the specification's send
(`endpointSendDualOnCore`).  It reads, before any write, whether the send's
writes can be made (`sendRendezvousWritable`, `sendBlockWritable`); where they
can, it writes them in place, and where they cannot it answers the refusal the
specification answers, with the state it was handed
(`endpointSendDualOnCore_rendezvous_refused`, `endpointSendDualOnCore_block_refused`).

The writable checks ask only what the specification's pop and enqueue ask: no
in-place guard.  A queue whose head is its own successor, or whose tail is the
thread being queued, is written as the specification writes it
(`sendRendezvous_alias_eq`, `endpointEnqueue_alias_eq`).
-/

namespace SeLe4n.Kernel
open SeLe4n.Model

/-- What a send rendezvous asks of the popped receiver's successor: none, or an
unreserved thread stored as a TCB -- the specification's pop refuses any other. -/
@[inline] def sendNextWritable (st : SystemState) (next : Option SeLe4n.ThreadId) : Bool :=
  match next with
  | none => true
  | some n => !n.isReserved && (st.getTcb? n).isSome

theorem sendWakesInPlace_of_writable (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (head : SeLe4n.ThreadId) (ht : TCB)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hT : st.objects[head.toObjId]? = some (.tcb ht))
    (hRes : head.isReserved = false)
    (hNx : sendNextWritable st ht.queueNext = true)
    (hNe : ht.queueNext ≠ some head) :
    sendWakesInPlace st endpointId head ht.queueNext = true := by
  have hTg : st.getTcb? head = some ht := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  unfold sendWakesInPlace
  simp only [hRes, Bool.not_false, Bool.true_and,
    storeLeavesIndexAndTypes_of_getTcb? hTg, ObjectStore.findsKey_of_getElem? hT,
    ObjectStore.findsKey_of_getElem? hE, Bool.and_true]
  rw [show storeLeavesIndexAndTypes st endpointId .endpoint = true by
    unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hE]; rfl, Bool.true_and]
  · unfold sendNextWritable at hNx
    cases hN : ht.queueNext with
    | none => rfl
    | some n =>
      rw [hN] at hNx hNe
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hNx
      obtain ⟨hRn, hSn⟩ := hNx
      obtain ⟨nt, hTn⟩ := Option.isSome_iff_exists.mp hSn
      simp only [hRn, Bool.not_false, Bool.true_and, hSn, Bool.and_true,
        storeLeavesIndexAndTypes_of_getTcb? hTn,
        ObjectStore.findsKey_of_getElem? ((SystemState.getTcb?_eq_some_iff _ _ _).mp hTn)]
      simpa using fun h => hNe (by rw [h])


theorem sendRendezvous_alias_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (head : SeLe4n.ThreadId) (ht : TCB) (msg : IpcMessage)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hH : ep.receiveQ.head = some head)
    (hT : st.objects[head.toObjId]? = some (.tcb ht))
    (hRes : head.isReserved = false)
    (hN : ht.queueNext = some head) :
    (match endpointQueuePopHead endpointId true st with
      | .error _ => none
      | .ok (r, _, st') =>
          match storeTcbReceiveComplete st' r (some msg) with
          | .error _ => none
          | .ok st'' => some (r, st''))
      = some (head, storeSendRendezvous st endpointId head ht.queueNext msg) := by
  have hFE := ObjectStore.findsKey_of_getElem? hE
  have hFH := ObjectStore.findsKey_of_getElem? hT
  have hLE : storeLeavesIndexAndTypes st endpointId .endpoint = true := by
    unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hE]; rfl
  have hLH : storeLeavesIndexAndTypes st head.toObjId .tcb = true := by
    unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hT]; rfl
  have hNeEH : endpointId ≠ head.toObjId := by
    intro h; rw [h, hT] at hE; cases hE
  have hLook : lookupTcb st head = some ht := by
    simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte]
    exact (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  obtain ⟨S1, hS1⟩ : ∃ S1 : SystemState, S1 = { st with objects :=
      (st.objects.insert endpointId
        (popEndpoint true (ThreadId.linkCode ht.queueNext) (.endpoint ep))) } :=
    ⟨_, rfl⟩
  have hMo : st.modifyObject endpointId (popEndpoint true (ThreadId.linkCode ht.queueNext)) =
      S1 := by
    rw [hS1]; unfold SystemState.modifyObject
    rw [ObjectStore.modify_of_getElem? hE]
  have hNotV : ∀ o, st.objects[endpointId]? = some o → o.objectType =
      (popEndpoint true (ThreadId.linkCode ht.queueNext) (.endpoint ep)).objectType := by
    intro o ho; rw [hE] at ho; cases ho; simp only [popEndpoint]; split <;> rfl
  have hF1 : ∀ k, S1.objects.findsKey k = st.objects.findsKey k := fun k => by
    rw [hS1]; exact ObjectStore.findsKey_insert_of_findsKey k _ hFE
  have hG1 : ∀ k, endpointId ≠ k → S1.objects[k]? = st.objects[k]? := fun k hk => by
    rw [hS1]; exact ObjectStore.getElem?_insert_ne_of_findsKey k _ hFE hk
  have hL1 : ∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
      storeLeavesIndexAndTypes S1 id ty = true := fun h => by
    rw [hS1]; exact storeLeavesIndexAndTypes_insert_inPlace hFE hNotV h
  have hT1 : S1.getTcb? head = some ht :=
    (SystemState.getTcb?_eq_some_iff _ _ _).mpr ((hG1 _ hNeEH).trans hT)
  unfold endpointQueuePopHead storeSendRendezvous
  simp only [SystemState.getObject?, hE, hH, hLook, ↓reduceIte]
  rw [hMo, hN]
  have hSt : storeObject endpointId
      (.endpoint (ep.withReceiveQ { head := some head, tail := ep.receiveQ.tail })) st =
      .ok ((), S1) := by
    rw [Endpoint.withReceiveQ_head, storeObject_eq_of_leaves (by simpa only [KernelObject.objectType] using hLE), hS1, hN]
    rcases head with ⟨_ | k⟩
    · exact absurd hRes (by simp [SeLe4n.ThreadId.isReserved])
    · rfl
  simp only [hSt]
  have hLook1 : lookupTcb S1 head = some ht := by
    simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte]; exact hT1
  rw [hLook1]
  simp only
  let g := tcbAsQueueHead
  have hQn : storeTcbQueueLinks S1 head none (some .endpointHead) ht.queueNext =
      .ok (S1.updateTcb head g) := by
    have := modifyTcb_eq_updateTcb (fun t => tcbWithQueueLinks t none (some .endpointHead)
      ht.queueNext) hRes hT1 (hL1 hLH)
    rw [show storeTcbQueueLinks S1 head none (some .endpointHead) ht.queueNext =
      modifyTcb S1 head (fun t => tcbWithQueueLinks t none (some .endpointHead) ht.queueNext)
      from rfl, this, SystemState.updateTcb_eq_of_some hT1, SystemState.updateTcb_eq_of_some hT1]
    simp only [g, tcbAsQueueHead_eq]

  rw [hQn]
  simp only
  obtain ⟨S2, hS2⟩ : ∃ S2 : SystemState, S2 = S1.updateTcb head g := ⟨_, rfl⟩
  rw [← hS2]
  have hFH1 : S1.objects.findsKey head.toObjId = true := (hF1 _).trans hFH
  have hT2 : S2.getTcb? head = some (g ht) := by
    rw [hS2]; exact updateTcb_getTcb?_self_of_findsKey g hT1 hFH1
  have hF2 : ∀ k, S2.objects.findsKey k = st.objects.findsKey k := fun k => by
    rw [hS2, updateTcb_findsKey g hT1 hFH1, hF1]
  have hL2 : storeLeavesIndexAndTypes S2 head.toObjId .tcb = true := by
    rw [hS2]; exact updateTcb_storeLeaves g hT1 hFH1 (hL1 hLH)
  have hQ : storeTcbQueueLinks S2 head none none none =
      .ok (S2.updateTcb head tcbOffQueue) :=
    modifyTcb_eq_updateTcb _ hRes hT2 hL2
  rw [hQ]
  simp only
  have hT3 := updateTcb_getTcb?_self_of_findsKey tcbOffQueue hT2 ((hF2 _).trans hFH)
  have hRC : storeTcbReceiveComplete (S2.updateTcb head tcbOffQueue) head (some msg) =
      .ok ((S2.updateTcb head tcbOffQueue).updateTcb head (receiveCompleteTcb msg)) :=
    modifyTcb_eq_updateTcb _ hRes hT3
      (updateTcb_storeLeaves _ hT2 ((hF2 _).trans hFH) hL2)
  rw [hRC]


theorem sendRendezvous_writable_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (head : SeLe4n.ThreadId) (ht : TCB) (msg : IpcMessage)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hH : ep.receiveQ.head = some head)
    (hT : st.objects[head.toObjId]? = some (.tcb ht))
    (hRes : head.isReserved = false)
    (hNx : sendNextWritable st ht.queueNext = true) :
    (match endpointQueuePopHead endpointId true st with
      | .error _ => none
      | .ok (r, _, st') =>
          match storeTcbReceiveComplete st' r (some msg) with
          | .error _ => none
          | .ok st'' => some (r, st''))
      = some (head, storeSendRendezvous st endpointId head ht.queueNext msg) := by
  by_cases hA : ht.queueNext = some head
  · exact sendRendezvous_alias_eq st endpointId ep head ht msg hE hH hT hRes hA
  · exact sendRendezvous_inPlace_eq st endpointId ep head ht msg hE hH hT
      (sendWakesInPlace_of_writable st endpointId ep head ht hE hT hRes hNx hA)

/-- What a send rendezvous asks of the state, read before it writes: the sender
stored as a TCB, the receive queue's head an unreserved TCB, and its successor
writable (`sendNextWritable`).  Where it fails the specification's send
refuses with `objectNotFound` (`endpointSendDualOnCore_rendezvous_refused`). -/
@[inline] def sendRendezvousWritable (st : SystemState) (sender r : SeLe4n.ThreadId) : Bool :=
  (st.getTcb? sender).isSome && !r.isReserved &&
    match st.getTcb? r with
    | some rt => sendNextWritable st rt.queueNext
    | none => false

theorem endpointSendDualOnCore_rendezvous_writable (st : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (sender r : SeLe4n.ThreadId) (rt : TCB)
    (payload : SendPayload) (executingCore : Concurrency.CoreId)
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = some r)
    (hT : st.getTcb? r = some rt) (hS : (st.getTcb? sender).isSome = true)
    (hRes : r.isReserved = false) (hNx : sendNextWritable st rt.queueNext = true) :
    endpointSendDualOnCore endpointId sender payload executingCore st =
      ((wakeThread (storeSendRendezvous st endpointId r rt.queueNext
          (sendPayloadMessage st sender payload)) r executingCore).1,
        .ok (wakeThread (storeSendRendezvous st endpointId r rt.queueNext
          (sendPayloadMessage st sender payload)) r executingCore).2) := by
  obtain ⟨sTcb, hSTcb⟩ := Option.isSome_iff_exists.mp hS
  have h := sendRendezvous_writable_eq st endpointId ep r rt
    (sendPayloadMessage st sender payload)
    ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE) hH
    ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hRes hNx
  unfold endpointSendDualOnCore
  simp only [hE, hH, hSTcb]
  revert h
  split
  · intro h; cases h
  · next r' _ st' hPop =>
    split
    · intro h; cases h
    · next st'' hRC =>
      intro h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [hPop, hRC]

theorem endpointSendDualOnCore_rendezvous_refused (st : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (sender r : SeLe4n.ThreadId)
    (payload : SendPayload) (executingCore : Concurrency.CoreId)
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = some r)
    (hW : sendRendezvousWritable st sender r = false) :
    endpointSendDualOnCore endpointId sender payload executingCore st =
      (st, .error .objectNotFound) := by
  have hE' := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
  unfold endpointSendDualOnCore
  simp only [hE, hH]
  cases hS : st.getTcb? sender with
  | none => rfl
  | some sTcb =>
    simp only
    unfold sendRendezvousWritable at hW
    rw [hS] at hW
    unfold endpointQueuePopHead
    simp only [SystemState.getObject?, hE', ↓reduceIte, hH]
    cases hR : r.isReserved with
    | true => simp [lookupTcb, hR]
    | false =>
      rw [hR] at hW
      cases hT : st.getTcb? r with
      | none => simp [lookupTcb, hR, hT]
      | some rt =>
        rw [hT] at hW
        simp only [Option.isSome_some, Bool.not_false, Bool.true_and] at hW
        have hLook : lookupTcb st r = some rt := by simp [lookupTcb, hR, hT]
        simp only [hLook]
        unfold sendNextWritable at hW
        cases hN : rt.queueNext with
        | none => rw [hN] at hW; cases hW
        | some n =>
          rw [hN] at hW
          have hLE : storeLeavesIndexAndTypes st endpointId
              (KernelObject.endpoint (ep.withReceiveQ
                { head := some n, tail := ep.receiveQ.tail })).objectType = true := by
            unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hE']; rfl
          rw [storeObject_eq_of_leaves hLE]
          have hFE := ObjectStore.findsKey_of_getElem? hE'
          have hNone : lookupTcb { st with objects := (st.objects.insert endpointId (KernelObject.endpoint (ep.withReceiveQ { head := some n, tail := ep.receiveQ.tail }))) } n = none := by
            unfold lookupTcb
            cases hRn : n.isReserved with
            | true => rfl
            | false =>
              simp only [hRn, Bool.not_false, Bool.true_and, Option.isSome_eq_false_iff,
                Option.isNone_iff_eq_none, Bool.false_eq_true, ↓reduceIte] at hW ⊢
              cases hG : SystemState.getTcb? { st with objects := (st.objects.insert endpointId (KernelObject.endpoint (ep.withReceiveQ { head := some n, tail := ep.receiveQ.tail }))) } n with
              | none => rfl
              | some t =>
                exfalso
                have h1 := (SystemState.getTcb?_eq_some_iff _ _ _).mp hG
                by_cases hEq : endpointId = n.toObjId
                · subst hEq
                  rw [ObjectStore.getElem?_insert_self_of_findsKey _ hFE] at h1
                  cases h1
                · rw [ObjectStore.getElem?_insert_ne_of_findsKey _ _ hFE hEq] at h1
                  rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr h1] at hW
                  cases hW
          simp only [hNone]

theorem endpointEnqueue_alias_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (rt : TCB)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hTail : (if isReceiveQ then ep.receiveQ else ep.sendQ).tail = some tid)
    (hR : st.objects[tid.toObjId]? = some (.tcb rt))
    (hA : enqueueAdmits rt = true)
    (hRes : tid.isReserved = false) :
    endpointQueueEnqueue endpointId isReceiveQ tid st =
        .ok (storeEndpointEnqueue st endpointId isReceiveQ tid (some tid)) ∧
      (storeEndpointEnqueue st endpointId isReceiveQ tid (some tid)).getTcb? tid =
        some (enqueueLinks (some tid) rt) ∧
      (storeEndpointEnqueue st endpointId isReceiveQ tid (some tid)).objects.findsKey
        tid.toObjId = true ∧
      storeLeavesIndexAndTypes (storeEndpointEnqueue st endpointId isReceiveQ tid (some tid))
        tid.toObjId .tcb = true := by
  have hFE := ObjectStore.findsKey_of_getElem? hE
  have hFR := ObjectStore.findsKey_of_getElem? hR
  have hLE : storeLeavesIndexAndTypes st endpointId .endpoint = true := by
    unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hE]; rfl
  have hLR : storeLeavesIndexAndTypes st tid.toObjId .tcb = true := by
    unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hR]; rfl
  simp only [enqueueAdmits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hA
  obtain ⟨⟨⟨hReady, hPP⟩, hPv⟩, hNx⟩ := hA
  have hNeER : endpointId ≠ tid.toObjId := by
    intro h; rw [h, hR] at hE; cases hE
  have hRT : st.getTcb? tid = some rt := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hR
  have hLook : lookupTcb st tid = some rt := by
    simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte]; exact hRT
  have hLinks : (rt.queuePPrev.isSome || rt.queuePrev.isSome || rt.queueNext.isSome) = false := by
    simp only [TCB.queuePPrev, TCB.queuePrev, TCB.queueNext] at *
    rw [hPP, hPv, hNx]; rfl
  have hLE' : ∀ e : Endpoint, storeLeavesIndexAndTypes st endpointId
      (KernelObject.endpoint e).objectType = true := fun _ => by
    simpa only [KernelObject.objectType] using hLE
  obtain ⟨S1, hS1⟩ : ∃ S1 : SystemState, S1 = { st with objects :=
      (st.objects.insert endpointId
        (enqueueEndpoint isReceiveQ tid (ThreadId.linkCode (some tid)) (.endpoint ep))) } :=
    ⟨_, rfl⟩
  have hMo : st.modifyObject endpointId
      (enqueueEndpoint isReceiveQ tid (ThreadId.linkCode (some tid))) = S1 := by
    rw [hS1]; unfold SystemState.modifyObject
    rw [ObjectStore.modify_of_getElem? hE]
  have hNotV : ∀ o, st.objects[endpointId]? = some o → o.objectType =
      (enqueueEndpoint isReceiveQ tid (ThreadId.linkCode (some tid)) (.endpoint ep)).objectType := by
    intro o ho; rw [hE] at ho; cases ho; simp only [enqueueEndpoint]; split <;> split <;> rfl
  have hF1 : ∀ k, S1.objects.findsKey k = st.objects.findsKey k := fun k => by
    rw [hS1]; exact ObjectStore.findsKey_insert_of_findsKey k _ hFE
  have hG1 : ∀ k, endpointId ≠ k → S1.objects[k]? = st.objects[k]? := fun k hk => by
    rw [hS1]; exact ObjectStore.getElem?_insert_ne_of_findsKey k _ hFE hk
  have hL1 : ∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
      storeLeavesIndexAndTypes S1 id ty = true := fun h => by
    rw [hS1]; exact storeLeavesIndexAndTypes_insert_inPlace hFE hNotV h
  have hRT1 : S1.getTcb? tid = some rt :=
    (SystemState.getTcb?_eq_some_iff _ _ _).mpr ((hG1 _ hNeER).trans hR)
  unfold endpointQueueEnqueue storeEndpointEnqueue
  simp only [SystemState.getObject?, hE, hLook, hReady, ne_eq, not_true_eq_false,
    ↓reduceIte, hLinks, Bool.false_eq_true, hTail]
  rw [hMo]
  have hSt : storeObject endpointId (.endpoint (if isReceiveQ then
      ep.withReceiveQ ⟨(if isReceiveQ then ep.receiveQ else ep.sendQ).head, some tid⟩
      else ep.withSendQ ⟨(if isReceiveQ then ep.receiveQ else ep.sendQ).head, some tid⟩))
      st = .ok ((), S1) := by
    rw [storeObject_eq_of_leaves (hLE' _), hS1]
    cases isReceiveQ
    · simp only [Bool.false_eq_true, ↓reduceIte, Endpoint.withSendQ_tail]
      rcases tid with ⟨_ | _⟩ <;> first | rfl | simp [SeLe4n.ThreadId.isReserved] at hRes
    · simp only [↓reduceIte, Endpoint.withReceiveQ_tail]
      rcases tid with ⟨_ | _⟩ <;> first | rfl | simp [SeLe4n.ThreadId.isReserved] at hRes
  simp only [hSt]
  let g := tcbWithQueueNext tid
  have hQp : storeTcbQueueLinks S1 tid rt.queuePrev rt.queuePPrev (some tid) =
      .ok (S1.updateTcb tid g) := by
    have := modifyTcb_eq_updateTcb (fun t => tcbWithQueueLinks t rt.queuePrev rt.queuePPrev
      (some tid)) hRes hRT1 (hL1 hLR)
    rw [show storeTcbQueueLinks S1 tid rt.queuePrev rt.queuePPrev (some tid) =
      modifyTcb S1 tid (fun t => tcbWithQueueLinks t rt.queuePrev rt.queuePPrev (some tid))
      from rfl, this, SystemState.updateTcb_eq_of_some hRT1,
      SystemState.updateTcb_eq_of_some hRT1]
    simp only [g, tcbWithQueueNext_eq]
  rw [hQp]
  simp only []
  obtain ⟨S2, hS2⟩ : ∃ S2 : SystemState, S2 = S1.updateTcb tid g := ⟨_, rfl⟩
  rw [← hS2]
  have hFr1 : S1.objects.findsKey tid.toObjId = true := (hF1 _).trans hFR
  have hRT2 : S2.getTcb? tid = some (g rt) := by
    rw [hS2]; exact updateTcb_getTcb?_self_of_findsKey g hRT1 hFr1
  have hF2 : ∀ k, S2.objects.findsKey k = st.objects.findsKey k := fun k => by
    rw [hS2, updateTcb_findsKey g hRT1 hFr1, hF1]
  have hL2 : storeLeavesIndexAndTypes S2 tid.toObjId .tcb = true := by
    rw [hS2]; exact updateTcb_storeLeaves g hRT1 hFr1 (hL1 hLR)
  have hQ : storeTcbQueueLinks S2 tid (some tid) (some (.tcbNext tid)) none =
      .ok (S2.updateTcb tid (enqueueLinks (some tid))) :=
    modifyTcb_eq_updateTcb _ hRes hRT2 hL2
  refine ⟨hQ, ?_, ?_, ?_⟩
  · exact (updateTcb_getTcb?_self_of_findsKey _ hRT2 ((hF2 _).trans hFR)).trans rfl
  · rw [updateTcb_findsKey _ hRT2 ((hF2 _).trans hFR), hF2]; exact hFR
  · exact updateTcb_storeLeaves _ hRT2 ((hF2 _).trans hFR) hL2


/-- What a blocking send asks of its send queue's tail: none, or an unreserved
thread stored as a TCB -- the specification's enqueue refuses any other. -/
@[inline] def sendTailWritable (st : SystemState) (tail? : Option SeLe4n.ThreadId) : Bool :=
  match tail? with
  | none => true
  | some p => !p.isReserved && (st.getTcb? p).isSome

theorem enqueuesInPlace_of_writable (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (tid : SeLe4n.ThreadId) (rt : TCB) (tail? : Option SeLe4n.ThreadId)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hR : st.objects[tid.toObjId]? = some (.tcb rt))
    (hRes : tid.isReserved = false)
    (hTl : sendTailWritable st tail? = true) (hNe : tail? ≠ some tid) :
    enqueuesInPlace st endpointId tid tail? = true := by
  have hRT : st.getTcb? tid = some rt := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hR
  unfold enqueuesInPlace
  rw [show storeLeavesIndexAndTypes st endpointId .endpoint = true by
    unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hE]; rfl]
  simp only [hRes, Bool.not_false, Bool.true_and,
    storeLeavesIndexAndTypes_of_getTcb? hRT, ObjectStore.findsKey_of_getElem? hR,
    ObjectStore.findsKey_of_getElem? hE]
  unfold sendTailWritable at hTl
  cases tail? with
  | none => rfl
  | some p =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hTl
    obtain ⟨hRp, hSp⟩ := hTl
    obtain ⟨pt, hTp⟩ := Option.isSome_iff_exists.mp hSp
    simp only [hRp, Bool.not_false, Bool.true_and, hSp, Bool.and_true,
      storeLeavesIndexAndTypes_of_getTcb? hTp,
      ObjectStore.findsKey_of_getElem? ((SystemState.getTcb?_eq_some_iff _ _ _).mp hTp)]
    simpa using fun h => hNe (by rw [h])

theorem endpointEnqueue_writable_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (rt : TCB)
    (tail? : Option SeLe4n.ThreadId)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hTail : (if isReceiveQ then ep.receiveQ else ep.sendQ).tail = tail?)
    (hR : st.objects[tid.toObjId]? = some (.tcb rt))
    (hA : enqueueAdmits rt = true) (hRes : tid.isReserved = false)
    (hTl : sendTailWritable st tail? = true) :
    endpointQueueEnqueue endpointId isReceiveQ tid st =
        .ok (storeEndpointEnqueue st endpointId isReceiveQ tid tail?) ∧
      (storeEndpointEnqueue st endpointId isReceiveQ tid tail?).getTcb? tid =
        some (enqueueLinks tail? rt) ∧
      (storeEndpointEnqueue st endpointId isReceiveQ tid tail?).objects.findsKey
        tid.toObjId = true ∧
      storeLeavesIndexAndTypes (storeEndpointEnqueue st endpointId isReceiveQ tid tail?)
        tid.toObjId .tcb = true := by
  by_cases hA' : tail? = some tid
  · subst hA'
    exact endpointEnqueue_alias_eq st endpointId ep isReceiveQ tid rt hE hTail hR hA hRes
  · exact endpointEnqueue_inPlace_eq st endpointId ep isReceiveQ tid rt tail? hE hTail hR hA
      (enqueuesInPlace_of_writable st endpointId ep tid rt tail? hE hR hRes hTl hA')

theorem sendBlock_writable_eq (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload) (executingCore : Concurrency.CoreId) (st : SystemState)
    (ep : Endpoint) (t : TCB)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hH : ep.receiveQ.head = none)
    (hR : st.objects[sender.toObjId]? = some (.tcb t))
    (hA : enqueueAdmits t = true) (hRes : sender.isReserved = false)
    (hTl : sendTailWritable st ep.sendQ.tail = true) :
    endpointSendDualOnCore endpointId sender payload executingCore st =
      (recordSendCap (removeRunnableOnCore (storeSendBlock st endpointId sender ep.sendTailCode)
        sender executingCore) sender payload.badge payload.grant payload.grantReply, .ok none) := by
  obtain ⟨hEnq, hT, hF, hL⟩ :=
    endpointEnqueue_writable_eq st endpointId ep false sender t ep.sendQ.tail hE rfl hR hA hRes hTl
  unfold endpointSendDualOnCore storeSendBlock
  rw [storeEndpointEnqueueCode_eq]
  rw [show SeLe4n.ThreadId.ofLinkCode ep.sendTailCode = ep.sendQ.tail from rfl]
  simp only [(SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE, hH, hEnq]
  generalize storeEndpointEnqueue st endpointId false sender ep.sendQ.tail = S at hT hF hL ⊢
  have h1 : storeTcbIpcStateAndMessage S sender (.blockedOnSend endpointId) none =
      .ok (S.updateTcb sender
        (fun t => TCB.setIpcState { t with pendingMessage := none } (.blockedOnSend endpointId))) :=
    modifyTcb_eq_updateTcb _ hRes hT hL
  rw [h1]


/-- What a blocking send asks of the state, read before it writes: the sender an
unreserved TCB that may be enqueued (`enqueueAdmits`) behind a writable tail. -/
@[inline] def sendBlockWritable (st : SystemState) (sender : SeLe4n.ThreadId)
    (tail? : Option SeLe4n.ThreadId) : Bool :=
  !sender.isReserved &&
    match st.getTcb? sender with
    | some t => enqueueAdmits t && sendTailWritable st tail?
    | none => false

/-- The refusal of a blocking send that is not writable: the enqueue's own. -/
@[inline] def sendBlockRefusal (st : SystemState) (sender : SeLe4n.ThreadId) : KernelError :=
  if sender.isReserved then .objectNotFound else
  match st.getTcb? sender with
  | some t =>
      if decide (t.ipcState = .ready) then
        if enqueueAdmits t then .objectNotFound else .illegalState
      else .alreadyWaiting
  | none => .objectNotFound

theorem endpointSendDualOnCore_block_refused (st : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (sender : SeLe4n.ThreadId)
    (payload : SendPayload) (executingCore : Concurrency.CoreId)
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = none)
    (hW : sendBlockWritable st sender ep.sendQ.tail = false) :
    endpointSendDualOnCore endpointId sender payload executingCore st =
      (st, .error (sendBlockRefusal st sender)) := by
  have hE' := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
  unfold endpointSendDualOnCore sendBlockRefusal
  simp only [hE, hH]
  unfold endpointQueueEnqueue
  simp only [SystemState.getObject?, hE']
  unfold sendBlockWritable at hW
  cases hR : sender.isReserved with
  | true => simp [lookupTcb, hR]
  | false =>
    rw [hR] at hW
    simp only [Bool.not_false, Bool.true_and] at hW
    cases hT : st.getTcb? sender with
    | none => simp [lookupTcb, hR, hT]
    | some t =>
      rw [hT] at hW
      have hLook : lookupTcb st sender = some t := by simp [lookupTcb, hR, hT]
      simp only [hLook, Bool.false_eq_true, ↓reduceIte]
      by_cases hRdy : t.ipcState = .ready
      · simp only [hRdy, decide_true, ne_eq, not_true_eq_false, ↓reduceIte]
        cases hA : enqueueAdmits t with
        | false =>
          have hL : (t.queuePPrev.isSome || t.queuePrev.isSome || t.queueNext.isSome) = true := by
            simp only [enqueueAdmits, hRdy, decide_true, Bool.true_and, Bool.and_eq_false_iff,
              ne_eq, beq_eq_false_iff_ne] at hA
            simp only [TCB.queuePPrev, TCB.queuePrev, TCB.queueNext]
            generalize t.queuePPrevTag = a at *
            generalize t.queuePrevCode = b at *
            generalize t.queueNextCode = c at *
            rcases a with _ | _ | _ <;> rcases b with _ | b <;> rcases c with _ | c <;>
              simp_all [SeLe4n.ThreadId.ofLinkCode, QueuePPrev.ofTag]
          simp only [hL, ↓reduceIte, Bool.false_eq_true]
        | true =>
          simp only [hA, Bool.true_and] at hW
          have hL : (t.queuePPrev.isSome || t.queuePrev.isSome || t.queueNext.isSome) = false := by
            simp only [enqueueAdmits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hA
            obtain ⟨⟨⟨_, hPP⟩, hPv⟩, hNx⟩ := hA
            simp only [TCB.queuePPrev, TCB.queuePrev, TCB.queueNext]
            rw [hPP, hPv, hNx]; rfl
          simp only [hL, Bool.false_eq_true, ↓reduceIte]
          unfold sendTailWritable at hW
          cases hTl : ep.sendQ.tail with
          | none => simp only [hTl] at hW; cases hW
          | some p =>
            simp only [hTl] at hW
            have hLp : lookupTcb st p = none := by
              unfold lookupTcb
              cases hRp : p.isReserved with
              | true => rfl
              | false =>
                simp only [hRp, Bool.not_false, Bool.true_and, Option.isSome_eq_false_iff,
                  Option.isNone_iff_eq_none] at hW
                simpa using hW
            simp only [hLp]
      · simp only [hRdy, decide_false, ne_eq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true]
/-- `sendNextWritable` asked of the successor's link **code**: a code names no
reserved thread, so only its TCB is asked for (`sendNextWritableCode_eq`). -/
@[inline] def sendNextWritableCode (st : SystemState) (nextCode : UInt64) : Bool :=
  if nextCode = 0 then true else (st.getTcb? (⟨nextCode⟩ : SeLe4n.ThreadId)).isSome

theorem sendNextWritableCode_eq (st : SystemState) (nextCode : UInt64) :
    sendNextWritableCode st nextCode =
      sendNextWritable st (SeLe4n.ThreadId.ofLinkCode nextCode) := by
  by_cases h : nextCode = 0
  · subst h; rfl
  · simp [sendNextWritableCode, sendNextWritable, SeLe4n.ThreadId.ofLinkCode,
      SeLe4n.ThreadId.isReserved, h]

/-- `sendTailWritable` asked of the tail's link **code** (`sendTailWritableCode_eq`). -/
@[inline] def sendTailWritableCode (st : SystemState) (tailCode : UInt64) : Bool :=
  if tailCode = 0 then true else (st.getTcb? (⟨tailCode⟩ : SeLe4n.ThreadId)).isSome

theorem sendTailWritableCode_eq (st : SystemState) (tailCode : UInt64) :
    sendTailWritableCode st tailCode =
      sendTailWritable st (SeLe4n.ThreadId.ofLinkCode tailCode) := by
  by_cases h : tailCode = 0
  · subst h; rfl
  · simp [sendTailWritableCode, sendTailWritable, SeLe4n.ThreadId.ofLinkCode,
      SeLe4n.ThreadId.isReserved, h]

end SeLe4n.Kernel
