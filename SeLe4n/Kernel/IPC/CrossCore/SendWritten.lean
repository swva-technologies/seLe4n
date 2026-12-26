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

WS-WQ: the writable checks ask only what the specification's pop and enqueue
ask of the threads.  A ring's writes need no guard of their own: each maps one
TCB cell where it stands, and the endpoint, found in the store, is rewritten
where it stands (`sendWakesInPlace_of_endpoint`, `enqueuesInPlace_of_endpoint`).
-/

namespace SeLe4n.Kernel
open SeLe4n.Model

/-- A rendezvous over a stored endpoint with an unreserved head writes in place. -/
theorem sendWakesInPlace_of_endpoint (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (head : SeLe4n.ThreadId)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hRes : head.isReserved = false) :
    sendWakesInPlace st endpointId head = true := by
  unfold sendWakesInPlace
  rw [show storeLeavesIndexAndTypes st endpointId .endpoint = true by
    unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hE]; rfl]
  simp only [hRes, Bool.not_false, Bool.true_and, ObjectStore.findsKey_of_getElem? hE]

/-- An enqueue onto a stored endpoint of an unreserved thread writes in place. -/
theorem enqueuesInPlace_of_endpoint (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (tid : SeLe4n.ThreadId)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hRes : tid.isReserved = false) :
    enqueuesInPlace st endpointId tid = true := by
  unfold enqueuesInPlace
  rw [show storeLeavesIndexAndTypes st endpointId .endpoint = true by
    unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hE]; rfl]
  simp only [hRes, Bool.not_false, Bool.true_and, ObjectStore.findsKey_of_getElem? hE]

theorem sendRendezvous_writable_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (head : SeLe4n.ThreadId) (ht : TCB) (msg : IpcMessage)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hH : ep.recvHead = some head)
    (hT : st.objects[head.toObjId]? = some (.tcb ht))
    (hRes : head.isReserved = false) :
    (match endpointQueuePopHead endpointId true st with
      | .error _ => none
      | .ok (r, _, st') =>
          match storeTcbReceiveComplete st' r (some msg) with
          | .error _ => none
          | .ok st'' => some (r, st''))
      = some (head, storeSendRendezvous st endpointId head msg) :=
  sendRendezvous_inPlace_eq st endpointId ep head ht msg hE hH hT
    (sendWakesInPlace_of_endpoint st endpointId ep head hE hRes)

/-- What a send rendezvous asks of the state, read before it writes: the sender
stored as a TCB and the receive side's first waiter an unreserved TCB.  Where it
fails the specification's send refuses with `objectNotFound`
(`endpointSendDualOnCore_rendezvous_refused`). -/
@[inline] def sendRendezvousWritable (st : SystemState) (sender r : SeLe4n.ThreadId) : Bool :=
  (st.getTcb? sender).isSome && !r.isReserved && (st.getTcb? r).isSome

theorem endpointSendDualOnCore_rendezvous_writable (st : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (sender r : SeLe4n.ThreadId) (rt : TCB)
    (payload : SendPayload) (executingCore : Concurrency.CoreId)
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.recvHead = some r)
    (hT : st.getTcb? r = some rt) (hS : (st.getTcb? sender).isSome = true)
    (hRes : r.isReserved = false) :
    endpointSendDualOnCore endpointId sender payload executingCore st =
      ((wakeThread (storeSendRendezvous st endpointId r
          (sendPayloadMessage st sender payload)) r executingCore).1,
        .ok (wakeThread (storeSendRendezvous st endpointId r
          (sendPayloadMessage st sender payload)) r executingCore).2) := by
  obtain ⟨sTcb, hSTcb⟩ := Option.isSome_iff_exists.mp hS
  have h := sendRendezvous_writable_eq st endpointId ep r rt
    (sendPayloadMessage st sender payload)
    ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE) hH
    ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hRes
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
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.recvHead = some r)
    (hW : sendRendezvousWritable st sender r = false) :
    endpointSendDualOnCore endpointId sender payload executingCore st =
      (st, .error .objectNotFound) := by
  have hE' := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
  have hH' : ep.headOf true = some r := hH
  unfold endpointSendDualOnCore
  simp only [hE, hH]
  cases hS : st.getTcb? sender with
  | none => rfl
  | some sTcb =>
    simp only
    unfold sendRendezvousWritable at hW
    rw [hS] at hW
    have hLook : lookupTcb st r = none := by
      unfold lookupTcb
      cases hR : r.isReserved with
      | true => rfl
      | false =>
        rw [hR] at hW
        simp only [Option.isSome_some, Bool.not_false, Bool.true_and,
          Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hW
        simp [hW]
    unfold endpointQueuePopHead
    simp only [SystemState.getObject?, hE', hH', hLook]

theorem endpointEnqueue_writable_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (rt : TCB)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hR : st.objects[tid.toObjId]? = some (.tcb rt))
    (hA : enqueueAdmits rt = true) (hSide : enqueueSideAdmits ep isReceiveQ = true)
    (hRes : tid.isReserved = false) :
    endpointQueueEnqueue endpointId isReceiveQ tid st =
        .ok (storeEndpointEnqueue st endpointId isReceiveQ tid ep.waitHeadCode) ∧
      (∃ rt', (storeEndpointEnqueue st endpointId isReceiveQ tid ep.waitHeadCode).getTcb? tid =
        some rt' ∧ tcbNtfnLinkRewrite rt' rt) ∧
      (storeEndpointEnqueue st endpointId isReceiveQ tid ep.waitHeadCode).objects.findsKey
        tid.toObjId = st.objects.findsKey tid.toObjId ∧
      (∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
        storeLeavesIndexAndTypes (storeEndpointEnqueue st endpointId isReceiveQ tid
          ep.waitHeadCode) id ty = true) :=
  endpointEnqueue_inPlace_eq st endpointId ep isReceiveQ tid rt hE hR hA hSide
    (enqueuesInPlace_of_endpoint st endpointId ep tid hE hRes)

theorem sendBlock_writable_eq (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload) (executingCore : Concurrency.CoreId) (st : SystemState)
    (ep : Endpoint) (t : TCB)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hH : ep.recvHead = none)
    (hR : st.objects[sender.toObjId]? = some (.tcb t))
    (hA : enqueueAdmits t = true) (hRes : sender.isReserved = false) :
    endpointSendDualOnCore endpointId sender payload executingCore st =
      (recordSendCap (removeRunnableOnCore (storeSendBlock st endpointId sender ep.waitHeadCode)
        sender executingCore) sender payload.badge payload.grant payload.grantReply, .ok none) := by
  obtain ⟨hEnq, ⟨rt', hT, _⟩, _, hL⟩ :=
    endpointEnqueue_writable_eq st endpointId ep false sender t hE hR hA
      (enqueueSideAdmits_send_of_recvHead_none hH) hRes
  have hL' := hL (storeLeavesIndexAndTypes_of_getTcb?
    ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hR))
  unfold endpointSendDualOnCore storeSendBlock
  simp only [(SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE, hH, hEnq]
  generalize storeEndpointEnqueue st endpointId false sender ep.waitHeadCode = S at hT hL' ⊢
  have h1 : storeTcbIpcStateAndMessage S sender (.blockedOnSend endpointId) none =
      .ok (S.updateTcb sender
        (fun t => TCB.setIpcState { t with pendingMessage := none } (.blockedOnSend endpointId))) :=
    modifyTcb_eq_updateTcb _ hRes hT hL'
  rw [h1]

/-- What a blocking send asks of the state, read before it writes: the sender an
unreserved TCB that may be enqueued (`enqueueAdmits`). -/
@[inline] def sendBlockWritable (st : SystemState) (sender : SeLe4n.ThreadId) : Bool :=
  !sender.isReserved &&
    match st.getTcb? sender with
    | some t => enqueueAdmits t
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
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.recvHead = none)
    (hW : sendBlockWritable st sender = false) :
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
      · have hNx : t.waitNextCode ≠ 0 := by
          simp only [enqueueAdmits, hRdy, decide_true, Bool.true_and, beq_eq_false_iff_ne] at hW
          exact hW
        simp [hRdy, hNx, enqueueAdmits]
      · simp only [hRdy, decide_false, ne_eq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true]

end SeLe4n.Kernel
