/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.CrossCore.SendWritten
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallDonatingInPlace
import SeLe4n.Kernel.IPC.CrossCore.LongCallInPlace
import SeLe4n.Kernel.IPC.CrossCore.EndpointReceiveInPlace
import SeLe4n.Kernel.IPC.CrossCore.ReceiveHandoffRefusal

/-!
# A call, decided on the state it is handed

The compiled call arm runs no part of the specification's call
(`endpointCallOnCore`, `endpointCallCrossCoreDispatch`).  A call that links its
caller to the reply object a waiting server stashed reads, before any write,
whether the call refuses (`callLinkRefusal?`); where it does not, it writes the
rendezvous in place (`storeCallRendezvous`), whatever the queue's shape: no
in-place guard is asked, because a call the specification completes is the
rendezvous written in place (`endpointCallOnCore_link_ok_eq`).
-/

namespace SeLe4n.Kernel
open SeLe4n.Model

/-- An object rewrite that rewrites endpoints to endpoints and leaves every
other object as it is keeps every reply object and scheduling context. -/
theorem modifyObject_popEndpoint_objects (X : SystemState) (k : SeLe4n.ObjId)
    (isReceiveQ : Bool) (c : Nat) (x : SeLe4n.ObjId)
    (hx : ∀ e, X.objects[x]? ≠ some (.endpoint e)) :
    (X.modifyObject k (popEndpoint isReceiveQ c)).objects[x]? = X.objects[x]? := by
  unfold SystemState.modifyObject
  cases h : X.objects[k]? with
  | none => rw [ObjectStore.modify_of_getElem?_none h]
  | some o =>
    rw [ObjectStore.modify_of_getElem? h]
    have hF := ObjectStore.findsKey_of_getElem? h
    by_cases e : k = x
    · subst e
      rw [ObjectStore.getElem?_insert_self_of_findsKey _ hF, h]
      cases o with
      | endpoint ep => exact absurd h (hx ep)
      | _ => rfl
    · rw [ObjectStore.getElem?_insert_ne_of_findsKey _ _ hF e]

/-- The pop keeps every reply object. -/
theorem getReply?_storePopHead (st : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (head : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) :
    (storePopHead st endpointId isReceiveQ head next).getReply? rid = st.getReply? rid := by
  unfold storePopHead
  dsimp only
  rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getReply?_mapTcbInPlace]
  have hM : (st.modifyObject endpointId
      (popEndpoint isReceiveQ (ThreadId.linkCode next))).getReply? rid = st.getReply? rid := by
    unfold SystemState.getReply?
    by_cases hx : ∀ e, st.objects[rid.toObjId]? ≠ some (.endpoint e)
    · rw [modifyObject_popEndpoint_objects _ _ _ _ _ hx]
    · simp only [ne_eq, Classical.not_forall, Classical.not_not] at hx
      obtain ⟨e, he⟩ := hx
      rw [he]
      unfold SystemState.modifyObject
      cases h : st.objects[endpointId]? with
      | none => rw [ObjectStore.modify_of_getElem?_none h, he]
      | some o =>
        rw [ObjectStore.modify_of_getElem? h]
        have hF := ObjectStore.findsKey_of_getElem? h
        by_cases ek : endpointId = rid.toObjId
        · subst ek
          rw [ObjectStore.getElem?_insert_self_of_findsKey _ hF]
          rw [h] at he; cases he
          unfold popEndpoint
          cases isReceiveQ <;> rcases ThreadId.linkCode next with _ | _ <;> rfl
        · rw [ObjectStore.getElem?_insert_ne_of_findsKey _ _ hF ek, he]
  cases next with
  | none => exact hM
  | some n =>
    show ((st.modifyObject endpointId (popEndpoint isReceiveQ (ThreadId.linkCode (some n)))).updateTcb
      n tcbAsQueueHead).getReply? rid = _
    rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getReply?_mapTcbInPlace, hM]

/-- **The receive queue's pop succeeds where its writes can be made**: an
unreserved head stored as a thread, and a successor the pop can write
(`sendNextWritable`), the head its own successor included. -/
theorem popReceive_writable (st : SystemState) (endpointId : SeLe4n.ObjId) (ep : Endpoint)
    (r : SeLe4n.ThreadId) (rt : TCB)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.receiveQ.head = some r)
    (hT : st.getTcb? r = some rt) (hRes : r.isReserved = false)
    (hNx : sendNextWritable st rt.queueNext = true) :
    endpointQueuePopHead endpointId true st =
      .ok (r, rt, storePopHead st endpointId true r rt.queueNext) := by
  have h := sendRendezvous_writable_eq st endpointId ep r rt
    { registers := #[], badge := none } hE hH
    ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hRes hNx
  revert h
  cases hPop : endpointQueuePopHead endpointId true st with
  | error e => intro h; cases h
  | ok v =>
    obtain ⟨r', t', P⟩ := v
    intro _
    obtain ⟨hT', hP⟩ := popHead_ok_eq hPop
    have hr : r = r' := by
      have := popHead_ok_head (ep := ep) hE hPop
      simp only [↓reduceIte, hH] at this
      exact Option.some.inj this
    subst hr
    rw [hT] at hT'; cases hT'
    rw [hP]

/-- **The receive queue's pop refuses where its writes cannot be made**, with
`objectNotFound`: a reserved head, a head stored as no thread, or a successor
the pop cannot write. -/
theorem popReceive_refused (st : SystemState) (endpointId : SeLe4n.ObjId) (ep : Endpoint)
    (r : SeLe4n.ThreadId)
    (hE' : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.receiveQ.head = some r)
    (hW : (!r.isReserved && match st.getTcb? r with
      | some rt => sendNextWritable st rt.queueNext
      | none => false) = false) :
    endpointQueuePopHead endpointId true st = .error .objectNotFound := by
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
      simp only [Bool.not_false, Bool.true_and] at hW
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

/-- **The call's writes up to the caller's store keep what they do not
write**: every projection of a thread that the pop's two link writes, the
server's store and the run links leave as they are reads the same after the
server is woken as before the pop. -/
theorem callWoken_map {α : Type} (p : TCB → α) (st : SystemState) (endpointId : SeLe4n.ObjId)
    (r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (msg : IpcMessage)
    (core : Concurrency.CoreId) (x : SeLe4n.ThreadId)
    (hq1 : ∀ t, p (tcbAsQueueHead t) = p t) (hq2 : ∀ t, p (tcbOffQueue t) = p t)
    (hrun : ∀ u : TCB, p u.withoutRunLinks = p u)
    (hrecv : ∀ t, p (callReceiverTcb msg t) = p t) :
    ((wakeThread ((storePopHead st endpointId true r next).updateTcb r (callReceiverTcb msg))
        r core).1.getTcb? x).map p = (st.getTcb? x).map p := by
  generalize hS2 : (storePopHead st endpointId true r next).updateTcb r (callReceiverTcb msg) = S2
  have hS2x : (S2.getTcb? x).map p = (st.getTcb? x).map p := by
    rw [← hS2, getTcb?_updateTcb_map _ _ _ _ _ hrecv]
    exact getTcb?_storePopHead_map _ _ _ _ _ _ _ hq1 hq2
  cases hT2 : S2.getTcb? r with
  | none =>
    have hW : (wakeThread S2 r core).1 = S2 := by
      show enqueueRunnableOnCore S2 (determineTargetCore S2 r) r = S2
      unfold enqueueRunnableOnCore
      rw [SystemState.getTcbWitnessed?_eq_none hT2]
    rw [hW, hS2x]
  | some t2 =>
    have hRdy : t2.ipcState = .ready := by
      have hM : (S2.getTcb? r).map TCB.ipcState =
          ((storePopHead st endpointId true r next).getTcb? r).map
            (fun t => (callReceiverTcb msg t).ipcState) := by
        rw [← hS2, SystemState.updateTcb_eq_mapTcbInPlace, SystemState.mapTcbInPlace_getTcb?_self,
          Option.map_map]; rfl
      rw [hT2] at hM
      revert hM
      cases (storePopHead st endpointId true r next).getTcb? r <;>
        simp [callReceiverTcb]
    have hA := enqueueRunnableOnCore_agree_of_findsKey S2 (determineTargetCore S2 r) r t2 hT2
      hRdy (ObjectStore.findsKey_of_getElem? ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT2))
    rw [show (wakeThread S2 r core).1 = enqueueRunnableOnCore S2 (determineTargetCore S2 r) r
      from rfl, TCB.map_proj_eq_of_map_withoutRunLinks_eq p (hA.getTcb? x) hrun, hS2x]

/-- The call's writes before the link keep the server's stash: the pop moves
queue links, the server's store its message and state, the wake its run links,
and the caller's store another thread's record. -/
theorem callLink_stash_kept (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (msg : IpcMessage)
    (core : Concurrency.CoreId) (e : ThreadIpcState) (hNe : caller ≠ r) :
    let S2 := (storePopHead st endpointId true r next).updateTcb r (callReceiverTcb msg)
    (((wakeThread S2 r core).1.updateTcb caller
        (fun t => TCB.setIpcState { t with pendingMessage := none } e)).getTcb? r).map
        TCB.pendingReceiveReply = (st.getTcb? r).map TCB.pendingReceiveReply := by
  intro S2
  rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getTcb?_mapTcbInPlace,
    if_neg hNe]
  exact callWoken_map _ _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- The call's writes up to the caller's store keep every reply object. -/
theorem callWoken_getReply? (st : SystemState) (endpointId : SeLe4n.ObjId)
    (r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (msg : IpcMessage)
    (core : Concurrency.CoreId) (rid : SeLe4n.ReplyId) :
    (wakeThread ((storePopHead st endpointId true r next).updateTcb r (callReceiverTcb msg))
        r core).1.getReply? rid = st.getReply? rid := by
  generalize hS2 : (storePopHead st endpointId true r next).updateTcb r (callReceiverTcb msg) = S2
  have hS2x : S2.getReply? rid = st.getReply? rid := by
    rw [← hS2, SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getReply?_mapTcbInPlace,
      getReply?_storePopHead]
  cases hT2 : S2.getTcb? r with
  | none =>
    have hW : (wakeThread S2 r core).1 = S2 := by
      show enqueueRunnableOnCore S2 (determineTargetCore S2 r) r = S2
      unfold enqueueRunnableOnCore
      rw [SystemState.getTcbWitnessed?_eq_none hT2]
    rw [hW, hS2x]
  | some t2 =>
    have hRdy : t2.ipcState = .ready := by
      have hM : (S2.getTcb? r).map TCB.ipcState =
          ((storePopHead st endpointId true r next).getTcb? r).map
            (fun t => (callReceiverTcb msg t).ipcState) := by
        rw [← hS2, SystemState.updateTcb_eq_mapTcbInPlace, SystemState.mapTcbInPlace_getTcb?_self,
          Option.map_map]; rfl
      rw [hT2] at hM
      revert hM
      cases (storePopHead st endpointId true r next).getTcb? r <;>
        simp [callReceiverTcb]
    have hA := enqueueRunnableOnCore_agree_of_findsKey S2 (determineTargetCore S2 r) r t2 hT2
      hRdy (ObjectStore.findsKey_of_getElem? ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT2))
    rw [show (wakeThread S2 r core).1 = enqueueRunnableOnCore S2 (determineTargetCore S2 r) r
      from rfl, ← hS2x]
    unfold SystemState.getReply?
    cases h : S2.objects[rid.toObjId]? with
    | none =>
      cases h' : (enqueueRunnableOnCore S2 (determineTargetCore S2 r) r).objects[rid.toObjId]? with
      | none => rfl
      | some o =>
        cases o with
        | reply rp => rw [hA.get_reply_iff.mp h'] at h; cases h
        | _ => rfl
    | some o =>
      cases o with
      | reply rp => rw [hA.get_reply_iff.mpr h]
      | _ =>
        cases h' : (enqueueRunnableOnCore S2 (determineTargetCore S2 r) r).objects[rid.toObjId]? with
        | none => rfl
        | some o' =>
          cases o' with
          | reply rp => rw [hA.get_reply_iff.mp h'] at h; cases h
          | _ => rfl

/-- **What a linking call refuses**, read before any write, in the order the
specification meets it: the pop (a reserved server, or a successor it cannot
write), the caller stored as no thread, a caller that is its own server, a
reply object the link cannot take, and a caller already holding a reply. -/
@[inline] def callLinkRefusal? (st : SystemState) (caller r : SeLe4n.ThreadId) (rt : TCB)
    (rid : SeLe4n.ReplyId) : Option KernelError :=
  if r.isReserved || !sendNextWritable st rt.queueNext then some .objectNotFound
  else match lookupTcb st caller with
  | none => some .objectNotFound
  | some ct =>
    if caller == r then some .illegalState
    else if !st.replyLinkable rid then some .replyCapInvalid
    else if ct.replyObject.isSome then some .replyCapInvalid
    else none

/-- **A linking call that succeeds wrote the rendezvous in place**: the server
popped and handed the message, woken on its home core, the caller blocked on
its reply and linked to the reply object the server stashed, the stash
cleared, the caller taken off its core and queued on the server's reply
waiters, each write in the specification's order.  No guard is asked: every
write succeeded, so each is the thread's rewrite in place, and a caller that is
the server's successor on the queue, or a server that is its own successor, is
written as the specification writes it.  The link's success says the caller is
another thread than the server (`linkServerStashedReply_ok_ne`). -/
theorem endpointCallOnCore_link_ok_eq {st S : SystemState} {endpointId : SeLe4n.ObjId}
    {ep : Endpoint} {caller r : SeLe4n.ThreadId} {rt : TCB} {rid : SeLe4n.ReplyId}
    {payload : SendPayload} {core : Concurrency.CoreId} {sgi : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = some r)
    (hT : st.getTcb? r = some rt) (hRid : rt.pendingReceiveReply = some rid)
    (hLk : callRendezvousLinks st r payload = true)
    (h : endpointCallOnCore endpointId caller payload core st = (S, .ok sgi)) :
    S = storeCallRendezvous st endpointId caller r rt.queueNext rid
        (sendPayloadMessage st caller payload) core ∧
      sgi = (wakeThread ((storePopHead st endpointId true r rt.queueNext).updateTcb r
        (callReceiverTcb (sendPayloadMessage st caller payload))) r core).2 ∧
      caller ≠ r ∧ r.isReserved = false ∧ caller.isReserved = false := by
  unfold endpointCallOnCore at h
  rw [hE] at h
  simp only [hH, hLk, ↓reduceIte] at h
  split at h
  · cases h
  · rename_i r' t' P hPop
    obtain ⟨hT', hP⟩ := popHead_ok_eq hPop
    have hr : r = r' := by
      have := popHead_ok_head ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE) hPop
      simp only [↓reduceIte, hH] at this
      exact Option.some.inj this
    subst hr
    rw [hT] at hT'; cases hT'
    subst hP
    split at h
    · cases h
    · rename_i S2 hS2
      split at h
      · cases h
      · rename_i S4 hS4
        split at h
        · cases h
        · rename_i _ S5 hL
          cases h
          unfold storeTcbIpcStateAndMessage at hS2 hS4
          obtain ⟨_, l4⟩ := modifyTcb_ok_lookup hS4
          obtain ⟨_, l2⟩ := modifyTcb_ok_lookup hS2
          have hRRes : r.isReserved = false := by
            unfold lookupTcb at l2; cases h : r.isReserved <;> simp_all
          have hCRes : caller.isReserved = false := by
            unfold lookupTcb at l4; cases h : caller.isReserved <;> simp_all
          have hNe := SystemState.linkServerStashedReply_ok_ne hL
          have e2 := modifyTcb_ok_eq hS2
          have e4 := modifyTcb_ok_eq hS4
          subst e2 e4
          have hC := SystemState.linkServerStashedReply_core hL
          unfold SystemState.linkServerStashedReplyCore at hC
          split at hC
          · cases hC
          rename_i rid' hRid'
          split at hC
          · cases hC
          rename_i S6 hL6
          have eL := linkCallerReply_ok_written hL6
          subst eL
          have hK := callLink_stash_kept st endpointId caller r rt.queueNext
            (sendPayloadMessage st caller payload) core
            (.blockedOnReply endpointId (some r)) hNe
          simp only [hT, Option.map_some, hRid] at hK
          have hK' := (Option.map_eq_some_iff.mp hK)
          obtain ⟨t4, hX, ht4⟩ := hK'
          have h1 : some rid' = some rid := by
            refine hRid'.symm.trans ?_
            exact (congrArg (fun o => Option.bind o TCB.pendingReceiveReply) hX).trans
              (by simp only [Option.bind_some, ht4])
          cases h1
          refine ⟨?_, rfl, hNe, hRRes, hCRes⟩
          · split at hC
            · rename_i hNo
              cases hC
              exact congrArg (fun X => (removeRunnableOnCore X caller core).linkReplyWaiter caller r)
                (SystemState.updateTcb_eq_self_of_none hNo _).symm
            · rename_i sT hST
              rw [storeObject_eq_storedState] at hC
              cases hC
              exact congrArg (fun X => (removeRunnableOnCore X caller core).linkReplyWaiter caller r)
                (storedState_tcb_eq_updateTcb hST (fun t => { t with pendingReceiveReplyCode := 0 }))

/-- **A linking call refuses as `callLinkRefusal?` reads**, off the state it is
handed. -/
theorem endpointCallOnCore_link_refusal {st : SystemState} {endpointId : SeLe4n.ObjId}
    {ep : Endpoint} {caller r : SeLe4n.ThreadId} {rt : TCB} {rid : SeLe4n.ReplyId}
    {payload : SendPayload} {core : Concurrency.CoreId}
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = some r)
    (hT : st.getTcb? r = some rt) (hRid : rt.pendingReceiveReply = some rid)
    (hLk : callRendezvousLinks st r payload = true) :
    refusalOf (endpointCallOnCore endpointId caller payload core st).2 =
      callLinkRefusal? st caller r rt rid := by
  have hE' := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
  unfold endpointCallOnCore callLinkRefusal?
  rw [hE]
  simp only [hH, hLk, ↓reduceIte]
  by_cases hW : (r.isReserved || !sendNextWritable st rt.queueNext) = true
  · rw [if_pos hW, popReceive_refused st endpointId ep r hE' hH (by
      rw [hT]; revert hW; cases r.isReserved <;> cases hN : sendNextWritable st rt.queueNext <;> simp [hN])]
    rfl
  rw [if_neg hW]
  have hRes : r.isReserved = false := by revert hW; cases r.isReserved <;> simp
  have hNx : sendNextWritable st rt.queueNext = true := by
    revert hW; cases sendNextWritable st rt.queueNext <;> simp
  rw [popReceive_writable st endpointId ep r rt hE' hH hT hRes hNx]
  dsimp only
  generalize hM : sendPayloadMessage st caller payload = msg
  -- The server's store.
  obtain ⟨u, hUg⟩ : ∃ u, (storePopHead st endpointId true r rt.queueNext).getTcb? r = some u := by
    have h := getTcb?_storePopHead_map (fun _ => ()) st endpointId true r rt.queueNext r
      (fun _ => rfl) (fun _ => rfl)
    rw [hT] at h
    cases h' : (storePopHead st endpointId true r rt.queueNext).getTcb? r with
    | none => rw [h'] at h; cases h
    | some u => exact ⟨u, rfl⟩
  have hU : lookupTcb (storePopHead st endpointId true r rt.queueNext) r = some u := by
    unfold lookupTcb; rw [hRes]; exact hUg
  rw [storeTcbIpcStateAndMessage_eq_stored hU]
  dsimp only
  rw [show storedState r.toObjId (.tcb (TCB.setIpcState { u with pendingMessage := some msg } .ready))
      (storePopHead st endpointId true r rt.queueNext) =
      (storePopHead st endpointId true r rt.queueNext).updateTcb r (callReceiverTcb msg) from
    storedState_tcb_eq_updateTcb hUg (callReceiverTcb msg)]
  have hWm := fun {α : Type} (p : TCB → α) x hq1 hq2 hrun hrecv =>
    callWoken_map p st endpointId r rt.queueNext msg core x hq1 hq2 hrun hrecv
  have hWr := callWoken_getReply? st endpointId r rt.queueNext msg core
  generalize hW : (wakeThread ((storePopHead st endpointId true r rt.queueNext).updateTcb r
    (callReceiverTcb msg)) r core).1 = W at hWm hWr
  -- The caller's store.
  have hWc := hWm (fun _ => ()) caller (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  cases hC : lookupTcb st caller with
  | none =>
    have hN : lookupTcb W caller = none := by
      unfold lookupTcb at hC ⊢
      split
      · rfl
      · rename_i hR
        rw [if_neg hR] at hC
        rw [hC] at hWc
        cases h : W.getTcb? caller with
        | none => rfl
        | some _ => rw [h] at hWc; cases hWc
    unfold storeTcbIpcStateAndMessage modifyTcb
    rw [hN]
    rfl
  | some ct =>
    have hCRes : caller.isReserved = false := by
      unfold lookupTcb at hC; cases h : caller.isReserved <;> simp_all
    have hCg : st.getTcb? caller = some ct := by
      unfold lookupTcb at hC; rw [hCRes] at hC; exact hC
    obtain ⟨c3, hC3g⟩ : ∃ c3, W.getTcb? caller = some c3 := by
      rw [hCg] at hWc
      cases h : W.getTcb? caller with
      | none => rw [h] at hWc; cases hWc
      | some c3 => exact ⟨c3, rfl⟩
    have hC3 : lookupTcb W caller = some c3 := by
      unfold lookupTcb; rw [hCRes]; exact hC3g
    have hRO3 : c3.replyObject = ct.replyObject := by
      have h := hWm TCB.replyObject caller (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl)
      rw [hC3g, hCg] at h
      exact Option.some.inj h
    rw [storeTcbIpcStateAndMessage_eq_stored hC3]
    dsimp only
    rw [show storedState caller.toObjId
        (.tcb (TCB.setIpcState { c3 with pendingMessage := none }
          (.blockedOnReply endpointId (some r)))) W =
        W.updateTcb caller (callCallerTcb endpointId r) from
      storedState_tcb_eq_updateTcb hC3g (callCallerTcb endpointId r)]
    by_cases hCR : caller = r
    · subst hCR
      unfold SystemState.linkServerStashedReply
      simp only [beq_self_eq_true, ↓reduceIte]
      rfl
    · rw [SystemState.linkServerStashedReply_of_ne _ hCR]
      have hCRb : (caller == r) = false := by simpa using hCR
      simp only [hCRb, Bool.false_eq_true, ↓reduceIte]
      -- The server's stash, kept to the link.
      have hS4r : (W.updateTcb caller (callCallerTcb endpointId r)).getTcb? r = W.getTcb? r := by
        rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getTcb?_mapTcbInPlace, if_neg hCR]
      have hWrit := hWm TCB.pendingReceiveReply r (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl)
      rw [hT, Option.map_some, hRid] at hWrit
      obtain ⟨t4, hX, ht4⟩ := Option.map_eq_some_iff.mp hWrit
      unfold SystemState.linkServerStashedReplyCore
      rw [hS4r, hX]
      simp only [Option.bind_some, ht4]
      -- The reply object, kept to the link.
      have hRp4 : (W.updateTcb caller (callCallerTcb endpointId r)).getReply? rid =
          st.getReply? rid := by
        rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getReply?_mapTcbInPlace, hWr]
      unfold SystemState.linkCallerReply SystemState.linkReply SystemState.replyLinkable
      rw [hRp4]
      cases hRp : st.getReply? rid with
      | none => rfl
      | some rp =>
        dsimp only
        by_cases hF : (rp.isFree && !rid.isReserved) = true
        · rw [if_pos hF, storeObject_eq_storedState]
          simp only [hF, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hRo4 := (SystemState.getReply?_eq_some_iff _ _ _).mp (hRp4.trans hRp)
          rw [getTcb?_storedState_nonTcb (fun _ h => by cases h) (fun _ h => by cases h) hRo4,
            SystemState.updateTcb_eq_mapTcbInPlace, SystemState.mapTcbInPlace_getTcb?_self, hC3g,
            Option.map_some]
          dsimp only
          have hRO : (callCallerTcb endpointId r c3).replyObject = ct.replyObject := hRO3
          rw [hRO]
          cases ct.replyObject with
          | none =>
            simp only [Option.isNone_none, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
              storeObject_eq_storedState]
            split
            · rename_i heq
              split at heq
              · cases heq
              · cases heq
            · rfl
          | some _ => rfl
        · rw [if_neg hF]
          simp only [hF, Bool.not_false, ↓reduceIte]
          rfl

end SeLe4n.Kernel
