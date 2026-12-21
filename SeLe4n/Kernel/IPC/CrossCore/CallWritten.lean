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
import SeLe4n.Kernel.IPC.CrossCore.ReceiveCallHandoff
import SeLe4n.Kernel.IPC.CrossCore.ReceiveCallDonatingInPlace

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
    (isReceiveQ : Bool) (c : UInt64) (x : SeLe4n.ObjId)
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

/-! ## What the call's donation reads after the rendezvous -/

/-- What a call's donation reads of an object other than the caller and the
reply it links: a thread's binding, a scheduling context whole, anything else
by kind. -/
noncomputable def callDonationView : KernelObject →
    (SchedContextBinding ⊕ SchedContext) ⊕ KernelObjectType
  | .tcb t => .inl (.inl t.schedContextBinding)
  | .schedContext sc => .inl (.inr sc)
  | o => .inr o.objectType

/-- A typed thread write keeps what `f` reads when its update does. -/
theorem agreeUnder_updateTcb {α : Type} (f : KernelObject → α) (st : SystemState)
    (tid : SeLe4n.ThreadId) {g : TCB → TCB} (hg : ∀ t, f (.tcb (g t)) = f (.tcb t)) :
    agreeUnder f (st.updateTcb tid g) st := by
  cases hT : st.getTcb? tid with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact fun _ => rfl
  | some t =>
    rw [SystemState.updateTcb_eq_of_some hT]
    intro x
    show ((st.objects.insert tid.toObjId (.tcb (g t)))[x]?).map _ = _
    rw [ObjectStore.getElem?_insert']
    by_cases hE : tid.toObjId = x
    · subst hE
      simp only [beq_self_eq_true, ↓reduceIte, Option.map_some,
        (SystemState.getTcb?_eq_some_iff st tid t).mp hT, hg]
    · simp only [beq_iff_eq, hE, ↓reduceIte]

/-- An object rewrite keeps what `f` reads when the rewrite does. -/
theorem agreeUnder_modifyObject {α : Type} (f : KernelObject → α) (st : SystemState)
    (k : SeLe4n.ObjId) {F : KernelObject → KernelObject} (hF : ∀ o, f (F o) = f o) :
    agreeUnder f (st.modifyObject k F) st := by
  intro x
  unfold SystemState.modifyObject
  cases h : st.objects[k]? with
  | none => rw [ObjectStore.modify_of_getElem?_none h]
  | some o =>
    rw [ObjectStore.modify_of_getElem? h]
    have hFk := ObjectStore.findsKey_of_getElem? h
    by_cases e : k = x
    · subst e
      rw [ObjectStore.getElem?_insert_self_of_findsKey _ hFk, h]
      simp only [Option.map_some, hF]
    · rw [ObjectStore.getElem?_insert_ne_of_findsKey _ _ hFk e]

/-- What the hand-off reads decides what the call's donation reads. -/
theorem agreeUnder_callDonationView_of_handoff {s' s : SystemState}
    (h : handoffReadsKept s' s) : agreeUnder callDonationView s' s := by
  intro x
  have hx := h x
  cases h1 : s'.objects[x]? with
  | none => rw [h1] at hx; cases h2 : s.objects[x]? <;> simp_all
  | some o' =>
    cases h2 : s.objects[x]? with
    | none => rw [h1, h2] at hx; cases hx
    | some o =>
      rw [h1, h2] at hx
      simp only [Option.map_some, Option.some.injEq] at hx ⊢
      cases o' <;> cases o <;> first | rfl | (simp only [handoffView] at hx; cases hx; done) |
        (simp only [handoffView, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hx
         simp only [callDonationView, hx]) |
        (simp only [handoffView, Sum.inl.injEq, Sum.inr.injEq] at hx; rw [hx]) |
        (simp only [handoffView] at hx; cases hx; rfl)

/-- What the call's donation reads decides what a scheduling-context read sees. -/
theorem agreeUnder_scView_of_callDonationView {s' s : SystemState}
    (h : agreeUnder callDonationView s' s) : agreeUnder scView s' s := by
  intro x
  have hx := h x
  cases h1 : s'.objects[x]? with
  | none => rw [h1] at hx; cases h2 : s.objects[x]? <;> simp_all
  | some o' =>
    cases h2 : s.objects[x]? with
    | none => rw [h1, h2] at hx; cases hx
    | some o =>
      rw [h1, h2] at hx
      simp only [Option.map_some, Option.some.injEq] at hx ⊢
      cases o' <;> cases o <;> first | rfl | (simp only [callDonationView] at hx; cases hx; done) |
        (simp only [callDonationView, Sum.inl.injEq, Sum.inr.injEq] at hx; rw [hx]) |
        (simp only [callDonationView] at hx; cases hx; rfl)

/-- What the call's donation reads decides each object's kind. -/
theorem kindsAgree_of_callDonationView {s' s : SystemState}
    (h : agreeUnder callDonationView s' s) : kindsAgree s' s := by
  intro x
  have hx := h x
  cases h1 : s'.objects[x]? with
  | none => rw [h1] at hx; cases h2 : s.objects[x]? <;> simp_all
  | some o' =>
    cases h2 : s.objects[x]? with
    | none => rw [h1, h2] at hx; cases hx
    | some o =>
      rw [h1, h2] at hx
      simp only [Option.map_some, Option.some.injEq] at hx ⊢
      cases o' <;> cases o <;> first | rfl | (simp only [callDonationView] at hx; cases hx; done) |
        (simp only [callDonationView, Sum.inr.injEq] at hx; exact hx) |
        (simp only [callDonationView] at hx; cases hx; rfl)

/-- **The call's writes up to the caller's store keep what its donation reads
of every object**: the pop moves queue links, the server's store its message
and state, the wake its run links. -/
theorem callWoken_callDonationView (st : SystemState) (endpointId : SeLe4n.ObjId)
    (r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (msg : IpcMessage)
    (core : Concurrency.CoreId) :
    agreeUnder callDonationView
      (wakeThread ((storePopHead st endpointId true r next).updateTcb r (callReceiverTcb msg))
        r core).1 st := by
  rw [wakeThread_state_eq_enqueue]
  have k0 : agreeUnder callDonationView (storePopHead st endpointId true r next) st := by
    unfold storePopHead
    dsimp only
    have k1 := agreeUnder_modifyObject callDonationView st endpointId
      (F := popEndpoint true (ThreadId.linkCode next))
      (fun o => by cases o <;> first | rfl | (simp only [popEndpoint]; split <;> rfl))
    cases next with
    | none =>
      exact (agreeUnder_updateTcb callDonationView
        (st.modifyObject endpointId (popEndpoint true (ThreadId.linkCode none))) r
        (g := tcbOffQueue) (fun _ => rfl)).trans k1
    | some n =>
      exact (agreeUnder_updateTcb callDonationView
        ((st.modifyObject endpointId (popEndpoint true (ThreadId.linkCode (some n)))).updateTcb n
          tcbAsQueueHead) r (g := tcbOffQueue) (fun _ => rfl)).trans
        ((agreeUnder_updateTcb callDonationView _ n (g := tcbAsQueueHead) (fun _ => rfl)).trans k1)
  generalize hS1 : storePopHead st endpointId true r next = S1 at k0
  have k2 : agreeUnder callDonationView (S1.updateTcb r (callReceiverTcb msg)) st :=
    (agreeUnder_updateTcb callDonationView _ r (g := callReceiverTcb msg) (fun _ => rfl)).trans k0
  generalize hS2 : S1.updateTcb r (callReceiverTcb msg) = S2 at k2
  have hRdy : ∀ t, S2.getTcb? r = some t → t.ipcState = .ready := by
    intro t hT2
    have hM : (S2.getTcb? r).map TCB.ipcState =
        (S1.getTcb? r).map (fun t => (callReceiverTcb msg t).ipcState) := by
      rw [← hS2, SystemState.updateTcb_eq_mapTcbInPlace, SystemState.mapTcbInPlace_getTcb?_self,
        Option.map_map]; rfl
    rw [hT2] at hM
    revert hM
    cases S1.getTcb? r <;> simp [callReceiverTcb]
  have k3 : agreeUnder callDonationView
      (enqueueRunnableOnCore S2 (determineTargetCore S2 r) r) st :=
    (agreeUnder_callDonationView_of_handoff (wakeThread_handoffReadsKept_of_ready S2 r core hRdy)).trans k2
  exact k3

/-- **The call rendezvous keeps what its donation reads of every object**:
each write keeps every thread's binding, every scheduling context, and every
object's kind. -/
theorem storeCallRendezvous_callDonationView (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (core : Concurrency.CoreId) :
    agreeUnder callDonationView
      (storeCallRendezvous st endpointId caller r next rid msg core) st := by
  unfold storeCallRendezvous
  dsimp only
  have k3 := callWoken_callDonationView st endpointId r next msg core
  rw [wakeThread_state_eq_enqueue] at k3
  generalize enqueueRunnableOnCore _ _ r = S3 at k3
  have k4 := (agreeUnder_updateTcb callDonationView S3 caller
    (g := callCallerTcb endpointId r) (fun _ => rfl)).trans k3
  have k5 := (agreeUnder_modifyObject callDonationView _ rid.toObjId
    (F := replyWithCaller caller) (fun o => by cases o <;> rfl)).trans k4
  have k6 := (agreeUnder_updateTcb callDonationView _ caller
    (g := fun t => { t with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) })
    (fun _ => rfl)).trans k5
  have k7 := (agreeUnder_updateTcb callDonationView _ r
    (g := fun t => { t with pendingReceiveReplyCode := 0 }) (fun _ => rfl)).trans k6
  refine (agreeUnder_callDonationView_of_handoff
    (linkReplyWaiter_handoffReadsKept _ caller r)).trans
    ((agreeUnder_callDonationView_of_handoff (handoffReadsKept_of_offRunLinks
      (removeRunnableOnCore_objectsAgreeOffRunLinks _ caller core))).trans k7)

/-- A thread that looks up keeps looking up, with its binding, across states
that agree on what the call's donation reads. -/
theorem agreeUnder_callDonationView.lookupTcb {s' s : SystemState}
    (h : agreeUnder callDonationView s' s) {t : SeLe4n.ThreadId} {u : TCB}
    (hu : lookupTcb s t = some u) :
    ∃ u', lookupTcb s' t = some u' ∧ u'.schedContextBinding = u.schedContextBinding := by
  have hR := isReserved_of_lookupTcb hu
  have hO := lookupTcb_some_objects _ _ _ hu
  have hx := h t.toObjId
  rw [hO] at hx
  cases h1 : s'.objects[t.toObjId]? with
  | none => rw [h1] at hx; cases hx
  | some o =>
    rw [h1] at hx
    cases o with
    | tcb u' =>
      simp only [Option.map_some, Option.some.injEq, callDonationView, Sum.inl.injEq] at hx
      refine ⟨u', ?_, hx⟩
      unfold SeLe4n.Kernel.lookupTcb
      simp only [hR, Bool.false_eq_true, ↓reduceIte]
      exact (SystemState.getTcb?_eq_some_iff _ _ _).mpr h1
    | _ => simp [callDonationView, KernelObject.objectType] at hx

/-- The reply object a call links, read after the link. -/
theorem getReply?_modifyObject_replyWithCaller_self (X : SystemState) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) :
    (X.modifyObject rid.toObjId (replyWithCaller c)).getReply? rid =
      (X.getReply? rid).map
        (fun r => { r with callerCode := SeLe4n.ThreadId.linkCode (some c) }) := by
  unfold SystemState.getReply? SystemState.modifyObject
  cases h : X.objects[rid.toObjId]? with
  | none => rw [ObjectStore.modify_of_getElem?_none h]; simp only [h, Option.map_none]
  | some o =>
    rw [ObjectStore.modify_of_getElem? h,
      ObjectStore.getElem?_insert_self_of_findsKey _ (ObjectStore.findsKey_of_getElem? h)]
    cases o <;> rfl

/-- **The call's donation after the rendezvous refuses as
`linkedDonationRefusal?` reads**, off the call's entry state: the caller is
blocked on its reply and linked to the free reply object the server stashed,
and every binding, every scheduling context and every object's kind is the
entry state's. -/
theorem storeCallRendezvous_donationRefusal_of_kept (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (core : Concurrency.CoreId) {ct : TCB} {rp : Reply}
    (hC : lookupTcb st caller = some ct) (hRp : st.getReply? rid = some rp)
    (hFree : rp.isFree = true) (hRidR : rid.isReserved = false) {Z : SystemState}
    (hZ : handoffReadsKept Z (storeCallRendezvous st endpointId caller r next rid msg core)) :
    rendezvousDequeuedCall Z caller = true ∧
    receiveRendezvousDonationRefusal? Z r caller = linkedDonationRefusal? st caller r rid := by
  have kAll := (agreeUnder_callDonationView_of_handoff hZ).trans
    (storeCallRendezvous_callDonationView st endpointId caller r next rid msg core)
  have hCR := isReserved_of_lookupTcb hC
  have k3 := callWoken_callDonationView st endpointId r next msg core
  have hRp3 := callWoken_getReply? st endpointId r next msg core rid
  obtain ⟨S3, hS3⟩ : ∃ S3, (wakeThread ((storePopHead st endpointId true r next).updateTcb r
      (callReceiverTcb msg)) r core).1 = S3 := ⟨_, rfl⟩
  rw [hS3] at k3 hRp3
  obtain ⟨t3, hT3, hB3⟩ := agreeUnder_callDonationView.lookupTcb k3 hC
  have hG3 : S3.getTcb? caller = some t3 := by
    unfold lookupTcb at hT3; simpa [hCR] using hT3
  let S6 := ((S3.updateTcb caller (callCallerTcb endpointId r)).modifyObject rid.toObjId
    (replyWithCaller caller)).updateTcb caller
      (fun t => { t with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) })
  have hG6 : S6.getTcb? caller = some { callCallerTcb endpointId r t3 with
      replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) } := by
    show (((S3.updateTcb caller (callCallerTcb endpointId r)).modifyObject rid.toObjId
      (replyWithCaller caller)).updateTcb caller
        (fun t => { t with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) })).getTcb? caller = _
    rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.mapTcbInPlace_getTcb?_self,
      getTcb?_modifyObject_replyWithCaller, SystemState.updateTcb_eq_mapTcbInPlace,
      SystemState.mapTcbInPlace_getTcb?_self, hG3]
    rfl
  have hRp6 : S6.getReply? rid =
      some { rp with callerCode := SeLe4n.ThreadId.linkCode (some caller) } := by
    show (((S3.updateTcb caller (callCallerTcb endpointId r)).modifyObject rid.toObjId
      (replyWithCaller caller)).updateTcb caller
        (fun t => { t with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) })).getReply? rid = _
    rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.getReply?_mapTcbInPlace,
      getReply?_modifyObject_replyWithCaller_self, SystemState.updateTcb_eq_mapTcbInPlace,
      SystemState.getReply?_mapTcbInPlace, hRp3, hRp]
    rfl
  have kF : handoffReadsKept Z S6 := by
    refine hZ.trans ?_
    unfold storeCallRendezvous
    dsimp only
    rw [← wakeThread_state_eq_enqueue _ r core, hS3]
    exact (linkReplyWaiter_handoffReadsKept _ caller r).trans
      ((handoffReadsKept_of_offRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks _ caller
        core)).trans (updateTcb_handoffReadsKept _ r
          (f := fun t => { t with pendingReceiveReplyCode := 0 }) (fun _ => rfl)))
  have eS := kF.lookupTcb caller
  have hL6 : lookupTcb S6 caller = some { callCallerTcb endpointId r t3 with
      replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) } := by
    unfold lookupTcb; simp only [hCR, Bool.false_eq_true, ↓reduceIte]; exact hG6
  rw [hL6] at eS
  cases hS : lookupTcb Z caller with
  | none => rw [hS] at eS; cases eS
  | some tS =>
  rw [hS] at eS
  simp only [Option.map_some, Option.some.injEq, tcbHandoffReads, Prod.mk.injEq] at eS
  obtain ⟨eI, eB, eR⟩ := eS
  obtain ⟨-, hPv, hNx⟩ := (Reply.isFree_iff rp).mp hFree
  have hC0 : caller ≠ ⟨0⟩ := fun e => by
    subst e; simp [SeLe4n.ThreadId.isReserved] at hCR
  have hR0 : (some rid : Option SeLe4n.ReplyId) ≠ some ⟨0⟩ := fun e => by
    obtain rfl := Option.some.inj e; exact absurd hRidR (by decide)
  have hI : tS.ipcState = .blockedOnReply endpointId (some r) := by
    rw [eI]; simp [callCallerTcb]
  refine ⟨by unfold rendezvousDequeuedCall; rw [hS]; dsimp only; rw [hI], ?_⟩
  refine receiveRendezvousDonationRefusal?_of_linked hS hC ⟨endpointId, some r, hI⟩ ?_ ?_
    (fun _ h => agreeUnder_callDonationView.lookupTcb kAll h)
    (agreeUnder_scView.getSchedContext? (agreeUnder_scView_of_callDonationView kAll))
    ((kF.getReply? rid).trans hRp6)
    ⟨hPv, hNx, by
      show (SeLe4n.ThreadId.ofLinkCode (SeLe4n.ThreadId.linkCode (some caller))).isSome = true
      rw [SeLe4n.ThreadId.ofLinkCode_linkCode _ (fun e => hC0 (Option.some.inj e))]; rfl⟩
    (kindsAgree_of_callDonationView kAll).getReply?
    (kindsAgree_of_callDonationView kAll).lookupTcb
  · rw [eB, ← hB3]; rfl
  · rw [eR]; exact SeLe4n.ReplyId.ofLinkCode_linkCode _ hR0

theorem storeCallRendezvous_donationRefusal (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (core : Concurrency.CoreId) {ct : TCB} {rp : Reply}
    (hC : lookupTcb st caller = some ct) (hRp : st.getReply? rid = some rp)
    (hFree : rp.isFree = true) (hRidR : rid.isReserved = false) :
    rendezvousDequeuedCall (storeCallRendezvous st endpointId caller r next rid msg core)
        caller = true ∧
    receiveRendezvousDonationRefusal?
        (storeCallRendezvous st endpointId caller r next rid msg core) r caller =
      linkedDonationRefusal? st caller r rid :=
  storeCallRendezvous_donationRefusal_of_kept st endpointId caller r next rid msg core hC hRp
    hFree hRidR (.refl _)

/-- Every thread's binding is kept across states that agree on what the call's
donation reads. -/
theorem agreeUnder_callDonationView.getTcb?_binding {s' s : SystemState}
    (h : agreeUnder callDonationView s' s) (t : SeLe4n.ThreadId) :
    (s'.getTcb? t).map TCB.schedContextBinding = (s.getTcb? t).map TCB.schedContextBinding := by
  have hx := h t.toObjId
  unfold SystemState.getTcb?
  cases h1 : s'.objects[t.toObjId]? with
  | none =>
    rw [h1] at hx
    cases h2 : s.objects[t.toObjId]? with
    | none => rfl
    | some o => rw [h2] at hx; cases hx
  | some o' =>
    cases h2 : s.objects[t.toObjId]? with
    | none => rw [h1, h2] at hx; cases hx
    | some o =>
      rw [h1, h2] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      cases o' <;> cases o <;> first | rfl | (simp only [callDonationView] at hx; cases hx; done) |
        (simp only [callDonationView, Sum.inl.injEq] at hx; simp only [Option.map_some, hx]) |
        (simp only [callDonationView] at hx; cases hx; rfl)

/-- **What a linking call refuses**, its donation included, read before any
write: the link's refusal (`callLinkRefusal?`), then the donation's
(`linkedDonationRefusal?`), each read off the call's entry state. -/
def callDispatchLinkRefusal? (st : SystemState) (caller r : SeLe4n.ThreadId) (rt : TCB)
    (rid : SeLe4n.ReplyId) : Option KernelError :=
  match callLinkRefusal? st caller r rt rid with
  | some e => some e
  | none => linkedDonationRefusal? st caller r rid

/-- **What a linking call that refuses nothing writes**: the rendezvous, then,
for a caller lending its context to a passive server, the donation and the
replenishment's migration between the two home cores, then the server's
priority walk. -/
noncomputable def callLinkWritten (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (core : Concurrency.CoreId) : SystemState :=
  match callDonationSchedContext? st caller r with
  | some sc => performCallDonating st endpointId caller r next rid sc
      (determineTargetCore st caller) (determineTargetCore st r) msg core
  | none => performCallRendezvous st endpointId caller r next rid msg core

/-- **A linking call the cross-core dispatch completes is `callLinkWritten`**,
whatever the queue's shape: the rendezvous written in place, the donation in
place where the caller lends its context, the walk. -/
theorem endpointCallCrossCoreDispatch_link_ok {st S : SystemState} {endpointId : SeLe4n.ObjId}
    {ep : Endpoint} {caller r : SeLe4n.ThreadId} {rt : TCB} {rid : SeLe4n.ReplyId}
    {payload : SendPayload} {core : Concurrency.CoreId} {summary : CapTransferSummary}
    {sgi : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = some r)
    (hT : st.getTcb? r = some rt) (hRid : rt.pendingReceiveReply = some rid)
    (hLk : callRendezvousLinks st r payload = true)
    (hReq : sendCapRequest st endpointId caller payload = none)
    (h : endpointCallCrossCoreDispatch endpointId caller payload core st =
      (S, .ok (summary, sgi))) :
    S = callLinkWritten st endpointId caller r rt.queueNext rid
        (sendPayloadMessage st caller payload) core ∧
      summary = { results := #[] } ∧
      sgi = (wakeThread ((storePopHead st endpointId true r rt.queueNext).updateTcb r
        (callReceiverTcb (sendPayloadMessage st caller payload))) r core).2 := by
  unfold endpointCallCrossCoreDispatch at h
  rw [endpointCallWithCapsOnCore_no_caps _ _ _ _ _ hReq] at h
  cases hC : endpointCallOnCore endpointId caller payload core st with
  | mk S0 res0 =>
  rw [hC] at h
  cases res0 with
  | error e => cases h
  | ok sgi0 =>
  obtain ⟨rfl, rfl, -, hRR, hCR⟩ := endpointCallOnCore_link_ok_eq hE hH hT hRid hLk hC
  obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp
    ((SeLe4n.ThreadId.toValid?_isSome_iff caller).mpr hCR)
  obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp
    ((SeLe4n.ThreadId.toValid?_isSome_iff r).mpr hRR)
  have hcv' := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hcv
  have hrv' := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hrv
  simp only [Except.map, hE, hH, hLk, ↓reduceIte, hcv, hrv] at h
  have kAll := storeCallRendezvous_callDonationView st endpointId caller r rt.queueNext rid
    (sendPayloadMessage st caller payload) core
  have hD := callDonationSchedContext?_congr (c := caller) (r := r)
    (agreeUnder_callDonationView.getTcb?_binding kAll caller)
    (agreeUnder_callDonationView.getTcb?_binding kAll r)
  unfold applyCallDonationOnCore at h
  rw [applyCallDonation_characterisation, hcv', hrv', hD] at h
  unfold callLinkWritten
  cases hSc : callDonationSchedContext? st caller r with
  | none =>
    simp only [hSc] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  | some sc =>
    simp only [hSc] at h
    cases hDo : donateSchedContext (storeCallRendezvous st endpointId caller r rt.queueNext rid
        (sendPayloadMessage st caller payload) core) caller r sc with
    | error e => rw [hDo] at h; cases h
    | ok S1 =>
      rw [hDo] at h
      rw [donateSchedContext_ok_eq hDo] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩

/-- A link that refuses nothing found the caller and a free reply object. -/
theorem callLinkRefusal?_none_facts {st : SystemState} {caller r : SeLe4n.ThreadId} {rt : TCB}
    {rid : SeLe4n.ReplyId} (h : callLinkRefusal? st caller r rt rid = none) :
    (∃ ct, lookupTcb st caller = some ct) ∧
      ∃ rp, st.getReply? rid = some rp ∧ rp.isFree = true ∧ rid.isReserved = false := by
  unfold callLinkRefusal? at h
  split at h
  · cases h
  · cases hC : lookupTcb st caller with
    | none => rw [hC] at h; cases h
    | some ct =>
      rw [hC] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hL
          refine ⟨⟨ct, rfl⟩, ?_⟩
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hL
          unfold SystemState.replyLinkable at hL
          split at hL
          · rename_i rp hRp
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hL
            exact ⟨rp, hRp, hL.1, hL.2⟩
          · cases hL

/-- **What the cross-core dispatch of a linking call refuses**, read before any
write: `callDispatchLinkRefusal?`. -/
theorem endpointCallCrossCoreDispatch_link_refusal {st : SystemState} {endpointId : SeLe4n.ObjId}
    {ep : Endpoint} {caller r : SeLe4n.ThreadId} {rt : TCB} {rid : SeLe4n.ReplyId}
    {payload : SendPayload} {core : Concurrency.CoreId}
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = some r)
    (hT : st.getTcb? r = some rt) (hRid : rt.pendingReceiveReply = some rid)
    (hLk : callRendezvousLinks st r payload = true)
    (hReq : sendCapRequest st endpointId caller payload = none) :
    refusalOf (endpointCallCrossCoreDispatch endpointId caller payload core st).2 =
      callDispatchLinkRefusal? st caller r rt rid := by
  have hR := endpointCallOnCore_link_refusal (core := core) (payload := payload)
    (caller := caller) hE hH hT hRid hLk
  unfold endpointCallCrossCoreDispatch callDispatchLinkRefusal?
  rw [endpointCallWithCapsOnCore_no_caps _ _ _ _ _ hReq]
  cases hC : endpointCallOnCore endpointId caller payload core st with
  | mk S0 res0 =>
  rw [hC] at hR
  cases res0 with
  | error e =>
    simp only [refusalOf] at hR
    rw [← hR]
    rfl
  | ok sgi0 =>
    simp only [refusalOf] at hR
    rw [← hR]
    obtain ⟨rfl, rfl, -, hRR, hCR⟩ := endpointCallOnCore_link_ok_eq hE hH hT hRid hLk hC
    obtain ⟨⟨ct, hCt⟩, rp, hRp, hFree, hRidR⟩ := callLinkRefusal?_none_facts hR.symm
    obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp
      ((SeLe4n.ThreadId.toValid?_isSome_iff caller).mpr hCR)
    obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp
      ((SeLe4n.ThreadId.toValid?_isSome_iff r).mpr hRR)
    obtain ⟨hCall, hRef⟩ := storeCallRendezvous_donationRefusal st endpointId caller r rt.queueNext
      rid (sendPayloadMessage st caller payload) core hCt hRp hFree hRidR
    unfold receiveRendezvousDonationRefusal? at hRef
    rw [if_pos hCall, hcv, hrv] at hRef
    dsimp only at hRef
    simp only [Except.map, hE, hH, hLk, ↓reduceIte, hcv, hrv]
    have hA := applyCallDonationOnCore_refusal (storeCallRendezvous st endpointId caller r
      rt.queueNext rid (sendPayloadMessage st caller payload) core) cv rv
      (determineTargetCore st caller) (determineTargetCore st r)
    rw [hRef] at hA
    cases hX : applyCallDonationOnCore (storeCallRendezvous st endpointId caller r rt.queueNext rid
        (sendPayloadMessage st caller payload) core) cv rv (determineTargetCore st caller)
        (determineTargetCore st r) with
    | error e => rw [hX] at hA; exact hA
    | ok S1 => rw [hX] at hA; exact hA

/-- **The context a call lends, read off the two threads' binding words**: the
caller's context, when the server holds none and the caller runs on one. -/
theorem callDonationSchedContext?_eq_code {st : SystemState} {caller r : SeLe4n.ThreadId}
    {rt : TCB} (hT : st.getTcb? r = some rt) (hRR : r.isReserved = false)
    (hCR : caller.isReserved = false) :
    callDonationSchedContext? st caller r =
      if rt.scBindingScCode == 0 && (callerScId st caller).word != 0 then
        some (callerScId st caller) else none := by
  rw [callDonationSchedContext?_eq_bindings]
  unfold callerScId
  simp only [lookupTcb, hRR, hCR, Bool.false_eq_true, ↓reduceIte, hT, Option.map_some]
  cases hC : st.getTcb? caller with
  | none =>
    simp only [Option.map_none]
    cases hb : (SchedContextBinding.ofCodes rt.scBindingScCode rt.scBindingOwnerCode) <;>
      simp [donationOfBindings]
  | some ct =>
    simp only [Option.map_some]
    show donationOfBindings
      (some (SchedContextBinding.ofCodes rt.scBindingScCode rt.scBindingOwnerCode))
      (some (SchedContextBinding.ofCodes ct.scBindingScCode ct.scBindingOwnerCode)) = _
    generalize rt.scBindingScCode = a
    generalize rt.scBindingOwnerCode = oa
    generalize ct.scBindingScCode = b
    generalize ct.scBindingOwnerCode = ob
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      by_cases h1 : oa = 0 <;> by_cases h2 : ob = 0 <;>
      simp [SchedContextBinding.ofCodes, donationOfBindings, SchedContextBinding.scId?, ha, hb,
        h1, h2]

/-- The call rendezvous, delivered, for a caller other than the server. -/
theorem callRendezvousDelivered_eq_of_ne (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : Concurrency.CoreId) (hNe : caller ≠ r) :
    callRendezvousDelivered st endpointId caller r rt.queueNextCode rid layout rf len badgeWord
        badged core =
      Architecture.stageWokenDelivery
        (performCallRendezvous st endpointId caller r rt.queueNext rid
          { registers := Architecture.regMessageBody layout rf len,
            badge := SeLe4n.Badge.opt badgeWord badged } core)
        (some r) 0 := by
  unfold callRendezvousDelivered
  split
  · next hSz =>
    rw [← TCB.linkCode_queueNext]
    exact (stageWokenDelivery_performCallRendezvous _ _ _ _ _ _ _ _ _ _ _ _
       hNe hSz (TCB.queueNext_ne_reserved _)).symm
  · unfold callRendezvousStaged
    rw [performCallRendezvousCode_eq, TCB.ofLinkCode_queueNextCode]

/-- The donating call rendezvous, delivered, for a caller other than the
server. -/
theorem callRendezvousDonatingDelivered_eq_of_ne (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId)
    (scId : SeLe4n.SchedContextId) (donorHome doneeHome : Concurrency.CoreId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : Concurrency.CoreId) (hNe : caller ≠ r) :
    callRendezvousDonatingDelivered st endpointId caller r rt.queueNextCode rid scId donorHome
        doneeHome layout rf len badgeWord badged core =
      Architecture.stageWokenDelivery
        (performCallDonating st endpointId caller r rt.queueNext rid scId donorHome doneeHome
          { registers := Architecture.regMessageBody layout rf len,
            badge := SeLe4n.Badge.opt badgeWord badged } core)
        (some r) 0 := by
  unfold callRendezvousDonatingDelivered
  split
  · next hSz =>
    rw [← TCB.linkCode_queueNext]
    exact (stageWokenDelivery_performCallDonating _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       hNe hSz (TCB.queueNext_ne_reserved _)).symm
  · unfold callDonatingStaged
    rw [performCallDonatingCode_eq, TCB.ofLinkCode_queueNextCode]

/-- **The checked call arm's linking rendezvous, written in place**: the
donating rendezvous where the server holds no context and the caller runs on
one, the plain one otherwise, each delivered into the server's registers for a
message of at most four words. -/
@[inline] def callLinkDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId) : SystemState :=
  if rt.scBindingScCode == 0 && (callerScId st caller).word != 0 then
    callRendezvousDonatingDelivered st endpointId caller r rt.queueNextCode rid
      (callerScId st caller) (determineTargetCore st caller) (determineTargetCore st r) layout rf
      len badgeWord badged core
  else
    callRendezvousDelivered st endpointId caller r rt.queueNextCode rid layout rf len badgeWord
      badged core

/-- `callLinkDelivered` is the linking call's written state, staged. -/
theorem callLinkDelivered_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (hT : st.getTcb? r = some rt) (hRR : r.isReserved = false)
    (hCR : caller.isReserved = false) (hNe : caller ≠ r) :
    callLinkDelivered st endpointId caller r rt rid layout rf len badgeWord badged core =
      Architecture.stageWokenDelivery
        (callLinkWritten st endpointId caller r rt.queueNext rid
          { registers := Architecture.regMessageBody layout rf len,
            badge := SeLe4n.Badge.opt badgeWord badged } core)
        (some r) 0 := by
  unfold callLinkDelivered callLinkWritten
  rw [callDonationSchedContext?_eq_code hT hRR hCR]
  split
  · exact callRendezvousDonatingDelivered_eq_of_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hNe
  · exact callRendezvousDelivered_eq_of_ne _ _ _ _ _ _ _ _ _ _ _ _ hNe

/-- A linking call that refuses nothing has a caller other than the server,
both unreserved, and found its caller. -/
theorem callDispatchLinkRefusal?_none {st : SystemState} {caller r : SeLe4n.ThreadId} {rt : TCB}
    {rid : SeLe4n.ReplyId} (h : callDispatchLinkRefusal? st caller r rt rid = none) :
    caller ≠ r ∧ r.isReserved = false ∧ caller.isReserved = false ∧
      (st.getTcb? caller).isSome = true := by
  unfold callDispatchLinkRefusal? at h
  split at h
  · cases h
  · rename_i hL
    unfold callLinkRefusal? at hL
    split at hL
    · cases hL
    · rename_i hW
      cases hC : lookupTcb st caller with
      | none => rw [hC] at hL; cases hL
      | some ct =>
        rw [hC] at hL
        dsimp only at hL
        split at hL
        · cases hL
        · rename_i hNe
          refine ⟨fun e => hNe (by rw [e]; exact beq_self_eq_true _), ?_,
            isReserved_of_lookupTcb hC, getTcb?_isSome_of_lookupTcb (by rw [hC]; rfl)⟩
          revert hW; cases r.isReserved <;> simp

/-! ## The long linking call -/

/-- **The donating call, delivered, for a message of more than four words**:
the server woken without the message, the donation, the replenishment's
migration and the priority walk, then the inline words written into the
server's saved registers and the rest copied from the caller's IPC buffer into
the server's, word by word, as seL4's `copyMRs` does. -/
@[noinline] def performCallDonatingDeliveredLong (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (nextCode : UInt64) (rid : SeLe4n.ReplyId)
    (scId : SeLe4n.SchedContextId) (donorHome doneeHome : Concurrency.CoreId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId) : SystemState :=
  deliverLongCallFrame (PriorityInheritance.propagatePipChainCrossCore
      (migrateSchedContextReplenishment
        (donateSchedContextInPlace (storeCallRendezvousReady st endpointId caller r nextCode rid
          core) caller r scId) scId donorHome doneeHome) r core).1 r
    layout rf len caller badgeWord badged

/-- **The staged donating call is the delivered one** for a message of more
than four words. -/
theorem stageWokenDelivery_performCallDonating_long (st : SystemState)
    (endpointId : SeLe4n.ObjId) (caller r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId) (donorHome doneeHome : Concurrency.CoreId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (hNe : caller ≠ r) (hSize : layout.msgRegs.size = 4) (hLen : 4 ≤ len)
    (hNext : next ≠ some ⟨0⟩) :
    Architecture.stageWokenDelivery
        (performCallDonating st endpointId caller r next rid scId donorHome doneeHome
          (longSendMessage layout rf st caller len (SeLe4n.Badge.opt badgeWord badged)) core)
        (some r) 0 =
      performCallDonatingDeliveredLong st endpointId caller r (ThreadId.linkCode next) rid scId
        donorHome doneeHome layout rf len badgeWord badged core := by
  have hA : ipcBufferReadsAgree (PriorityInheritance.propagatePipChainCrossCore
      (migrateSchedContextReplenishment
        (donateSchedContextInPlace (storeCallRendezvousReady st endpointId caller r
          (ThreadId.linkCode next) rid core) caller r scId) scId donorHome doneeHome) r core).1 st :=
    (ipcBufferReadsAgree_propagatePipChainCrossCore _ r core).trans
      ((ipcBufferReadsAgree_migrateDonateInPlace _ caller r scId donorHome doneeHome).trans
        (ipcBufferReadsAgree_storeCallRendezvousReady st endpointId caller r _ rid core))
  unfold performCallDonating performCallDonatingDeliveredLong deliverLongCallFrame
  rw [storeCallRendezvous_eq_hold _ _ _ _ _ _ _ _ hNe hNext,
    donateSchedContextInPlace_msg _ _ _ _ _ _ _ _ (Ne.symm hNe),
    migrateSchedContextReplenishment_mapTcbInPlace,
    propagatePipChainCrossCore_msg _ _ _ _ _ _ _, Architecture.stageWokenDelivery_some,
    deliverLongSendFrame_eq _ st r caller layout rf len badgeWord badged 0 hA.words hSize hLen]

/-- **The checked long call arm's linking rendezvous, written in place**: the
donating rendezvous where the server holds no context and the caller runs on
one, the plain one otherwise, each delivered word by word. -/
@[inline] def callLinkDeliveredLong (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId) : SystemState :=
  if rt.scBindingScCode == 0 && (callerScId st caller).word != 0 then
    performCallDonatingDeliveredLong st endpointId caller r rt.queueNextCode rid
      (callerScId st caller) (determineTargetCore st caller) (determineTargetCore st r) layout rf
      len badgeWord badged core
  else
    performCallDeliveredLong st endpointId caller r rt.queueNextCode rid layout rf len badgeWord
      badged core

/-- `callLinkDeliveredLong` is the long linking call's written state, staged. -/
theorem callLinkDeliveredLong_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (hT : st.getTcb? r = some rt) (hRR : r.isReserved = false)
    (hCR : caller.isReserved = false) (hNe : caller ≠ r)
    (hSize : layout.msgRegs.size = 4) (hLen : 4 ≤ len) :
    callLinkDeliveredLong st endpointId caller r rt rid layout rf len badgeWord badged core =
      Architecture.stageWokenDelivery
        (callLinkWritten st endpointId caller r rt.queueNext rid
          (longSendMessage layout rf st caller len (SeLe4n.Badge.opt badgeWord badged)) core)
        (some r) 0 := by
  unfold callLinkDeliveredLong callLinkWritten
  rw [callDonationSchedContext?_eq_code hT hRR hCR]
  rw [← TCB.linkCode_queueNext]
  split
  · exact (stageWokenDelivery_performCallDonating_long _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hNe hSize hLen (TCB.queueNext_ne_reserved _)).symm
  · exact (stageWokenDelivery_performCallRendezvous_long _ _ _ _ _ _ _ _ _ _ _ _
      hNe hSize hLen (TCB.queueNext_ne_reserved _)).symm

/-! ### The call that links no reply, for every queue shape -/

/-- **The no-reply call's receiver is ready**, for every queue shape: the
pop leaves the head a thread, the receive completion makes it ready, and the
wake and the caller's `Inactive` deschedule move no IPC state. -/
theorem storeCallNoReplyReady_ready_of_tcb (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rewind : Bool) (core : Concurrency.CoreId)
    (hT : st.getTcb? r = some rt) :
    ipcStateHolds (storeCallNoReplyReady st endpointId caller r rewind rt.queueNextCode core) r
      (· = .ready) := by
  unfold storeCallNoReplyReady descheduleInactive storeSendRendezvousReady
  rw [TCB.ofLinkCode_queueNextCode,
    show storeSendRendezvousWith st endpointId r rt.queueNext receiveReadyTcb =
      (storePopHead st endpointId true r rt.queueNext).updateTcb r receiveReadyTcb from rfl]
  have hM := getTcb?_storePopHead_map (fun _ => ()) st endpointId true r rt.queueNext r
    (fun _ => rfl) (fun _ => rfl)
  generalize storePopHead st endpointId true r rt.queueNext = S1 at hM
  rw [hT] at hM
  obtain ⟨t1, hT1⟩ : ∃ t1, S1.getTcb? r = some t1 := by
    cases h : S1.getTcb? r with
    | none => rw [h] at hM; cases hM
    | some t1 => exact ⟨t1, rfl⟩
  have hFH1 : S1.objects.findsKey r.toObjId = true :=
    ObjectStore.findsKey_of_getElem? ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT1)
  have hT2 := updateTcb_getTcb?_self_of_findsKey receiveReadyTcb hT1 hFH1
  have hF2 := (updateTcb_findsKey receiveReadyTcb hT1 hFH1 r.toObjId).trans hFH1
  have hR2 : (receiveReadyTcb t1).ipcState = .ready := by
    simp only [receiveReadyTcb, TCB.ipcState_setIpcState]
  have hA3 := enqueueRunnableOnCore_agree_of_findsKey _
    (determineTargetCore (S1.updateTcb r receiveReadyTcb) r) r _ hT2 hR2 hF2
  have h3 : ipcStateHolds (wakeThread (S1.updateTcb r receiveReadyTcb) r core).1 r
      (· = .ready) :=
    ipcStateHolds.of_carried (ipcStateCarried_of_agree hA3) ⟨_, hT2, hR2⟩
  generalize (wakeThread (S1.updateTcb r receiveReadyTcb) r core).1 = S3 at h3
  have h4 := ipcStateHolds.of_carried
    (ipcStateCarried_of_agree (removeRunnableOnCore_objectsAgreeOffRunLinks _ caller core)) h3
  exact ipcStateHolds.of_carried (ipcStateCarried_updateTcb _ caller (TCB.inactiveAfterCall rewind)
     (fun _ => rfl)) h4

/-- **The call that links no reply, written**: where the rendezvous's writes
can be made (`sendRendezvousWritable`'s receiver half) and the caller is a
thread, the specification's call that links no reply is the send rendezvous
written for every queue shape, the receiver's wake and the caller's `Inactive`
deschedule. -/
theorem endpointCallOnCore_noLink_writable (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (caller r : SeLe4n.ThreadId) (rt : TCB) (payload : SendPayload)
    (core : Concurrency.CoreId)
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = some r)
    (hT : st.getTcb? r = some rt)
    (hLinks : callRendezvousLinks st r payload = false)
    (hRes : r.isReserved = false) (hNx : sendNextWritable st rt.queueNext = true)
    (hC : (lookupTcb st caller).isSome = true) :
    endpointCallOnCore endpointId caller payload core st =
      (descheduleInactive (wakeThread (storeSendRendezvous st endpointId r rt.queueNext
          (sendPayloadMessage st caller payload)) r core).1 caller payload.rewindsCaller core,
       .ok (wakeThread (storeSendRendezvous st endpointId r rt.queueNext
          (sendPayloadMessage st caller payload)) r core).2) := by
  have hE' := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
  have h := sendRendezvous_writable_eq st endpointId ep r rt
    (sendPayloadMessage st caller payload) hE' hH
    ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hRes hNx
  rcases hPop : endpointQueuePopHead endpointId true st with e | ⟨r', t0, st'⟩
  · rw [hPop] at h; cases h
  · rw [hPop] at h
    dsimp only at h
    rcases hSt : storeTcbReceiveComplete st' r' (some (sendPayloadMessage st caller payload))
      with e | st''
    · rw [hSt] at h; cases h
    · rw [hSt] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨ct, hct⟩ := Option.isSome_iff_exists.mp hC
      exact endpointCallOnCore_noReply_eq endpointId caller payload core st ep r' t0 st' _ hE' hH
        hLinks hPop hSt ct hct

/-- **The call that links no reply refuses with `objectNotFound`** where the
caller is no thread or the rendezvous's writes cannot be made, in the state it
was handed. -/
theorem endpointCallOnCore_noLink_refused (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (caller r : SeLe4n.ThreadId) (payload : SendPayload) (core : Concurrency.CoreId)
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = some r)
    (hLinks : callRendezvousLinks st r payload = false)
    (hW : ((lookupTcb st caller).isSome && !r.isReserved && match st.getTcb? r with
      | some rt => sendNextWritable st rt.queueNext
      | none => false) = false) :
    endpointCallOnCore endpointId caller payload core st = (st, .error .objectNotFound) := by
  have hE' := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
  cases hP : (!r.isReserved && match st.getTcb? r with
      | some rt => sendNextWritable st rt.queueNext
      | none => false) with
  | false =>
    unfold endpointCallOnCore
    simp only [hE, hH, hLinks, Bool.false_eq_true, ↓reduceIte,
      popReceive_refused st endpointId ep r hE' hH hP]
  | true =>
    rw [Bool.and_assoc, hP, Bool.and_true] at hW
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hP
    obtain ⟨hRes, hNx⟩ := hP
    cases hT : st.getTcb? r with
    | none => rw [hT] at hNx; cases hNx
    | some rt =>
    rw [hT] at hNx
    have h := sendRendezvous_writable_eq st endpointId ep r rt
      (sendPayloadMessage st caller payload) hE' hH
      ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hRes hNx
    have hL : lookupTcb st caller = none := Option.isSome_eq_false_iff.mp hW |> Option.isNone_iff_eq_none.mp
    unfold endpointCallOnCore
    simp only [hE, hH, hLinks, Bool.false_eq_true, ↓reduceIte]
    rcases hPop : endpointQueuePopHead endpointId true st with e | ⟨r', t0, st'⟩
    · rw [hPop] at h; cases h
    · rw [hPop] at h
      dsimp only at h ⊢
      rcases hSt : storeTcbReceiveComplete st' r' (some (sendPayloadMessage st caller payload))
        with e | st''
      · rw [hSt] at h; cases h
      · simp only [hL]

/-! ### The call that blocks, for every queue shape -/

/-- **The blocking call, written** (`sendBlock_writable_eq` for a call): with no
receiver waiting and the block's writes possible (`sendBlockWritable`), the
specification's call is the enqueue and block written for every queue shape,
the caller descheduled and its capability's badge and grant bits recorded. -/
theorem callBlock_writable_eq (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload) (executingCore : Concurrency.CoreId) (st : SystemState)
    (ep : Endpoint) (t : TCB)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hH : ep.receiveQ.head = none)
    (hR : st.objects[sender.toObjId]? = some (.tcb t))
    (hA : enqueueAdmits t = true) (hRes : sender.isReserved = false)
    (hTl : sendTailWritable st ep.sendQ.tail = true) :
    endpointCallOnCore endpointId sender payload executingCore st =
      (recordSendCap (removeRunnableOnCore (storeCallBlock st endpointId sender ep.sendTailCode)
        sender executingCore) sender payload.badge payload.grant payload.grantReply, .ok none) := by
  obtain ⟨hEnq, hT, hF, hL⟩ :=
    endpointEnqueue_writable_eq st endpointId ep false sender t ep.sendQ.tail hE rfl hR hA hRes hTl
  unfold endpointCallOnCore storeCallBlock
  rw [storeEndpointEnqueueCode_eq]
  rw [show SeLe4n.ThreadId.ofLinkCode ep.sendTailCode = ep.sendQ.tail from rfl]
  simp only [(SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE, hH, hEnq]
  generalize storeEndpointEnqueue st endpointId false sender ep.sendQ.tail = S at hT hF hL ⊢
  have h1 : storeTcbIpcStateAndMessage S sender (.blockedOnCall endpointId) none =
      .ok (S.updateTcb sender
        (fun t => TCB.setIpcState { t with pendingMessage := none } (.blockedOnCall endpointId))) :=
    modifyTcb_eq_updateTcb _ hRes hT hL
  rw [h1]


/-- **The blocking call refuses as the blocking send does**
(`sendBlockRefusal`), in the state it was handed. -/
theorem endpointCallOnCore_block_refused (st : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (sender : SeLe4n.ThreadId)
    (payload : SendPayload) (executingCore : Concurrency.CoreId)
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = none)
    (hW : sendBlockWritable st sender ep.sendQ.tail = false) :
    endpointCallOnCore endpointId sender payload executingCore st =
      (st, .error (sendBlockRefusal st sender)) := by
  have hE' := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
  unfold endpointCallOnCore sendBlockRefusal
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

/-- **A call through a capability naming no endpoint** refuses with
`invalidCapability` where an object of another kind is stored and with
`objectNotFound` where none is. -/
theorem endpointCallOnCore_noEndpoint (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload) (core : Concurrency.CoreId)
    (hE : st.getEndpoint? endpointId = none) :
    endpointCallOnCore endpointId caller payload core st =
      (st, .error (if (st.getObject? endpointId).isSome then .invalidCapability 0
        else .objectNotFound)) := by
  unfold endpointCallOnCore
  simp only [hE]
  split <;> rfl

/-! ### The call's dispatch, for the shapes that link no reply -/

/-- **A refusing call refuses its dispatch** in the same state: the transfer
and the donation run only after a call that succeeded. -/
theorem endpointCallCrossCoreDispatch_of_error {st S : SystemState}
    {endpointId : SeLe4n.ObjId} {caller : SeLe4n.ThreadId} {payload : SendPayload}
    {core : Concurrency.CoreId} {e : KernelError}
    (h : endpointCallOnCore endpointId caller payload core st = (S, .error e)) :
    endpointCallCrossCoreDispatch endpointId caller payload core st = (S, .error e) := by
  unfold endpointCallCrossCoreDispatch endpointCallWithCapsOnCore
  rw [h]

/-- **The no-reply call's dispatch, written**: with no capability to transfer,
the dispatch is the written no-reply call with an empty transfer summary, for
every queue shape. -/
theorem endpointCallCrossCoreDispatch_noLink_writable (st : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (caller r : SeLe4n.ThreadId) (rt : TCB)
    (payload : SendPayload) (core : Concurrency.CoreId)
    (hReq : sendCapRequest st endpointId caller payload = none)
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = some r)
    (hT : st.getTcb? r = some rt)
    (hLinks : callRendezvousLinks st r payload = false)
    (hRes : r.isReserved = false) (hNx : sendNextWritable st rt.queueNext = true)
    (hC : (lookupTcb st caller).isSome = true) :
    endpointCallCrossCoreDispatch endpointId caller payload core st =
      (descheduleInactive (wakeThread (storeSendRendezvous st endpointId r rt.queueNext
          (sendPayloadMessage st caller payload)) r core).1 caller payload.rewindsCaller core,
       .ok ({ results := #[] }, (wakeThread (storeSendRendezvous st endpointId r rt.queueNext
          (sendPayloadMessage st caller payload)) r core).2)) := by
  unfold endpointCallCrossCoreDispatch
  rw [endpointCallWithCapsOnCore_no_caps _ _ _ _ _ hReq,
    endpointCallOnCore_noLink_writable st endpointId ep caller r rt payload core hE hH hT hLinks
      hRes hNx hC]
  simp only [hE, hH, hLinks, Except.map, Bool.false_eq_true, ↓reduceIte]

/-! ### The linking call with a capability transfer -/

/-- **What a linking call that refuses nothing writes, its transfer included**:
on the state `Z` the transfer leaves after the rendezvous, the donation and the
replenishment's migration where the caller lends its context, then the
server's priority walk.  With nothing to transfer `Z` is the rendezvous's
state and this is `callLinkWritten`. -/
noncomputable def callLinkCapsWritten (st : SystemState) (caller r : SeLe4n.ThreadId)
    (core : Concurrency.CoreId) (Z : SystemState) : SystemState :=
  match callDonationSchedContext? st caller r with
  | some sc => (PriorityInheritance.propagatePipChainCrossCore
      (migrateSchedContextReplenishment (donateSchedContextInPlace Z caller r sc) sc
        (determineTargetCore st caller) (determineTargetCore st r)) r core).1
  | none => (PriorityInheritance.propagatePipChainCrossCore Z r core).1

/-- The transfer's state and report after the linking rendezvous. -/
noncomputable def callLinkTransfer (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId) (payload : SendPayload)
    (core : Concurrency.CoreId) : CapTransferSummary × SystemState :=
  receiveTransferCapsDone (sendCapRequest st endpointId caller payload) (some endpointId)
    (receiverCapTarget? st r)
    (storeCallRendezvous st endpointId caller r rt.queueNext rid
      (sendPayloadMessage st caller payload) core)

/-- A linking call's transfer, once its rendezvous succeeded, is
`callLinkTransfer`'s. -/
theorem endpointCallWithCapsOnCore_link_ok {st S0 : SystemState} {endpointId : SeLe4n.ObjId}
    {ep : Endpoint} {caller r : SeLe4n.ThreadId} {rt : TCB} {rid : SeLe4n.ReplyId}
    {payload : SendPayload} {core : Concurrency.CoreId}
    {sgi : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = some r)
    (hT : st.getTcb? r = some rt) (hRid : rt.pendingReceiveReply = some rid)
    (hLk : callRendezvousLinks st r payload = true)
    (hC : endpointCallOnCore endpointId caller payload core st = (S0, .ok sgi)) :
    endpointCallWithCapsOnCore endpointId caller payload core st =
      ((callLinkTransfer st endpointId caller r rt rid payload core).2,
        .ok ((callLinkTransfer st endpointId caller r rt rid payload core).1, sgi)) := by
  obtain ⟨rfl, -, -⟩ := endpointCallOnCore_link_ok_eq hE hH hT hRid hLk hC
  unfold endpointCallWithCapsOnCore callLinkTransfer
  rw [hC]
  simp only [hE, Option.bind_some, hH]
  cases hq : sendCapRequest st endpointId caller payload with
  | none =>
    simp only [Option.isNone_none, ↓reduceIte, receiveTransferCapsDone, receiveTransferCaps]
  | some q =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, receiveTransferCaps_eq_done]

/-- **A linking call the cross-core dispatch completes, its transfer included,
is `callLinkCapsWritten`** on the transfer's state, whatever the queue's shape:
the transfer keeps every binding and context the donation reads. -/
theorem endpointCallCrossCoreDispatch_linkCaps_ok {st S : SystemState}
    {endpointId : SeLe4n.ObjId} {ep : Endpoint} {caller r : SeLe4n.ThreadId} {rt : TCB}
    {rid : SeLe4n.ReplyId} {payload : SendPayload} {core : Concurrency.CoreId}
    {summary : CapTransferSummary} {sgi : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = some r)
    (hT : st.getTcb? r = some rt) (hRid : rt.pendingReceiveReply = some rid)
    (hLk : callRendezvousLinks st r payload = true)
    (h : endpointCallCrossCoreDispatch endpointId caller payload core st =
      (S, .ok (summary, sgi))) :
    S = callLinkCapsWritten st caller r core
        (callLinkTransfer st endpointId caller r rt rid payload core).2 ∧
      summary = (callLinkTransfer st endpointId caller r rt rid payload core).1 ∧
      sgi = (wakeThread ((storePopHead st endpointId true r rt.queueNext).updateTcb r
        (callReceiverTcb (sendPayloadMessage st caller payload))) r core).2 := by
  unfold endpointCallCrossCoreDispatch at h
  cases hC : endpointCallOnCore endpointId caller payload core st with
  | mk S0 res0 =>
  cases res0 with
  | error e =>
    unfold endpointCallWithCapsOnCore at h
    rw [hC] at h
    cases h
  | ok sgi0 =>
  rw [endpointCallWithCapsOnCore_link_ok hE hH hT hRid hLk hC] at h
  obtain ⟨rfl, rfl, -, hRR, hCR⟩ := endpointCallOnCore_link_ok_eq hE hH hT hRid hLk hC
  obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp
    ((SeLe4n.ThreadId.toValid?_isSome_iff caller).mpr hCR)
  obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp
    ((SeLe4n.ThreadId.toValid?_isSome_iff r).mpr hRR)
  have hcv' := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hcv
  have hrv' := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hrv
  simp only [hE, hH, hLk, ↓reduceIte, hcv, hrv] at h
  have hK : handoffReadsKept (callLinkTransfer st endpointId caller r rt rid payload core).2
      (storeCallRendezvous st endpointId caller r rt.queueNext rid
        (sendPayloadMessage st caller payload) core) :=
    receiveTransferCaps_handoffReadsKept _ _ _
      (receiveTransferCaps_eq_done (sendCapRequest st endpointId caller payload) (some endpointId)
        (receiverCapTarget? st r) (storeCallRendezvous st endpointId caller r rt.queueNext rid
          (sendPayloadMessage st caller payload) core))
  have kAll := (agreeUnder_callDonationView_of_handoff hK).trans
    (storeCallRendezvous_callDonationView st endpointId caller r rt.queueNext rid
      (sendPayloadMessage st caller payload) core)
  have hD := callDonationSchedContext?_congr (c := caller) (r := r)
    (agreeUnder_callDonationView.getTcb?_binding kAll caller)
    (agreeUnder_callDonationView.getTcb?_binding kAll r)
  unfold applyCallDonationOnCore at h
  rw [applyCallDonation_characterisation, hcv', hrv'] at h
  rw [hD] at h
  unfold callLinkCapsWritten
  cases hSc : callDonationSchedContext? st caller r with
  | none =>
    simp only [hSc] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  | some sc =>
    simp only [hSc] at h
    cases hDo : donateSchedContext (callLinkTransfer st endpointId caller r rt rid payload
        core).2 caller r sc with
    | error e => rw [hDo] at h; cases h
    | ok S1 =>
      rw [hDo] at h
      rw [donateSchedContext_ok_eq hDo] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩

/-- **What the cross-core dispatch of a linking call refuses, its transfer
included**, read before any write: `callDispatchLinkRefusal?` -- the transfer
never refuses and keeps everything the donation reads. -/
theorem endpointCallCrossCoreDispatch_linkCaps_refusal {st : SystemState}
    {endpointId : SeLe4n.ObjId} {ep : Endpoint} {caller r : SeLe4n.ThreadId} {rt : TCB}
    {rid : SeLe4n.ReplyId} {payload : SendPayload} {core : Concurrency.CoreId}
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = some r)
    (hT : st.getTcb? r = some rt) (hRid : rt.pendingReceiveReply = some rid)
    (hLk : callRendezvousLinks st r payload = true) :
    refusalOf (endpointCallCrossCoreDispatch endpointId caller payload core st).2 =
      callDispatchLinkRefusal? st caller r rt rid := by
  have hR := endpointCallOnCore_link_refusal (core := core) (payload := payload)
    (caller := caller) hE hH hT hRid hLk
  unfold endpointCallCrossCoreDispatch callDispatchLinkRefusal?
  cases hC : endpointCallOnCore endpointId caller payload core st with
  | mk S0 res0 =>
  rw [hC] at hR
  cases res0 with
  | error e =>
    simp only [refusalOf] at hR
    rw [← hR]
    unfold endpointCallWithCapsOnCore
    rw [hC]
    rfl
  | ok sgi0 =>
    simp only [refusalOf] at hR
    rw [← hR, endpointCallWithCapsOnCore_link_ok hE hH hT hRid hLk hC]
    obtain ⟨rfl, rfl, -, hRR, hCR⟩ := endpointCallOnCore_link_ok_eq hE hH hT hRid hLk hC
    obtain ⟨⟨ct, hCt⟩, rp, hRp, hFree, hRidR⟩ := callLinkRefusal?_none_facts hR.symm
    obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp
      ((SeLe4n.ThreadId.toValid?_isSome_iff caller).mpr hCR)
    obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp
      ((SeLe4n.ThreadId.toValid?_isSome_iff r).mpr hRR)
    have hK : handoffReadsKept (callLinkTransfer st endpointId caller r rt rid payload core).2
        (storeCallRendezvous st endpointId caller r rt.queueNext rid
          (sendPayloadMessage st caller payload) core) :=
      receiveTransferCaps_handoffReadsKept _ _ _
        (receiveTransferCaps_eq_done (sendCapRequest st endpointId caller payload)
          (some endpointId) (receiverCapTarget? st r) (storeCallRendezvous st endpointId caller r
            rt.queueNext rid (sendPayloadMessage st caller payload) core))
    obtain ⟨hCall, hRef⟩ := storeCallRendezvous_donationRefusal_of_kept st endpointId caller r
      rt.queueNext rid (sendPayloadMessage st caller payload) core hCt hRp hFree hRidR hK
    unfold receiveRendezvousDonationRefusal? at hRef
    rw [if_pos hCall, hcv, hrv] at hRef
    dsimp only at hRef
    simp only [hE, hH, hLk, ↓reduceIte, hcv, hrv]
    have hA := applyCallDonationOnCore_refusal (callLinkTransfer st endpointId caller r rt rid
      payload core).2 cv rv (determineTargetCore st caller) (determineTargetCore st r)
    rw [hRef] at hA
    split
    · rename_i e hX; rw [hX] at hA; exact hA
    · rename_i S1 hX; rw [hX] at hA; exact hA

/-- **The no-reply call's dispatch with its transfer, written**, for every queue
shape: the written no-reply call, then the specification's transfer of the
caller's request to the receiver's side, both read before the rendezvous; no
donation and no priority walk follow. -/
theorem endpointCallCrossCoreDispatch_noLink_transfer (st : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (caller r : SeLe4n.ThreadId) (rt : TCB)
    (payload : SendPayload) (core : Concurrency.CoreId)
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = some r)
    (hT : st.getTcb? r = some rt)
    (hLinks : callRendezvousLinks st r payload = false)
    (hRes : r.isReserved = false) (hNx : sendNextWritable st rt.queueNext = true)
    (hC : (lookupTcb st caller).isSome = true) :
    endpointCallCrossCoreDispatch endpointId caller payload core st =
      ((receiveTransferCapsDone (sendCapRequest st endpointId caller payload) (some endpointId)
          (receiverCapTarget? st r)
          (descheduleInactive (wakeThread (storeSendRendezvous st endpointId r rt.queueNext
            (sendPayloadMessage st caller payload)) r core).1 caller payload.rewindsCaller
            core)).2,
       .ok ((receiveTransferCapsDone (sendCapRequest st endpointId caller payload)
          (some endpointId) (receiverCapTarget? st r)
          (descheduleInactive (wakeThread (storeSendRendezvous st endpointId r rt.queueNext
            (sendPayloadMessage st caller payload)) r core).1 caller payload.rewindsCaller
            core)).1,
         (wakeThread (storeSendRendezvous st endpointId r rt.queueNext
            (sendPayloadMessage st caller payload)) r core).2)) := by
  unfold endpointCallCrossCoreDispatch endpointCallWithCapsOnCore
  rw [endpointCallOnCore_noLink_writable st endpointId ep caller r rt payload core hE hH hT hLinks
    hRes hNx hC]
  simp only [hE, Option.bind_some, hH]
  cases hq : sendCapRequest st endpointId caller payload with
  | none =>
    simp only [Option.isNone_none, ↓reduceIte, receiveTransferCapsDone, receiveTransferCaps,
      hLinks, Bool.false_eq_true]
  | some q =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, receiveTransferCaps_eq_done,
      hLinks]

/-! ### The send that transfers capabilities -/

/-- A send whose rendezvous or block refuses refuses with its transfer too:
nothing is transferred. -/
theorem endpointSendDualWithCapsOnCore_of_error {st S : SystemState}
    {endpointId : SeLe4n.ObjId} {sender : SeLe4n.ThreadId} {payload : SendPayload}
    {core : Concurrency.CoreId} {e : KernelError}
    (h : endpointSendDualOnCore endpointId sender payload core st = (S, .error e)) :
    endpointSendDualWithCapsOnCore endpointId sender payload core st = (S, .error e) := by
  unfold endpointSendDualWithCapsOnCore
  rw [h]

/-- **The send rendezvous with its transfer, written**, for every queue shape:
the written rendezvous and wake, then the specification's transfer of the
sender's request to the receiver's side, both read before the rendezvous. -/
theorem endpointSendDualWithCapsOnCore_rendezvous_transfer (st : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (sender r : SeLe4n.ThreadId) (rt : TCB)
    (payload : SendPayload) (core : Concurrency.CoreId)
    (hE : st.getEndpoint? endpointId = some ep) (hH : ep.receiveQ.head = some r)
    (hT : st.getTcb? r = some rt) (hS : (st.getTcb? sender).isSome = true)
    (hRes : r.isReserved = false) (hNx : sendNextWritable st rt.queueNext = true) :
    endpointSendDualWithCapsOnCore endpointId sender payload core st =
      ((receiveTransferCapsDone (sendCapRequest st endpointId sender payload) (some endpointId)
          (receiverCapTarget? st r)
          (wakeThread (storeSendRendezvous st endpointId r rt.queueNext
            (sendPayloadMessage st sender payload)) r core).1).2,
       .ok ((receiveTransferCapsDone (sendCapRequest st endpointId sender payload)
          (some endpointId) (receiverCapTarget? st r)
          (wakeThread (storeSendRendezvous st endpointId r rt.queueNext
            (sendPayloadMessage st sender payload)) r core).1).1,
         (wakeThread (storeSendRendezvous st endpointId r rt.queueNext
            (sendPayloadMessage st sender payload)) r core).2)) := by
  unfold endpointSendDualWithCapsOnCore
  rw [endpointSendDualOnCore_rendezvous_writable st endpointId ep sender r rt payload core hE hH
    hT hS hRes hNx]
  simp only [hE, Option.bind_some, hH]
  cases hq : sendCapRequest st endpointId sender payload with
  | none =>
    simp only [Option.isNone_none, ↓reduceIte, receiveTransferCapsDone, receiveTransferCaps]
  | some q =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, receiveTransferCaps_eq_done]

end SeLe4n.Kernel
