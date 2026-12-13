/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.DualQueue.Core

/-!
# An endpoint queue operation's refusal, read before it writes

WS-SX SX53.3 (checks-first): the refusal each dual-queue primitive answers,
read off the state it is handed, before any write.  A transition built from
these steps decides whether it refuses before its first write, and the write
that follows cannot fail, so no entry state is kept alive across it and no
result is built for it.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **The refusal `endpointQueuePopHead` answers**, read off the state it is
handed: no endpoint, an empty queue, a head that is no thread, or a successor
that is no thread; `none` when the pop succeeds. -/
def popHeadRefusal? (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st : SystemState) :
    Option KernelError :=
  match st.getObject? endpointId with
  | some (.endpoint ep) =>
      match (if isReceiveQ then ep.receiveQ else ep.sendQ).head with
      | none => some .endpointQueueEmpty
      | some tid =>
          match lookupTcb st tid with
          | none => some .objectNotFound
          | some headTcb =>
              match headTcb.queueNext with
              | none => none
              | some n => if (lookupTcb st n).isSome then none else some .objectNotFound
  | some _ => some (.invalidCapability 0)
  | none => some .objectNotFound

/-- A write of a non-thread object leaves every thread lookup as it was,
given a non-thread object already stood at that id. -/
theorem lookupTcb_storeObject_nonTcb {st st' : SystemState} {id : SeLe4n.ObjId}
    {o o0 : KernelObject} (hO : ∀ t, o ≠ .tcb t) (hO0 : ∀ t, o0 ≠ .tcb t)
    (h0 : st.objects[id]? = some o0) (h : storeObject id o st = .ok ((), st'))
    (n : SeLe4n.ThreadId) : lookupTcb st' n = lookupTcb st n := by
  unfold storeObject at h
  cases h
  unfold lookupTcb SystemState.getTcb?
  simp only [ObjectStore.getElem?_insert']
  by_cases hE : id = n.toObjId
  · subst hE
    simp only [beq_self_eq_true, ↓reduceIte, h0]
    cases o <;> cases o0 <;> first | rfl | exact absurd rfl (hO _) | exact absurd rfl (hO0 _)
  · simp only [beq_iff_eq, hE, ↓reduceIte]

/-- The state a store leaves: `storeObject` never refuses. -/
def storedState (id : SeLe4n.ObjId) (o : KernelObject) (st : SystemState) : SystemState :=
  match storeObject id o st with
  | .ok ((), s) => s
  | .error _ => st

theorem storeObject_eq_ok {id : SeLe4n.ObjId} {o : KernelObject} {st : SystemState} :
    storeObject id o st = .ok ((), storedState id o st) := rfl

/-- A thread lookup after storing an endpoint over an endpoint is the lookup before. -/
theorem lookupTcb_storedState_endpoint {st : SystemState} {id : SeLe4n.ObjId} {e0 : Endpoint}
    (h0 : st.objects[id]? = some (.endpoint e0)) (e : Endpoint) (n : SeLe4n.ThreadId) :
    lookupTcb (storedState id (.endpoint e) st) n = lookupTcb st n :=
  lookupTcb_storeObject_nonTcb (fun _ h => by cases h) (fun _ h => by cases h) h0 storeObject_eq_ok n

/-- A TCB write on a thread is the store of the written TCB. -/
theorem modifyTcb_eq_stored {s : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    (f : TCB → TCB) (h : lookupTcb s tid = some t) :
    modifyTcb s tid f = .ok (storedState tid.toObjId (.tcb (f t)) s) := by
  unfold modifyTcb; rw [h]; rfl

/-- A thread lookup after storing a TCB. -/
theorem lookupTcb_storedState_tcb (s : SystemState) (k : SeLe4n.ObjId) (x : TCB)
    (n : SeLe4n.ThreadId) :
    lookupTcb (storedState k (.tcb x) s) n =
      if n.isReserved then none else if k = n.toObjId then some x else lookupTcb s n := by
  unfold lookupTcb SystemState.getTcb? storedState storeObject
  simp only [ObjectStore.getElem?_insert']
  by_cases hR : n.isReserved = true
  · simp only [hR, ↓reduceIte]
  · by_cases hE : k = n.toObjId
    · simp only [hR, hE, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
    · simp only [hR, hE, beq_iff_eq, ↓reduceIte, Bool.false_eq_true]

/-- **The pop refuses exactly as `popHeadRefusal?` reads**, on any state. -/
theorem endpointQueuePopHead_refusal (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (st : SystemState) :
    (match endpointQueuePopHead endpointId isReceiveQ st with
     | .error e => some e
     | .ok _ => none) = popHeadRefusal? endpointId isReceiveQ st := by
  unfold endpointQueuePopHead popHeadRefusal?
  cases hO : st.getObject? endpointId with
  | none => rfl
  | some o =>
    cases o with
    | endpoint ep =>
      dsimp only
      cases (if isReceiveQ then ep.receiveQ else ep.sendQ).head with
      | none => rfl
      | some tid =>
        dsimp only
        cases hT : lookupTcb st tid with
        | none => rfl
        | some headTcb =>
          dsimp only
          have hEp : st.objects[endpointId]? = some (.endpoint ep) := by
            unfold SystemState.getObject? at hO; exact hO
          rw [storeObject_eq_ok]
          dsimp only
          cases hN : headTcb.queueNext with
          | none =>
            dsimp only
            unfold storeTcbQueueLinks
            rw [modifyTcb_eq_stored _ (by rw [lookupTcb_storedState_endpoint hEp]; exact hT)]
          | some n =>
            dsimp only
            rw [lookupTcb_storedState_endpoint hEp]
            cases hNT : lookupTcb st n with
            | none => rfl
            | some nTcb =>
              dsimp only
              unfold storeTcbQueueLinks
              rw [modifyTcb_eq_stored _ (by rw [lookupTcb_storedState_endpoint hEp]; exact hNT)]
              dsimp only
              rw [modifyTcb_eq_stored (t := if n.toObjId = tid.toObjId then
                  tcbWithQueueLinks nTcb none (some .endpointHead) nTcb.queueNext else headTcb) _
                (by
                  rw [lookupTcb_storedState_tcb, lookupTcb_storedState_endpoint hEp]
                  have hR : tid.isReserved = false := by
                    unfold lookupTcb at hT; split at hT
                    · cases hT
                    · next hR => simpa using hR
                  simp only [hR, Bool.false_eq_true, ↓reduceIte]
                  split <;> simp_all)]
              rfl
    | _ => rfl

/-- **The refusal `endpointQueueEnqueue` answers**, read off the state it is
handed: no endpoint, an enqueued thread that is no thread, is not ready or
still carries queue links, or a queue tail that is no thread; `none` when the
enqueue succeeds. -/
def enqueueRefusal? (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st : SystemState) : Option KernelError :=
  match st.getObject? endpointId with
  | some (.endpoint ep) =>
      match lookupTcb st tid with
      | none => some .objectNotFound
      | some tcb =>
          if tcb.ipcState ≠ .ready then some .alreadyWaiting
          else if tcb.queuePPrev.isSome || tcb.queuePrev.isSome || tcb.queueNext.isSome then
            some .illegalState
          else
            match (if isReceiveQ then ep.receiveQ else ep.sendQ).tail with
            | none => none
            | some tailTid => if (lookupTcb st tailTid).isSome then none else some .objectNotFound
  | some _ => some (.invalidCapability 0)
  | none => some .objectNotFound

/-- **The enqueue refuses exactly as `enqueueRefusal?` reads**, on any state. -/
theorem endpointQueueEnqueue_refusal (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st : SystemState) :
    (match endpointQueueEnqueue endpointId isReceiveQ tid st with
     | .error e => some e
     | .ok _ => none) = enqueueRefusal? endpointId isReceiveQ tid st := by
  unfold endpointQueueEnqueue enqueueRefusal?
  cases hO : st.getObject? endpointId with
  | none => rfl
  | some o =>
    cases o with
    | endpoint ep =>
      have hEp : st.objects[endpointId]? = some (.endpoint ep) := by
        unfold SystemState.getObject? at hO; exact hO
      dsimp only
      cases hT : lookupTcb st tid with
      | none => rfl
      | some tcb =>
        dsimp only
        have hR : tid.isReserved = false := by
          unfold lookupTcb at hT; split at hT
          · cases hT
          · next hR => simpa using hR
        by_cases hS : tcb.ipcState ≠ .ready
        · rw [if_pos hS, if_pos hS]
        rw [if_neg hS, if_neg hS]
        by_cases hL : (tcb.queuePPrev.isSome || tcb.queuePrev.isSome || tcb.queueNext.isSome) = true
        · rw [if_pos hL, if_pos hL]
        rw [if_neg hL, if_neg hL]
        cases (if isReceiveQ then ep.receiveQ else ep.sendQ).tail with
        | none =>
          dsimp only
          rw [storeObject_eq_ok]
          dsimp only
          unfold storeTcbQueueLinks
          rw [modifyTcb_eq_stored _ (by rw [lookupTcb_storedState_endpoint hEp]; exact hT)]
        | some tailTid =>
          dsimp only
          cases hTT : lookupTcb st tailTid with
          | none => rfl
          | some tailTcb =>
            dsimp only
            rw [storeObject_eq_ok]
            dsimp only
            unfold storeTcbQueueLinks
            rw [modifyTcb_eq_stored _ (by rw [lookupTcb_storedState_endpoint hEp]; exact hTT)]
            dsimp only
            rw [modifyTcb_eq_stored (t := if tailTid.toObjId = tid.toObjId then
                tcbWithQueueLinks tailTcb tailTcb.queuePrev tailTcb.queuePPrev (some tid) else tcb) _
              (by
                rw [lookupTcb_storedState_tcb, lookupTcb_storedState_endpoint hEp]
                simp only [hR, Bool.false_eq_true, ↓reduceIte]
                split <;> simp_all)]
            rfl
    | _ => rfl

/-- A TCB read after storing a non-thread object over a non-thread object is
the read before. -/
theorem getTcb?_storedState_nonTcb {st : SystemState} {id : SeLe4n.ObjId}
    {o o0 : KernelObject} (hO : ∀ t, o ≠ .tcb t) (hO0 : ∀ t, o0 ≠ .tcb t)
    (h0 : st.objects[id]? = some o0) (n : SeLe4n.ThreadId) :
    (storedState id o st).getTcb? n = st.getTcb? n := by
  unfold SystemState.getTcb? storedState storeObject
  simp only [ObjectStore.getElem?_insert']
  by_cases hE : id = n.toObjId
  · subst hE
    simp only [beq_self_eq_true, ↓reduceIte, h0]
    cases o <;> cases o0 <;> first | rfl | exact absurd rfl (hO _) | exact absurd rfl (hO0 _)
  · simp only [beq_iff_eq, hE, ↓reduceIte]

/-- **The refusal `linkCallerReply` answers**, read off the state it is
handed: a reply object that is absent or not free, a caller that is no
thread, or a caller already holding a reply object; `none` when the link
succeeds. -/
def linkCallerReplyRefusal? (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (st : SystemState) : Option KernelError :=
  match st.getReply? rid with
  | some r =>
      if r.isFree then
        match st.getTcb? caller with
        | none => some .objectNotFound
        | some tcb => if tcb.replyObject.isNone then none else some .replyCapInvalid
      else some .replyCapInvalid
  | none => some .replyCapInvalid

/-- **The link refuses exactly as `linkCallerReplyRefusal?` reads**, on any state. -/
theorem linkCallerReply_refusal (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (st : SystemState) :
    (match SystemState.linkCallerReply caller rid st with
     | .error e => some e
     | .ok _ => none) = linkCallerReplyRefusal? caller rid st := by
  unfold SystemState.linkCallerReply SystemState.linkReply linkCallerReplyRefusal?
  cases hR : st.getReply? rid with
  | none => rfl
  | some r =>
    have hO : st.objects[rid.toObjId]? = some (.reply r) := by
      unfold SystemState.getReply? at hR; split at hR <;> simp_all
    dsimp only
    by_cases hF : r.isFree = true
    · rw [if_pos hF, if_pos hF, storeObject_eq_ok]
      dsimp only
      rw [getTcb?_storedState_nonTcb (fun _ h => by cases h) (fun _ h => by cases h) hO]
      cases st.getTcb? caller with
      | none => rfl
      | some tcb =>
        dsimp only
        by_cases hN : tcb.replyObject.isNone = true
        · rw [if_pos hN, if_pos hN, storeObject_eq_ok]
        · rw [if_neg hN, if_neg hN]
    · rw [if_neg hF, if_neg hF]

end SeLe4n.Kernel
