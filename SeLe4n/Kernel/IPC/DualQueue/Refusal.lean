/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.DualQueue.Core
import SeLe4n.Model.StoredState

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
handed: no endpoint, no waiter on the side named, or a first waiter that is no
thread; `none` when the pop succeeds. -/
def popHeadRefusal? (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st : SystemState) :
    Option KernelError :=
  match st.getObject? endpointId with
  | some (.endpoint ep) =>
      match ep.headOf isReceiveQ with
      | none => some .endpointQueueEmpty
      | some tid =>
          match lookupTcb st tid with
          | none => some .objectNotFound
          | some _ => none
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

/-- A thread lookup after storing an endpoint over an endpoint is the lookup before. -/
theorem lookupTcb_storedState_endpoint {st : SystemState} {id : SeLe4n.ObjId} {e0 : Endpoint}
    (h0 : st.objects[id]? = some (.endpoint e0)) (e : Endpoint) (n : SeLe4n.ThreadId) :
    lookupTcb (storedState id (.endpoint e) st) n = lookupTcb st n :=
  lookupTcb_storeObject_nonTcb (fun _ h => by cases h) (fun _ h => by cases h) h0 (storeObject_eq_storedState _ _ _) n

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
  cases st.getObject? endpointId with
  | none => rfl
  | some o =>
    cases o with
    | endpoint ep =>
      dsimp only
      cases ep.headOf isReceiveQ with
      | none => rfl
      | some tid =>
        dsimp only
        cases lookupTcb st tid with
        | none => rfl
        | some headTcb => rw [storeObject_eq_storedState]
    | _ => rfl

/-- **The refusal `endpointQueueEnqueue` answers**, read off the state it is
handed: no endpoint, an enqueued thread that is no thread, is not ready or
still holds a ring link, or an endpoint the other side waits on; `none` when
the enqueue succeeds. -/
def enqueueRefusal? (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st : SystemState) : Option KernelError :=
  match st.getObject? endpointId with
  | some (.endpoint ep) =>
      match lookupTcb st tid with
      | none => some .objectNotFound
      | some tcb =>
          if tcb.ipcState ≠ .ready then some .alreadyWaiting
          else if tcb.waitNextCode ≠ 0 then some .illegalState
          else if ep.waitHeadCode ≠ 0 ∧ ep.receiversWait ≠ isReceiveQ then some .illegalState
          else none
  | some _ => some (.invalidCapability 0)
  | none => some .objectNotFound

/-- **The enqueue refuses exactly as `enqueueRefusal?` reads**, on any state. -/
theorem endpointQueueEnqueue_refusal (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st : SystemState) :
    (match endpointQueueEnqueue endpointId isReceiveQ tid st with
     | .error e => some e
     | .ok _ => none) = enqueueRefusal? endpointId isReceiveQ tid st := by
  unfold endpointQueueEnqueue enqueueRefusal?
  cases st.getObject? endpointId with
  | none => rfl
  | some o =>
    cases o with
    | endpoint ep =>
      dsimp only
      cases lookupTcb st tid with
      | none => rfl
      | some tcb =>
        dsimp only
        by_cases hS : tcb.ipcState ≠ .ready
        · rw [ite_eq_left hS, ite_eq_left hS]
        rw [ite_eq_right hS, ite_eq_right hS]
        by_cases hL : tcb.waitNextCode ≠ 0
        · rw [ite_eq_left hL, ite_eq_left hL]
        rw [ite_eq_right hL, ite_eq_right hL]
        by_cases hW : ep.waitHeadCode ≠ 0 ∧ ep.receiversWait ≠ isReceiveQ
        · rw [ite_eq_left hW, ite_eq_left hW]
        rw [ite_eq_right hW, ite_eq_right hW, storeObject_eq_storedState]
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
handed: a reply object that is absent, not free or the reserved id `0`, a
caller that is no thread, or a caller already holding a reply object; `none`
when the link succeeds. -/
def linkCallerReplyRefusal? (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (st : SystemState) : Option KernelError :=
  match st.getReply? rid with
  | some r =>
      if r.isFree && !rid.isReserved then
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
    by_cases hF : (r.isFree && !rid.isReserved) = true
    · rw [ite_eq_left hF, ite_eq_left hF, (storeObject_eq_storedState _ _ _)]
      dsimp only
      rw [getTcb?_storedState_nonTcb (fun _ h => by cases h) (fun _ h => by cases h) hO]
      cases st.getTcb? caller with
      | none => rfl
      | some tcb =>
        dsimp only
        by_cases hN : tcb.replyObject.isNone = true
        · rw [ite_eq_left hN, ite_eq_left hN, (storeObject_eq_storedState _ _ _)]
        · rw [ite_eq_right hN, ite_eq_right hN]
    · rw [ite_eq_right hF, ite_eq_right hF]

end SeLe4n.Kernel
