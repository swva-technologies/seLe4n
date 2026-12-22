/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.EndpointSend
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallDispatch

/-!
# The call rendezvous, written in place

WS-ZA ZA4.7: a call that finds a receiver waiting writes the endpoint, the
receiver, its queue successor, the caller, the reply object, the run queues
and the reply-waiter links.  The specification (`endpointCallOnCore` inside
`endpointCallCrossCoreDispatch`) reaches each write through a step that may
refuse, so its compiled form keeps the pre-state alive for the refusal and
copies every table it writes.  Here every refusal is ruled out before the first
write (`callRendezvousFast`, the seL4 decode/perform split), and the writes run
on a state nothing else holds (`storeCallRendezvous`), proven equal to the
specification (`callRendezvous_inPlace_eq`).

What makes the proof go without a table invariant is that each write either
rewrites a present id in its cell (`ObjectStore.findsKey`) or maps one cell's value
(`ObjectStore.mapValueAt`): neither touches another cell, so the in-place question asked of
the pre-state stays answered along the chain (`objectsKeepFinds`).
-/

namespace SeLe4n.Model.SystemState

open SeLe4n.Kernel.RobinHood


theorem mapTcbInPlace_keepsFinds (st : SystemState) (t : SeLe4n.ThreadId) (g : TCB → TCB) :
    (st.mapTcbInPlace t g).objectsKeepFinds st := fun _ =>
  ObjectStore.findsKey_mapValueAt _ _ _ _

theorem updateTcbAtCode_keepsFinds (st : SystemState) (k : UInt64) (g : TCB → TCB) :
    (st.updateTcbAtCode k g).objectsKeepFinds st := by
  unfold updateTcbAtCode; split
  · exact .refl _
  · exact mapTcbInPlace_keepsFinds _ _ _

theorem runAppendLinks_keepsFinds (st : SystemState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    (st.runAppendLinks c t p).objectsKeepFinds st := by
  unfold runAppendLinks
  exact (updateTcbAtCode_keepsFinds _ _ _).trans
    ((updateTcbAtCode_keepsFinds _ _ _).trans (mapTcbInPlace_keepsFinds _ _ _))

theorem runEnqueueAdmitted_keepsFinds (st : SystemState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    (st.runEnqueueAdmitted c t p).objectsKeepFinds st := by
  have h := runEnqueueAdmitted_objects st c t p
  split at h
  · exact .of_objects_eq h
  · exact fun k => by rw [h]; exact runAppendLinks_keepsFinds st c t p k

end SeLe4n.Model.SystemState

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood

/-- A wake's enqueue rewrites the woken TCB where it stands and maps run-link
slots, so it moves no key. -/
theorem enqueueRunnableOnCore_keepsFinds (st : SystemState) (c : Concurrency.CoreId)
    (tid : SeLe4n.ThreadId) (hF : st.objects.findsKey tid.toObjId = true) :
    (enqueueRunnableOnCore st c tid).objectsKeepFinds st := by
  unfold enqueueRunnableOnCore
  split
  · split
    · exact .refl _
    · exact fun k => ((SystemState.runEnqueueAdmitted_keepsFinds _ c tid _) k).trans
        (ObjectStore.findsKey_insert_of_findsKey k _ hF)
  · exact .refl _

/-- `enqueueRunnableOnCore_objectsAgreeOffRunLinks_of_ready` with the woken key
found in place instead of a well-formed table. -/
theorem enqueueRunnableOnCore_agree_of_findsKey
    (st : SystemState) (c : Concurrency.CoreId) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hTcb : st.getTcb? tid = some tcb) (hReady : tcb.ipcState = .ready)
    (hF : st.objects.findsKey tid.toObjId = true) :
    (enqueueRunnableOnCore st c tid).objectsAgreeOffRunLinks st := by
  have hObjTcb := (SystemState.getTcb?_eq_some_iff st tid tcb).mp hTcb
  have hVal : (KernelObject.tcb (tcb.setIpcState .ready)) = .tcb tcb := by rw [TCB.setIpcState_ready_of_ready hReady]
  unfold enqueueRunnableOnCore
  simp only [SystemState.getTcbWitnessed?_eq_some hTcb]
  split
  · exact .refl _
  · refine SystemState.objectsAgreeOffRunLinks.congr rfl rfl
      ((SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks _ c tid _).trans
        (.of_getElem_eq fun oid => ?_))
    show (st.objects.insert tid.toObjId (.tcb (tcb.setIpcState .ready)))[oid]?
        = st.objects[oid]?
    rw [hVal]
    by_cases hEq : tid.toObjId = oid
    · subst hEq
      rw [ObjectStore.getElem?_insert_self_of_findsKey _ hF]
      exact hObjTcb.symm
    · exact ObjectStore.getElem?_insert_ne_of_findsKey oid _ hF hEq

/-- A write that holds every object up to run links keeps every store local:
the check reads only the kind at each key (WS-UC UC2). -/
theorem storeLeaves_of_agree {s s' : SystemState} (hA : s'.objectsAgreeOffRunLinks s)
    {id : SeLe4n.ObjId} {ty : KernelObjectType}
    (h : storeLeavesIndexAndTypes s id ty = true) :
    storeLeavesIndexAndTypes s' id ty = true := by
  unfold storeLeavesIndexAndTypes at h ⊢
  rw [SystemState.storeKeepsKind_of_getObjectType? (hA.getObjectType? id)]
  exact h

theorem runUnlinkLinks_keepsFinds (st : SystemState) (t : SeLe4n.ThreadId)
    (pv nx bpv bnx : UInt64) : (st.runUnlinkLinks t pv nx bpv bnx).objectsKeepFinds st := by
  unfold SystemState.runUnlinkLinks
  exact (SystemState.mapTcbInPlace_keepsFinds _ _ _).trans
    ((SystemState.updateTcbAtCode_keepsFinds _ _ _).trans
    ((SystemState.updateTcbAtCode_keepsFinds _ _ _).trans
    ((SystemState.updateTcbAtCode_keepsFinds _ _ _).trans
    (SystemState.updateTcbAtCode_keepsFinds _ _ _))))

/-- The dequeue rewrites run links where they stand, so it moves no key. -/
theorem removeRunnableOnCore_keepsFinds (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : Concurrency.CoreId) : (removeRunnableOnCore st tid c).objectsKeepFinds st := by
  intro k
  show (st.runRemoveOnCore c tid).objects.findsKey k = _
  rw [SystemState.runRemoveOnCore_objects]
  split
  · exact runUnlinkLinks_keepsFinds st tid _ _ _ _ k
  · rfl

/-- Joining a reply-waiter queue maps three slots' values, so it moves no key. -/
theorem linkReplyWaiter_keepsFinds (st : SystemState) (w s : SeLe4n.ThreadId) :
    (st.linkReplyWaiter w s).objectsKeepFinds st := by
  unfold SystemState.linkReplyWaiter
  simp only [SystemState.updateTcbAtLink_eq_code]
  exact (SystemState.mapTcbInPlace_keepsFinds _ _ _).trans
    ((SystemState.updateTcbAtCode_keepsFinds _ _ _).trans
    (SystemState.mapTcbInPlace_keepsFinds _ _ _))

/-- The SchedContext a call donates, read off the two bindings alone. -/
def donationOfBindings : Option SchedContextBinding → Option SchedContextBinding →
    Option SeLe4n.SchedContextId
  | some .unbound, some b => b.scId?
  | _, _ => none

theorem callDonationSchedContext?_eq_bindings (st : SystemState) (c r : SeLe4n.ThreadId) :
    callDonationSchedContext? st c r =
      donationOfBindings ((lookupTcb st r).map TCB.schedContextBinding)
        ((lookupTcb st c).map TCB.schedContextBinding) := by
  unfold callDonationSchedContext?
  cases lookupTcb st r with
  | none => rfl
  | some rt =>
    cases hb : rt.schedContextBinding <;> cases lookupTcb st c <;>
      simp only [hb, Option.map_some, Option.map_none, donationOfBindings]

/-- Two states whose two threads hold the same bindings agree on the donation. -/
theorem callDonationSchedContext?_congr {s s' : SystemState} {c r : SeLe4n.ThreadId}
    (hc : (s'.getTcb? c).map TCB.schedContextBinding = (s.getTcb? c).map TCB.schedContextBinding)
    (hr : (s'.getTcb? r).map TCB.schedContextBinding = (s.getTcb? r).map TCB.schedContextBinding) :
    callDonationSchedContext? s' c r = callDonationSchedContext? s c r := by
  have hl : ∀ x, (s'.getTcb? x).map TCB.schedContextBinding =
      (s.getTcb? x).map TCB.schedContextBinding →
      (lookupTcb s' x).map TCB.schedContextBinding =
        (lookupTcb s x).map TCB.schedContextBinding := fun x h => by
    unfold lookupTcb; split
    · rfl
    · exact h
  rw [callDonationSchedContext?_eq_bindings, callDonationSchedContext?_eq_bindings,
    hl c hc, hl r hr]

/-- The donation guard on the two TCBs: a call donates only to an unbound
receiver from a caller holding a SchedContext. -/
@[inline] def callDonatesNothing (ct rt : TCB) : Bool :=
  match rt.schedContextBinding with
  | .unbound => match ct.schedContextBinding with
    | .unbound => true
    | _ => false
  | _ => true

/-- The reply object a call links its caller into. -/
@[inline] def replyWithCaller (caller : SeLe4n.ThreadId) : KernelObject → KernelObject
  | .reply r => .reply { r with callerCode := SeLe4n.ThreadId.linkCode (some caller) }
  | o => o

/-- The receiver a call wakes: ready, holding the message. -/
@[inline] def callReceiverTcb (msg : IpcMessage) (t : TCB) : TCB :=
  (TCB.setIpcState { t with pendingMessage := some msg } .ready)

/-- The caller a call blocks: waiting on the receiver's reply. -/
@[inline] def callCallerTcb (endpointId : SeLe4n.ObjId) (r : SeLe4n.ThreadId) (t : TCB) : TCB :=
  (TCB.setIpcState { t with pendingMessage := none } (.blockedOnReply endpointId (some r)))

/-- **The call rendezvous writes only its slots**: the send rendezvous's slots
(`sendWakesInPlace`), the caller and the reply object each rewritten where they
stand, each store changing only `objects`, the caller a third unreserved thread
holding no reply object, the reply object free, and no SchedContext donated. -/
@[inline] def callWakesInPlace (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId) : Bool :=
  sendWakesInPlace st endpointId r rt.queueNext &&
  !caller.isReserved && caller != r &&
  (match rt.queueNext with
   | none => true
   | some n => caller != n) &&
  storeLeavesIndexAndTypes st caller.toObjId .tcb &&
  st.objects.findsKey caller.toObjId &&
  storeLeavesIndexAndTypes st rid.toObjId .reply &&
  st.objects.findsKey rid.toObjId &&
  (match st.getTcb? caller with
   | some ct => ct.replyObject.isNone && callDonatesNothing ct rt
   | none => false) &&
  (match st.getReply? rid with
   | some rp => rp.isFree && !rid.isReserved
   | none => false)

/-- `callWakesInPlace` as it is compiled: the receiver's successor asked of its
link code (`sendWakesInPlaceCode`, `queueSuccessorDiffers`), so no `some` cell
is built for a receiver with a successor (`callWakesInPlace_eq_impl`). -/
@[inline] def callWakesInPlaceImpl (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId) : Bool :=
  sendWakesInPlaceCode st endpointId r rt.queueNextCode &&
  !caller.isReserved && caller != r &&
  queueSuccessorDiffers caller rt.queueNextCode &&
  storeLeavesIndexAndTypes st caller.toObjId .tcb &&
  st.objects.findsKey caller.toObjId &&
  storeLeavesIndexAndTypes st rid.toObjId .reply &&
  st.objects.findsKey rid.toObjId &&
  (match st.getTcb? caller with
   | some ct => ct.replyObject.isNone && callDonatesNothing ct rt
   | none => false) &&
  st.replyLinkable rid

@[csimp] theorem callWakesInPlace_eq_impl : @callWakesInPlace = @callWakesInPlaceImpl := by
  funext st endpointId caller r rt rid
  unfold callWakesInPlace callWakesInPlaceImpl
  rw [sendWakesInPlaceCode_eq, queueSuccessorDiffers_eq, TCB.ofLinkCode_queueNextCode]
  rfl

/-- The call rendezvous's writes up to the priority walk, each in its slot: the
receiver popped and handed the message, woken on its home core; the caller
blocked on its reply, linked to the reply object the receiver stashed, taken off
its core and queued on the receiver's reply waiters. -/
noncomputable def storeCallRendezvous (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (core : Concurrency.CoreId) : SystemState :=
  let s2 := (storePopHead st endpointId true r next).updateTcb r (callReceiverTcb msg)
  let s3 := enqueueRunnableOnCore s2 (determineTargetCore s2 r) r
  let s5 := (s3.updateTcb caller (callCallerTcb endpointId r)).modifyObject rid.toObjId
    (replyWithCaller caller)
  let s7 := (s5.updateTcb caller (fun t => { t with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) })).updateTcb r
    (fun t => { t with pendingReceiveReplyCode := 0 })
  (removeRunnableOnCore s7 caller core).linkReplyWaiter caller r

/-- `storeCallRendezvous` behind the successor's link word, so a caller holding
the word builds no `some` cell for it (`storeCallRendezvousCode_eq`). -/
@[noinline] def storeCallRendezvousCode (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (nextCode : UInt64) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (core : Concurrency.CoreId) : SystemState :=
  let s2 := (storePopHeadCode st endpointId true r nextCode).updateTcb r (callReceiverTcb msg)
  let s3 := enqueueRunnableOnCore s2 (determineTargetCore s2 r) r
  let s5 := (s3.updateTcb caller (callCallerTcb endpointId r)).modifyObject rid.toObjId
    (replyWithCaller caller)
  let s7 := (s5.updateTcb caller (fun t => { t with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) })).updateTcb r
    (fun t => { t with pendingReceiveReplyCode := 0 })
  (removeRunnableOnCore s7 caller core).linkReplyWaiter caller r

theorem storeCallRendezvousCode_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (nextCode : UInt64) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (core : Concurrency.CoreId) :
    storeCallRendezvousCode st endpointId caller r nextCode rid msg core =
      storeCallRendezvous st endpointId caller r (SeLe4n.ThreadId.ofLinkCode nextCode) rid msg
        core := by
  unfold storeCallRendezvousCode storeCallRendezvous
  rw [storePopHeadCode_eq]

/-- **The call rendezvous takes its slots and the caller's reply in place**:
`callWakesInPlace` without its donation test — the send rendezvous's slots, the
caller a third unreserved thread holding no reply object, the reply object
free, each store changing only `objects`.  What the call then donates is the
caller's own question (`callWakesInPlace`'s `callDonatesNothing`, or a
donation's checks). -/
@[inline] def callTakesReplyInPlace (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId) : Bool :=
  sendWakesInPlace st endpointId r rt.queueNext &&
  !caller.isReserved && caller != r &&
  (match rt.queueNext with
   | none => true
   | some n => caller != n) &&
  storeLeavesIndexAndTypes st caller.toObjId .tcb &&
  st.objects.findsKey caller.toObjId &&
  storeLeavesIndexAndTypes st rid.toObjId .reply &&
  st.objects.findsKey rid.toObjId &&
  (match st.getTcb? caller with
   | some ct => ct.replyObject.isNone
   | none => false) &&
  (match st.getReply? rid with
   | some rp => rp.isFree && !rid.isReserved
   | none => false)

/-- `callTakesReplyInPlace` as it is compiled: the receiver's successor asked
of its link code, so no `some` cell is built for it
(`callTakesReplyInPlace_eq_impl`). -/
@[inline] def callTakesReplyInPlaceImpl (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId) : Bool :=
  sendWakesInPlaceCode st endpointId r rt.queueNextCode &&
  !caller.isReserved && caller != r &&
  queueSuccessorDiffers caller rt.queueNextCode &&
  storeLeavesIndexAndTypes st caller.toObjId .tcb &&
  st.objects.findsKey caller.toObjId &&
  storeLeavesIndexAndTypes st rid.toObjId .reply &&
  st.objects.findsKey rid.toObjId &&
  (match st.getTcb? caller with
   | some ct => ct.replyObject.isNone
   | none => false) &&
  st.replyLinkable rid

@[csimp] theorem callTakesReplyInPlace_eq_impl :
    @callTakesReplyInPlace = @callTakesReplyInPlaceImpl := by
  funext st endpointId caller r rt rid
  unfold callTakesReplyInPlace callTakesReplyInPlaceImpl
  rw [sendWakesInPlaceCode_eq, queueSuccessorDiffers_eq, TCB.ofLinkCode_queueNextCode]
  rfl


/-- The call rendezvous's state after the receiver's priority walk: what the
call dispatch commits on a rendezvous that donates nothing. -/
noncomputable def performCallRendezvous (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (core : Concurrency.CoreId) : SystemState :=
  (PriorityInheritance.propagatePipChainCrossCore
    (storeCallRendezvous st endpointId caller r next rid msg core) r core).1

/-- `performCallRendezvous` behind the successor's link word
(`performCallRendezvousCode_eq`). -/
@[noinline] def performCallRendezvousCode (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (nextCode : UInt64) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (core : Concurrency.CoreId) : SystemState :=
  (PriorityInheritance.propagatePipChainCrossCore
    (storeCallRendezvousCode st endpointId caller r nextCode rid msg core) r core).1

theorem performCallRendezvousCode_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (nextCode : UInt64) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (core : Concurrency.CoreId) :
    performCallRendezvousCode st endpointId caller r nextCode rid msg core =
      performCallRendezvous st endpointId caller r (SeLe4n.ThreadId.ofLinkCode nextCode) rid msg
        core := by
  unfold performCallRendezvousCode performCallRendezvous
  rw [storeCallRendezvousCode_eq]

end SeLe4n.Kernel
