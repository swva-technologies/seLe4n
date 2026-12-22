/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.DualQueue.PopInPlace
import SeLe4n.Kernel.IPC.DualQueue.Transport

/-!
# A waiter removed from anywhere in an endpoint queue, in place

WS-ZA ZA5.4 part 24: the removal of an arbitrary waiter from an endpoint queue
(`endpointQueueRemoveDual`, the removal the rendezvous paths use), written as one
rewrite of each object it touches where that object stands (`storeQueueRemove`),
and proven equal to the specification's removal whenever every store stays in
its slot (`queueRemoveInPlace`, `queueRemove_inPlace`).  The final delete of a
thread blocked sending, calling or receiving takes the thread off its queue this
way, wherever in the queue it waits, as seL4's `cancelIPC` does through
`tcbEPDequeue`.  It is the head pop's generalisation (`storePopHead`,
`popHead_inPlace`) and stated beside it so that any other cancel of a queued
thread can take the same form.

Every write is a scalar code written in its cell: the endpoint's queue ends
(`headAdvancedEndpoint`, `endsSetEndpoint`), the neighbours' link codes
(`queueUnlinkPredecessor`, `queueUnlinkSuccessor`) and the removed thread's
(`tcbOffQueue`).  The writes are the specification's own, in its order, so
the proof is the specification's steps read one at a time.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood

/-- **The end code a removal leaves at one queue boundary**: `endCode`, unless it
names the removed thread `tid` (`ThreadId.linkIs`), and then `replacement`
(`queueRemoveBoundary`, on link words). -/
@[inline] def removedEndCode (endCode : UInt64) (tid : SeLe4n.ThreadId) (replacement : UInt64) : UInt64 :=
  if SeLe4n.ThreadId.linkIs endCode tid then replacement else endCode

/-- The endpoint whose receive queue (`isReceiveQ`) or send queue starts at the
thread `nextCode` names, its tail kept: the write the removal of a queue's head
makes first. -/
@[inline] def headAdvancedEndpoint (isReceiveQ : Bool) (nextCode : UInt64) :
    KernelObject → KernelObject
  | .endpoint e => .endpoint
      (if isReceiveQ then { e with recvHeadCode := nextCode } else { e with sendHeadCode := nextCode })
  | o => o

/-- The endpoint with both ends of its receive queue (`isReceiveQ`) or its send
queue written as codes. -/
@[inline] def endsSetEndpoint (isReceiveQ : Bool) (headCode tailCode : UInt64) :
    KernelObject → KernelObject
  | .endpoint e => .endpoint
      (if isReceiveQ then { e with recvHeadCode := headCode, recvTailCode := tailCode }
       else { e with sendHeadCode := headCode, sendTailCode := tailCode })
  | o => o

/-- The head code of one of `ep`'s queues. -/
@[inline] def _root_.SeLe4n.Model.Endpoint.headCodeOf (ep : Endpoint) (isReceiveQ : Bool) : UInt64 :=
  if isReceiveQ then ep.recvHeadCode else ep.sendHeadCode

/-- The tail code of one of `ep`'s queues. -/
@[inline] def _root_.SeLe4n.Model.Endpoint.tailCodeOf (ep : Endpoint) (isReceiveQ : Bool) : UInt64 :=
  if isReceiveQ then ep.recvTailCode else ep.sendTailCode

/-- **The removal of `tid` (whose TCB is `tcb`) from one of the queues of the
endpoint `ep` at `endpointId`, each write in its slot**, in the specification's
order: a removed head advances the queue's head; otherwise the predecessor skips
it; the successor inherits its back links; the queue's two ends are written;
and the thread is unlinked. -/
@[inline] def storeQueueRemove (st : SystemState) (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB) : SystemState :=
  let headCode := removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode
  let tailCode := removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode
  let s1 := match tcb.queuePPrev with
    | some .endpointHead => st.modifyObject endpointId (headAdvancedEndpoint isReceiveQ tcb.queueNextCode)
    | some (.tcbNext p) => st.updateTcb p (queueUnlinkPredecessor tcb)
    | none => st
  let s2 := match tcb.queueNext with
    | some n => s1.updateTcb n (queueUnlinkSuccessor tcb)
    | none => s1
  (s2.modifyObject endpointId (endsSetEndpoint isReceiveQ headCode tailCode)).updateTcb tid
    tcbOffQueue

/-- **`storeQueueRemove` on words**: the two end codes the queue is left with, and
the removed thread's back link (tag and thread), next and previous codes.  A
removal handed the words holds neither the endpoint's nor the thread's record
when it writes them. -/
@[inline] def storeQueueRemoveWords (st : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (headCode tailCode : UInt64)
    (tag : QueuePPrevTag) (pprev next prev : UInt64) : SystemState :=
  let s1 := match tag with
    | .endpointHead => st.modifyObject endpointId (headAdvancedEndpoint isReceiveQ next)
    | .tcbNext => st.updateTcb ⟨pprev⟩ fun p => p.withQueueNextCode next
    | .detached => st
  let s2 := if next = 0 then s1
    else s1.updateTcb ⟨next⟩ fun n => n.withQueuePrevCodes prev tag pprev
  (s2.modifyObject endpointId (endsSetEndpoint isReceiveQ headCode tailCode)).updateTcb tid
    tcbOffQueue

theorem storeQueueRemove_eq_words (st : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB) :
    storeQueueRemove st endpointId isReceiveQ tid ep tcb =
      storeQueueRemoveWords st endpointId isReceiveQ tid
        (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
        (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode)
        tcb.queuePPrevTag tcb.queuePPrevThread tcb.queueNextCode tcb.queuePrevCode := by
  unfold storeQueueRemove storeQueueRemoveWords
  rw [queueUnlinkPredecessor_eq_impl, queueUnlinkSuccessor_eq_impl]
  unfold queueUnlinkPredecessorImpl queueUnlinkSuccessorImpl TCB.queuePPrev TCB.queueNext
    SeLe4n.ThreadId.ofLinkCode
  by_cases hn : tcb.queueNextCode = 0 <;> cases tcb.queuePPrevTag <;>
    simp only [hn, ↓reduceIte] <;> rfl

/-- **Whether the removal of `tid` writes only its slots**: the specification's
own checks pass (`dualQueueRemovalEnabled`, and a predecessor names the thread,
`queuePredecessorNamesSuccessor`), and the endpoint, the thread, its predecessor
and its successor are each rewritten where they stand (`ObjectStore.findsKey`),
each store changing only `objects` (`storeLeavesIndexAndTypes`), the three
threads distinct unreserved TCBs. -/
@[inline] def queueRemoveInPlace (st : SystemState) (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB) : Bool :=
  !tid.isReserved &&
  storeLeavesIndexAndTypes st endpointId .endpoint && st.objects.findsKey endpointId &&
  storeLeavesIndexAndTypes st tid.toObjId .tcb && st.objects.findsKey tid.toObjId &&
  (match tcb.queuePPrev with
   | none => false
   | some pprev =>
     dualQueueRemovalEnabled (if isReceiveQ then ep.receiveQ else ep.sendQ) tid tcb pprev &&
     match pprev with
     | .endpointHead => true
     | .tcbNext p => !p.isReserved && p != tid &&
         storeLeavesIndexAndTypes st p.toObjId .tcb && st.objects.findsKey p.toObjId &&
         match st.getTcb? p with
         | some pt => queuePredecessorNamesSuccessor pt tid
         | none => false) &&
  (match tcb.queueNext with
   | none => true
   | some n => !n.isReserved && n != tid && tcb.queuePrev != some n &&
       storeLeavesIndexAndTypes st n.toObjId .tcb && st.objects.findsKey n.toObjId &&
       (st.getTcb? n).isSome)

/-- `dualQueueRemovalEnabled` read off a queue's two end codes and the thread's
link codes (WS-ZA ZA6.35): the same answer (`dualQueueRemovalEnabled_ofCodes`),
building neither the queue record nor any `some` to compare. -/
@[inline] def dualQueueRemovalEnabledCode (headCode tailCode : UInt64) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (pprev : QueuePPrev) : Bool :=
  !(headCode == 0 || tailCode == 0) &&
    (SeLe4n.ThreadId.linkIs tailCode tid == (tcb.queueNextCode == 0)) &&
    match pprev with
    | .endpointHead => SeLe4n.ThreadId.linkIs headCode tid && tcb.queuePrevCode == 0
    | .tcbNext p => !SeLe4n.ThreadId.linkIs headCode tid &&
        SeLe4n.ThreadId.linkIs tcb.queuePrevCode p

theorem dualQueueRemovalEnabled_ofCodes (headCode tailCode : UInt64) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (pprev : QueuePPrev) :
    dualQueueRemovalEnabled (IntrusiveQueue.mk (SeLe4n.ThreadId.ofLinkCode headCode)
        (SeLe4n.ThreadId.ofLinkCode tailCode)) tid tcb pprev =
      dualQueueRemovalEnabledCode headCode tailCode tid tcb pprev := by
  have hN : ∀ c : UInt64, (SeLe4n.ThreadId.ofLinkCode c).isNone = (c == 0) := by
    intro c; by_cases h : c = 0 <;> simp [SeLe4n.ThreadId.ofLinkCode, h]
  have hS : ∀ (c : UInt64) (t : SeLe4n.ThreadId),
      decide (SeLe4n.ThreadId.ofLinkCode c = some t) = SeLe4n.ThreadId.linkIs c t := by
    intro c t
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact ThreadId.ofLinkCode_eq_some_iff c t
  unfold dualQueueRemovalEnabled dualQueueRemovalGuard queueTailPairAgrees queueBoundariesEmpty
    dualQueueRemovalEnabledCode
  simp only [hN, TCB.queueNext, TCB.queuePrev]
  cases pprev with
  | endpointHead => simp only [hS, Bool.and_assoc]
  | tcbNext p => simp only [hS, decide_not, Bool.and_assoc]

/-- `queueRemoveInPlace` as compiled: the removal's own checks read off the
endpoint's end codes (`dualQueueRemovalEnabledCode`) and the thread's link
codes, and the back-pointer by its tag, so the check builds no queue record, no
`some` and no back-pointer. -/
@[inline] def queueRemoveInPlaceImpl (st : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB) : Bool :=
  !tid.isReserved &&
  storeLeavesIndexAndTypes st endpointId .endpoint && st.objects.findsKey endpointId &&
  storeLeavesIndexAndTypes st tid.toObjId .tcb && st.objects.findsKey tid.toObjId &&
  (match tcb.queuePPrevTag with
   | .detached => false
   | .endpointHead =>
     dualQueueRemovalEnabledCode (ep.headCodeOf isReceiveQ) (ep.tailCodeOf isReceiveQ) tid tcb
       .endpointHead
   | .tcbNext =>
     let p : SeLe4n.ThreadId := ⟨tcb.queuePPrevThread⟩
     dualQueueRemovalEnabledCode (ep.headCodeOf isReceiveQ) (ep.tailCodeOf isReceiveQ) tid tcb
       (.tcbNext p) &&
       (!p.isReserved && p != tid &&
         storeLeavesIndexAndTypes st p.toObjId .tcb && st.objects.findsKey p.toObjId &&
         match st.getTcb? p with
         | some pt => queuePredecessorNamesSuccessor pt tid
         | none => false)) &&
  (match tcb.queueNext with
   | none => true
   | some n => !n.isReserved && n != tid && !SeLe4n.ThreadId.linkIs tcb.queuePrevCode n &&
       storeLeavesIndexAndTypes st n.toObjId .tcb && st.objects.findsKey n.toObjId &&
       (st.getTcb? n).isSome)

@[csimp] theorem queueRemoveInPlace_eq_impl : @queueRemoveInPlace = @queueRemoveInPlaceImpl := by
  funext st endpointId isReceiveQ tid ep tcb
  have hQ : (if isReceiveQ then ep.receiveQ else ep.sendQ) =
      IntrusiveQueue.mk (SeLe4n.ThreadId.ofLinkCode (ep.headCodeOf isReceiveQ))
        (SeLe4n.ThreadId.ofLinkCode (ep.tailCodeOf isReceiveQ)) := by
    cases isReceiveQ <;> rfl
  have hP : ∀ n : SeLe4n.ThreadId,
      (tcb.queuePrev != some n) = !SeLe4n.ThreadId.linkIs tcb.queuePrevCode n := by
    intro n
    simp only [bne, TCB.queuePrev]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq]
    exact ThreadId.ofLinkCode_eq_some_iff _ n
  unfold queueRemoveInPlace queueRemoveInPlaceImpl
  simp only [hQ, dualQueueRemovalEnabled_ofCodes, hP, TCB.queuePPrev]
  cases tcb.queuePPrevTag <;> simp only [QueuePPrev.ofTag, Bool.and_true]

/-- **Whether `t` is blocked on the side of the endpoint `endpointId` a removal
from its receive queue (`isReceiveQ`) or its send queue acts on**, read from its
two IPC codes (`ThreadIpcState.ofCodes`): receiving there, or sending or calling
there. -/
@[inline] def blockedOnQueueSide (isReceiveQ : Bool) (endpointId : SeLe4n.ObjId) (t : TCB) :
    Bool :=
  if isReceiveQ then t.ipcStateCode == 1 && t.ipcObjectCode == endpointId.word
  else (t.ipcStateCode == 4 && t.ipcObjectCode == endpointId.word) ||
    (t.ipcStateCode == 3 && t.ipcObjectCode == endpointId.word)

/-- What `blockedOnQueueSide` reads: the thread's IPC state. -/
theorem blockedOnQueueSide_ipcState {isReceiveQ : Bool} {endpointId : SeLe4n.ObjId} {t : TCB}
    (h : blockedOnQueueSide isReceiveQ endpointId t = true) :
    (isReceiveQ = true → t.ipcState = .blockedOnReceive endpointId) ∧
      (isReceiveQ = false →
        t.ipcState = .blockedOnSend endpointId ∨ t.ipcState = .blockedOnCall endpointId) := by
  unfold blockedOnQueueSide at h
  cases isReceiveQ
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h
    refine ⟨fun h' => absurd h' (by decide), fun _ => ?_⟩
    rcases h with ⟨hS, hO⟩ | ⟨hS, hO⟩
    · left; simp [TCB.ipcState, hS, hO, ThreadIpcState.ofCodes]
    · right; simp [TCB.ipcState, hS, hO, ThreadIpcState.ofCodes]
  · simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨fun _ => ?_, fun h' => absurd h' (by decide)⟩
    simp [TCB.ipcState, h.1, h.2, ThreadIpcState.ofCodes]

-- ============================================================================
-- The writes, as the specification's values
-- ============================================================================

/-- A removal's end code is the code of the boundary `queueRemoveBoundary`
leaves. -/
theorem linkCode_removedBoundary (c : UInt64) (tid : SeLe4n.ThreadId) (r : Option SeLe4n.ThreadId) :
    SeLe4n.ThreadId.linkCode
      (if SeLe4n.ThreadId.ofLinkCode c = some tid then r else SeLe4n.ThreadId.ofLinkCode c) =
      removedEndCode c tid (SeLe4n.ThreadId.linkCode r) := by
  unfold removedEndCode
  by_cases h : SeLe4n.ThreadId.linkIs c tid = true
  · rw [if_pos ((SeLe4n.ThreadId.ofLinkCode_eq_some_iff c tid).mpr h), if_pos h]
  · rw [if_neg (fun e => h ((SeLe4n.ThreadId.ofLinkCode_eq_some_iff c tid).mp e)), if_neg h,
      SeLe4n.ThreadId.linkCode_ofLinkCode]

/-- **The ends written are the specification's boundary**: on the endpoint the
removal started from, `endsSetEndpoint` writes the queue `queueRemoveBoundary`
computes. -/
theorem endsSetEndpoint_removed (isReceiveQ : Bool) (ep : Endpoint) (tid : SeLe4n.ThreadId)
    (tcb : TCB) :
    endsSetEndpoint isReceiveQ
        (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
        (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode)
        (.endpoint ep) =
      .endpoint (if isReceiveQ then
          ep.withReceiveQ (queueRemoveBoundary (if isReceiveQ then ep.receiveQ else ep.sendQ) tid tcb)
        else ep.withSendQ (queueRemoveBoundary (if isReceiveQ then ep.receiveQ else ep.sendQ) tid tcb)) := by
  cases isReceiveQ <;>
  simp only [endsSetEndpoint, Endpoint.withReceiveQ, Endpoint.withSendQ, queueRemoveBoundary,
    Endpoint.receiveQ, Endpoint.sendQ, linkCode_removedBoundary, TCB.linkCode_queueNext,
    TCB.linkCode_queuePrev, Endpoint.headCodeOf, Endpoint.tailCodeOf, Bool.false_eq_true,
    ↓reduceIte]

/-- Writing both ends overwrites an advanced head. -/
theorem endsSetEndpoint_headAdvanced (isReceiveQ : Bool) (h t c : UInt64) (o : KernelObject) :
    endsSetEndpoint isReceiveQ h t (headAdvancedEndpoint isReceiveQ c o) =
      endsSetEndpoint isReceiveQ h t o := by
  cases o <;> cases isReceiveQ <;> rfl

/-- **The head's advance is the specification's first write**: the queue starts
at the removed head's successor and keeps its tail. -/
theorem headAdvancedEndpoint_eq (isReceiveQ : Bool) (ep : Endpoint) (tcb : TCB) :
    headAdvancedEndpoint isReceiveQ tcb.queueNextCode (.endpoint ep) =
      .endpoint (if isReceiveQ then
          ep.withReceiveQ ⟨tcb.queueNext, (if isReceiveQ then ep.receiveQ else ep.sendQ).tail⟩
        else ep.withSendQ ⟨tcb.queueNext, (if isReceiveQ then ep.receiveQ else ep.sendQ).tail⟩) := by
  cases isReceiveQ <;>
  simp only [headAdvancedEndpoint, Endpoint.withReceiveQ_head, Endpoint.withSendQ_head,
    TCB.linkCode_queueNext, Bool.false_eq_true, ↓reduceIte]

/-- **The predecessor's skip is the specification's link store**: the
predecessor's links rewritten with the removed thread's successor. -/
theorem tcbWithQueueLinks_predecessor (removed p : TCB) :
    tcbWithQueueLinks p p.queuePrev p.queuePPrev removed.queueNext =
      queueUnlinkPredecessor removed p := by
  simp only [tcbWithQueueLinks, TCB.linkCode_queuePrev, TCB.tagOf_queuePPrev, TCB.threadOf_queuePPrev,
    TCB.linkCode_queueNext, queueUnlinkPredecessor]

/-- **The successor's back links are the specification's link store**. -/
theorem tcbWithQueueLinks_successor (removed n : TCB) {pprev : QueuePPrev}
    (hP : removed.queuePPrev = some pprev) :
    tcbWithQueueLinks n removed.queuePrev (some pprev) n.queueNext =
      queueUnlinkSuccessor removed n := by
  rw [← hP]
  simp only [tcbWithQueueLinks, TCB.linkCode_queuePrev, TCB.tagOf_queuePPrev,
    TCB.linkCode_queueNext, queueUnlinkSuccessor]

-- ============================================================================
-- Writes in their slots
-- ============================================================================

/-- **An object rewritten in its slot**: `modifyObject` of a present key is the
insert of its new value, and an insert in place keeps every key's in-place
question, every other key's object and every local store local. -/
theorem modifyObject_inPlace {st : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (f : KernelObject → KernelObject) (hO : st.objects[k]? = some o)
    (hF : st.objects.findsKey k = true) (hKind : (f o).objectType = o.objectType) :
    st.modifyObject k f = { st with objects := st.objects.insert k (f o) } ∧
    (∀ k', (st.modifyObject k f).objects.findsKey k' = st.objects.findsKey k') ∧
    (∀ k', k ≠ k' → (st.modifyObject k f).objects[k']? = st.objects[k']?) ∧
    (st.modifyObject k f).objects[k]? = some (f o) ∧
    (∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
      storeLeavesIndexAndTypes (st.modifyObject k f) id ty = true) := by
  have hEq : st.modifyObject k f = { st with objects := st.objects.insert k (f o) } := by
    unfold SystemState.modifyObject; rw [ObjectStore.modify_of_getElem? hO]
  refine ⟨hEq, fun k' => ?_, fun k' hk => ?_, ?_, fun h => ?_⟩
  · rw [hEq]; exact ObjectStore.findsKey_insert_of_findsKey k' _ hF
  · rw [hEq]; exact ObjectStore.getElem?_insert_ne_of_findsKey k' _ hF hk
  · rw [hEq]; exact ObjectStore.getElem?_insert_self_of_findsKey _ hF
  · rw [hEq]
    exact storeLeavesIndexAndTypes_insert_inPlace hF
      (fun o' ho' => by rw [hO] at ho'; cases ho'; exact hKind.symm) h

/-- A store of an endpoint that changes only `objects` is the modify of its slot
by any update giving that endpoint. -/
theorem storeObject_endpoint_eq_modifyObject {st : SystemState} {k : SeLe4n.ObjId}
    {o : KernelObject} {ep' : Endpoint} (f : KernelObject → KernelObject)
    (hO : st.objects[k]? = some o) (hf : f o = .endpoint ep')
    (hL : storeLeavesIndexAndTypes st k .endpoint = true) :
    storeObject k (.endpoint ep') st = .ok ((), st.modifyObject k f) := by
  rw [storeObject_eq_of_leaves (by simpa only [KernelObject.objectType] using hL)]
  unfold SystemState.modifyObject; rw [ObjectStore.modify_of_getElem? hO, hf]

/-- A link store of a present, unreserved thread that changes only `objects` is
the rewrite of its slot by any update giving those links. -/
theorem storeTcbQueueLinks_eq_updateTcb {st : SystemState} {t : SeLe4n.ThreadId} {tt : TCB}
    (g : TCB → TCB) (prev : Option SeLe4n.ThreadId) (pprev : Option QueuePPrev)
    (next : Option SeLe4n.ThreadId) (hR : t.isReserved = false) (hT : st.getTcb? t = some tt)
    (hL : storeLeavesIndexAndTypes st t.toObjId .tcb = true)
    (hg : tcbWithQueueLinks tt prev pprev next = g tt) :
    storeTcbQueueLinks st t prev pprev next = .ok (st.updateTcb t g) := by
  unfold storeTcbQueueLinks
  rw [modifyTcb_eq_updateTcb _ hR hT hL, SystemState.updateTcb_eq_of_some hT,
    SystemState.updateTcb_eq_of_some hT, hg]

-- ============================================================================
-- The removal, in place
-- ============================================================================

/-- **What a removal written in place leaves**: the removed thread unlinked,
every key found where it was, every store still local, and every key other than
the endpoint, the thread and its two neighbours untouched. -/
structure QueueRemoveFrame (st s : SystemState) (endpointId : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (tcb : TCB) : Prop where
  removed_tcb : s.getTcb? tid = some (tcbOffQueue tcb)
  keepsFinds : s.objectsKeepFinds st
  leaves : ∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
    storeLeavesIndexAndTypes s id ty = true
  other : ∀ x, endpointId ≠ x → tid.toObjId ≠ x → (∀ p, tcb.queuePrev = some p → p.toObjId ≠ x) →
    (∀ n, tcb.queueNext = some n → n.toObjId ≠ x) → s.objects[x]? = st.objects[x]?

/-- **The removal's last two writes, in place**: the queue's ends written over
whatever the first steps left at the endpoint, then the thread unlinked. -/
theorem queueRemove_finish {S2 : SystemState} {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {tid : SeLe4n.ThreadId} {ep : Endpoint} {cur : KernelObject} {tcb : TCB}
    (hE2 : S2.objects[endpointId]? = some cur)
    (hCur : ∀ h t, endsSetEndpoint isReceiveQ h t cur =
      endsSetEndpoint isReceiveQ h t (.endpoint ep))
    (hFE : S2.objects.findsKey endpointId = true)
    (hLE : storeLeavesIndexAndTypes S2 endpointId .endpoint = true)
    (hR : tid.isReserved = false)
    (hT2 : S2.objects[tid.toObjId]? = some (.tcb tcb))
    (hFT : S2.objects.findsKey tid.toObjId = true)
    (hLT : storeLeavesIndexAndTypes S2 tid.toObjId .tcb = true)
    (hNe : endpointId ≠ tid.toObjId) :
    let S3 := S2.modifyObject endpointId (endsSetEndpoint isReceiveQ
      (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
      (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode))
    storeObject endpointId (.endpoint (if isReceiveQ then
          ep.withReceiveQ (queueRemoveBoundary (if isReceiveQ then ep.receiveQ else ep.sendQ) tid tcb)
        else ep.withSendQ (queueRemoveBoundary (if isReceiveQ then ep.receiveQ else ep.sendQ) tid tcb)))
        S2 = .ok ((), S3) ∧
      storeTcbQueueLinks S3 tid none none none = .ok (S3.updateTcb tid tcbOffQueue) ∧
      (S3.updateTcb tid tcbOffQueue).getTcb? tid = some (tcbOffQueue tcb) ∧
      (S3.updateTcb tid tcbOffQueue).objectsKeepFinds S2 ∧
      (∀ {id ty}, storeLeavesIndexAndTypes S2 id ty = true →
        storeLeavesIndexAndTypes (S3.updateTcb tid tcbOffQueue) id ty = true) ∧
      (∀ x, endpointId ≠ x → tid.toObjId ≠ x →
        (S3.updateTcb tid tcbOffQueue).objects[x]? = S2.objects[x]?) := by
  intro S3
  have hf := (hCur (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
    (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode)).trans
    (endsSetEndpoint_removed isReceiveQ ep tid tcb)
  obtain ⟨-, hF3, hG3, -, hL3⟩ := modifyObject_inPlace (endsSetEndpoint isReceiveQ
      (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
      (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode))
    hE2 hFE (by rw [hf, storeLeavesIndexAndTypes_kind hLE hE2]; rfl)
  have hT3 : S3.getTcb? tid = some tcb :=
    (SystemState.getTcb?_eq_some_iff _ _ _).mpr ((hG3 _ hNe).trans hT2)
  have hFT3 : S3.objects.findsKey tid.toObjId = true := (hF3 _).trans hFT
  exact ⟨storeObject_endpoint_eq_modifyObject _ hE2 hf hLE,
    storeTcbQueueLinks_eq_updateTcb tcbOffQueue none none none hR hT3 (hL3 hLT) rfl,
    updateTcb_getTcb?_self_of_findsKey _ hT3 hFT3,
    fun k => (updateTcb_findsKey _ hT3 hFT3 k).trans (hF3 k),
    fun h => updateTcb_storeLeaves _ hT3 hFT3 (hL3 h),
    fun x hEx hTx => (updateTcb_get?_ne_of_findsKey _ hT3 hFT3 hTx).trans (hG3 x hEx)⟩

/-- **The removal of a waiter from an endpoint queue, in place**: under
`queueRemoveInPlace` the specification's removal (`endpointQueueRemoveDual`)
succeeds with `storeQueueRemove`'s state, which keeps the removal's frame. -/
theorem queueRemove_inPlace (st : SystemState) (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hT : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hG : queueRemoveInPlace st endpointId isReceiveQ tid ep tcb = true) :
    endpointQueueRemoveDual endpointId isReceiveQ tid st =
        .ok ((), storeQueueRemove st endpointId isReceiveQ tid ep tcb) ∧
      QueueRemoveFrame st (storeQueueRemove st endpointId isReceiveQ tid ep tcb) endpointId tid
        tcb := by
  unfold queueRemoveInPlace at hG
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hG
  obtain ⟨⟨⟨⟨⟨⟨hR, hLE⟩, hFE⟩, hLT⟩, hFT⟩, hPrevG⟩, hNextG⟩ := hG
  have hNeET : endpointId ≠ tid.toObjId := by intro h; rw [h, hT] at hE; cases hE
  have hTg : st.getTcb? tid = some tcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hLook : lookupTcb st tid = some tcb := by
    simp only [lookupTcb, hR, Bool.false_eq_true, ↓reduceIte]; exact hTg
  cases hPP : tcb.queuePPrev with
  | none => rw [hPP] at hPrevG; cases hPrevG
  | some pprev =>
  rw [hPP] at hPrevG
  simp only [Bool.and_eq_true] at hPrevG
  obtain ⟨hEn, hPrevG⟩ := hPrevG
  unfold endpointQueueRemoveDual storeQueueRemove
  simp only [SystemState.getObject?, hE, hLook, hPP, hEn, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  -- The successor's step and the last two writes, on whatever the first step left.
  have rest : ∀ (S1 : SystemState) (cur : KernelObject),
      S1.objects[endpointId]? = some cur →
      (∀ h t, endsSetEndpoint isReceiveQ h t cur = endsSetEndpoint isReceiveQ h t (.endpoint ep)) →
      (∀ k, S1.objects.findsKey k = st.objects.findsKey k) →
      (∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
        storeLeavesIndexAndTypes S1 id ty = true) →
      S1.objects[tid.toObjId]? = some (.tcb tcb) →
      (∀ n, tcb.queueNext = some n → n.toObjId ≠ endpointId →
        S1.objects[n.toObjId]? = st.objects[n.toObjId]?) →
      (match (match tcb.queueNext with
        | none => Except.ok S1
        | some nextTid =>
          match lookupTcb S1 nextTid with
          | none => Except.error KernelError.objectNotFound
          | some nextTcb =>
            storeTcbQueueLinks S1 nextTid tcb.queuePrev (some pprev) nextTcb.queueNext) with
      | Except.error e => Except.error e
      | Except.ok st2 =>
        match storeObject endpointId (KernelObject.endpoint (if isReceiveQ = true then
            ep.withReceiveQ (queueRemoveBoundary (if isReceiveQ = true then ep.receiveQ else ep.sendQ) tid tcb)
          else ep.withSendQ (queueRemoveBoundary (if isReceiveQ = true then ep.receiveQ else ep.sendQ) tid tcb)))
          st2 with
        | Except.error e => Except.error e
        | Except.ok (PUnit.unit, st3) =>
          match storeTcbQueueLinks st3 tid none none none with
          | Except.error e => Except.error e
          | Except.ok st4 => Except.ok ((), st4)) =
        Except.ok ((), ((match tcb.queueNext with
            | some n => S1.updateTcb n (queueUnlinkSuccessor tcb)
            | none => S1).modifyObject endpointId (endsSetEndpoint isReceiveQ
              (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
              (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode))).updateTcb
            tid tcbOffQueue) ∧
      (((match tcb.queueNext with
            | some n => S1.updateTcb n (queueUnlinkSuccessor tcb)
            | none => S1).modifyObject endpointId (endsSetEndpoint isReceiveQ
              (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
              (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode))).updateTcb
            tid tcbOffQueue).getTcb? tid = some (tcbOffQueue tcb) ∧
      (∀ k, (((match tcb.queueNext with
            | some n => S1.updateTcb n (queueUnlinkSuccessor tcb)
            | none => S1).modifyObject endpointId (endsSetEndpoint isReceiveQ
              (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
              (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode))).updateTcb
            tid tcbOffQueue).objects.findsKey k = st.objects.findsKey k) ∧
      (∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
        storeLeavesIndexAndTypes (((match tcb.queueNext with
            | some n => S1.updateTcb n (queueUnlinkSuccessor tcb)
            | none => S1).modifyObject endpointId (endsSetEndpoint isReceiveQ
              (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
              (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode))).updateTcb
            tid tcbOffQueue) id ty = true) ∧
      (∀ x, endpointId ≠ x → tid.toObjId ≠ x → (∀ n, tcb.queueNext = some n → n.toObjId ≠ x) →
        (((match tcb.queueNext with
            | some n => S1.updateTcb n (queueUnlinkSuccessor tcb)
            | none => S1).modifyObject endpointId (endsSetEndpoint isReceiveQ
              (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
              (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode))).updateTcb
            tid tcbOffQueue).objects[x]? = S1.objects[x]?) := by
    intro S1 cur hE1 hCur hF1 hL1 hT1 hN1
    cases hN : tcb.queueNext with
    | none =>
      obtain ⟨h3, h4, hTT, hKF, hLL, hOO⟩ := queueRemove_finish (S2 := S1) hE1 hCur
        ((hF1 _).trans hFE) (hL1 hLE) hR hT1 ((hF1 _).trans hFT) (hL1 hLT) hNeET
      simp only []
      rw [h3]; simp only []; rw [h4]
      exact ⟨rfl, hTT, fun k => (hKF k).trans (hF1 k), fun h => hLL (hL1 h),
        fun x hEx hTx _ => hOO x hEx hTx⟩
    | some n =>
      rw [hN] at hNextG
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hNextG
      obtain ⟨⟨⟨⟨⟨hRn, hNeN⟩, -⟩, hLn⟩, hFn⟩, hTnB⟩ := hNextG
      obtain ⟨nt, hTn⟩ := Option.isSome_iff_exists.mp hTnB
      have hTno := (SystemState.getTcb?_eq_some_iff _ _ _).mp hTn
      have hNeEN : n.toObjId ≠ endpointId := by intro h; rw [h, hE] at hTno; cases hTno
      have hTn1 : S1.getTcb? n = some nt :=
        (SystemState.getTcb?_eq_some_iff _ _ _).mpr ((hN1 n hN hNeEN).trans hTno)
      have hLookN : lookupTcb S1 n = some nt := by
        simp only [lookupTcb, hRn, Bool.false_eq_true, ↓reduceIte]; exact hTn1
      have hFn1 : S1.objects.findsKey n.toObjId = true := (hF1 _).trans hFn
      have hS2 := storeTcbQueueLinks_eq_updateTcb (queueUnlinkSuccessor tcb) _ _ _ hRn hTn1
        (hL1 hLn) (tcbWithQueueLinks_successor tcb nt hPP)
      have hNeNT : n.toObjId ≠ tid.toObjId := fun h => hNeN (SeLe4n.ThreadId.toObjId_injective _ _ h)
      generalize hS2d : S1.updateTcb n (queueUnlinkSuccessor tcb) = S2 at hS2
      have hF2 : ∀ k, S2.objects.findsKey k = S1.objects.findsKey k := fun k => by
        rw [← hS2d]; exact updateTcb_findsKey _ hTn1 hFn1 k
      have hG2 : ∀ k, n.toObjId ≠ k → S2.objects[k]? = S1.objects[k]? := fun k hk => by
        rw [← hS2d]; exact updateTcb_get?_ne_of_findsKey _ hTn1 hFn1 hk
      have hL2 : ∀ {id ty}, storeLeavesIndexAndTypes S1 id ty = true →
          storeLeavesIndexAndTypes S2 id ty = true := fun h => by
        rw [← hS2d]; exact updateTcb_storeLeaves _ hTn1 hFn1 h
      obtain ⟨h3, h4, hTT, hKF, hLL, hOO⟩ := queueRemove_finish (S2 := S2)
        ((hG2 _ hNeEN).trans hE1) hCur ((hF2 _).trans ((hF1 _).trans hFE))
        (hL2 (hL1 hLE)) hR ((hG2 _ hNeNT).trans hT1) ((hF2 _).trans ((hF1 _).trans hFT))
        (hL2 (hL1 hLT)) hNeET
      simp only [hLookN, hS2]
      rw [h3]; simp only []; rw [h4]
      subst hS2d
      exact ⟨rfl, hTT, fun k => (hKF k).trans ((hF2 k).trans (hF1 k)),
        fun h => hLL (hL2 (hL1 h)),
        fun x hEx hTx hNx => (hOO x hEx hTx).trans (hG2 x (hNx n rfl))⟩
  cases pprev with
  | endpointHead =>
    obtain ⟨-, hF1, hG1, hE1, hL1⟩ := modifyObject_inPlace
      (headAdvancedEndpoint isReceiveQ tcb.queueNextCode) hE hFE
      (by rw [headAdvancedEndpoint_eq]; rfl)
    have hS1 := storeObject_endpoint_eq_modifyObject
      (headAdvancedEndpoint isReceiveQ tcb.queueNextCode) hE
      (headAdvancedEndpoint_eq isReceiveQ ep tcb) hLE
    simp only [hS1]
    obtain ⟨hR1, hT', hF', hL', hO'⟩ := rest _ _ hE1
      (fun h t => endsSetEndpoint_headAdvanced isReceiveQ h t _ _) hF1 hL1
      ((hG1 _ hNeET).trans hT) (fun n _ hNe => hG1 _ (Ne.symm hNe))
    exact ⟨hR1, { removed_tcb := hT', keepsFinds := hF', leaves := hL'
                  other := fun x hEx hTx _ hNx => (hO' x hEx hTx hNx).trans (hG1 x hEx) }⟩
  | tcbNext p =>
    have hQP : tcb.queuePrev = some p := by
      have hGd := dualQueueRemovalEnabled_guard hEn
      unfold dualQueueRemovalGuard at hGd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hGd
      exact hGd.2.2
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hPrevG
    obtain ⟨⟨⟨⟨hRp, hNePT⟩, hLp⟩, hFp⟩, hNames⟩ := hPrevG
    cases hTp : st.getTcb? p with
    | none => rw [hTp] at hNames; cases hNames
    | some pt =>
    rw [hTp] at hNames
    have hLookP : lookupTcb st p = some pt := by
      simp only [lookupTcb, hRp, Bool.false_eq_true, ↓reduceIte]; exact hTp
    have hS1 := storeTcbQueueLinks_eq_updateTcb (queueUnlinkPredecessor tcb) _ _ _ hRp hTp hLp
      (tcbWithQueueLinks_predecessor tcb pt)
    simp only [hLookP, hNames, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hS1]
    have hTpo := (SystemState.getTcb?_eq_some_iff _ _ _).mp hTp
    have hNePE : p.toObjId ≠ endpointId := by intro h; rw [h, hE] at hTpo; cases hTpo
    have hNePT' : p.toObjId ≠ tid.toObjId := fun h =>
      hNePT (SeLe4n.ThreadId.toObjId_injective _ _ h)
    have hF1 : ∀ k, (st.updateTcb p (queueUnlinkPredecessor tcb)).objects.findsKey k =
        st.objects.findsKey k := updateTcb_findsKey _ hTp hFp
    have hG1 : ∀ k, p.toObjId ≠ k →
        (st.updateTcb p (queueUnlinkPredecessor tcb)).objects[k]? = st.objects[k]? :=
      fun k hk => updateTcb_get?_ne_of_findsKey _ hTp hFp hk
    obtain ⟨hR1, hT', hF', hL', hO'⟩ := rest _ _ ((hG1 _ hNePE).trans hE)
      (fun _ _ => rfl) hF1 (fun h => updateTcb_storeLeaves _ hTp hFp h)
      ((hG1 _ hNePT').trans hT) (fun n hN _ => hG1 _ (by
        intro h
        have := SeLe4n.ThreadId.toObjId_injective _ _ h
        subst this
        revert hNextG
        simp [hN, hQP]))
    exact ⟨hR1, { removed_tcb := hT', keepsFinds := hF', leaves := hL'
                  other := fun x hEx hTx hPx hNx =>
                    (hO' x hEx hTx hNx).trans (hG1 x (hPx p hQP)) }⟩


-- ============================================================================
-- The removal, written for every queue shape
-- ============================================================================
/-- **The successor's refusal**, as a code (0: none): a successor the
specification's removal cannot look up (`lookupTcb`) answers `objectNotFound`.
The predecessor's write keeps every thread where it is, so the lookup is read
off the entry state. -/
@[inline] def queueRemoveSuccessorRefusal (st : SystemState) (tcb : TCB) : Nat :=
  match tcb.queueNext with
  | none => 0
  | some n => if !n.isReserved && (st.getTcb? n).isSome then 0 else 1

/-- **The refusal the specification's removal answers** (`endpointQueueRemoveDual`),
as a code read off the entry state, 0 when there is none: 1 `objectNotFound`
(the thread, its predecessor or its successor unresolvable), 2
`endpointQueueEmpty` (the thread on no queue), 3 `illegalState` (the removal's
own check, `dualQueueRemovalEnabled`, or a predecessor that does not name the
thread).  A code, so a refusal builds no `Option` cell. -/
@[inline] def queueRemoveRefusal (st : SystemState) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (ep : Endpoint) (tcb : TCB) : Nat :=
  if tid.isReserved then 1 else
  match tcb.queuePPrev with
  | none => 2
  | some pprev =>
    if dualQueueRemovalEnabled (if isReceiveQ then ep.receiveQ else ep.sendQ) tid tcb pprev then
      match pprev with
      | .endpointHead => queueRemoveSuccessorRefusal st tcb
      | .tcbNext p =>
        if p.isReserved then 1 else
        match st.getTcb? p with
        | some pt => if queuePredecessorNamesSuccessor pt tid then queueRemoveSuccessorRefusal st tcb else 3
        | none => 1
    else 3

/-- The error a `queueRemoveRefusal` code names. -/
@[inline] def queueRemoveRefusalError : Nat → KernelError
  | 1 => .objectNotFound
  | 2 => .endpointQueueEmpty
  | _ => .illegalState

theorem updateTcb_getTcb?_written {S : SystemState} {x : SeLe4n.ThreadId} {t : TCB} (g : TCB → TCB)
    (hT : S.getTcb? x = some t) (y : SeLe4n.ThreadId) :
    (S.updateTcb x g).getTcb? y = if y = x then some (g t) else S.getTcb? y := by
  have hF := ObjectStore.findsKey_of_getElem? ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)
  split
  · next h => subst h; exact updateTcb_getTcb?_self_of_findsKey g hT hF
  · next h =>
    unfold SystemState.getTcb?
    rw [updateTcb_get?_ne_of_findsKey g hT hF (fun e => h (SeLe4n.ThreadId.toObjId_injective _ _ e).symm)]

theorem updateTcb_get?_nonTcb {S : SystemState} {x : SeLe4n.ThreadId} {t : TCB} (g : TCB → TCB)
    (hT : S.getTcb? x = some t) {k : SeLe4n.ObjId} {o : KernelObject}
    (hk : S.objects[k]? = some o) (ho : ∀ t', o ≠ .tcb t') :
    (S.updateTcb x g).objects[k]? = some o := by
  have hF := ObjectStore.findsKey_of_getElem? ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)
  rw [updateTcb_get?_ne_of_findsKey g hT hF (by
    intro e; rw [← e, (SystemState.getTcb?_eq_some_iff _ _ _).mp hT] at hk
    cases hk; exact ho t rfl)]
  exact hk

theorem storeTcbQueueLinks_written {S : SystemState} {x : SeLe4n.ThreadId} {t : TCB}
    (g : TCB → TCB) (prev : Option SeLe4n.ThreadId) (pprev : Option QueuePPrev)
    (next : Option SeLe4n.ThreadId) (hR : x.isReserved = false) (hT : S.getTcb? x = some t)
    (hg : tcbWithQueueLinks t prev pprev next = g t) :
    storeTcbQueueLinks S x prev pprev next = .ok (S.updateTcb x g) :=
  storeTcbQueueLinks_eq_updateTcb g prev pprev next hR hT (storeLeavesIndexAndTypes_of_getTcb? hT) hg


/-- The removal's last three writes, from the state the predecessor's step left:
the successor's back links, the queue's two ends and the thread unlinked, with
the successor's refusal read off the entry state. -/
theorem queueRemove_written_rest (st S1 : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB) (pprev : QueuePPrev)
    (cur : KernelObject) (hPP : tcb.queuePPrev = some pprev)
    (hE1 : S1.objects[endpointId]? = some cur)
    (hCur : ∀ h t, endsSetEndpoint isReceiveQ h t cur = endsSetEndpoint isReceiveQ h t (.endpoint ep))
    (hKind : ∀ y, (S1.getTcb? y).isSome = (st.getTcb? y).isSome)
    (hR : tid.isReserved = false) (hT : (st.getTcb? tid).isSome = true)
    (hEC : ∀ t', cur ≠ .tcb t') :
    (match (match tcb.queueNext with
        | none => Except.ok S1
        | some nextTid =>
          match lookupTcb S1 nextTid with
          | none => Except.error KernelError.objectNotFound
          | some nextTcb =>
            storeTcbQueueLinks S1 nextTid tcb.queuePrev (some pprev) nextTcb.queueNext) with
      | Except.error e => Except.error e
      | Except.ok st2 =>
        match storeObject endpointId (KernelObject.endpoint (if isReceiveQ = true then
            ep.withReceiveQ (queueRemoveBoundary (if isReceiveQ = true then ep.receiveQ else ep.sendQ) tid tcb)
          else ep.withSendQ (queueRemoveBoundary (if isReceiveQ = true then ep.receiveQ else ep.sendQ) tid tcb)))
          st2 with
        | Except.error e => Except.error e
        | Except.ok (PUnit.unit, st3) =>
          match storeTcbQueueLinks st3 tid none none none with
          | Except.error e => Except.error e
          | Except.ok st4 => Except.ok ((), st4)) =
      if queueRemoveSuccessorRefusal st tcb = 0 then
        Except.ok ((), ((match tcb.queueNext with
            | some n => S1.updateTcb n (queueUnlinkSuccessor tcb)
            | none => S1).modifyObject endpointId (endsSetEndpoint isReceiveQ
              (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
              (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode))).updateTcb
            tid tcbOffQueue)
      else .error (queueRemoveRefusalError (queueRemoveSuccessorRefusal st tcb)) := by
  have hEndp : cur.objectType = .endpoint := by
    have := hCur 0 0
    cases cur <;> cases isReceiveQ <;> simp_all [endsSetEndpoint, KernelObject.objectType]
  have finish : ∀ S2 : SystemState, S2.objects[endpointId]? = some cur →
      (∀ y, (S2.getTcb? y).isSome = (st.getTcb? y).isSome) →
      (match storeObject endpointId (KernelObject.endpoint (if isReceiveQ = true then
            ep.withReceiveQ (queueRemoveBoundary (if isReceiveQ = true then ep.receiveQ else ep.sendQ) tid tcb)
          else ep.withSendQ (queueRemoveBoundary (if isReceiveQ = true then ep.receiveQ else ep.sendQ) tid tcb)))
          S2 with
        | Except.error e => Except.error e
        | Except.ok (PUnit.unit, st3) =>
          match storeTcbQueueLinks st3 tid none none none with
          | Except.error e => Except.error e
          | Except.ok st4 => Except.ok ((), st4)) =
        Except.ok ((), (S2.modifyObject endpointId (endsSetEndpoint isReceiveQ
              (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
              (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode))).updateTcb
            tid tcbOffQueue) := by
    intro S2 hE2 hK2
    have hf := (hCur (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
      (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode)).trans
      (endsSetEndpoint_removed isReceiveQ ep tid tcb)
    have hLE : storeLeavesIndexAndTypes S2 endpointId .endpoint = true := by
      unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hE2]; dsimp only; rw [hEndp]; rfl
    have hFE := ObjectStore.findsKey_of_getElem? hE2
    obtain ⟨-, -, hG3, -, -⟩ := modifyObject_inPlace (endsSetEndpoint isReceiveQ
        (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
        (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode))
      hE2 hFE (by rw [hf, hEndp]; rfl)
    rw [storeObject_endpoint_eq_modifyObject _ hE2 hf hLE]
    dsimp only
    obtain ⟨t2, hT2⟩ := Option.isSome_iff_exists.mp ((hK2 tid).trans hT)
    have hNe : endpointId ≠ tid.toObjId := by
      intro e; rw [e, (SystemState.getTcb?_eq_some_iff _ _ _).mp hT2] at hE2
      cases hE2; exact hEC t2 rfl
    have hT3 : (S2.modifyObject endpointId (endsSetEndpoint isReceiveQ
              (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
              (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode))).getTcb? tid =
        some t2 := by
      rw [SystemState.getTcb?_eq_some_iff, hG3 _ hNe]
      exact (SystemState.getTcb?_eq_some_iff _ _ _).mp hT2
    rw [storeTcbQueueLinks_written tcbOffQueue none none none hR hT3 rfl]
  cases hN : tcb.queueNext with
  | none =>
    simp only [queueRemoveSuccessorRefusal, hN, ↓reduceIte]
    exact finish S1 hE1 hKind
  | some n =>
    simp only [queueRemoveSuccessorRefusal, hN]
    by_cases hOk : (!n.isReserved && (st.getTcb? n).isSome) = true
    · rw [if_pos hOk, if_pos rfl]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOk
      obtain ⟨nt, hTn⟩ := Option.isSome_iff_exists.mp ((hKind n).trans hOk.2)
      have hLook : lookupTcb S1 n = some nt := by
        simp only [lookupTcb, hOk.1, Bool.false_eq_true, ↓reduceIte]; exact hTn
      simp only [hLook]
      rw [storeTcbQueueLinks_written (queueUnlinkSuccessor tcb) _ _ _ hOk.1 hTn
        (tcbWithQueueLinks_successor tcb nt hPP)]
      dsimp only
      exact finish _ (updateTcb_get?_nonTcb _ hTn hE1 hEC)
        (fun y => by rw [updateTcb_getTcb?_written _ hTn]; split
                     · next h => subst h; rw [← hKind y, hTn]; rfl
                     · exact hKind y)
    · rw [if_neg hOk]
      have hLook : lookupTcb S1 n = none := by
        simp only [lookupTcb]
        split
        · rfl
        · next hRn =>
          simp only [Bool.not_eq_true] at hRn
          simp only [hRn, Bool.not_false, Bool.true_and] at hOk
          rw [← hKind n] at hOk
          simpa using hOk
      simp only [hLook]
      rfl

/-- **The removal of a waiter from an endpoint queue, written**: the
specification's removal (`endpointQueueRemoveDual`) of a present thread from a
present endpoint refuses exactly as `queueRemoveRefusal` reads off the entry
state, and otherwise leaves `storeQueueRemove`'s state, whatever the queue's
links name: a predecessor or successor that is the thread itself, or one thread
on both sides, is written as the specification writes it, over the state each
earlier write left. -/
theorem queueRemove_written (st : SystemState) (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hT : st.getTcb? tid = some tcb) :
    endpointQueueRemoveDual endpointId isReceiveQ tid st =
      if queueRemoveRefusal st isReceiveQ tid ep tcb = 0 then
        .ok ((), storeQueueRemove st endpointId isReceiveQ tid ep tcb)
      else .error (queueRemoveRefusalError (queueRemoveRefusal st isReceiveQ tid ep tcb)) := by
  have hEC : ∀ t', KernelObject.endpoint ep ≠ .tcb t' := fun _ h => by cases h
  unfold endpointQueueRemoveDual queueRemoveRefusal storeQueueRemove
  simp only [SystemState.getObject?, hE]
  by_cases hR : tid.isReserved = true
  · simp only [lookupTcb, hR, ↓reduceIte]; rfl
  have hR' : tid.isReserved = false := by simpa using hR
  have hLook : lookupTcb st tid = some tcb := by
    simp only [lookupTcb, hR', Bool.false_eq_true, ↓reduceIte]; exact hT
  simp only [hLook, hR', Bool.false_eq_true, ↓reduceIte]
  cases hPP : tcb.queuePPrev with
  | none => rfl
  | some pprev =>
  dsimp only
  by_cases hEn : dualQueueRemovalEnabled (if isReceiveQ = true then ep.receiveQ else ep.sendQ)
      tid tcb pprev = true
  · rw [if_pos hEn]
    simp only [hEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases pprev with
    | endpointHead =>
      have hLE : storeLeavesIndexAndTypes st endpointId .endpoint = true := by
        unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hE]; rfl
      obtain ⟨-, -, hG1, hE1, -⟩ := modifyObject_inPlace
        (headAdvancedEndpoint isReceiveQ tcb.queueNextCode) hE (ObjectStore.findsKey_of_getElem? hE)
        (by rw [headAdvancedEndpoint_eq]; rfl)
      rw [storeObject_endpoint_eq_modifyObject _ hE (headAdvancedEndpoint_eq isReceiveQ ep tcb) hLE]
      dsimp only
      rw [headAdvancedEndpoint_eq] at hE1
      exact queueRemove_written_rest st _ endpointId isReceiveQ tid ep tcb .endpointHead _ hPP hE1
        (fun h t => by rw [← headAdvancedEndpoint_eq]; exact endsSetEndpoint_headAdvanced _ _ _ _ _)
        (fun y => by
          unfold SystemState.getTcb?
          by_cases hy : endpointId = y.toObjId
          · rw [← hy, hE1, hE]
          · rw [hG1 _ hy])
        hR' (by rw [hT]; rfl) (fun _ h => by cases h)
    | tcbNext p =>
      dsimp only
      by_cases hRp : p.isReserved = true
      · simp only [lookupTcb, hRp, ↓reduceIte]; rfl
      have hRp' : p.isReserved = false := by simpa using hRp
      simp only [lookupTcb, hRp', Bool.false_eq_true, ↓reduceIte]
      cases hTp : st.getTcb? p with
      | none => rfl
      | some pt =>
      dsimp only
      by_cases hNm : queuePredecessorNamesSuccessor pt tid = true
      · simp only [hNm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [storeTcbQueueLinks_written (queueUnlinkPredecessor tcb) _ _ _ hRp' hTp
          (tcbWithQueueLinks_predecessor tcb pt)]
        dsimp only
        exact queueRemove_written_rest st _ endpointId isReceiveQ tid ep tcb _ _ hPP
          (updateTcb_get?_nonTcb _ hTp hE hEC) (fun _ _ => rfl)
          (fun y => by rw [updateTcb_getTcb?_written _ hTp]; split
                       · next h => subst h; rw [hTp]; rfl
                       · rfl)
          hR' (by rw [hT]; rfl) hEC
      · simp only [hNm, Bool.not_false, ↓reduceIte, Bool.false_eq_true]; rfl
  · rw [if_neg hEn]
    simp only [Bool.not_eq_true] at hEn
    simp only [hEn, Bool.not_false, ↓reduceIte]; rfl

/-- `queueRemoveRefusal` as compiled: the removal's own check read off the
endpoint's end codes (`dualQueueRemovalEnabledCode`) and the thread's
back-pointer tag and thread word, so it builds no queue record and no `some`,
and reads the back-pointer with no arithmetic. -/
@[inline] def queueRemoveRefusalImpl (st : SystemState) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB) : Nat :=
  if tid.isReserved then 1 else
  match tcb.queuePPrevTag with
  | .detached => 2
  | .endpointHead =>
    if dualQueueRemovalEnabledCode (ep.headCodeOf isReceiveQ) (ep.tailCodeOf isReceiveQ) tid tcb
        .endpointHead then
      queueRemoveSuccessorRefusal st tcb
    else 3
  | .tcbNext =>
    let p : SeLe4n.ThreadId := ⟨tcb.queuePPrevThread⟩
    if dualQueueRemovalEnabledCode (ep.headCodeOf isReceiveQ) (ep.tailCodeOf isReceiveQ) tid tcb
        (.tcbNext p) then
      if p.isReserved then 1 else
      match st.getTcb? p with
      | some pt =>
        if queuePredecessorNamesSuccessor pt tid then queueRemoveSuccessorRefusal st tcb else 3
      | none => 1
    else 3

@[csimp] theorem queueRemoveRefusal_eq_impl : @queueRemoveRefusal = @queueRemoveRefusalImpl := by
  funext st isReceiveQ tid ep tcb
  have hQ : (if isReceiveQ then ep.receiveQ else ep.sendQ) =
      IntrusiveQueue.mk (SeLe4n.ThreadId.ofLinkCode (ep.headCodeOf isReceiveQ))
        (SeLe4n.ThreadId.ofLinkCode (ep.tailCodeOf isReceiveQ)) := by
    cases isReceiveQ <;> rfl
  unfold queueRemoveRefusal queueRemoveRefusalImpl
  simp only [hQ, dualQueueRemovalEnabled_ofCodes, TCB.queuePPrev]
  cases tcb.queuePPrevTag <;> rfl

/-- A thread write keeps every thread's presence. -/
theorem updateTcb_getTcb?_isSome (S : SystemState) (x : SeLe4n.ThreadId) (g : TCB → TCB)
    (y : SeLe4n.ThreadId) : ((S.updateTcb x g).getTcb? y).isSome = (S.getTcb? y).isSome := by
  cases hT : S.getTcb? x with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]
  | some t =>
    rw [updateTcb_getTcb?_written g hT]
    split
    · next h => subst h; rw [hT]; rfl
    · rfl

/-- **The written removal keeps every thread present**: the writes are the
neighbours' and the thread's own links and the endpoint's ends. -/
theorem storeQueueRemove_getTcb?_isSome (st : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (y : SeLe4n.ThreadId) :
    ((storeQueueRemove st endpointId isReceiveQ tid ep tcb).getTcb? y).isSome =
      (st.getTcb? y).isSome := by
  have hEC : ∀ t', KernelObject.endpoint ep ≠ .tcb t' := fun _ h => by cases h
  -- The endpoint's slot holds an endpoint through every thread write.
  have hMod : ∀ (S : SystemState) (o : KernelObject) (f : KernelObject → KernelObject),
      S.objects[endpointId]? = some o → o.objectType = .endpoint →
      (f o).objectType = .endpoint →
      (∀ y, ((S.modifyObject endpointId f).getTcb? y).isSome = (S.getTcb? y).isSome) ∧
      ∃ o', (S.modifyObject endpointId f).objects[endpointId]? = some o' ∧
        o'.objectType = .endpoint := by
    intro S o f hO hTy hfTy
    obtain ⟨-, -, hG, hS, -⟩ := modifyObject_inPlace f hO (ObjectStore.findsKey_of_getElem? hO)
      (by rw [hfTy, hTy])
    refine ⟨fun y => ?_, ⟨f o, hS, hfTy⟩⟩
    unfold SystemState.getTcb?
    by_cases hy : endpointId = y.toObjId
    · rw [← hy, hS, hO]
      cases o <;> simp only [KernelObject.objectType] at hTy <;> cases hTy
      cases hf : f (.endpoint _) <;> rw [hf] at hfTy <;>
        simp only [KernelObject.objectType] at hfTy <;> first | cases hfTy | rfl
    · rw [hG _ hy]
  have hUpd : ∀ (S : SystemState) (x : SeLe4n.ThreadId) (g : TCB → TCB) (o : KernelObject),
      S.objects[endpointId]? = some o → o.objectType = .endpoint →
      (S.updateTcb x g).objects[endpointId]? = some o := by
    intro S x g o hO hTy
    cases hT : S.getTcb? x with
    | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact hO
    | some t => exact updateTcb_get?_nonTcb g hT hO (fun t' h => by subst h; cases hTy)
  unfold storeQueueRemove
  dsimp only
  let P : SystemState → Prop := fun S =>
    (∃ o, S.objects[endpointId]? = some o ∧ o.objectType = .endpoint) ∧
      ∀ y, (S.getTcb? y).isSome = (st.getTcb? y).isSome
  have h1 : P (match tcb.queuePPrev with
      | some .endpointHead => st.modifyObject endpointId (headAdvancedEndpoint isReceiveQ tcb.queueNextCode)
      | some (.tcbNext p) => st.updateTcb p (queueUnlinkPredecessor tcb)
      | none => st) := by
    split
    · obtain ⟨hK, o', hO', hT'⟩ := hMod st _ (headAdvancedEndpoint isReceiveQ tcb.queueNextCode) hE rfl
        (by rw [headAdvancedEndpoint_eq]; rfl)
      exact ⟨⟨o', hO', hT'⟩, hK⟩
    · exact ⟨⟨_, hUpd _ _ _ _ hE rfl, rfl⟩, fun y => updateTcb_getTcb?_isSome _ _ _ y⟩
    · exact ⟨⟨_, hE, rfl⟩, fun _ => rfl⟩
  have h2 : ∀ S1, P S1 → P (match tcb.queueNext with
      | some n => S1.updateTcb n (queueUnlinkSuccessor tcb)
      | none => S1) := by
    intro S1 ⟨⟨o1, hO1, hTy1⟩, hK1⟩
    split
    · exact ⟨⟨_, hUpd _ _ _ _ hO1 hTy1, hTy1⟩, fun y => (updateTcb_getTcb?_isSome _ _ _ y).trans (hK1 y)⟩
    · exact ⟨⟨_, hO1, hTy1⟩, hK1⟩
  have h3 : ∀ S2, P S2 → ∀ y, (((S2.modifyObject endpointId (endsSetEndpoint isReceiveQ
      (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
      (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode))).updateTcb tid
        tcbOffQueue).getTcb? y).isSome = (st.getTcb? y).isSome := by
    intro S2 ⟨⟨o2, hO2, hTy2⟩, hK2⟩ y
    have hE3 : (endsSetEndpoint isReceiveQ
        (removedEndCode (ep.headCodeOf isReceiveQ) tid tcb.queueNextCode)
        (removedEndCode (ep.tailCodeOf isReceiveQ) tid tcb.queuePrevCode) o2).objectType =
          .endpoint := by
      cases o2 <;> simp only [KernelObject.objectType] at hTy2 <;> cases hTy2
      cases isReceiveQ <;> rfl
    obtain ⟨hK3, -⟩ := hMod S2 o2 _ hO2 hTy2 hE3
    rw [updateTcb_getTcb?_isSome, hK3, hK2]
  exact h3 _ (h2 _ h1) y

end SeLe4n.Kernel
