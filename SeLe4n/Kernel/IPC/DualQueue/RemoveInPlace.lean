/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.DualQueue.PopInPlace
import SeLe4n.Kernel.IPC.DualQueue.Transport

/-!
# A waiter removed from anywhere in an endpoint ring, in place

WS-ZA ZA5.4 part 24, WS-WQ: the removal of an arbitrary waiter from an endpoint's
ring (`endpointQueueRemoveDual`, the removal the cancellation paths use), written
as one rewrite of each object it touches where that object stands
(`storeQueueRemove`), and proven equal to the specification's removal whenever
the endpoint's store stays in its slot (`queueRemoveInPlace`,
`queueRemove_inPlace`).  The final delete of a thread blocked sending, calling or
receiving takes the thread off its ring this way, wherever in the ring it waits,
as seL4's `cancelIPC` does through `tcbEPDequeue`.

The writes are the endpoint's word (`popEndpoint`, moved only when the thread
was the first waiter) and the ring's link writes (`WaitRing.removeLinks`), each
a scalar code written in its cell.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood

/-- **The removal of `tid` from the ring of the endpoint `ep` at `endpointId`,
each write in its slot**, in the specification's order: the endpoint's word
moves past `tid` when it was the first waiter, then the ring closes over `tid`,
which holds no link afterwards. -/
@[inline] def storeQueueRemove (st : SystemState) (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (ep : Endpoint) : SystemState :=
  let s1 := st.modifyObject endpointId
    (popEndpoint (WaitRing.removeHead st.objects (ep.headCodeOf isReceiveQ) tid.word))
  { s1 with objects := WaitRing.removeLinks s1.objects (ep.headCodeOf isReceiveQ) tid.word }

/-- `storeQueueRemove` on the words it reads: the ring's first waiter `h` and
the endpoint's new word `headCode`, both read before any write, so a caller
passing them keeps no read of the store across the writes. -/
@[inline] def storeQueueRemoveWords (st : SystemState) (endpointId : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (h headCode : UInt64) : SystemState :=
  let s1 := st.modifyObject endpointId (popEndpoint headCode)
  { s1 with objects := WaitRing.removeLinks s1.objects h tid.word }

theorem storeQueueRemove_eq_words (st : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (ep : Endpoint) :
    storeQueueRemove st endpointId isReceiveQ tid ep =
      storeQueueRemoveWords st endpointId tid (ep.headCodeOf isReceiveQ)
        (WaitRing.removeHead st.objects (ep.headCodeOf isReceiveQ) tid.word) := rfl

/-- **Whether the removal of `tid` writes only its slots**: the specification's
own checks pass (the side named has a waiter and `tid` holds a ring link), `tid`
is an unreserved id, and the endpoint's store changes only `objects` and
rewrites it where it stands. -/
@[inline] def queueRemoveInPlace (st : SystemState) (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB) : Bool :=
  !tid.isReserved &&
  storeLeavesIndexAndTypes st endpointId .endpoint && st.objects.findsKey endpointId &&
  ep.headCodeOf isReceiveQ != 0 && tcb.waitNextCode != 0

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
-- The removal, in place
-- ============================================================================

/-- **What a removal written in place leaves**: the removed thread off every
ring, every key found where it was, every store still local, and every key
other than the endpoint holding what it held or a TCB with only its ring links
rewritten. -/
structure QueueRemoveFrame (st s : SystemState) (endpointId : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (tcb : TCB) : Prop where
  removed_tcb : s.getTcb? tid = some (tcbOffQueue tcb)
  keepsFinds : s.objectsKeepFinds st
  leaves : ∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
    storeLeavesIndexAndTypes s id ty = true
  other : ∀ x, endpointId ≠ x → s.objects[x]? = st.objects[x]? ∨
    ∃ t t', st.objects[x]? = some (.tcb t) ∧ s.objects[x]? = some (.tcb t') ∧
      tcbNtfnLinkRewrite t' t

/-- The removal's endpoint write is the specification's store, over a present
endpoint whose store changes only `objects`. -/
theorem queueRemove_store (st : SystemState) (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (ep : Endpoint)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) :
    storeObject endpointId (.endpoint { ep with waitHeadCode :=
        (WaitRing.removeHead st.objects (ep.headCodeOf isReceiveQ) tid.word) }) st =
      .ok ((), st.modifyObject endpointId
        (popEndpoint (WaitRing.removeHead st.objects (ep.headCodeOf isReceiveQ) tid.word))) :=
  storeObject_endpoint_eq_modifyObject _ hE rfl (by
    unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hE]; rfl)

/-- **The removal of a waiter from an endpoint ring, in place**: under
`queueRemoveInPlace` the specification's removal (`endpointQueueRemoveDual`)
succeeds with `storeQueueRemove`'s state, which keeps the removal's frame. -/
theorem queueRemove_inPlace (st : SystemState) (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hT : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hG : queueRemoveInPlace st endpointId isReceiveQ tid ep tcb = true) :
    endpointQueueRemoveDual endpointId isReceiveQ tid st =
        .ok ((), storeQueueRemove st endpointId isReceiveQ tid ep) ∧
      QueueRemoveFrame st (storeQueueRemove st endpointId isReceiveQ tid ep) endpointId tid
        tcb := by
  unfold queueRemoveInPlace at hG
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hG
  obtain ⟨⟨⟨⟨hR, hLE⟩, hFE⟩, hH⟩, hN⟩ := hG
  have hNeET : endpointId ≠ tid.toObjId := by intro h; rw [h, hT] at hE; cases hE
  have hW0 : tid.word ≠ 0 := by
    intro h; simp [SeLe4n.ThreadId.isReserved, h] at hR
  have hLook : lookupTcb st tid = some tcb := by
    simp only [lookupTcb, hR, Bool.false_eq_true, ↓reduceIte]
    exact (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  obtain ⟨hEq, hF1, hG1, -, hL1⟩ := modifyObject_inPlace
    (popEndpoint (WaitRing.removeHead st.objects (ep.headCodeOf isReceiveQ) tid.word)) hE hFE rfl
  generalize hS1 : st.modifyObject endpointId
    (popEndpoint (WaitRing.removeHead st.objects (ep.headCodeOf isReceiveQ) tid.word)) = S1 at *
  have hRL := WaitRing.LinkRewrite.removeLinks S1.objects (ep.headCodeOf isReceiveQ) tid.word
  have hCond : ¬ (ep.headCodeOf isReceiveQ = 0 ∨ tcb.waitNextCode = 0) := by
    rintro (h | h)
    · exact hH h
    · exact hN h
  unfold endpointQueueRemoveDual endpointQueueRemove storeQueueRemove
  simp only [SystemState.getObject?, hE, hLook, hCond, ↓reduceIte]
  rw [queueRemove_store st endpointId isReceiveQ tid ep hE, hS1]
  refine ⟨rfl, ?_⟩
  exact
    { removed_tcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr
        (removeLinks_get_self S1.objects _ tid.word hW0 ((hG1 _ hNeET).trans hT))
      keepsFinds := fun k => (hRL.findsKey k).trans (hF1 k)
      leaves := fun h => by rw [storeLeavesIndexAndTypes_of_linkRewrite hRL]; exact hL1 h
      other := fun x hEx => by
        rcases hRL.2.2 x with e | ⟨t, t', h1, h2, r⟩
        · exact Or.inl (e.trans (hG1 x hEx))
        · exact Or.inr ⟨t, t', (hG1 x hEx) ▸ h1, h2, r⟩ }

/-- **The refusal the specification's removal answers** (`endpointQueueRemoveDual`),
as a code read off the entry state, 0 when there is none: 1 `objectNotFound`
(the thread unresolvable), 2 `endpointQueueEmpty` (no waiter on the side named,
or the thread on no ring).  A code, so a refusal builds no `Option` cell. -/
@[inline] def queueRemoveRefusal (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (ep : Endpoint) (tcb : TCB) : Nat :=
  if tid.isReserved then 1 else
  if ep.headCodeOf isReceiveQ == 0 || tcb.waitNextCode == 0 then 2 else 0

/-- The error a `queueRemoveRefusal` code names. -/
@[inline] def queueRemoveRefusalError : Nat → KernelError
  | 1 => .objectNotFound
  | _ => .endpointQueueEmpty

/-- **The removal, written for every ring shape**: the specification's removal
from a present endpoint refuses exactly as `queueRemoveRefusal` reads off the
entry state, and otherwise leaves `storeQueueRemove`'s state. -/
theorem queueRemove_written (st : SystemState) (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hT : st.getTcb? tid = some tcb) :
    endpointQueueRemoveDual endpointId isReceiveQ tid st =
      if queueRemoveRefusal isReceiveQ tid ep tcb = 0 then
        .ok ((), storeQueueRemove st endpointId isReceiveQ tid ep)
      else .error (queueRemoveRefusalError (queueRemoveRefusal isReceiveQ tid ep tcb)) := by
  unfold endpointQueueRemoveDual endpointQueueRemove queueRemoveRefusal storeQueueRemove
  simp only [SystemState.getObject?, hE]
  by_cases hR : tid.isReserved = true
  · simp only [lookupTcb, hR, ↓reduceIte]; rfl
  have hR' : tid.isReserved = false := by simpa using hR
  have hLook : lookupTcb st tid = some tcb := by
    simp only [lookupTcb, hR', Bool.false_eq_true, ↓reduceIte]; exact hT
  simp only [hLook, hR', Bool.false_eq_true, ↓reduceIte]
  by_cases hC : ep.headCodeOf isReceiveQ = 0 ∨ tcb.waitNextCode = 0
  · have hC' : (ep.headCodeOf isReceiveQ == 0 || tcb.waitNextCode == 0) = true := by
      rcases hC with h | h <;> simp [h]
    simp only [hC, hC', ↓reduceIte]; rfl
  · have hC' : (ep.headCodeOf isReceiveQ == 0 || tcb.waitNextCode == 0) = false := by
      simp only [not_or] at hC; simp [hC.1, hC.2]
    simp only [hC, hC', ↓reduceIte, Bool.false_eq_true]
    rw [queueRemove_store st endpointId isReceiveQ tid ep hE]
    rfl

/-- **The written removal keeps every thread present**: its writes are the
endpoint's word and ring links. -/
theorem storeQueueRemove_getTcb?_isSome (st : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (ep : Endpoint)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (y : SeLe4n.ThreadId) :
    ((storeQueueRemove st endpointId isReceiveQ tid ep).getTcb? y).isSome =
      (st.getTcb? y).isSome := by
  obtain ⟨-, -, hG1, hS, -⟩ := modifyObject_inPlace
    (popEndpoint (WaitRing.removeHead st.objects (ep.headCodeOf isReceiveQ) tid.word)) hE
    (ObjectStore.findsKey_of_getElem? hE) rfl
  unfold storeQueueRemove
  dsimp only
  rw [getTcb?_isSome_of_linkRewrite (WaitRing.LinkRewrite.removeLinks _ _ _)]
  unfold SystemState.getTcb?
  by_cases hy : endpointId = y.toObjId
  · rw [← hy, hS, hE]; rfl
  · rw [hG1 _ hy]

/-- **The in-place removal is an endpoint ring write.** -/
theorem storeQueueRemove_ringWrite {st : SystemState} {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {tid : SeLe4n.ThreadId} {ep : Endpoint} (hE : st.objects[endpointId]? = some (.endpoint ep)) :
    EndpointRingWrite st (storeQueueRemove st endpointId isReceiveQ tid ep) endpointId := by
  unfold storeQueueRemove
  exact modifyEndpointWord_ringWrite _ hE (WaitRing.LinkRewrite.removeLinks _ _ _)

end SeLe4n.Kernel
