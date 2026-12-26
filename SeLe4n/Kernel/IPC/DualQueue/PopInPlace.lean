/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.DualQueue.Core

/-!
# An endpoint queue's head popped in place

WS-ZA ZA4.7, WS-WQ: the pop of an endpoint ring's first waiter
(`endpointQueuePopHead`), written as one rewrite of each object it touches where
that object stands (`storePopHead`): the endpoint's word, then the ring's link
writes (`detachNtfnHead`), and proven equal to the specification's pop whenever
the endpoint's store stays in its slot (`sendWakesInPlace`, `popHead_inPlace`).  The send, the
call and the receive rendezvous each pop a head this way, and so does the final
delete's cancellation of an endpoint's waiters, which is why the pop sits below
all of them rather than inside the send.

What makes the proof go without a table invariant is that each write either
rewrites a present id in its cell (`ObjectStore.findsKey`) or maps one cell's value
(`ObjectStore.mapValueAt`): neither touches another cell, so the in-place question asked of
the pre-state stays answered along the chain (`objectsKeepFinds`).
-/

namespace SeLe4n.Model.SystemState

open SeLe4n.Kernel.RobinHood

/-- Every key's in-place question is answered in `st'` as in `st`. -/
def objectsKeepFinds (st' st : SystemState) : Prop :=
  ∀ k, st'.objects.findsKey k = st.objects.findsKey k

namespace objectsKeepFinds

theorem refl (st : SystemState) : objectsKeepFinds st st := fun _ => rfl

theorem trans {a b c : SystemState} (h₂ : objectsKeepFinds c b) (h₁ : objectsKeepFinds b a) :
    objectsKeepFinds c a := fun k => (h₂ k).trans (h₁ k)

theorem of_objects_eq {st st' : SystemState} (h : st'.objects = st.objects) :
    objectsKeepFinds st' st := fun k => by rw [h]

end objectsKeepFinds

end SeLe4n.Model.SystemState

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood

/-- WS-WQ: the endpoint a pop leaves: its ring's word is `w`, the word
`WaitRing.removeHead` answers for the popped waiter.  The direction bit stays:
a ring that empties names no waiter whatever the bit says. -/
@[inline] def popEndpoint (w : UInt64) : KernelObject → KernelObject
  | .endpoint e => .endpoint { e with waitHeadCode := w }
  | o => o

/-- WS-WQ: a thread taken off every ring: its four ring links `0`, as
`WaitRing.clearOwnO` leaves them. -/
@[inline] def tcbOffQueue (t : TCB) : TCB :=
  { t with waitNextCode := 0, waitPrevCode := 0, runLeadNextCode := 0, runLeadPrevCode := 0 }

theorem tcbOffQueue_linkRewrite (t : TCB) : tcbNtfnLinkRewrite (tcbOffQueue t) t :=
  ⟨_, _, _, _, rfl⟩

/-- WS-WQ: the removal leaves the removed thread's record as it was, its four
ring links `0`: the splice rewrites at most its links, and the clear zeroes
them. -/
theorem removeLinks_get_self (o : ObjectStore) (h t : WaitRing.Word) (ht0 : t ≠ 0) {x : TCB}
    (hx : o[WaitRing.keyOf t]? = some (.tcb x)) :
    (WaitRing.removeLinks o h t)[WaitRing.keyOf t]? = some (.tcb (tcbOffQueue x)) := by
  have e0 : t ≠ 0 ∧ t = t := ⟨ht0, rfl⟩
  unfold WaitRing.removeLinks WaitRing.clearOwnO
  rw [WaitRing.writeTcb_get, ite_eq_left e0]
  rcases (WaitRing.LinkRewrite.spliceOutO o h t).2.2 (WaitRing.keyOf t) with
    e | ⟨t1, t2, h1, h2, ⟨a, b, c, d, rfl⟩⟩
  · rw [e, hx]; rfl
  · rw [hx] at h1; cases h1
    rw [h2]; rfl

/-- WS-ZA ZA4.7, WS-WQ: **the pop writes the endpoint in its slot** — the
popped thread an unreserved id, the endpoint's store changing only `objects`
(`storeLeavesIndexAndTypes`) and rewriting it where it stands
(`ObjectStore.findsKey`).  The ring's writes need no guard: each maps one TCB
cell where it stands (`WaitRing.LinkRewrite`). -/
@[inline] def sendWakesInPlace (st : SystemState) (endpointId : SeLe4n.ObjId)
    (head : SeLe4n.ThreadId) : Bool :=
  !head.isReserved &&
  storeLeavesIndexAndTypes st endpointId .endpoint &&
  st.objects.findsKey endpointId

/-- The pop of an endpoint ring's first waiter `head`, each write in its slot:
the endpoint's word moves to the waiter after it (or `0`), then the rings close
over `head`, which holds no link afterwards. -/
@[inline] def storePopHead (st : SystemState) (endpointId : SeLe4n.ObjId)
    (head : SeLe4n.ThreadId) : SystemState :=
  detachNtfnHead
    (st.modifyObject endpointId (popEndpoint (WaitRing.removeHead st.objects head.word head.word)))
    head

/-- What a pop written in place leaves: the head off every ring, every key found
where it was, every store still local, and every key other than the endpoint
holding what it held or a TCB with only its ring links rewritten. -/
structure PopHeadFrame (st s : SystemState) (endpointId : SeLe4n.ObjId)
    (head : SeLe4n.ThreadId) (ht : TCB) : Prop where
  head_tcb : s.getTcb? head = some (tcbOffQueue ht)
  keepsFinds : s.objectsKeepFinds st
  leaves : ∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
    storeLeavesIndexAndTypes s id ty = true
  other : ∀ x, endpointId ≠ x → s.objects[x]? = st.objects[x]? ∨
    ∃ t t', st.objects[x]? = some (.tcb t) ∧ s.objects[x]? = some (.tcb t') ∧
      tcbNtfnLinkRewrite t' t

/-- **The pop of an endpoint ring's first waiter, in place**: under
`sendWakesInPlace` the specification's pop succeeds with `storePopHead`'s
state, which keeps the pop's frame. -/
theorem popHead_inPlace (st : SystemState) (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (ep : Endpoint) (head : SeLe4n.ThreadId) (ht : TCB)
    (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hH : ep.headOf isReceiveQ = some head)
    (hT : st.objects[head.toObjId]? = some (.tcb ht))
    (hG : sendWakesInPlace st endpointId head = true) :
    endpointQueuePopHead endpointId isReceiveQ st =
        .ok (head, ht, storePopHead st endpointId head) ∧
      PopHeadFrame st (storePopHead st endpointId head) endpointId head ht := by
  simp only [sendWakesInPlace, Bool.and_eq_true, Bool.not_eq_true'] at hG
  obtain ⟨⟨hRes, hLE⟩, hFE⟩ := hG
  have hNeEH : endpointId ≠ head.toObjId := by
    intro h; rw [h, hT] at hE; cases hE
  have hLook : lookupTcb st head = some ht := by
    simp only [lookupTcb, hRes, Bool.false_eq_true, ↓reduceIte]
    exact (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hW0 : head.word ≠ 0 := by
    intro h; simp [SeLe4n.ThreadId.isReserved, h] at hRes
  let w := WaitRing.removeHead st.objects head.word head.word
  obtain ⟨S1, hS1⟩ : ∃ S1 : SystemState, S1 = { st with objects :=
      (st.objects.insert endpointId (.endpoint { ep with waitHeadCode := w })) } := ⟨_, rfl⟩
  have hMo : st.modifyObject endpointId (popEndpoint w) = S1 := by
    rw [hS1]; unfold SystemState.modifyObject
    rw [ObjectStore.modify_of_getElem? hE]; rfl
  have hNotV : ∀ o, st.objects[endpointId]? = some o → o.objectType =
      (KernelObject.endpoint { ep with waitHeadCode := w }).objectType := by
    intro o ho; rw [hE] at ho; cases ho; rfl
  have hLE' : ∀ e : Endpoint, storeLeavesIndexAndTypes st endpointId
      (KernelObject.endpoint e).objectType = true := fun _ => by
    simpa only [KernelObject.objectType] using hLE
  have hF1 : ∀ k, S1.objects.findsKey k = st.objects.findsKey k := fun k => by
    rw [hS1]; exact ObjectStore.findsKey_insert_of_findsKey k _ hFE
  have hG1 : ∀ k, endpointId ≠ k → S1.objects[k]? = st.objects[k]? := fun k hk => by
    rw [hS1]; exact ObjectStore.getElem?_insert_ne_of_findsKey k _ hFE hk
  have hL1 : ∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
      storeLeavesIndexAndTypes S1 id ty = true := fun h => by
    rw [hS1]; exact storeLeavesIndexAndTypes_insert_inPlace hFE hNotV h
  have hSt : storeObject endpointId (.endpoint { ep with waitHeadCode := w }) st =
      .ok ((), S1) := by
    rw [storeObject_eq_of_leaves (hLE' _), hS1]
  have hRL := WaitRing.LinkRewrite.removeLinks S1.objects head.word head.word
  unfold endpointQueuePopHead storePopHead
  simp only [SystemState.getObject?, hE, hH, hLook]
  rw [hMo, hSt]
  refine ⟨rfl, ?_⟩
  unfold detachNtfnHead
  exact
    { head_tcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr
        (removeLinks_get_self S1.objects head.word head.word hW0 ((hG1 _ hNeEH).trans hT))
      keepsFinds := fun k => (hRL.findsKey k).trans (hF1 k)
      leaves := fun h => by rw [storeLeavesIndexAndTypes_of_linkRewrite hRL]; exact hL1 h
      other := fun x hEx => by
        rcases hRL.2.2 x with e | ⟨t, t', h1, h2, r⟩
        · exact Or.inl (e.trans (hG1 x hEx))
        · exact Or.inr ⟨t, t', (hG1 x hEx) ▸ h1, h2, r⟩ }

/-- **A pop that succeeds is the pop written in place**: the head it returns is
the thread stored at the ring's head, and the state it leaves is
`storePopHead`'s.  No guard is asked: the endpoint's store is over a present
endpoint, so it changes only `objects`. -/
theorem popHead_ok_eq {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool} {st s : SystemState}
    {head : SeLe4n.ThreadId} {ht : TCB}
    (hPop : endpointQueuePopHead endpointId isReceiveQ st = .ok (head, ht, s)) :
    st.getTcb? head = some ht ∧ s = storePopHead st endpointId head := by
  unfold endpointQueuePopHead at hPop
  cases hO : st.getObject? endpointId with
  | none => rw [hO] at hPop; cases hPop
  | some o =>
    rw [hO] at hPop
    cases o with
    | endpoint ep =>
      simp only [] at hPop
      cases hH : ep.headOf isReceiveQ with
      | none => rw [hH] at hPop; cases hPop
      | some tid =>
        rw [hH] at hPop; simp only [] at hPop
        cases hL : lookupTcb st tid with
        | none => rw [hL] at hPop; cases hPop
        | some t =>
          rw [hL] at hPop; simp only [] at hPop
          have hE : st.objects[endpointId]? = some (.endpoint ep) := hO
          have hLE : ∀ e : Endpoint, storeLeavesIndexAndTypes st endpointId
              (KernelObject.endpoint e).objectType = true := fun _ => by
            unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hE]; rfl
          rw [storeObject_eq_of_leaves (hLE _)] at hPop
          simp only [] at hPop
          have hR : tid.isReserved = false := by
            unfold lookupTcb at hL; cases h : tid.isReserved <;> simp_all
          have hT : st.getTcb? tid = some t := by
            unfold lookupTcb at hL; simpa only [hR, Bool.false_eq_true, ↓reduceIte] using hL
          cases hPop
          refine ⟨hT, ?_⟩
          unfold storePopHead
          simp only [SystemState.modifyObject, ObjectStore.modify_of_getElem? hE]
          rfl
    | _ => cases hPop

/-- The thread a successful pop returns is the ring's head on the side asked. -/
theorem popHead_ok_head {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool} {st s : SystemState}
    {ep : Endpoint} {head : SeLe4n.ThreadId} {ht : TCB}
    (hE : st.getObject? endpointId = some (.endpoint ep))
    (hPop : endpointQueuePopHead endpointId isReceiveQ st = .ok (head, ht, s)) :
    ep.headOf isReceiveQ = some head := by
  unfold endpointQueuePopHead at hPop
  rw [hE] at hPop
  simp only [] at hPop
  cases hH : ep.headOf isReceiveQ with
  | none => rw [hH] at hPop; cases hPop
  | some tid =>
    rw [hH] at hPop; simp only [] at hPop
    repeat' (first | split at hPop | (cases hPop; rfl) | cases hPop)

/-- **An endpoint's word rewritten in its slot, then ring links rewritten**, is an
endpoint ring write: the rewrite is the store of the endpoint with its new word. -/
theorem modifyEndpointWord_ringWrite {st : SystemState} {endpointId : SeLe4n.ObjId} {ep : Endpoint}
    (w : UInt64) {o : ObjectStore} (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hL : WaitRing.LinkRewrite (st.modifyObject endpointId (popEndpoint w)).objects o) :
    EndpointRingWrite st { st.modifyObject endpointId (popEndpoint w) with objects := o }
      endpointId := by
  have hLE : storeLeavesIndexAndTypes st endpointId
      (KernelObject.endpoint { ep with waitHeadCode := w }).objectType = true := by
    unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hE]; rfl
  have hSt : storeObject endpointId (.endpoint { ep with waitHeadCode := w }) st =
      .ok ((), st.modifyObject endpointId (popEndpoint w)) := by
    rw [storeObject_eq_of_leaves hLE]
    simp only [SystemState.modifyObject, ObjectStore.modify_of_getElem? hE]
    rfl
  exact EndpointRingWrite.of_store hE hSt hL

/-- **The in-place pop is an endpoint ring write.** -/
theorem storePopHead_ringWrite {st : SystemState} {endpointId : SeLe4n.ObjId} {ep : Endpoint}
    (head : SeLe4n.ThreadId) (hE : st.objects[endpointId]? = some (.endpoint ep)) :
    EndpointRingWrite st (storePopHead st endpointId head) endpointId := by
  unfold storePopHead detachNtfnHead
  exact modifyEndpointWord_ringWrite _ hE (WaitRing.LinkRewrite.removeLinks _ _ _)

end SeLe4n.Kernel
