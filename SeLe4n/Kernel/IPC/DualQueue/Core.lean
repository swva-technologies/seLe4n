-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Operations

namespace SeLe4n.Model.Endpoint

/-- The send side's first-waiter word names the send side's first waiter. -/
theorem ofLinkCode_headCodeOf_send (e : Endpoint) :
    SeLe4n.ThreadId.ofLinkCode (e.headCodeOf false) = e.sendHead :=
  (headOf_eq e false).symm

/-- The receive side's first-waiter word names the receive side's first waiter. -/
theorem ofLinkCode_headCodeOf_recv (e : Endpoint) :
    SeLe4n.ThreadId.ofLinkCode (e.headCodeOf true) = e.recvHead :=
  (headOf_eq e true).symm

end SeLe4n.Model.Endpoint

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- WS-WQ WQ2.1: an endpoint's waiters on the priority ring (seL4 MCS)
-- ============================================================================

/-! An endpoint holds one ring of waiters and the side that waits
(`Endpoint.receiversWait`), as seL4's `endpoint_t` holds one queue and a state.
The ring runs through the waiting threads' own links, the ones a notification's
waiters use (`TCB.waitPrev`, `TCB.waitNext` and the run-leader pair): a thread
waits on one object at a time.  Waiters are held by priority, first come within
a priority (seL4 MCS's `tcbAppend`): a block inserts after walking at most one
run leader a priority (`WaitRing.insertPoint`), a rendezvous takes the first
waiter and a cancellation removes a waiter from anywhere, both in constant
time (`WaitRing.removeLinks`). -/

/-- Park `tid` on endpoint `endpointId`'s ring, on the receive side when
`isReceiveQ`, by priority.

Refused when the endpoint is missing or another object (`objectNotFound`,
`invalidCapability 0`), when the thread is missing, when it is not ready
(`alreadyWaiting`), when it already holds a ring link (`illegalState`: a thread
on no queue holds none), and when the other side waits (`illegalState`: the
caller meets a waiter of the other side rather than queueing behind it, so one
side waits at a time).  The endpoint's word is read before any write: the new
first waiter is the newcomer when the ring was empty or the newcomer outranks
the old first waiter (`WaitRing.headAfterInsert`). -/
noncomputable def endpointQueueEnqueue
    (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId)
    (st : SystemState) : Except KernelError SystemState :=
  match st.getObject? endpointId with
  | some (.endpoint ep) =>
      match lookupTcb st tid with
      | none => .error .objectNotFound
      | some tcb =>
          if tcb.ipcState ≠ .ready then
            .error .alreadyWaiting
          else if tcb.waitNextCode ≠ 0 then
            .error .illegalState
          else if ep.waitHeadCode ≠ 0 ∧ ep.receiversWait ≠ isReceiveQ then
            .error .illegalState
          else
            let h := ep.waitHeadCode
            let ep' : Endpoint :=
              { waitHeadCode := WaitRing.headAfterInsert st.objects h tid.word
                receiversWait := isReceiveQ }
            match storeObject endpointId (.endpoint ep') st with
            | .error e => .error e
            | .ok ((), st1) => .ok (linkNtfnWaiter st1 tid h)
  | some _ => .error (.invalidCapability 0)
  | none => .error .objectNotFound

/-- Take the first waiter of endpoint `endpointId`'s receive side
(`isReceiveQ`) or send side: the waiter, its record as read before the pop,
and the state with it off the ring holding no link.  Refused with
`endpointQueueEmpty` when that side has no waiter. -/
noncomputable def endpointQueuePopHead
    (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool)
    (st : SystemState) : Except KernelError (SeLe4n.ThreadId × TCB × SystemState) :=
  match st.getObject? endpointId with
  | some (.endpoint ep) =>
      match ep.headOf isReceiveQ with
      | none => .error .endpointQueueEmpty
      | some tid =>
          match lookupTcb st tid with
          | none => .error .objectNotFound
          | some headTcb =>
              let ep' : Endpoint :=
                { ep with waitHeadCode := WaitRing.removeHead st.objects tid.word tid.word }
              match storeObject endpointId (.endpoint ep') st with
              | .error e => .error e
              | .ok ((), st1) => .ok (tid, headTcb, detachNtfnHead st1 tid)
  | some _ => .error (.invalidCapability 0)
  | none => .error .objectNotFound

/-- Remove `tid` from endpoint `endpointId`'s ring, wherever it waits in it, in
constant time: its neighbours close the gap, the endpoint's word moves only
when `tid` was the first waiter, and `tid` holds no link afterwards.

Refused with `endpointQueueEmpty` when the side named has no waiter or `tid`
holds no ring link (it is on no queue).  Compiled as `endpointQueueRemoveImpl`. -/
noncomputable def endpointQueueRemove
    (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId)
    (st : SystemState) : Except KernelError SystemState :=
  match st.getObject? endpointId with
  | some (.endpoint ep) =>
      match lookupTcb st tid with
      | none => .error .objectNotFound
      | some tcb =>
          let h := ep.headCodeOf isReceiveQ
          if h = 0 ∨ tcb.waitNextCode = 0 then
            .error .endpointQueueEmpty
          else
            let ep' : Endpoint :=
              { ep with waitHeadCode := WaitRing.removeHead st.objects h tid.word }
            match storeObject endpointId (.endpoint ep') st with
            | .error e => .error e
            | .ok ((), st1) =>
                .ok { st1 with objects := WaitRing.removeLinks st1.objects h tid.word }
  | some _ => .error (.invalidCapability 0)
  | none => .error .objectNotFound

/-- WS-UC UC6: `endpointQueueRemove` as compiled: the endpoint was read where
it is stored, so its word is written over it in place (`storeObjectPresent`). -/
def endpointQueueRemoveImpl
    (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId)
    (st : SystemState) : Except KernelError SystemState :=
  match hO : st.getObject? endpointId with
  | some o =>
    match o with
    | .endpoint ep =>
      match lookupTcb st tid with
      | none => .error .objectNotFound
      | some tcb =>
          let h := ep.headCodeOf isReceiveQ
          if h = 0 ∨ tcb.waitNextCode = 0 then
            .error .endpointQueueEmpty
          else
            let ep' : Endpoint :=
              { ep with waitHeadCode := WaitRing.removeHead st.objects h tid.word }
            match storeObjectPresent endpointId (.endpoint ep') st
                (by rw [← SystemState.getObject?_eq_getElem, hO]; rfl) with
            | .error e => .error e
            | .ok ((), st1) =>
                .ok { st1 with objects := WaitRing.removeLinks st1.objects h tid.word }
    | _ => .error (.invalidCapability 0)
  | none => .error .objectNotFound

@[csimp] theorem endpointQueueRemove_eq_impl : @endpointQueueRemove = @endpointQueueRemoveImpl := by
  funext endpointId isReceiveQ tid st
  unfold endpointQueueRemove endpointQueueRemoveImpl
  symm
  split
  · next o hO =>
    simp only [hO]
    cases o <;> simp only [storeObjectPresent_eq]
  · next hO => simp only [hO]

/-- The removal as a kernel step (the cancellation and rendezvous paths). -/
def endpointQueueRemoveStep
    (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) : Kernel Unit :=
  fun st => (endpointQueueRemove endpointId isReceiveQ tid st).map fun st' => ((), st')

/-- A thread a successful enqueue queues is never the reserved id. -/
theorem endpointQueueEnqueue_ok_link_ne {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {tid : SeLe4n.ThreadId} {st st' : SystemState}
    (hEnq : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') : tid ≠ ⟨0⟩ := by
  revert hEnq
  unfold endpointQueueEnqueue
  cases st.getObject? endpointId with
  | none => intro h; cases h
  | some o =>
    cases o with
    | endpoint ep =>
      simp only []
      cases hL : lookupTcb st tid with
      | none => intro h; cases h
      | some _ => intro _; exact lookupTcb_some_link_ne hL
    | _ => intro h; cases h

/-- The thread a successful pop returns is never the reserved id. -/
theorem endpointQueuePopHead_ok_link_ne {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {st st' : SystemState} {popped : SeLe4n.ThreadId} {poppedTcb : TCB}
    (hPop : endpointQueuePopHead endpointId isReceiveQ st = .ok (popped, poppedTcb, st')) :
    popped ≠ ⟨0⟩ := by
  revert hPop
  unfold endpointQueuePopHead
  cases st.getObject? endpointId with
  | none => intro h; cases h
  | some o =>
    cases o with
    | endpoint ep =>
      simp only []
      cases ep.headOf isReceiveQ with
      | none => intro h; cases h
      | some tid =>
        simp only []
        cases hL : lookupTcb st tid with
        | none => intro h; cases h
        | some headTcb =>
          simp only []
          split
          · intro h; cases h
          · intro h; cases h; exact lookupTcb_some_link_ne hL
    | _ => intro h; cases h

/-- The thread a successful pop returns is the first waiter it read, and its
record is that thread's lookup before the pop. -/
theorem endpointQueuePopHead_popped
    {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool} {st st' : SystemState}
    {ep : Endpoint} {head popped : SeLe4n.ThreadId} {poppedTcb : TCB}
    (hEp : st.objects[endpointId]? = some (.endpoint ep))
    (hHead : ep.headOf isReceiveQ = some head)
    (hPop : endpointQueuePopHead endpointId isReceiveQ st = .ok (popped, poppedTcb, st')) :
    popped = head ∧ lookupTcb st head = some poppedTcb := by
  revert hPop
  unfold endpointQueuePopHead SystemState.getObject?
  rw [hEp]
  simp only []
  rw [hHead]
  simp only []
  cases hTcb : lookupTcb st head with
  | none => intro hPop; cases hPop
  | some headTcb =>
    simp only []
    split
    · intro hPop; cases hPop
    · intro hPop
      simp only [Except.ok.injEq, Prod.mk.injEq] at hPop
      exact ⟨hPop.1.symm, congrArg some hPop.2.1⟩

theorem endpointQueuePopHead_popped_eq_head
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (ep : Endpoint) (popped head : SeLe4n.ThreadId) (poppedTcb : TCB)
    (hEp : st.objects[endpointId]? = some (.endpoint ep))
    (hHead : ep.headOf isReceiveQ = some head)
    (hPop : endpointQueuePopHead endpointId isReceiveQ st = .ok (popped, poppedTcb, st')) :
    popped = head :=
  (endpointQueuePopHead_popped hEp hHead hPop).1

theorem endpointQueuePopHead_popped_tcb_eq_lookup
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (ep : Endpoint) (popped head : SeLe4n.ThreadId) (poppedTcb : TCB)
    (hEp : st.objects[endpointId]? = some (.endpoint ep))
    (hHead : ep.headOf isReceiveQ = some head)
    (hPop : endpointQueuePopHead endpointId isReceiveQ st = .ok (popped, poppedTcb, st')) :
    lookupTcb st head = some poppedTcb :=
  (endpointQueuePopHead_popped hEp hHead hPop).2

-- ============================================================================
-- WS-WQ: the frame every endpoint ring operation keeps
-- ============================================================================

/-- WS-WQ: **what an endpoint ring operation writes**: the endpoint at
`endpointId`, which stays an endpoint, and ring links elsewhere.  Every field
outside the object table is `st`'s; with a well-formed table the table stays
well formed and every other key holds what it held or a TCB with only its four
ring links rewritten (`tcbNtfnLinkRewrite`).  The enqueue, the pop and the
removal each keep it (`endpointQueueEnqueue_ringWrite`,
`endpointQueuePopHead_ringWrite`, `endpointQueueRemove_ringWrite`), and every
transport lemma below is read off it. -/
structure EndpointRingWrite (st st' : SystemState) (endpointId : SeLe4n.ObjId) : Prop where
  rest : st' = { st with objects := st'.objects }
  ep : ∃ ep, st.objects[endpointId]? = some (.endpoint ep)
  objects : st.objects.invExt → st'.objects.invExt ∧
    (∃ ep', st'.objects[endpointId]? = some (.endpoint ep')) ∧
    ∀ k, k ≠ endpointId → st'.objects[k]? = st.objects[k]? ∨
      ∃ t t', st.objects[k]? = some (.tcb t) ∧ st'.objects[k]? = some (.tcb t') ∧
        tcbNtfnLinkRewrite t' t
  kind : st.objects.invExt → kindPreservingWrite st st'

namespace EndpointRingWrite

/-- A store of an endpoint over a present endpoint, followed by ring link writes. -/
theorem of_store {st st1 : SystemState} {endpointId : SeLe4n.ObjId} {ep ep' : Endpoint}
    {o : ObjectStore} (hE : st.objects[endpointId]? = some (.endpoint ep))
    (hS : storeObject endpointId (.endpoint ep') st = .ok ((), st1))
    (hL : WaitRing.LinkRewrite st1.objects o) :
    EndpointRingWrite st { st1 with objects := o } endpointId := by
  have hLE : storeLeavesIndexAndTypes st endpointId (KernelObject.endpoint ep').objectType =
      true := by
    unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hE]; rfl
  have hS' := hS
  rw [storeObject_eq_of_leaves hLE] at hS'
  cases hS'
  refine ⟨rfl, ⟨ep, hE⟩, fun hInv => ?_, fun hInv => ?_⟩
  rotate_left
  · have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ _ hInv hS
    exact (storeObject_kindPreservingWrite hInv hS hE rfl (by simp [KernelObject.objectType])).trans
      ((ntfnLinksRewritten.refl hInv1).ofLinkRewrite hL |>.kindPreserving
        (Nat.le_of_eq hL.2.1.symm))
  have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ _ hInv hS
  have hEq1 := storeObject_objects_eq st _ endpointId _ hInv hS
  refine ⟨hL.1 hInv1, ⟨ep', ?_⟩, fun k hk => ?_⟩
  · dsimp only
    rw [hL.non_tcb (fun t h => by rw [hEq1] at h; cases h)]; exact hEq1
  · have hNe1 := storeObject_objects_ne st _ endpointId k _ hk hInv hS
    dsimp only
    rcases hL.2.2 k with e | ⟨t, t', h1, h2, r⟩
    · exact Or.inl (e.trans hNe1)
    · exact Or.inr ⟨t, t', hNe1 ▸ h1, h2, r⟩

theorem scheduler_eq {st st' : SystemState} {e : SeLe4n.ObjId} (w : EndpointRingWrite st st' e) :
    st'.scheduler = st.scheduler := by rw [w.rest]
theorem machine_eq {st st' : SystemState} {e : SeLe4n.ObjId} (w : EndpointRingWrite st st' e) :
    st'.machine = st.machine := by rw [w.rest]
theorem cdt_eq {st st' : SystemState} {e : SeLe4n.ObjId} (w : EndpointRingWrite st st' e) :
    st'.cdt = st.cdt := by rw [w.rest]
theorem lifecycle_eq {st st' : SystemState} {e : SeLe4n.ObjId} (w : EndpointRingWrite st st' e) :
    st'.lifecycle = st.lifecycle := by rw [w.rest]

/-- Every key other than the endpoint that holds no TCB keeps its object. -/
theorem non_tcb {st st' : SystemState} {e : SeLe4n.ObjId} (w : EndpointRingWrite st st' e)
    (hInv : st.objects.invExt) {k : SeLe4n.ObjId} (hk : k ≠ e)
    (hT : ∀ t, st.objects[k]? ≠ some (.tcb t)) : st'.objects[k]? = st.objects[k]? := by
  rcases (w.objects hInv).2.2 k hk with h | ⟨t, _, h1, _, _⟩
  · exact h
  · exact absurd h1 (hT t)

/-- An object at `k` after the write that is no TCB was there before, unless it
is the endpoint. -/
theorem non_tcb_backward {st st' : SystemState} {e : SeLe4n.ObjId} (w : EndpointRingWrite st st' e)
    (hInv : st.objects.invExt) {k : SeLe4n.ObjId} (hk : k ≠ e) {o : KernelObject}
    (hO : st'.objects[k]? = some o) (hT : ∀ t, o ≠ .tcb t) : st.objects[k]? = some o := by
  rcases (w.objects hInv).2.2 k hk with h | ⟨t, t', _, h2, _⟩
  · rw [← h]; exact hO
  · rw [h2] at hO; cases hO; exact absurd rfl (hT t')

theorem endpoint_forward {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hInv : st.objects.invExt) {k : SeLe4n.ObjId}
    {ep : Endpoint} (h : st.objects[k]? = some (.endpoint ep)) :
    ∃ ep', st'.objects[k]? = some (.endpoint ep') := by
  by_cases hk : k = e
  · subst hk; exact (w.objects hInv).2.1
  · exact ⟨ep, (w.non_tcb hInv hk fun t h' => by rw [h] at h'; cases h').trans h⟩

theorem notification_backward {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hInv : st.objects.invExt) {k : SeLe4n.ObjId}
    {n : Notification} (h : st'.objects[k]? = some (.notification n)) :
    st.objects[k]? = some (.notification n) := by
  by_cases hk : k = e
  · subst hk
    obtain ⟨ep', h'⟩ := (w.objects hInv).2.1
    rw [h'] at h; cases h
  · exact w.non_tcb_backward hInv hk h fun _ h => by cases h

theorem reply_forward {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hInv : st.objects.invExt) {k : SeLe4n.ObjId}
    {r : SeLe4n.Kernel.Reply} (h : st.objects[k]? = some (.reply r)) :
    st'.objects[k]? = some (.reply r) := by
  by_cases hk : k = e
  · subst hk; obtain ⟨ep, hE⟩ := w.ep; rw [hE] at h; cases h
  · exact (w.non_tcb hInv hk fun t h' => by rw [h] at h'; cases h').trans h

theorem tcb_forward {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hInv : st.objects.invExt) {k : SeLe4n.ObjId}
    {tcb : TCB} (h : st.objects[k]? = some (.tcb tcb)) :
    ∃ tcb', st'.objects[k]? = some (.tcb tcb') := by
  by_cases hk : k = e
  · subst hk; obtain ⟨ep, hE⟩ := w.ep; rw [hE] at h; cases h
  · rcases (w.objects hInv).2.2 k hk with h' | ⟨t, t', _, h2, _⟩
    · exact ⟨tcb, h'.trans h⟩
    · exact ⟨t', h2⟩

/-- A field the ring writes leave alone reads after the write as before. -/
theorem tcb_field_backward {α : Type} {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hInv : st.objects.invExt) (f : TCB → α)
    (hf : ∀ t t', tcbNtfnLinkRewrite t' t → f t = f t') {k : SeLe4n.ObjId} {tcb' : TCB}
    (h : st'.objects[k]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[k]? = some (.tcb tcb) ∧ f tcb = f tcb' := by
  by_cases hk : k = e
  · subst hk; obtain ⟨ep', hE⟩ := (w.objects hInv).2.1; rw [hE] at h; cases h
  · rcases (w.objects hInv).2.2 k hk with h' | ⟨t, t', h1, h2, r⟩
    · exact ⟨tcb', h'.symm.trans h, rfl⟩
    · rw [h2] at h; cases h; exact ⟨t, h1, hf t _ r⟩

/-- A field the ring writes leave alone reads before the write as after. -/
theorem tcb_field_forward {α : Type} {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hInv : st.objects.invExt) (f : TCB → α)
    (hf : ∀ t t', tcbNtfnLinkRewrite t' t → f t = f t') {k : SeLe4n.ObjId} {tcb : TCB}
    (h : st.objects[k]? = some (.tcb tcb)) :
    ∃ tcb', st'.objects[k]? = some (.tcb tcb') ∧ f tcb = f tcb' := by
  by_cases hk : k = e
  · subst hk; obtain ⟨ep, hE⟩ := w.ep; rw [hE] at h; cases h
  · rcases (w.objects hInv).2.2 k hk with h' | ⟨t, t', h1, h2, r⟩
    · exact ⟨tcb, h'.trans h, rfl⟩
    · rw [h1] at h; cases h; exact ⟨t', h2, hf _ t' r⟩

/-- An object that is neither a TCB nor an endpoint reads the same after the
write as before. -/
theorem other_eq {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hInv : st.objects.invExt) {k : SeLe4n.ObjId}
    {o : KernelObject} (hT : ∀ t, o ≠ .tcb t) (hE : ∀ ep, o ≠ .endpoint ep) :
    st'.objects[k]? = some o ↔ st.objects[k]? = some o := by
  by_cases hk : k = e
  · subst hk
    obtain ⟨ep, hEp⟩ := w.ep
    obtain ⟨ep', hEp'⟩ := (w.objects hInv).2.1
    rw [hEp, hEp']
    exact ⟨fun h => absurd (Option.some.inj h).symm (hE ep'),
      fun h => absurd (Option.some.inj h).symm (hE ep)⟩
  · constructor
    · intro h; exact w.non_tcb_backward hInv hk h hT
    · intro h; exact (w.non_tcb hInv hk fun t h' => by rw [h] at h'; exact hT t (Option.some.inj h')).trans h

/-- Every thread field the ring links do not carry reads the same through
`getTcb?` after the write. -/
theorem getTcb_map {α : Type} {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hInv : st.objects.invExt) (f : TCB → α)
    (hf : ∀ t t', tcbNtfnLinkRewrite t' t → f t = f t') (x : SeLe4n.ThreadId) :
    (st'.getTcb? x).map f = (st.getTcb? x).map f := by
  refine SystemState.map_tcbField_eq_of_refines f (fun t0 hT0 => ?_) (fun t' hT' => ?_)
  · obtain ⟨t', h', e'⟩ := w.tcb_field_forward hInv f hf
      ((SystemState.getTcb?_eq_some_iff st x t0).mp hT0)
    exact ⟨t', (SystemState.getTcb?_eq_some_iff _ x t').mpr h', e'.symm⟩
  · obtain ⟨t0, h0, -⟩ := w.tcb_field_backward hInv f hf
      ((SystemState.getTcb?_eq_some_iff _ x t').mp hT')
    exact ⟨t0, (SystemState.getTcb?_eq_some_iff st x t0).mpr h0⟩

/-- A ring write touches no scheduling context. -/
theorem getSchedContext?_eq {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hInv : st.objects.invExt) (scId : SeLe4n.SchedContextId) :
    st'.getSchedContext? scId = st.getSchedContext? scId :=
  SystemState.getSchedContext?_eq_of_kind_iff fun _ =>
    w.other_eq hInv (fun _ h => by cases h) (fun _ h => by cases h)

end EndpointRingWrite

/-- WS-WQ: a link rewrite of the thread records keeps every field but the four
ring links. -/
theorem tcbNtfnLinkRewrite_field {α : Type} (f : TCB → α)
    (hf : ∀ (t : TCB) (a b c d : UInt32),
      f { t with waitPrevWord := a, waitNextWord := b, runLeadPrevWord := c, runLeadNextWord := d } =
        f t) :
    ∀ t t', tcbNtfnLinkRewrite t' t → f t = f t' := by
  rintro t t' ⟨a, b, c, d, rfl⟩; exact (hf t a b c d).symm

-- ============================================================================
-- The three operations keep it
-- ============================================================================

/-- WS-WQ: a successful enqueue is an endpoint ring write. -/
theorem endpointQueueEnqueue_ringWrite {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {tid : SeLe4n.ThreadId} {st st' : SystemState}
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    EndpointRingWrite st st' endpointId := by
  unfold endpointQueueEnqueue at hStep
  cases hO : st.getObject? endpointId with
  | none => rw [hO] at hStep; cases hStep
  | some o =>
    rw [hO] at hStep
    cases o with
    | endpoint ep =>
      simp only [] at hStep
      cases hL : lookupTcb st tid with
      | none => rw [hL] at hStep; cases hStep
      | some tcb =>
        rw [hL] at hStep
        simp only [] at hStep
        split at hStep
        · cases hStep
        split at hStep
        · cases hStep
        split at hStep
        · cases hStep
        cases hS : storeObject endpointId _ st with
        | error e => rw [hS] at hStep; cases hStep
        | ok p =>
          obtain ⟨⟨⟩, st1⟩ := p
          rw [hS] at hStep
          cases hStep
          exact EndpointRingWrite.of_store hO hS (WaitRing.LinkRewrite.insertLinks _ _ _ _)
    | _ => cases hStep

/-- WS-WQ: a successful pop is an endpoint ring write. -/
theorem endpointQueuePopHead_ringWrite {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {st st' : SystemState} {tid : SeLe4n.ThreadId} {headTcb : TCB}
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, headTcb, st')) :
    EndpointRingWrite st st' endpointId := by
  unfold endpointQueuePopHead at hStep
  cases hO : st.getObject? endpointId with
  | none => rw [hO] at hStep; cases hStep
  | some o =>
    rw [hO] at hStep
    cases o with
    | endpoint ep =>
      simp only [] at hStep
      cases hH : ep.headOf isReceiveQ with
      | none => rw [hH] at hStep; cases hStep
      | some h =>
        rw [hH] at hStep; simp only [] at hStep
        cases hL : lookupTcb st h with
        | none => rw [hL] at hStep; cases hStep
        | some t =>
          rw [hL] at hStep; simp only [] at hStep
          cases hS : storeObject endpointId _ st with
          | error e => rw [hS] at hStep; cases hStep
          | ok p =>
            obtain ⟨⟨⟩, st1⟩ := p
            rw [hS] at hStep
            cases hStep
            exact EndpointRingWrite.of_store hO hS (WaitRing.LinkRewrite.removeLinks _ _ _)
    | _ => cases hStep

/-- WS-WQ: a successful removal is an endpoint ring write. -/
theorem endpointQueueRemove_ringWrite {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {tid : SeLe4n.ThreadId} {st st' : SystemState}
    (hStep : endpointQueueRemove endpointId isReceiveQ tid st = .ok st') :
    EndpointRingWrite st st' endpointId := by
  unfold endpointQueueRemove at hStep
  cases hO : st.getObject? endpointId with
  | none => rw [hO] at hStep; cases hStep
  | some o =>
    rw [hO] at hStep
    cases o with
    | endpoint ep =>
      simp only [] at hStep
      cases hL : lookupTcb st tid with
      | none => rw [hL] at hStep; cases hStep
      | some tcb =>
        rw [hL] at hStep
        simp only [] at hStep
        split at hStep
        · cases hStep
        cases hS : storeObject endpointId _ st with
        | error e => rw [hS] at hStep; cases hStep
        | ok p =>
          obtain ⟨⟨⟩, st1⟩ := p
          rw [hS] at hStep
          cases hStep
          exact EndpointRingWrite.of_store hO hS (WaitRing.LinkRewrite.removeLinks _ _ _)
    | _ => cases hStep

theorem endpointQueueRemoveStep_ringWrite {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {tid : SeLe4n.ThreadId} {st st' : SystemState}
    (hStep : endpointQueueRemoveStep endpointId isReceiveQ tid st = .ok ((), st')) :
    EndpointRingWrite st st' endpointId := by
  unfold endpointQueueRemoveStep at hStep
  cases h : endpointQueueRemove endpointId isReceiveQ tid st with
  | error e => rw [h] at hStep; cases hStep
  | ok s => rw [h] at hStep; cases hStep; exact endpointQueueRemove_ringWrite h

/-- WS-WQ: the removal keeps the object table well formed. -/
theorem endpointQueueRemove_preserves_objects_invExt
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemove endpointId isReceiveQ tid st = .ok st') :
    st'.objects.invExt := ((endpointQueueRemove_ringWrite hStep).objects hObjInv).1

theorem endpointQueueRemove_scheduler_eq
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState)
    (hStep : endpointQueueRemove endpointId isReceiveQ tid st = .ok st') :
    st'.scheduler = st.scheduler := (endpointQueueRemove_ringWrite hStep).scheduler_eq

theorem endpointQueueRemove_machine
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState)
    (hStep : endpointQueueRemove endpointId isReceiveQ tid st = .ok st') :
    st'.machine = st.machine := (endpointQueueRemove_ringWrite hStep).machine_eq

/-- WS-WQ: the removal of a thread that waits on the side named succeeds: the
side has a first waiter and the thread holds a ring link. -/
theorem endpointQueueRemove_succeeds
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st : SystemState) (ep : Endpoint) (tcb : TCB)
    (hEp : st.objects[endpointId]? = some (.endpoint ep))
    (hLk : lookupTcb st tid = some tcb)
    (hH : ep.headCodeOf isReceiveQ ≠ 0) (hN : tcb.waitNextCode ≠ 0) :
    ∃ st', endpointQueueRemove endpointId isReceiveQ tid st = .ok st' := by
  have hLE : ∀ e : Endpoint, storeLeavesIndexAndTypes st endpointId
      (KernelObject.endpoint e).objectType = true := fun _ => by
    unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hEp]; rfl
  have hC : ¬ (ep.headCodeOf isReceiveQ = 0 ∨ tcb.waitNextCode = 0) := by
    rintro (h | h)
    · exact hH h
    · exact hN h
  unfold endpointQueueRemove
  simp only [SystemState.getObject?, hEp, hLk, hC, ↓reduceIte]
  rw [storeObject_eq_of_leaves (hLE _)]
  exact ⟨_, rfl⟩

namespace EndpointRingWrite

theorem objects_present_backward {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hInv : st.objects.invExt) {k : SeLe4n.ObjId}
    (h : st'.objects[k]? ≠ none) : st.objects[k]? ≠ none := by
  by_cases hk : k = e
  · subst hk; obtain ⟨ep, hE⟩ := w.ep; rw [hE]; simp
  · rcases (w.objects hInv).2.2 k hk with h' | ⟨t, _, h1, _, _⟩
    · rwa [← h']
    · rw [h1]; simp

theorem objectIndexSetComplete {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hInv : st.objects.invExt)
    (hC : SeLe4n.Model.objectIndexSetComplete st) : SeLe4n.Model.objectIndexSetComplete st' := by
  intro oid hSome
  rw [w.rest]
  exact hC oid (w.objects_present_backward hInv hSome)

theorem tableReferenceFrame {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hInv : st.objects.invExt) :
    SystemState.TableReferenceFrame st st' :=
  .of_map_tableBackLinks (w.kind hInv).tableBackLinks

end EndpointRingWrite

theorem endpointQueuePopHead_preserves_objects_invExt
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (headTcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, headTcb, st')) :
    st'.objects.invExt := ((endpointQueuePopHead_ringWrite hStep).objects hObjInv).1

theorem endpointQueueEnqueue_preserves_objects_invExt
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    st'.objects.invExt := ((endpointQueueEnqueue_ringWrite hStep).objects hObjInv).1

theorem endpointQueuePopHead_kindPreservingWrite
    {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {st st' : SystemState} {tid : SeLe4n.ThreadId} {headTcb : TCB}
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, headTcb, st')) :
    kindPreservingWrite st st' := (endpointQueuePopHead_ringWrite hStep).kind hObjInv

theorem endpointQueueEnqueue_kindPreservingWrite
    {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {tid : SeLe4n.ThreadId} {st st' : SystemState}
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    kindPreservingWrite st st' := (endpointQueueEnqueue_ringWrite hStep).kind hObjInv

theorem endpointQueuePopHead_cdt_eq
    {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {st st' : SystemState} {tid : SeLe4n.ThreadId} {headTcb : TCB}
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, headTcb, st')) :
    st'.cdt = st.cdt := (endpointQueuePopHead_ringWrite hStep).cdt_eq

theorem endpointQueueEnqueue_cdt_eq
    {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {tid : SeLe4n.ThreadId} {st st' : SystemState}
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    st'.cdt = st.cdt := (endpointQueueEnqueue_ringWrite hStep).cdt_eq

/-- A field the removal's ring writes leave alone reads after it as before. -/
theorem endpointQueueRemove_getTcb_upToField {α : Type} (f : TCB → α)
    (hLinkFree : ∀ (t : TCB) (a b c d : UInt32),
      f { t with waitPrevWord := a, waitNextWord := b, runLeadPrevWord := c, runLeadNextWord := d } =
        f t)
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState) (hInv : st.objects.invExt)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st')
    (a : SeLe4n.ObjId) (ot : TCB) (ha : st.objects[a]? = some (.tcb ot)) :
    ∃ ot', st'.objects[a]? = some (.tcb ot') ∧ f ot = f ot' := by
  have w := endpointQueueRemove_ringWrite h
  by_cases hk : a = endpointId
  · subst hk; obtain ⟨ep, hE⟩ := w.ep; rw [hE] at ha; cases ha
  · rcases (w.objects hInv).2.2 a hk with h' | ⟨t, t', h1, h2, np, nn, lp, ln, rfl⟩
    · exact ⟨ot, h'.trans ha, rfl⟩
    · rw [ha] at h1; cases h1; exact ⟨_, h2, (hLinkFree ot np nn lp ln).symm⟩

theorem endpointQueueRemove_getTcb_backward_upToField {α : Type} (f : TCB → α)
    (hLinkFree : ∀ (t : TCB) (a b c d : UInt32),
      f { t with waitPrevWord := a, waitNextWord := b, runLeadPrevWord := c, runLeadNextWord := d } =
        f t)
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState) (hInv : st.objects.invExt)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st')
    (a : SeLe4n.ObjId) (ot' : TCB) (ha : st'.objects[a]? = some (.tcb ot')) :
    ∃ ot, st.objects[a]? = some (.tcb ot) ∧ f ot = f ot' :=
  (endpointQueueRemove_ringWrite h).tcb_field_backward hInv f
    (fun t t' ⟨a, b, c, d, e⟩ => by subst e; exact (hLinkFree t a b c d).symm) ha

theorem endpointQueueRemove_getTcb_upToReg
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState) (hInv : st.objects.invExt)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st')
    (a : SeLe4n.ObjId) (ot : TCB) (ha : st.objects[a]? = some (.tcb ot)) :
    ∃ ot', st'.objects[a]? = some (.tcb ot') ∧
      ot.registerContext = ot'.registerContext :=
  endpointQueueRemove_getTcb_upToField TCB.registerContext (fun _ _ _ _ _ => rfl)
    endpointId isReceiveQ tid st st' hInv h a ot ha

theorem endpointQueueRemove_getTcb_upToPlacement
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState) (hInv : st.objects.invExt)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st')
    (a : SeLe4n.ObjId) (ot : TCB) (ha : st.objects[a]? = some (.tcb ot)) :
    ∃ ot', st'.objects[a]? = some (.tcb ot') ∧ ot.placement = ot'.placement :=
  endpointQueueRemove_getTcb_upToField TCB.placement (fun _ _ _ _ _ => rfl)
    endpointId isReceiveQ tid st st' hInv h a ot ha

/-- An object of a kind the removal never writes (no TCB, no endpoint) is kept,
backwards. -/
theorem endpointQueueRemove_unwritten_kind_backward
    (P : KernelObject → Prop)
    (hTcb : ∀ t, ¬ P (.tcb t)) (hEp : ∀ e, ¬ P (.endpoint e))
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState) (hInv : st.objects.invExt)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st')
    (oid : SeLe4n.ObjId) (o : KernelObject) (hP : P o)
    (hPost : st'.objects[oid]? = some o) :
    st.objects[oid]? = some o := by
  have w := endpointQueueRemove_ringWrite h
  by_cases hk : oid = endpointId
  · subst hk; obtain ⟨ep', hE⟩ := (w.objects hInv).2.1; rw [hE] at hPost; cases hPost
    exact absurd hP (hEp ep')
  · exact w.non_tcb_backward hInv hk hPost fun t e => hTcb t (e ▸ hP)

/-- ...and forwards. -/
theorem endpointQueueRemove_unwritten_kind_forward
    (P : KernelObject → Prop)
    (hTcb : ∀ t, ¬ P (.tcb t)) (hEp : ∀ e, ¬ P (.endpoint e))
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState) (hInv : st.objects.invExt)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st')
    (oid : SeLe4n.ObjId) (o : KernelObject) (hP : P o)
    (hPre : st.objects[oid]? = some o) :
    st'.objects[oid]? = some o := by
  have w := endpointQueueRemove_ringWrite h
  by_cases hk : oid = endpointId
  · subst hk; obtain ⟨ep, hE⟩ := w.ep; rw [hE] at hPre; cases hPre; exact absurd hP (hEp ep)
  · exact (w.non_tcb hInv hk fun t e => by rw [hPre] at e; cases e; exact hTcb t hP).trans hPre

theorem endpointQueueRemove_notification_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState) (hInv : st.objects.invExt)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st')
    (oid : SeLe4n.ObjId) (ntfn : Notification)
    (hPost : st'.objects[oid]? = some (.notification ntfn)) :
    st.objects[oid]? = some (.notification ntfn) :=
  (endpointQueueRemove_ringWrite h).notification_backward hInv hPost

theorem endpointQueueRemove_schedContext_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState) (hInv : st.objects.invExt)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st')
    (oid : SeLe4n.ObjId) (sc : SchedContext)
    (hPost : st'.objects[oid]? = some (.schedContext sc)) :
    st.objects[oid]? = some (.schedContext sc) :=
  endpointQueueRemove_unwritten_kind_backward (fun o => ∃ c, o = .schedContext c)
    (fun _ hc => by obtain ⟨_, hc⟩ := hc; cases hc)
    (fun _ hc => by obtain ⟨_, hc⟩ := hc; cases hc)
    endpointId isReceiveQ tid st st' hInv h oid _ ⟨sc, rfl⟩ hPost

theorem endpointQueueRemove_schedContext_forward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState) (hInv : st.objects.invExt)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st')
    (oid : SeLe4n.ObjId) (sc : SchedContext)
    (hPre : st.objects[oid]? = some (.schedContext sc)) :
    st'.objects[oid]? = some (.schedContext sc) :=
  endpointQueueRemove_unwritten_kind_forward (fun o => ∃ c, o = .schedContext c)
    (fun _ hc => by obtain ⟨_, hc⟩ := hc; cases hc)
    (fun _ hc => by obtain ⟨_, hc⟩ := hc; cases hc)
    endpointId isReceiveQ tid st st' hInv h oid _ ⟨sc, rfl⟩ hPre

theorem endpointQueueRemove_objects_present_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState) (hInv : st.objects.invExt)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st')
    (oid : SeLe4n.ObjId) (hPost : st'.objects[oid]? ≠ none) :
    st.objects[oid]? ≠ none :=
  (endpointQueueRemove_ringWrite h).objects_present_backward hInv hPost

theorem endpointQueueRemove_preserves_objectIndexSetComplete
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState) (hInv : st.objects.invExt)
    (hComplete : SeLe4n.Model.objectIndexSetComplete st)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st') :
    SeLe4n.Model.objectIndexSetComplete st' :=
  (endpointQueueRemove_ringWrite h).objectIndexSetComplete hInv hComplete

theorem endpointQueueRemove_tableBackLinks
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState) (hInv : st.objects.invExt)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st') (oid : SeLe4n.ObjId) :
    (st'.objects[oid]?).map KernelObject.tableBackLinks =
      (st.objects[oid]?).map KernelObject.tableBackLinks :=
  ((endpointQueueRemove_ringWrite h).kind hInv).tableBackLinks oid

theorem endpointQueueRemove_tableReferenceFrame
    {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool} {tid : SeLe4n.ThreadId}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st') :
    SystemState.TableReferenceFrame st st' :=
  (endpointQueueRemove_ringWrite h).tableReferenceFrame hInv

theorem endpointQueueRemove_releaseStateAgree
    {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool} {tid : SeLe4n.ThreadId}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st') :
    SystemState.releaseStateAgree st' st :=
  .of_schedContexts
    (endpointQueueRemove_schedContext_forward endpointId isReceiveQ tid st st' hInv h)
    (endpointQueueRemove_schedContext_backward endpointId isReceiveQ tid st st' hInv h)
    (by rw [endpointQueueRemove_scheduler_eq endpointId isReceiveQ tid st st' h])

theorem endpointQueueRemove_objectIndexSet_eq
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st') :
    st'.objectIndexSet = st.objectIndexSet := by
  rw [(endpointQueueRemove_ringWrite h).rest]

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

end SeLe4n.Kernel
