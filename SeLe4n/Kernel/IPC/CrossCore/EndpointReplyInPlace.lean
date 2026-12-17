/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallInPlace
import SeLe4n.Kernel.IPC.CrossCore.Fault
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyDispatchInvariant
import SeLe4n.Kernel.Scheduler.TcbWriteCommute

/-!
# The reply, written in place

WS-ZA ZA4.7: a reply to a caller blocked on it writes the caller (ready, holding
the message, its reply object released), the reply object (consumed), the
caller's run queue and the server's reply-waiter queue, then reverts the
server's priority boost.  The specification (`endpointReplyOnCore` inside
`endpointReplyCrossCoreDispatch` inside `replyTransferOnCoreChecked`) reaches
each write through a step that may refuse, so its compiled form keeps the
pre-state alive for the refusal and copies every table it writes.  Here every
refusal is ruled out before the first write (`replyWakesInPlace`), the writes
run on a state nothing else holds (`performReplyRendezvous`), and the result is
proven equal to the specification (`replyTransferChecked_inPlace`).  The
argument is the call rendezvous's (`EndpointCallInPlace`): each write rewrites
a key where it stands or maps one slot's value, so no key moves.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood

/-- Leaving a reply-waiter queue maps four slots' values, so it moves no key. -/
theorem unlinkReplyWaiter_keepsFinds (st : SystemState) (w s : SeLe4n.ThreadId) :
    (st.unlinkReplyWaiter w s).objectsKeepFinds st := by
  unfold SystemState.unlinkReplyWaiter; simp only [SeLe4n.Model.SystemState.updateTcbAtLink_eq_code]
  exact (SystemState.mapTcbInPlace_keepsFinds _ _ _).trans
    ((SystemState.mapTcbInPlace_keepsFinds _ _ _).trans
    ((SystemState.updateTcbAtCode_keepsFinds _ _ _).trans
    (SystemState.updateTcbAtCode_keepsFinds _ _ _)))

/-- The reply object a delivered reply consumes. -/
@[inline] def replyConsumedObject : KernelObject → KernelObject
  | .reply r => .reply r.consumed
  | o => o

/-- **The reply writes only its slots**: the answered caller and its reply
object each rewritten where they stand, each store changing only `objects`, the
caller an unreserved thread, its reply object heading no stack and below no
frame.  Whether the caller carries a fault is the arm's question, not the
slots': an ordinary reply asks that it does not (`replyTransferChecked_inPlace`),
a fault reply that it does (`faultReplyTransferChecked_inPlace`), and a
reply-receive, whose reply leg is the ordinary reply's either way, does not
ask. -/
@[inline] def replyWakesInPlace (st : SystemState) (c : SeLe4n.ThreadId) (_ct : TCB)
    (rid : SeLe4n.ReplyId) : Bool :=
  !c.isReserved &&
  storeLeavesIndexAndTypes st c.toObjId .tcb &&
  st.objects.findsKey c.toObjId &&
  storeLeavesIndexAndTypes st rid.toObjId .reply &&
  st.objects.findsKey rid.toObjId &&
  (match st.getReply? rid with
   | some rp => rp.next.isNone && rp.prev.isNone
   | none => false)

/-- A Reply store at a key holding a Reply rewrites it in its slot: the
store check passes on any Reply (`storeLeavesIndexAndTypes`). -/
theorem storeReplyWith_eq_modify {st : SystemState} {id : SeLe4n.ObjId} {r : Reply}
    (f : Reply → Reply) (h : st.objects[id]? = some (.reply r)) :
    st.storeReplyWith id f = st.modifyObject id (SystemState.mapReplyObject f) := by
  have hL : storeLeavesIndexAndTypes st id .reply = true := by
    unfold storeLeavesIndexAndTypes storeKeepsKind; rw [h]; rfl
  unfold SystemState.storeReplyWith
  rw [h]; dsimp only; rw [if_pos hL]

/-- A Reply store at a key holding no Reply writes nothing. -/
theorem storeReplyWith_of_not_reply {st : SystemState} {id : SeLe4n.ObjId}
    (f : Reply → Reply) (h : ∀ r, st.objects[id]? ≠ some (.reply r)) :
    st.storeReplyWith id f = st := by
  unfold SystemState.storeReplyWith
  split
  · next r hr => exact absurd hr (h r)
  · rfl

/-- A Reply store commutes with a TCB rewrite in its slot. -/
theorem storeReplyWith_mapTcbInPlace (r : SeLe4n.ThreadId) (g : TCB → TCB)
    (st : SystemState) (id : SeLe4n.ObjId) (f : Reply → Reply) :
    (st.mapTcbInPlace r g).storeReplyWith id f =
      (st.storeReplyWith id f).mapTcbInPlace r g := by
  have hO : (st.mapTcbInPlace r g).objects[id]? =
      (st.objects[id]?).map (fun o => if r.toObjId == id then KernelObject.mapTcb g o else o) := by
    rw [SystemState.objects_mapTcbInPlace]; split <;> cases st.objects[id]? <;> simp_all
  cases hS : st.objects[id]? with
  | none =>
    have h1 : ∀ x, st.objects[id]? ≠ some (.reply x) := by intro x; rw [hS]; simp
    have h2 : ∀ x, (st.mapTcbInPlace r g).objects[id]? ≠ some (.reply x) := by
      intro x; rw [hO, hS]; simp
    rw [storeReplyWith_of_not_reply f h1, storeReplyWith_of_not_reply f h2]
  | some o =>
    cases o with
    | reply x =>
      have h2 : (st.mapTcbInPlace r g).objects[id]? = some (.reply x) := by
        rw [hO, hS]; simp only [Option.map_some]; split <;> rfl
      rw [storeReplyWith_eq_modify f hS, storeReplyWith_eq_modify f h2,
        SystemState.modifyObject_eq_mapValueAt (st.mapTcbInPlace r g),
        SystemState.modifyObject_eq_mapValueAt st]
      exact SystemState.mapTcbInPlace_swap_objects st r g _ _ (fun _ o => by cases o <;> rfl)
    | _ =>
      all_goals
        have h1 : ∀ x, st.objects[id]? ≠ some (.reply x) := by intro x; rw [hS]; simp
        have h2 : ∀ x, (st.mapTcbInPlace r g).objects[id]? ≠ some (.reply x) := by
          intro x; rw [hO, hS]; simp only [Option.map_some]; split <;> simp [KernelObject.mapTcb]
        rw [storeReplyWith_of_not_reply f h1, storeReplyWith_of_not_reply f h2]

/-- **The frame cut commutes with a TCB rewrite in its slot**: it reads and
writes Replies alone. -/
theorem cutReplyFrameOutOrSelfInPlace_mapTcbInPlace (r : SeLe4n.ThreadId) (g : TCB → TCB)
    (st : SystemState) (rid : SeLe4n.ReplyId) :
    cutReplyFrameOutOrSelfInPlace (st.mapTcbInPlace r g) rid =
      (cutReplyFrameOutOrSelfInPlace st rid).mapTcbInPlace r g := by
  unfold cutReplyFrameOutOrSelfInPlace cutReplyFrameStoresInPlace severReplyFrameBelowStoresInPlace
    cutFrameBelow?
  simp only [SystemState.getReply?_mapTcbInPlace]
  split
  · rfl
  · split
    · split
      · rfl
      · split
        · rfl
        · split <;> simp only [storeReplyWith_mapTcbInPlace]
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · simp only [storeReplyWith_mapTcbInPlace]

/-- The reply leg's writes to the answered caller and its reply object, each in
its slot: the caller handed the message and woken on its home core, its reply
object consumed and released.  A caller recording a server then leaves that
server's reply waiters (`storeReplyRendezvous`); one recording none has no
queue to leave. -/
@[inline] def storeReplyLeg (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (msg : IpcMessage) : SystemState :=
  let s1 := st.updateTcb c (callReceiverTcb msg)
  let s2 := enqueueRunnableOnCore s1 (determineTargetCore s1 c) c
  ((cutReplyFrameOutOrSelfInPlace s2 rid).modifyObject rid.toObjId replyConsumedObject).updateTcb c
    (fun t => { t with replyObjectCode := 0 })

/-- **A reply object the frame cut leaves where it is**: linked to nothing,
or heading a stack.  The shape every in-place reply arm's gate admitted
before the leg wrote the cut itself (`cutReplyFrameOutOrSelfInPlace_of_uncut`). -/
def replyFrameUncut (st : SystemState) (rid : SeLe4n.ReplyId) : Prop :=
  ∀ r, st.getReply? rid = some r →
    (r.next = none ∧ r.prev = none) ∨ ∃ s, r.next = some (.head s)

/-- A reply object heading a stack is left where it is. -/
theorem replyFrameUncut_of_head {st : SystemState} {rid : SeLe4n.ReplyId} {rp : Reply}
    {s : SeLe4n.SchedContextId} (hR : st.objects[rid.toObjId]? = some (.reply rp))
    (hN : rp.next = some (.head s)) : replyFrameUncut st rid := fun r hr => by
  rw [(SystemState.getReply?_eq_some_iff _ _ _).mp hr] at hR
  cases hR; exact Or.inr ⟨s, hN⟩

/-- A reply object linked to nothing is left where it is. -/
theorem replyFrameUncut_of_unlinked {st : SystemState} {rid : SeLe4n.ReplyId} {rp : Reply}
    (hR : st.objects[rid.toObjId]? = some (.reply rp))
    (hN : rp.next = none) (hP : rp.prev = none) : replyFrameUncut st rid := fun r hr => by
  rw [(SystemState.getReply?_eq_some_iff _ _ _).mp hr] at hR
  cases hR; exact Or.inl ⟨hN, hP⟩

/-- The in-place reply's gate admits only a reply object the cut leaves where
it is. -/
theorem replyFrameUncut_of_wakes {st : SystemState} {c : SeLe4n.ThreadId} {ct : TCB}
    {rid : SeLe4n.ReplyId} (hG : replyWakesInPlace st c ct rid = true) :
    replyFrameUncut st rid := fun r hr => by
  simp only [replyWakesInPlace, Bool.and_eq_true] at hG
  have h := hG.2
  rw [hr, Bool.and_eq_true] at h
  exact Or.inl ⟨Option.isNone_iff_eq_none.mp h.1, Option.isNone_iff_eq_none.mp h.2⟩

/-- The frame cut writes nothing on a reply object it leaves where it is. -/
theorem cutReplyFrameOutOrSelfInPlace_of_uncut {st : SystemState} {rid : SeLe4n.ReplyId}
    (h : replyFrameUncut st rid) : cutReplyFrameOutOrSelfInPlace st rid = st := by
  unfold cutReplyFrameOutOrSelfInPlace
  cases hR : st.getReply? rid with
  | none => rfl
  | some r =>
    rcases h r hR with ⟨hN, hP⟩ | ⟨s, hN⟩
    · simp only [hN, hP]
    · simp only [hN]

/-- The shape reads the reply object alone. -/
theorem replyFrameUncut_congr {st s1 : SystemState} {rid : SeLe4n.ReplyId}
    (hE : s1.getReply? rid = st.getReply? rid) (h : replyFrameUncut st rid) :
    replyFrameUncut s1 rid := fun r hr => h r (hE ▸ hr)

/-- The caller's wake writes no Reply. -/
theorem replyLegWake_getReply? (st : SystemState) (c : SeLe4n.ThreadId) (ct : TCB)
    (g : TCB → TCB) (hT : st.getTcb? c = some ct) (hFC : st.objects.findsKey c.toObjId = true)
    (hReady : (g ct).ipcState = .ready) (q : SeLe4n.ReplyId) :
    (enqueueRunnableOnCore (st.updateTcb c g) (determineTargetCore (st.updateTcb c g) c) c).getReply? q =
      st.getReply? q := by
  have hT1 := updateTcb_getTcb?_self_of_findsKey g hT hFC
  have hF1 : (st.updateTcb c g).objects.findsKey c.toObjId = true := by
    rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _]
    exact (SystemState.mapTcbInPlace_keepsFinds _ _ _ _).trans hFC
  have hA2 := enqueueRunnableOnCore_agree_of_findsKey _
    (determineTargetCore (st.updateTcb c g) c) c (g ct) hT1 hReady hF1
  have h1 : (st.updateTcb c g).getReply? q = st.getReply? q := by
    rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _, SystemState.getReply?_mapTcbInPlace]
  rw [← h1]
  cases hq : (st.updateTcb c g).getReply? q with
  | some r =>
    exact (SystemState.getReply?_eq_some_iff _ _ _).mpr
      (hA2.get_reply_iff.mpr ((SystemState.getReply?_eq_some_iff _ _ _).mp hq))
  | none =>
    cases h2 : (enqueueRunnableOnCore (st.updateTcb c g) (determineTargetCore (st.updateTcb c g) c) c).getReply? q with
    | none => rfl
    | some r =>
      have := hA2.get_reply_iff.mp ((SystemState.getReply?_eq_some_iff _ _ _).mp h2)
      rw [(SystemState.getReply?_eq_some_iff _ _ _).mpr this] at hq; cases hq

/-- **The leg's cut is the identity on an uncut reply object**: the wake
before it writes no Reply. -/
theorem replyLegCut_id (st : SystemState) (c : SeLe4n.ThreadId) (ct : TCB)
    (g : TCB → TCB) (rid : SeLe4n.ReplyId) (hT : st.getTcb? c = some ct)
    (hFC : st.objects.findsKey c.toObjId = true)
    (hReady : (g ct).ipcState = .ready) (hU : replyFrameUncut st rid) :
    cutReplyFrameOutOrSelfInPlace
      (enqueueRunnableOnCore (st.updateTcb c g) (determineTargetCore (st.updateTcb c g) c) c) rid =
      enqueueRunnableOnCore (st.updateTcb c g) (determineTargetCore (st.updateTcb c g) c) c :=
  cutReplyFrameOutOrSelfInPlace_of_uncut
    (replyFrameUncut_congr (replyLegWake_getReply? st c ct g hT hFC hReady rid) hU)

/-- A Reply store leaves every slot holding no Reply. -/
theorem storeReplyWith_objects_of_not_reply {s : SystemState} {k : SeLe4n.ObjId}
    (hk : ∀ r, s.objects[k]? ≠ some (.reply r)) (id : SeLe4n.ObjId) (f : Reply → Reply) :
    (s.storeReplyWith id f).objects[k]? = s.objects[k]? := by
  by_cases hR : ∃ r, s.objects[id]? = some (.reply r)
  · obtain ⟨r, hr⟩ := hR
    have hNe : k ≠ id := fun e => hk r (e ▸ hr)
    rw [storeReplyWith_eq_modify f hr, SystemState.modifyObject_eq_mapValueAt]
    show (s.objects.mapValueAt id _)[k]? = _
    rw [ObjectStore.getElem?_mapValueAt, if_neg (fun h => hNe (eq_of_beq h).symm)]
  · rw [storeReplyWith_of_not_reply f (fun r h => hR ⟨r, h⟩)]

/-- A Reply store keeps every key where it is found. -/
theorem storeReplyWith_keepsFinds (s : SystemState) (id : SeLe4n.ObjId) (f : Reply → Reply) :
    (s.storeReplyWith id f).objectsKeepFinds s := by
  intro k
  by_cases hR : ∃ r, s.objects[id]? = some (.reply r)
  · obtain ⟨r, hr⟩ := hR
    rw [storeReplyWith_eq_modify f hr, SystemState.modifyObject_eq_mapValueAt]
    exact ObjectStore.findsKey_mapValueAt _ _ _ _
  · rw [storeReplyWith_of_not_reply f (fun r h => hR ⟨r, h⟩)]

/-- A Reply store writes nothing, or rewrites its key in its slot. -/
theorem storeReplyWith_cases (s : SystemState) (id : SeLe4n.ObjId) (f : Reply → Reply) :
    s.storeReplyWith id f = s ∨
      s.storeReplyWith id f = s.modifyObject id (SystemState.mapReplyObject f) := by
  by_cases hR : ∃ r, s.objects[id]? = some (.reply r)
  · obtain ⟨r, hr⟩ := hR; exact Or.inr (storeReplyWith_eq_modify f hr)
  · exact Or.inl (storeReplyWith_of_not_reply f (fun r h => hR ⟨r, h⟩))

/-- **What every Reply store keeps, the frame cut keeps**: it is Reply stores
alone. -/
theorem cutReplyFrameOutOrSelfInPlace_induct {P : SystemState → Prop}
    (hStep : ∀ s id f, P s → P (s.storeReplyWith id f)) {st : SystemState} (hP : P st)
    (rid : SeLe4n.ReplyId) : P (cutReplyFrameOutOrSelfInPlace st rid) := by
  unfold cutReplyFrameOutOrSelfInPlace cutReplyFrameStoresInPlace severReplyFrameBelowStoresInPlace
  repeat' split
  all_goals first | exact hP | (repeat' apply hStep) <;> exact hP

/-- The frame cut keeps every key where it is found. -/
theorem cutReplyFrameOutOrSelfInPlace_keepsFinds (st : SystemState) (rid : SeLe4n.ReplyId) :
    (cutReplyFrameOutOrSelfInPlace st rid).objectsKeepFinds st :=
  cutReplyFrameOutOrSelfInPlace_induct (P := fun s => s.objectsKeepFinds st)
    (fun s id f h => (storeReplyWith_keepsFinds s id f).trans h) (fun _ => rfl) rid

/-- The frame cut leaves every slot holding no Reply. -/
theorem cutReplyFrameOutOrSelfInPlace_objects_of_not_reply {st : SystemState} {k : SeLe4n.ObjId}
    (hk : ∀ r, st.objects[k]? ≠ some (.reply r)) (rid : SeLe4n.ReplyId) :
    (cutReplyFrameOutOrSelfInPlace st rid).objects[k]? = st.objects[k]? :=
  cutReplyFrameOutOrSelfInPlace_induct (P := fun s => s.objects[k]? = st.objects[k]?)
    (fun s id f h => by
      dsimp only at h ⊢
      rw [storeReplyWith_objects_of_not_reply (k := k) (by rw [h]; exact hk) id f, h]) rfl rid

theorem objects_updateTcb_ne (s : SystemState) (t : SeLe4n.ThreadId) (g : TCB → TCB)
    (x : SeLe4n.ObjId) (hx : x ≠ t.toObjId) :
    (s.updateTcb t g).objects[x]? = s.objects[x]? := by
  rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _, SystemState.objects_mapTcbInPlace,
    if_neg (fun h => hx (beq_iff_eq.mp h).symm)]

theorem objects_modifyObject_ne (s : SystemState) (k : SeLe4n.ObjId) (F : KernelObject → KernelObject)
    (x : SeLe4n.ObjId) (hx : x ≠ k) :
    (s.modifyObject k F).objects[x]? = s.objects[x]? := by
  rw [SystemState.modifyObject_eq_mapValueAt _ _ _]
  rw [ObjectStore.getElem?_mapValueAt, if_neg (fun h => hx (eq_of_beq h).symm)]

theorem agreeAt_of_not_tcb {s s' : SystemState} {x : SeLe4n.ObjId} {o : KernelObject}
    (h : (s'.objects[x]?).map KernelObject.withoutRunLinks = (s.objects[x]?).map KernelObject.withoutRunLinks)
    (hNot : ∀ t, o ≠ .tcb t) (hx : s.objects[x]? = some o) : s'.objects[x]? = some o := by
  rw [hx] at h
  cases e : s'.objects[x]? with
  | none => rw [e] at h; cases h
  | some o' =>
      rw [e] at h
      exact congrArg some (KernelObject.withoutRunLinks_eq_of_not_tcb (Option.some.inj h) hNot)

/-- The in-place reply store reads its own write at its key. -/
theorem storeReplyWith_self {st : SystemState} {id : SeLe4n.ObjId} {r : Reply}
    (f : Reply → Reply) (h : st.objects[id]? = some (.reply r)) :
    (st.storeReplyWith id f).objects[id]? = some (.reply (f r)) := by
  have hF := ObjectStore.findsKey_of_getElem? h
  unfold SystemState.storeReplyWith
  rw [h]
  dsimp only
  split
  · show (st.objects.modify id (SystemState.mapReplyObject f))[id]? = _
    rw [ObjectStore.modify_of_getElem? h]
    exact ObjectStore.getElem?_insert_self_of_findsKey _ hF
  · cases hS : storeObject id (.reply (f r)) st with
    | error _ => unfold storeObject at hS; cases hS
    | ok p =>
      obtain ⟨⟨⟩, st'⟩ := p
      exact storeObject_objects_self_of_findsKey hF hS

/-- ...and leaves every other key's object. -/
theorem storeReplyWith_ne {st : SystemState} {id k : SeLe4n.ObjId}
    (f : Reply → Reply) (hNe : id ≠ k) :
    (st.storeReplyWith id f).objects[k]? = st.objects[k]? := by
  unfold SystemState.storeReplyWith
  cases h : st.objects[id]? with
  | none => rfl
  | some o =>
    cases o with
    | reply r =>
      have hF := ObjectStore.findsKey_of_getElem? h
      dsimp only
      split
      · show (st.objects.modify id (SystemState.mapReplyObject f))[k]? = _
        rw [ObjectStore.modify_of_getElem? h]
        exact ObjectStore.getElem?_insert_ne_of_findsKey _ _ hF hNe
      · cases hS : storeObject id (.reply (f r)) st with
        | error _ => unfold storeObject at hS; cases hS
        | ok p =>
          obtain ⟨⟨⟩, st'⟩ := p
          exact storeObject_objects_ne_of_findsKey hF hNe hS
    | _ => rfl

/-- **The reply leg, written**: on a caller blocked on a reply that holds the
reply object `rid`, the specification's leg is written in place, off the
recorded server's reply waiters where there is one, with the caller wake's SGI:
the caller handed the message and woken on its home core, the answered frame
cut off its stack, and the caller's reply link consumed, each in its slot. -/
theorem replyOnCore_eq_storeLegCut (st : SystemState) (replier c : SeLe4n.ThreadId)
    (server? : Option SeLe4n.ThreadId) (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (core : Concurrency.CoreId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.getTcb? c = some ct)
    (hIpc : ct.ipcState = .blockedOnReply ep server?)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false) :
    endpointReplyOnCore replier c msg core st =
      ((consumeCallerReplyInPlace (cutReplyFrameOutOrSelfInPlace
          (enqueueRunnableOnCore (st.updateTcb c (callReceiverTcb msg))
            (determineTargetCore (st.updateTcb c (callReceiverTcb msg)) c) c) rid) c rid).unlinkReplyWaiterOpt
          c server?,
       .ok (wakeThread (st.updateTcb c (callReceiverTcb msg)) c core).2) := by
  have hLook : lookupTcb st c = some ct := by
    simp only [lookupTcb, hCRes, Bool.false_eq_true, ↓reduceIte]; exact hT
  have hFC : st.objects.findsKey c.toObjId = true :=
    ObjectStore.findsKey_of_getElem? ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)
  have hSt1 : storeTcbIpcStateAndMessage_fromTcb st c ct .ready (some msg) =
      .ok (st.updateTcb c (callReceiverTcb msg)) := by
    unfold storeTcbIpcStateAndMessage_fromTcb
    rw [storeObject_eq_of_leaves (by simpa only [KernelObject.objectType] using
        storeLeavesIndexAndTypes_of_getTcb? hT),
      SystemState.updateTcb_eq_of_some hT]
    rfl
  rw [endpointReplyOnCore_eq_checked]
  unfold endpointReplyOnCoreChecked
  rw [if_neg hSz]
  simp only [hLook, hIpc, hRO]
  have hState : storeTcbIpcStateAndMessageState st c ct .ready (some msg) =
      st.updateTcb c (callReceiverTcb msg) := by
    have := storeTcbIpcStateAndMessage_fromTcb_eq_state st c ct .ready (some msg)
    rw [hSt1] at this
    exact (Except.ok.inj this).symm
  rw [hState]
  unfold removeCallerReplyFrameState
  simp only [cutReplyFrameOutOrSelfInPlace_eq, consumeCallerReplyInPlace_eq]
  rfl

/-- A Reply store keeps every slot holding a Reply holding one. -/
theorem storeReplyWith_replyAt {s : SystemState} {k : SeLe4n.ObjId}
    (h : ∃ r, s.objects[k]? = some (.reply r)) (id : SeLe4n.ObjId) (f : Reply → Reply) :
    ∃ r, (s.storeReplyWith id f).objects[k]? = some (.reply r) := by
  rcases storeReplyWith_cases s id f with h1 | h1
  · rw [h1]; exact h
  · obtain ⟨r, hr⟩ := h
    rw [h1, SystemState.modifyObject_eq_mapValueAt]
    show ∃ r', (s.objects.mapValueAt id _)[k]? = _
    rw [ObjectStore.getElem?_mapValueAt, hr]
    split
    · exact ⟨f r, rfl⟩
    · exact ⟨r, rfl⟩

/-- A Reply store keeps every key's in-place question. -/
theorem storeReplyWith_storeLeaves {s : SystemState} {k : SeLe4n.ObjId} {ty : KernelObjectType}
    (h : storeLeavesIndexAndTypes s k ty = true) (id : SeLe4n.ObjId) (f : Reply → Reply) :
    storeLeavesIndexAndTypes (s.storeReplyWith id f) k ty = true := by
  by_cases hR : ∃ r, s.objects[id]? = some (.reply r)
  · obtain ⟨r, hr⟩ := hR
    rw [storeReplyWith_eq_modify f hr]
    exact (modifyObject_inPlace (SystemState.mapReplyObject f) hr
      (ObjectStore.findsKey_of_getElem? hr) rfl).2.2.2.2 h
  · rw [storeReplyWith_of_not_reply f (fun r h => hR ⟨r, h⟩)]; exact h

/-- The frame cut keeps every slot holding a Reply holding one. -/
theorem cutReplyFrameOutOrSelfInPlace_replyAt {st : SystemState} {k : SeLe4n.ObjId}
    (h : ∃ r, st.objects[k]? = some (.reply r)) (rid : SeLe4n.ReplyId) :
    ∃ r, (cutReplyFrameOutOrSelfInPlace st rid).objects[k]? = some (.reply r) :=
  cutReplyFrameOutOrSelfInPlace_induct (P := fun s => ∃ r, s.objects[k]? = some (.reply r))
    (fun _ id f h => storeReplyWith_replyAt h id f) h rid

/-- The frame cut keeps every key's in-place question. -/
theorem cutReplyFrameOutOrSelfInPlace_storeLeaves {st : SystemState} {k : SeLe4n.ObjId}
    {ty : KernelObjectType} (h : storeLeavesIndexAndTypes st k ty = true) (rid : SeLe4n.ReplyId) :
    storeLeavesIndexAndTypes (cutReplyFrameOutOrSelfInPlace st rid) k ty = true :=
  cutReplyFrameOutOrSelfInPlace_induct (P := fun s => storeLeavesIndexAndTypes s k ty = true)
    (fun _ id f h => storeReplyWith_storeLeaves h id f) h rid

/-- **The consume in place is the leg's two slot writes** on a state holding a
Reply at `rid` and a thread at `c`: the Reply consumed and the caller's reply
link cleared, each rewritten where it stands. -/
theorem consumeCallerReplyInPlace_eq_leg {X : SystemState} {c : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {t : TCB} {r : Reply}
    (hT : X.objects[c.toObjId]? = some (.tcb t)) (hR : X.objects[rid.toObjId]? = some (.reply r))
    (hL : storeLeavesIndexAndTypes X c.toObjId .tcb = true) :
    consumeCallerReplyInPlace X c rid =
      (X.modifyObject rid.toObjId replyConsumedObject).updateTcb c
        (fun t => { t with replyObjectCode := 0 }) := by
  have hNe : rid.toObjId ≠ c.toObjId := fun e => by rw [e, hT] at hR; cases hR
  have hM := modifyObject_inPlace replyConsumedObject hR (ObjectStore.findsKey_of_getElem? hR) rfl
  have hMap : SystemState.mapReplyObject Reply.consumed = replyConsumedObject := by
    funext o; cases o <;> rfl
  unfold consumeCallerReplyInPlace
  rw [storeReplyWith_eq_modify Reply.consumed hR, hMap]
  have hTY := (hM.2.2.1 _ hNe).trans hT
  have hLY := hM.2.2.2.2 hL
  generalize X.modifyObject rid.toObjId replyConsumedObject = Y at hTY hLY ⊢
  have h1 := SystemState.storeObject_tcb_eq_storeTcbWith hTY (fun t => { t with replyObjectCode := 0 })
  rw [storeObject_eq_of_leaves (by simpa only [KernelObject.objectType] using hLY)] at h1
  rw [SystemState.updateTcb_eq_of_some ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hTY)]
  exact ((Prod.mk.inj (Except.ok.inj h1)).2).symm

/-- **The reply leg, in place, on every reply-stack shape**: on a caller blocked
on a reply that holds the reply object `rid`, the specification's leg is
`storeReplyLeg` (which cuts the answered frame in place), off the recorded
server's reply waiters where there is one, with the caller wake's SGI.  No
assumption on the reply stack's shape. -/
theorem replyOnCore_eq_storeLegAll (st : SystemState) (replier c : SeLe4n.ThreadId)
    (server? : Option SeLe4n.ThreadId)
    (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId) (rp : Reply) (msg : IpcMessage)
    (core : Concurrency.CoreId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep server?)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false)
    (hLC : storeLeavesIndexAndTypes st c.toObjId .tcb = true)
    (hRo : st.objects[rid.toObjId]? = some (.reply rp)) :
    endpointReplyOnCore replier c msg core st =
        ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?,
         .ok (wakeThread (st.updateTcb c (callReceiverTcb msg)) c core).2) := by
  have hNeCQ : c.toObjId ≠ rid.toObjId := fun h => by rw [h, hRo] at hT; cases hT
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hFC : st.objects.findsKey c.toObjId = true := ObjectStore.findsKey_of_getElem? hT
  rw [replyOnCore_eq_storeLegCut st replier c server? ct ep rid msg core hSz hTc hIpc hRO hCRes]
  have hT1 := updateTcb_getTcb?_self_of_findsKey (callReceiverTcb msg) hTc hFC
  have hO1q := (updateTcb_get?_ne_of_findsKey (callReceiverTcb msg) hTc hFC hNeCQ).trans hRo
  have hK1 : ∀ k, (st.updateTcb c (callReceiverTcb msg)).objects.findsKey k =
      st.objects.findsKey k := updateTcb_findsKey _ hTc hFC
  have hL1 := updateTcb_storeLeaves (callReceiverTcb msg) hTc hFC hLC
  unfold storeReplyLeg
  dsimp only
  generalize st.updateTcb c (callReceiverTcb msg) = S1 at hT1 hO1q hK1 hL1 ⊢
  have hA2 := enqueueRunnableOnCore_agree_of_findsKey S1 (determineTargetCore S1 c) c _ hT1
    rfl ((hK1 _).trans hFC)
  have hL2 := storeLeaves_of_agree hA2 hL1
  obtain ⟨ct2, hO2c, -⟩ := hA2.get_tcb ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT1)
  have hO2q := hA2.get_reply_iff.mpr hO1q
  generalize enqueueRunnableOnCore S1 (determineTargetCore S1 c) c = S2 at hL2 hO2c hO2q ⊢
  have hTX : (cutReplyFrameOutOrSelfInPlace S2 rid).objects[c.toObjId]? = some (.tcb ct2) :=
    (cutReplyFrameOutOrSelfInPlace_objects_of_not_reply (by rw [hO2c]; simp) rid).trans hO2c
  obtain ⟨r', hRX⟩ := cutReplyFrameOutOrSelfInPlace_replyAt (k := rid.toObjId) ⟨rp, hO2q⟩ rid
  rw [consumeCallerReplyInPlace_eq_leg hTX hRX (cutReplyFrameOutOrSelfInPlace_storeLeaves hL2 rid)]

/-- A slot map that makes a SchedContext only of that SchedContext. -/
theorem sc_back_of_map {o? : Option KernelObject} {F : KernelObject → KernelObject}
    {sc : SchedContext} (hF : ∀ o, F o = .schedContext sc → o = .schedContext sc)
    (h : o?.map F = some (.schedContext sc)) : o? = some (.schedContext sc) := by
  cases o? with
  | none => cases h
  | some o => exact congrArg some (hF o (Option.some.inj h))

/-- A slot rewrite that makes no SchedContext found no new one. -/
theorem modifyObject_sc_back {s : SystemState} {k x : SeLe4n.ObjId} {F : KernelObject → KernelObject}
    {sc : SchedContext} (hF : ∀ o, F o = .schedContext sc → o = .schedContext sc)
    (h : (s.modifyObject k F).objects[x]? = some (.schedContext sc)) :
    s.objects[x]? = some (.schedContext sc) := by
  rw [SystemState.modifyObject_eq_mapValueAt] at h
  change (s.objects.mapValueAt k F)[x]? = _ at h
  rw [ObjectStore.getElem?_mapValueAt] at h
  split at h
  · exact sc_back_of_map hF h
  · exact h

/-- A TCB update makes no SchedContext. -/
theorem updateTcb_sc_back {s : SystemState} {t : SeLe4n.ThreadId} {g : TCB → TCB} {x : SeLe4n.ObjId}
    {sc : SchedContext} (h : (s.updateTcb t g).objects[x]? = some (.schedContext sc)) :
    s.objects[x]? = some (.schedContext sc) := by
  rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.objects_mapTcbInPlace] at h
  split at h
  · exact sc_back_of_map (fun o ho => by cases o <;> cases ho <;> rfl) h
  · exact h

/-- A Reply store makes no SchedContext. -/
theorem storeReplyWith_sc_back {s : SystemState} {id x : SeLe4n.ObjId} {f : Reply → Reply}
    {sc : SchedContext} (h : (s.storeReplyWith id f).objects[x]? = some (.schedContext sc)) :
    s.objects[x]? = some (.schedContext sc) := by
  rcases storeReplyWith_cases s id f with h1 | h1
  · rw [h1] at h; exact h
  · rw [h1] at h
    exact modifyObject_sc_back (fun o ho => by cases o <;> cases ho <;> rfl) h

/-- The frame cut makes no SchedContext. -/
theorem cutReplyFrameOutOrSelfInPlace_sc_back {st : SystemState} {rid : SeLe4n.ReplyId}
    {x : SeLe4n.ObjId} {sc : SchedContext}
    (h : (cutReplyFrameOutOrSelfInPlace st rid).objects[x]? = some (.schedContext sc)) :
    st.objects[x]? = some (.schedContext sc) :=
  (cutReplyFrameOutOrSelfInPlace_induct
    (P := fun s => ∀ x sc, s.objects[x]? = some (.schedContext sc) →
      st.objects[x]? = some (.schedContext sc))
    (fun _ _ _ hP x sc h => hP x sc (storeReplyWith_sc_back h)) (fun _ _ h => h) rid) x sc h

/-- Agreement off the run links makes no SchedContext. -/
theorem agree_sc_back {s s' : SystemState} (hA : s'.objectsAgreeOffRunLinks s) {x : SeLe4n.ObjId}
    {sc : SchedContext} (h : s'.objects[x]? = some (.schedContext sc)) :
    s.objects[x]? = some (.schedContext sc) :=
  agreeAt_of_not_tcb (hA x).symm (fun _ e => by cases e) h

/-- A Reply store whose update makes no head link leaves a frame heading
nothing heading nothing. -/
theorem storeReplyWith_noHead {s : SystemState} {k id : SeLe4n.ObjId} {f : Reply → Reply}
    (hf : ∀ x sc, (f x).next = some (.head sc) → x.next = some (.head sc))
    (h : ∀ r, s.objects[k]? = some (.reply r) → ∀ sc, r.next ≠ some (.head sc)) :
    ∀ r, (s.storeReplyWith id f).objects[k]? = some (.reply r) → ∀ sc, r.next ≠ some (.head sc) := by
  intro r hr sc hn
  rcases storeReplyWith_cases s id f with h1 | h1
  · rw [h1] at hr; exact h r hr sc hn
  · rw [h1, SystemState.modifyObject_eq_mapValueAt] at hr
    change (s.objects.mapValueAt id _)[k]? = _ at hr
    rw [ObjectStore.getElem?_mapValueAt] at hr
    split at hr
    · cases ho : s.objects[k]? with
      | none => rw [ho] at hr; cases hr
      | some o =>
        rw [ho] at hr
        cases o <;> simp only [Option.map_some, SystemState.mapReplyObject, Option.some.injEq,
          reduceCtorEq] at hr
        next x =>
          cases hr
          exact h x ho sc (hf x sc hn)
    · exact h r hr sc hn

/-- The frame cut leaves a frame heading nothing heading nothing. -/
theorem cutReplyFrameOutOrSelfInPlace_noHead {st : SystemState} {rid : SeLe4n.ReplyId}
    (h : ∀ r, st.objects[rid.toObjId]? = some (.reply r) → ∀ sc, r.next ≠ some (.head sc)) :
    ∀ r, (cutReplyFrameOutOrSelfInPlace st rid).objects[rid.toObjId]? = some (.reply r) →
      ∀ sc, r.next ≠ some (.head sc) := by
  unfold cutReplyFrameOutOrSelfInPlace cutReplyFrameStoresInPlace severReplyFrameBelowStoresInPlace
  repeat' split
  all_goals first
    | exact h
    | (repeat' refine storeReplyWith_noHead ?_ ?_) <;>
        first
          | exact h
          | (intro x sc hx; simp only [Reply.unlinkedFrom] at hx; (repeat' split at hx) <;> simp_all)

/-- **The reply leg heads no validated context where the pre-state's frame
headed none**: the leg's writes make no SchedContext, keep a heading frame's
links (the cut is then the identity) and clear any other frame's, so the pop
that follows the leg is the identity. -/
theorem storeReplyLeg_headContext_none (st : SystemState) (c : SeLe4n.ThreadId) (ct : TCB)
    (rid : SeLe4n.ReplyId) (rp : Reply) (msg : IpcMessage) (server? : Option SeLe4n.ThreadId)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hRo : st.objects[rid.toObjId]? = some (.reply rp))
    (hH : replyFrameHeadContext? st rid = none) :
    replyFrameHeadContext? ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?) rid
      = none := by
  have hNeCQ : c.toObjId ≠ rid.toObjId := fun h => by rw [h, hRo] at hT; cases hT
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hFC : st.objects.findsKey c.toObjId = true := ObjectStore.findsKey_of_getElem? hT
  have hReady : (callReceiverTcb msg ct).ipcState = .ready := by
    simp [callReceiverTcb]
  have hW := replyLegWake_getReply? st c ct (callReceiverTcb msg) hTc hFC hReady rid
  have hRp : st.getReply? rid = some rp := (SystemState.getReply?_eq_some_iff _ _ _).mpr hRo
  rw [hRp] at hW
  have hT1 := updateTcb_getTcb?_self_of_findsKey (callReceiverTcb msg) hTc hFC
  have hF1 : (st.updateTcb c (callReceiverTcb msg)).objects.findsKey c.toObjId = true := by
    rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _]
    exact (SystemState.mapTcbInPlace_keepsFinds _ _ _ _).trans hFC
  have hA2 := enqueueRunnableOnCore_agree_of_findsKey _
    (determineTargetCore (st.updateTcb c (callReceiverTcb msg)) c) c _ hT1 hReady hF1
  -- every SchedContext the leg's state holds, the pre-state held
  have hScBack : ∀ (x : SeLe4n.ObjId) (sc : SchedContext),
      ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?).objects[x]? =
        some (.schedContext sc) → st.objects[x]? = some (.schedContext sc) := by
    intro x sc h
    have h1 := agree_sc_back (SystemState.unlinkReplyWaiterOpt_objectsAgreeOffRunLinks _ _ _) h
    unfold storeReplyLeg at h1
    exact updateTcb_sc_back (agree_sc_back hA2 (cutReplyFrameOutOrSelfInPlace_sc_back
      (modifyObject_sc_back (fun o ho => by cases o <;> cases ho <;> rfl) (updateTcb_sc_back h1))))
  generalize hW2 : enqueueRunnableOnCore (st.updateTcb c (callReceiverTcb msg))
    (determineTargetCore (st.updateTcb c (callReceiverTcb msg)) c) c = W at hW
  have hWo : W.objects[rid.toObjId]? = some (.reply rp) := (SystemState.getReply?_eq_some_iff _ _ _).mp hW
  -- the reply record after the cut
  obtain ⟨x, hX, hXh⟩ : ∃ x, (cutReplyFrameOutOrSelfInPlace W rid).objects[rid.toObjId]? =
      some (.reply x) ∧ ((∃ sc, x.next = some (.head sc) ∧ x = rp) ∨
        ∀ sc, x.next ≠ some (.head sc)) := by
    by_cases hN : ∃ sc, rp.next = some (.head sc)
    · obtain ⟨sc, hN⟩ := hN
      refine ⟨rp, ?_, .inl ⟨sc, hN, rfl⟩⟩
      rw [cutReplyFrameOutOrSelfInPlace_of_uncut (replyFrameUncut_of_head hWo hN)]; exact hWo
    · obtain ⟨x, hx⟩ := cutReplyFrameOutOrSelfInPlace_replyAt (k := rid.toObjId) ⟨rp, hWo⟩ rid
      refine ⟨x, hx, .inr (cutReplyFrameOutOrSelfInPlace_noHead ?_ x hx)⟩
      intro r hr sc hn
      rw [hWo] at hr; cases hr; exact hN ⟨sc, hn⟩
  have hL : (storeReplyLeg st c rid msg).getReply? rid = some x.consumed := by
    unfold storeReplyLeg
    dsimp only
    rw [hW2]
    refine (SystemState.getReply?_eq_some_iff _ _ _).mpr ?_
    rw [objects_updateTcb_ne _ _ _ _ (fun h => hNeCQ h.symm)]
    have hM := modifyObject_inPlace replyConsumedObject hX (ObjectStore.findsKey_of_getElem? hX) rfl
    exact hM.2.2.2.1
  have hU : ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?).getReply? rid =
      some x.consumed :=
    (SystemState.getReply?_eq_some_iff _ _ _).mpr
      ((SystemState.unlinkReplyWaiterOpt_objectsAgreeOffRunLinks _ _ _).get_reply_iff.mpr
        ((SystemState.getReply?_eq_some_iff _ _ _).mp hL))
  unfold replyFrameHeadContext?
  rw [hU]
  rcases hXh with ⟨sc, hN, rfl⟩ | hNH
  · have hC : x.consumed.next = some (.head sc) := by simp [Reply.consumed, hN]
    simp only [hC]
    cases hS : SystemState.getSchedContext? _ sc with
    | none => rfl
    | some s =>
      have hS0 : st.getSchedContext? sc = some s :=
        (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr
          (hScBack _ _ ((SystemState.getSchedContext?_eq_some_iff _ _ _).mp hS))
      unfold replyFrameHeadContext? at hH
      rw [hRp] at hH
      simp only [hN, hS0] at hH
      simp only [hH]
  · have hC : x.consumed.next = none := by
      unfold Reply.consumed
      split
      · next sc hn => exact absurd hn (hNH sc)
      · rfl
    simp only [hC]

/-- The reply's writes up to the priority walk, each in its slot: the reply
leg (`storeReplyLeg`), and the caller off the server's reply waiters. -/
@[noinline] def storeReplyRendezvous (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (msg : IpcMessage) : SystemState :=
  (storeReplyLeg st c rid msg).unlinkReplyWaiter c server

/-- The reply's state: the writes, the server's priority walk, and the
caller's delivered message staged in its return frame. -/
@[noinline] def performReplyRendezvous (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (msg : IpcMessage) (core : Concurrency.CoreId) : SystemState :=
  Architecture.stageDeliveredMessage
    (PriorityInheritance.propagatePipChainCrossCore
      (storeReplyRendezvous st c server rid msg) server core).1 c 0

/-- **The reply leg, in place**, on a reply object linked to nothing or heading
a stack (the splice is the identity on both), whether or not the caller records
a server: every write lands in its slot, so the specification's reply returns
`storeReplyLeg`'s state, off the recorded server's reply waiters where there is
one, with the caller wake's SGI. -/
theorem replyOnCore_eq_storeLeg (st : SystemState) (replier c : SeLe4n.ThreadId)
    (server? : Option SeLe4n.ThreadId)
    (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId) (rp : Reply) (msg : IpcMessage)
    (core : Concurrency.CoreId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep server?)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false)
    (hLC : storeLeavesIndexAndTypes st c.toObjId .tcb = true)
    (hFC : st.objects.findsKey c.toObjId = true)
    (hLR : storeLeavesIndexAndTypes st rid.toObjId .reply = true)
    (hFR : st.objects.findsKey rid.toObjId = true)
    (hRo : st.objects[rid.toObjId]? = some (.reply rp))
    (hShape : (rp.next = none ∧ rp.prev = none) ∨ ∃ s, rp.next = some (.head s)) :
    endpointReplyOnCore replier c msg core st =
        ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?,
         .ok (wakeThread (st.updateTcb c (callReceiverTcb msg)) c core).2) ∧
      ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?).getReply? rid =
        some rp.consumed := by
  have hNeCQ : c.toObjId ≠ rid.toObjId := fun h => by rw [h, hRo] at hT; cases hT
  have hNeQC : rid.toObjId ≠ c.toObjId := fun h => hNeCQ h.symm
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hLook : lookupTcb st c = some ct := by
    simp only [lookupTcb, hCRes, Bool.false_eq_true, ↓reduceIte]; exact hTc
  -- The caller handed the message.
  have hSt1 : storeTcbIpcStateAndMessage_fromTcb st c ct .ready (some msg) =
      .ok (st.updateTcb c (callReceiverTcb msg)) := by
    unfold storeTcbIpcStateAndMessage_fromTcb
    rw [storeObject_eq_of_leaves (by simpa only [KernelObject.objectType] using hLC),
      SystemState.updateTcb_eq_of_some hTc]
    rfl
  have hT1 := updateTcb_getTcb?_self_of_findsKey (callReceiverTcb msg) hTc hFC
  have hO1q := (updateTcb_get?_ne_of_findsKey (callReceiverTcb msg) hTc hFC hNeCQ).trans hRo
  have hK1 : ∀ k, (st.updateTcb c (callReceiverTcb msg)).objects.findsKey k =
      st.objects.findsKey k := updateTcb_findsKey _ hTc hFC
  have hL1 : ∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
      storeLeavesIndexAndTypes (st.updateTcb c (callReceiverTcb msg)) id ty = true :=
    fun h => updateTcb_storeLeaves _ hTc hFC h
  unfold storeReplyLeg
  dsimp only
  generalize hS1 : st.updateTcb c (callReceiverTcb msg) = S1 at *
  -- The wake.
  have hA2 := enqueueRunnableOnCore_agree_of_findsKey S1 (determineTargetCore S1 c) c _ hT1
    rfl ((hK1 _).trans hFC)
  have hD2 := enqueueRunnableOnCore_onlyObjectsSchedulerDiffer S1 (determineTargetCore S1 c) c
  have hK2 : ∀ k, (enqueueRunnableOnCore S1 (determineTargetCore S1 c) c).objects.findsKey k
      = st.objects.findsKey k := fun k =>
    (enqueueRunnableOnCore_keepsFinds S1 _ c ((hK1 _).trans hFC) k).trans (hK1 k)
  have hL2 : ∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
      storeLeavesIndexAndTypes (enqueueRunnableOnCore S1 (determineTargetCore S1 c) c) id ty
        = true := fun h => storeLeaves_of_agree hA2 (hL1 h)
  obtain ⟨ct2, hO2c, hct2⟩ := hA2.get_tcb ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT1)
  have hO2q := hA2.get_reply_iff.mpr hO1q
  have hW : (wakeThread S1 c core).1 = enqueueRunnableOnCore S1 (determineTargetCore S1 c) c := rfl
  generalize hS2 : enqueueRunnableOnCore S1 (determineTargetCore S1 c) c = S2 at *
  have hFR2 := (hK2 _).trans hFR
  have hFC2 := (hK2 _).trans hFC
  have hRp2 : S2.getReply? rid = some rp := (SystemState.getReply?_eq_some_iff _ _ _).mpr hO2q
  have hSp : cutReplyFrameOutOrSelf S2 rid = S2 := by
    unfold cutReplyFrameOutOrSelf
    rcases hShape with ⟨hNext, hPrev⟩ | ⟨s, hNext⟩
    · rw [cutReplyFrameOut_of_no_frame_above S2 rid rp hRp2 hNext hPrev]
    · rw [cutReplyFrameOut_of_head S2 rid rp s hRp2 hNext]
  have hS3 : S2.modifyObject rid.toObjId replyConsumedObject =
      { S2 with objects := (S2.objects.insert rid.toObjId (.reply rp.consumed)) } := by
    unfold SystemState.modifyObject
    rw [ObjectStore.modify_of_getElem? (by exact hO2q)]
    rfl
  have hStR : storeObject rid.toObjId (.reply rp.consumed) S2 =
      .ok ((), { S2 with objects := (S2.objects.insert rid.toObjId (.reply rp.consumed)) }) :=
    storeObject_eq_of_leaves (by simpa only [KernelObject.objectType] using hL2 hLR)
  have hSpI : cutReplyFrameOutOrSelfInPlace S2 rid = S2 := by
    rw [cutReplyFrameOutOrSelfInPlace_eq]; exact hSp
  rw [hSpI, hS3]
  generalize hS3' : ({ S2 with objects := (S2.objects.insert rid.toObjId
      (.reply rp.consumed)) } : SystemState) = S3 at *
  have hT3c : S3.getTcb? c = some ct2 := by
    rw [← hS3']
    exact (SystemState.getTcb?_eq_some_iff _ _ _).mpr
      ((ObjectStore.getElem?_insert_ne_of_findsKey _ _ hFR2 hNeQC).trans hO2c)
  have hO3q : S3.objects[rid.toObjId]? = some (.reply rp.consumed) := by
    rw [← hS3']; exact ObjectStore.getElem?_insert_self_of_findsKey _ hFR2
  have hFC3 : S3.objects.findsKey c.toObjId = true := by
    rw [← hS3']; exact (ObjectStore.findsKey_insert_of_findsKey _ _ hFR2).trans hFC2
  have hL3 : storeLeavesIndexAndTypes S3 c.toObjId .tcb = true := by
    rw [← hS3']
    exact storeLeavesIndexAndTypes_insert_inPlace_of_leaves hFR2 (by simpa only [KernelObject.objectType] using hL2 hLR) (hL2 hLC)
  have hSt4 : storeObject c.toObjId (.tcb { ct2 with replyObjectCode := 0 }) S3 =
      .ok ((), S3.updateTcb c (fun t => { t with replyObjectCode := 0 })) := by
    rw [storeObject_eq_of_leaves (by simpa only [KernelObject.objectType] using hL3),
      SystemState.updateTcb_eq_of_some hT3c]
  have hO4q : (S3.updateTcb c (fun t => { t with replyObjectCode := 0 })).objects[rid.toObjId]?
      = some (.reply rp.consumed) :=
    (updateTcb_get?_ne_of_findsKey _ hT3c hFC3 hNeCQ).trans hO3q
  refine ⟨?_, ?_⟩
  · unfold endpointReplyOnCore
    rw [if_neg hSz, hLook]
    dsimp only
    rw [hIpc]
    dsimp only
    rw [hSt1]
    dsimp only
    rw [hRO]
    dsimp only
    unfold removeCallerReplyFrame
    rw [hW, hSp]
    unfold SystemState.consumeCallerReply SystemState.consumeReply
    simp only [hRp2, hStR, hT3c, hSt4, SystemState.unlinkReplyWaiterOpt]
  · cases server? with
    | none => exact (SystemState.getReply?_eq_some_iff _ _ _).mpr hO4q
    | some server =>
      exact (SystemState.getReply?_eq_some_iff _ _ _).mpr
        ((SystemState.unlinkReplyWaiter_objectsAgreeOffRunLinks
          (S3.updateTcb c (fun t => { t with replyObjectCode := 0 })) c server).get_reply_iff.mpr hO4q)

/-- **The reply leg, in place**, to a caller recording a server: the
specification's reply returns `storeReplyRendezvous`'s state with the caller
wake's SGI (`replyOnCore_eq_storeLeg`). -/
theorem replyOnCore_eq_store (st : SystemState) (replier c server : SeLe4n.ThreadId)
    (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId) (rp : Reply) (msg : IpcMessage)
    (core : Concurrency.CoreId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep (some server))
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false)
    (hLC : storeLeavesIndexAndTypes st c.toObjId .tcb = true)
    (hFC : st.objects.findsKey c.toObjId = true)
    (hLR : storeLeavesIndexAndTypes st rid.toObjId .reply = true)
    (hFR : st.objects.findsKey rid.toObjId = true)
    (hRo : st.objects[rid.toObjId]? = some (.reply rp))
    (hShape : (rp.next = none ∧ rp.prev = none) ∨ ∃ s, rp.next = some (.head s)) :
    endpointReplyOnCore replier c msg core st =
        (storeReplyRendezvous st c server rid msg,
         .ok (wakeThread (st.updateTcb c (callReceiverTcb msg)) c core).2) ∧
      (storeReplyRendezvous st c server rid msg).getReply? rid = some rp.consumed :=
  replyOnCore_eq_storeLeg st replier c (some server) ct ep rid rp msg core hSz hT hIpc hRO hCRes
    hLC hFC hLR hFR hRo hShape

/-- **Whether the reply object heads a validated context**, read off the slots
with no `Option` built: the frame heads a SchedContext that names it back
(`replyFrameHeadContext?` answers `some`). -/
@[inline] def replyHeadsContextInPlace (st : SystemState) (rid : SeLe4n.ReplyId) : Bool :=
  match st.getReply? rid with
  | some r =>
    match r.next with
    | some (.head s) =>
      match st.getSchedContext? s with
      | some sc =>
        match sc.scReply with
        | some h => h.val == rid.val
        | none => false
      | none => false
    | _ => false
  | none => false

theorem replyFrameHeadContext?_of_not_heads {st : SystemState} {rid : SeLe4n.ReplyId}
    (h : replyHeadsContextInPlace st rid = false) : replyFrameHeadContext? st rid = none := by
  unfold replyHeadsContextInPlace at h
  unfold replyFrameHeadContext?
  split
  · rfl
  · next r hr =>
    rw [hr] at h
    dsimp only at h
    split
    · next s hn =>
      rw [hn] at h
      dsimp only at h
      split
      · rfl
      · next sc hs =>
        rw [hs] at h
        dsimp only at h
        split at h
        · next hh hR =>
          rw [hR]
          have hne : hh ≠ rid := fun e => by subst e; simp at h
          simp only [Option.some_beq_some]
          rw [if_neg (by simpa using hne)]
        · next hR => rw [hR]; rfl
    · rfl

/-- **Whether a reply may wake its caller in place on any reply-stack shape**:
the caller an unreserved thread found in place, its reply object a Reply that
heads no validated context, so the specification's pop after the leg is the
identity.  The leg cuts the answered frame out of whatever stack it sits on
(`replyOnCore_eq_storeLegAll`). -/
@[inline] def replyWakesAnyInPlace (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) : Bool :=
  !c.isReserved && storeLeavesIndexAndTypes st c.toObjId .tcb &&
  (match st.getReply? rid with
   | some _ => !replyHeadsContextInPlace st rid
   | none => false)

theorem replyWakesAnyInPlace_spec {st : SystemState} {c : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId}
    (h : replyWakesAnyInPlace st c rid = true) :
    c.isReserved = false ∧ storeLeavesIndexAndTypes st c.toObjId .tcb = true ∧
      (∃ rp, st.objects[rid.toObjId]? = some (.reply rp)) ∧
      replyFrameHeadContext? st rid = none := by
  unfold replyWakesAnyInPlace at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hC, hL⟩, hR⟩ := h
  split at hR
  · next rp hrp =>
    simp only [Bool.not_eq_true'] at hR
    exact ⟨hC, hL, ⟨rp, (SystemState.getReply?_eq_some_iff _ _ _).mp hrp⟩,
      replyFrameHeadContext?_of_not_heads hR⟩
  · cases hR

theorem replyWakesAnyInPlace_of_wakes {st : SystemState} {c : SeLe4n.ThreadId} {ct : TCB}
    {rid : SeLe4n.ReplyId} (hG : replyWakesInPlace st c ct rid = true) :
    replyWakesAnyInPlace st c rid = true := by
  simp only [replyWakesInPlace, Bool.and_eq_true, Bool.not_eq_true'] at hG
  obtain ⟨⟨⟨⟨⟨hCRes, hLC⟩, _⟩, _⟩, _⟩, hRp⟩ := hG
  unfold replyWakesAnyInPlace
  simp only [hCRes, hLC, Bool.not_false, Bool.true_and]
  split at hRp
  · next rp hrp =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hRp
    have hH : replyHeadsContextInPlace st rid = false := by
      unfold replyHeadsContextInPlace
      simp only [hrp, hRp.1]
    simp only [hH, Bool.not_false]
  · cases hRp

/-- **The reply leg, in place, on any shape the wake admits**: the
specification's reply returns `storeReplyRendezvous`'s state with the caller
wake's SGI, and the reply object heads no validated context after it. -/
theorem replyOnCore_inPlaceAny (st : SystemState) (replier c server : SeLe4n.ThreadId)
    (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId) (msg : IpcMessage)
    (core : Concurrency.CoreId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep (some server))
    (hRO : ct.replyObject = some rid)
    (hG : replyWakesAnyInPlace st c rid = true) :
    endpointReplyOnCore replier c msg core st =
        (storeReplyRendezvous st c server rid msg,
         .ok (wakeThread (st.updateTcb c (callReceiverTcb msg)) c core).2) ∧
      replyFrameHeadContext? (storeReplyRendezvous st c server rid msg) rid = none := by
  obtain ⟨hCRes, hLC, ⟨rp, hRo⟩, hH⟩ := replyWakesAnyInPlace_spec hG
  exact ⟨replyOnCore_eq_storeLegAll st replier c (some server) ct ep rid rp msg core hSz hT hIpc
    hRO hCRes hLC hRo,
    storeReplyLeg_headContext_none st c ct rid rp msg (some server) hT hRo hH⟩

/-- **The reply leg, in place**, under `replyWakesInPlace`
(`replyOnCore_inPlaceAny`). -/
theorem replyOnCore_inPlace (st : SystemState) (replier c server : SeLe4n.ThreadId)
    (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId) (msg : IpcMessage)
    (core : Concurrency.CoreId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep (some server))
    (hRO : ct.replyObject = some rid)
    (hG : replyWakesInPlace st c ct rid = true) :
    endpointReplyOnCore replier c msg core st =
        (storeReplyRendezvous st c server rid msg,
         .ok (wakeThread (st.updateTcb c (callReceiverTcb msg)) c core).2) ∧
      replyFrameHeadContext? (storeReplyRendezvous st c server rid msg) rid = none :=
  replyOnCore_inPlaceAny st replier c server ct ep rid msg core hSz hT hIpc hRO
    (replyWakesAnyInPlace_of_wakes hG)

/-- **The reply's dispatch, in place**: under `replyWakesInPlace` the
cross-core reply dispatch returns the in-place writes followed by the server's
priority walk, whatever the message and whether or not the caller carries a
fault. -/
theorem replyDispatch_inPlace (st : SystemState) (replier c server : SeLe4n.ThreadId)
    (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId) (msg : IpcMessage)
    (core : Concurrency.CoreId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep (some server))
    (hRO : ct.replyObject = some rid)
    (hSRes : server.isReserved = false)
    (hG : replyWakesAnyInPlace st c rid = true) (keep : Bool := false) :
    ∃ sgi, endpointReplyCrossCoreDispatch replier c msg core st keep =
      ((PriorityInheritance.propagatePipChainCrossCore
        (storeReplyRendezvous st c server rid msg) server core).1, .ok sgi) := by
  have hCRes : c.isReserved = false := (replyWakesAnyInPlace_spec hG).1
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  obtain ⟨hEq, hHead⟩ := replyOnCore_inPlaceAny st replier c server ct ep rid msg core hSz
    hT hIpc hRO hG
  obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp ((SeLe4n.ThreadId.toValid?_isSome_iff c).mpr hCRes)
  obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp
    ((SeLe4n.ThreadId.toValid?_isSome_iff server).mpr hSRes)
  have hRec : recordedReplyServer? st c = some server := by
    simp only [recordedReplyServer?, hTc, hIpc]
  have hAns : answeredReplyObject? st c = some rid := by
    simp only [answeredReplyObject?, hTc, Option.bind_some, hRO]
  unfold endpointReplyCrossCoreDispatch
  rw [hEq]
  simp only [hRec, hsv, hAns, hcv]
  unfold applyReplyDonationOnCore
  rw [SeLe4n.ThreadId.toValid?_some_val_eq _ _ hcv, replyFrameHeadHolder?_of_no_head _ _ hHead]
  simp only [popUnheldReplyHead_of_no_head _ _ _ _ hHead]
  exact ⟨_, rfl⟩

/-- **The checked reply transfer, in place**: under the flow gate and
`replyWakesInPlace`, a reply to an unfaulted caller blocked on it commits
`performReplyRendezvous`'s state. -/
theorem replyTransferChecked_inPlace (ctx : LabelingContext) (st : SystemState)
    (replier c server : SeLe4n.ThreadId) (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (msg : IpcMessage) (grant : Bool)
    (core : Concurrency.CoreId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep (some server))
    (hRO : ct.replyObject = some rid)
    (hSRes : server.isReserved = false)
    (hG : replyWakesAnyInPlace st c rid = true)
    (hNoF : ct.faultWords.isFault = false)
    (hX : replyTransferInert st replier ct grant = true)
    (hFlow : securityFlowsTo (ctx.threadLabelOf replier) (ctx.threadLabelOf c) = true)
    (keep : Bool := false) :
    replyTransferOnCoreChecked ctx replier c mi regs msg grant core st keep =
      .ok ((), performReplyRendezvous st c server rid msg core) := by
  have hPF : ct.pendingFault = none := TCB.pendingFault_eq_none_of_not_isFault hNoF
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hNF : threadHasPendingFault st c = false := by
    simp only [threadHasPendingFault, hTc, Option.bind_some, hPF, Option.isSome_none]
  obtain ⟨sgi, hD⟩ := replyDispatch_inPlace st replier c server ct ep rid msg core hSz hT hIpc
    hRO hSRes hG keep
  unfold replyTransferOnCoreChecked
  rw [hNF, endpointReplyCrossCoreDispatchChecked_flow_allowed _ _ _ _ _ _ hFlow keep]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hD]
  simp only [replyTransferCaps_of_inert st replier c grant ct hTc hX,
    CapTransferSummary.capInfo_empty]
  rfl

/-- **The in-place reply keeps the donation chain.**  Its reply object heads no
frame (`replyWakesInPlace` asks `next = none`, and `prev = none` so the
removal has no frame below to sever either), so the specification's reply
takes the chain-preserving case of `endpointReplyOnCore_donationChain_cases`,
and the in-place store is that state (`replyOnCore_inPlace`). -/
theorem storeReplyRendezvous_preserves_donationChainWellFormed (st : SystemState)
    (c server : SeLe4n.ThreadId) (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (core : Concurrency.CoreId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep (some server))
    (hRO : ct.replyObject = some rid)
    (hG : replyWakesInPlace st c ct rid = true)
    (hObjInv : st.objects.invExt) (hChain : donationChainWellFormed st) :
    donationChainWellFormed (storeReplyRendezvous st c server rid msg) := by
  have hEq := (replyOnCore_inPlace st server c server ct ep rid msg core hSz hT hIpc hRO hG).1
  rcases endpointReplyOnCore_donationChain_cases server c msg core st hObjInv hChain with
    h | ⟨tcb, rid', r, scId, hLk, hRo', hR, hNext, _, _⟩
  · rw [hEq] at h; exact h
  · exfalso
    have hTcb : tcb = ct := by
      have h1 := lookupTcb_some_objects st c tcb hLk
      rw [hT] at h1; cases h1; rfl
    subst hTcb
    rw [hRO] at hRo'; cases hRo'
    simp only [replyWakesInPlace, Bool.and_eq_true] at hG
    have hRp := hG.2
    rw [hR] at hRp
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hRp
    rw [hRp.1] at hNext; cases hNext

/-- **The reply leg keeps the donation chain**, on a caller recording no server
whose reply object heads no frame: the specification's reply is the leg there
(`replyOnCore_eq_storeLeg`, with no reply waiters to leave), and its reply
object heading no frame puts it in the chain-preserving case of
`endpointReplyOnCore_donationChain_cases`. -/
theorem storeReplyLeg_preserves_donationChainWellFormed (st : SystemState)
    (c : SeLe4n.ThreadId) (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (core : Concurrency.CoreId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep none)
    (hRO : ct.replyObject = some rid)
    (hG : replyWakesInPlace st c ct rid = true)
    (hObjInv : st.objects.invExt) (hChain : donationChainWellFormed st) :
    donationChainWellFormed (storeReplyLeg st c rid msg) := by
  have hG' := hG
  simp only [replyWakesInPlace, Bool.and_eq_true, Bool.not_eq_true'] at hG'
  obtain ⟨⟨⟨⟨⟨hCRes, hLC⟩, hFC⟩, hLR⟩, hFR⟩, hRp⟩ := hG'
  obtain ⟨rp, hRo, hNext, hPrev⟩ : ∃ rp, st.objects[rid.toObjId]? = some (.reply rp) ∧
      rp.next = none ∧ rp.prev = none := by
    split at hRp
    · next rp hRo =>
      rw [Bool.and_eq_true] at hRp
      exact ⟨rp, (SystemState.getReply?_eq_some_iff _ _ _).mp hRo,
        Option.isNone_iff_eq_none.mp hRp.1, Option.isNone_iff_eq_none.mp hRp.2⟩
    · cases hRp
  have hEq := (replyOnCore_eq_storeLeg st c c none ct ep rid rp msg core hSz hT hIpc hRO hCRes
    hLC hFC hLR hFR hRo (Or.inl ⟨hNext, hPrev⟩)).1
  rcases endpointReplyOnCore_donationChain_cases c c msg core st hObjInv hChain with
    h | ⟨tcb, rid', r, scId, hLk, hRo', hR, hNext', _, _⟩
  · rw [hEq] at h; exact h
  · exfalso
    have hTcb : tcb = ct := by
      have h1 := lookupTcb_some_objects st c tcb hLk
      rw [hT] at h1; cases h1; rfl
    subst hTcb
    rw [hRO] at hRo'; cases hRo'
    rw [(SystemState.getReply?_eq_some_iff _ _ _).mpr hRo] at hR; cases hR
    rw [hNext] at hNext'; cases hNext'

end SeLe4n.Kernel
