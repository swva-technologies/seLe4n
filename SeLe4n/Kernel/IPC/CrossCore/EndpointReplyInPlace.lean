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

/-- **The reply, in place**: under `replyWakesInPlace` the specification's
reply returns `storeReplyRendezvous`'s state with the caller wake's SGI, and the
consumed reply object heads no context there. -/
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
      replyFrameHeadContext? (storeReplyRendezvous st c server rid msg) rid = none := by
  simp only [replyWakesInPlace, Bool.and_eq_true, Bool.not_eq_true'] at hG
  obtain ⟨⟨⟨⟨⟨hCRes, hLC⟩, hFC⟩, hLR⟩, hFR⟩, hRp⟩ := hG
  obtain ⟨rp, hRo, hNext, hPrev⟩ : ∃ rp, st.objects[rid.toObjId]? = some (.reply rp) ∧
      rp.next = none ∧ rp.prev = none := by
    split at hRp
    · next rp hRo =>
      rw [Bool.and_eq_true] at hRp
      exact ⟨rp, (SystemState.getReply?_eq_some_iff _ _ _).mp hRo,
        Option.isNone_iff_eq_none.mp hRp.1, Option.isNone_iff_eq_none.mp hRp.2⟩
    · cases hRp
  obtain ⟨hEq, hR5⟩ := replyOnCore_eq_store st replier c server ct ep rid rp msg core hSz hT hIpc
    hRO hCRes hLC hFC hLR hFR hRo (Or.inl ⟨hNext, hPrev⟩)
  refine ⟨hEq, ?_⟩
  unfold replyFrameHeadContext?
  rw [hR5]
  simp only [Reply.consumed, hNext]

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
    (hG : replyWakesInPlace st c ct rid = true) (keep : Bool := false) :
    ∃ sgi, endpointReplyCrossCoreDispatch replier c msg core st keep =
      ((PriorityInheritance.propagatePipChainCrossCore
        (storeReplyRendezvous st c server rid msg) server core).1, .ok sgi) := by
  have hG' := hG
  simp only [replyWakesInPlace, Bool.and_eq_true, Bool.not_eq_true'] at hG'
  have hCRes : c.isReserved = false := hG'.1.1.1.1.1
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  obtain ⟨hEq, hHead⟩ := replyOnCore_inPlace st replier c server ct ep rid msg core hSz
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
    (hG : replyWakesInPlace st c ct rid = true)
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
