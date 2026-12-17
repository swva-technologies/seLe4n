/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyInPlace
import SeLe4n.Kernel.IPC.CrossCore.ReplyPopRefusal

/-!
# The reply leg keeps what the reply's pop reads

WS-SX SX53.3 (checks-first): the reply's writes before its donation pop (the
leg `storeReplyLeg` and the caller off its server's reply waiters) change, of
what the pop reads, only the answered caller's IPC state (made ready) and the
answered reply's caller (cleared), when the answered reply heads a stack.  So
the pop's refusal on the state it runs on is `replyPopRefusalPre?` on the
reply's entry state, and the reply arms refuse there, before any write.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- What the reply's pop reads of one object: a thread's binding (and its IPC
state off the answered caller), a reply's links (and its caller off the
answered reply), a scheduling context whole, any other object's kind.  A sum
of existing types, so the view adds no compiled declaration. -/
abbrev ReplyPopView : Type :=
  (Nat × Nat × Option ThreadIpcState) ⊕
    ((Option ReplyStackLink × Option SeLe4n.ReplyId × Option Nat) ⊕
      (SchedContext ⊕ KernelObjectType))

/-- The view of the object at `x`, off the answered caller `c` and reply `rid`. -/
noncomputable def replyPopView (c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (x : SeLe4n.ObjId) :
    KernelObject → ReplyPopView
  | .tcb t => .inl (t.scBindingScCode, t.scBindingOwnerCode,
      if x = c.toObjId then none else some t.ipcState)
  | .reply r => .inr (.inl (r.next, r.prev, if x = rid.toObjId then none else some r.callerCode))
  | .schedContext sc => .inr (.inr (.inl sc))
  | o => .inr (.inr (.inr o.objectType))

/-- Two states whose objects agree in that view, everywhere. -/
def LegReadsKept (s' s : SystemState) (c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) : Prop :=
  ∀ x, (s'.objects[x]?).map (replyPopView c rid x) = (s.objects[x]?).map (replyPopView c rid x)

namespace LegReadsKept

variable {c : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId}

theorem refl (s : SystemState) : LegReadsKept s s c rid := fun _ => rfl

theorem trans {a b d : SystemState} (h₂ : LegReadsKept d b c rid) (h₁ : LegReadsKept b a c rid) :
    LegReadsKept d a c rid := fun x => (h₂ x).trans (h₁ x)

theorem view_withoutRunLinks (x : SeLe4n.ObjId) (o : KernelObject) :
    replyPopView c rid x o.withoutRunLinks = replyPopView c rid x o := by
  cases o <;> rfl

theorem of_agree {s' s : SystemState} (h : s'.objectsAgreeOffRunLinks s) :
    LegReadsKept s' s c rid := fun x => by
  have := congrArg (Option.map (replyPopView c rid x)) (h x)
  simp only [Option.map_map] at this
  have e : (replyPopView c rid x ∘ KernelObject.withoutRunLinks) = replyPopView c rid x :=
    funext (view_withoutRunLinks x)
  rw [e] at this
  exact this

theorem updateTcb_caller {s : SystemState} {g : TCB → TCB}
    (hg : ∀ t, (g t).scBindingScCode = t.scBindingScCode ∧
      (g t).scBindingOwnerCode = t.scBindingOwnerCode) :
    LegReadsKept (s.updateTcb c g) s c rid := fun x => by
  rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.objects_mapTcbInPlace]
  split
  · next hx =>
    have hx' : x = c.toObjId := (eq_of_beq hx).symm
    rw [Option.map_map]
    congr 1; funext o
    cases o with
    | tcb t =>
      simp only [Function.comp, KernelObject.mapTcb, replyPopView, if_pos hx', (hg t).1, (hg t).2]
    | _ => rfl
  · rfl

theorem modifyObject_consumed {s : SystemState}
    (hH : ∀ r, s.objects[rid.toObjId]? = some (.reply r) → ∃ sc, r.next = some (.head sc)) :
    LegReadsKept (s.modifyObject rid.toObjId replyConsumedObject) s c rid := fun x => by
  rw [SystemState.modifyObject_eq_mapValueAt]
  change ((s.objects.mapValueAt rid.toObjId replyConsumedObject)[x]?).map _ = _
  rw [ObjectStore.getElem?_mapValueAt]
  split
  · next hx =>
    have hx' : rid.toObjId = x := eq_of_beq hx
    subst hx'
    cases ho : s.objects[rid.toObjId]? with
    | none => rfl
    | some o =>
      cases o with
      | reply r =>
        obtain ⟨sc, hn⟩ := hH r ho
        simp only [Option.map_some, replyConsumedObject, replyPopView, if_true,
          Reply.consumed, hn]
      | _ => rfl
  · rfl

theorem view_eq_cases {x : SeLe4n.ObjId} {o o' : KernelObject}
    (hv : replyPopView c rid x o' = replyPopView c rid x o) :
    (∃ t t', o = .tcb t ∧ o' = .tcb t' ∧ t'.scBindingScCode = t.scBindingScCode ∧
      t'.scBindingOwnerCode = t.scBindingOwnerCode ∧ (x ≠ c.toObjId → t'.ipcState = t.ipcState)) ∨
    (∃ r r', o = .reply r ∧ o' = .reply r' ∧ r'.next = r.next ∧ r'.prev = r.prev ∧
      (x ≠ rid.toObjId → r'.callerCode = r.callerCode)) ∨
    (∃ sc, o = .schedContext sc ∧ o' = .schedContext sc) ∨
    ((∀ t, o ≠ .tcb t) ∧ (∀ t, o' ≠ .tcb t) ∧ (∀ r, o ≠ .reply r) ∧ (∀ r, o' ≠ .reply r) ∧
      (∀ sc, o ≠ .schedContext sc) ∧ (∀ sc, o' ≠ .schedContext sc) ∧
      o'.objectType = o.objectType) := by
  cases o <;> cases o' <;> simp_all [replyPopView, KernelObject.objectType] <;>
    first
    | (split at hv <;> simp_all)
    | skip

theorem obj_cases {s' s : SystemState} (h : LegReadsKept s' s c rid) (x : SeLe4n.ObjId) :
    (s.objects[x]? = none ∧ s'.objects[x]? = none) ∨
    ∃ o o', s.objects[x]? = some o ∧ s'.objects[x]? = some o' ∧
      replyPopView c rid x o' = replyPopView c rid x o := by
  have := h x
  cases ha : s.objects[x]? with
  | none =>
    rw [ha] at this
    cases hb : s'.objects[x]? with
    | none => exact .inl ⟨rfl, rfl⟩
    | some _ => rw [hb] at this; cases this
  | some o =>
    rw [ha] at this
    cases hb : s'.objects[x]? with
    | none => rw [hb] at this; cases this
    | some o' => rw [hb] at this; exact .inr ⟨o, o', rfl, rfl, Option.some.inj this⟩

/-- **The view, with the answered caller made ready, is everything the pop
reads.** -/
theorem toPop {s' s : SystemState} (h : LegReadsKept s' s c rid)
    (hReady : ∀ x, s'.getTcb? c = some x → x.ipcState = .ready) :
    ReplyPopReadsKept s' s c rid where
  kinds := fun x => by
    rcases h.obj_cases x with ⟨ha, hb⟩ | ⟨o, o', ha, hb, hv⟩
    · rw [ha, hb]
    · rw [ha, hb]
      rcases view_eq_cases hv with ⟨t, t', rfl, rfl, _⟩ | ⟨r, r', rfl, rfl, _⟩ | ⟨sc, rfl, rfl⟩ |
        ⟨_, _, _, _, _, _, hT⟩
      · rfl
      · rfl
      · rfl
      · simp only [Option.map_some, hT]
  sc := fun y => by
    unfold SystemState.getSchedContext?
    rcases h.obj_cases y.toObjId with ⟨ha, hb⟩ | ⟨o, o', ha, hb, hv⟩
    · rw [ha, hb]
    · rw [ha, hb]
      rcases view_eq_cases hv with ⟨t, t', rfl, rfl, _⟩ | ⟨r, r', rfl, rfl, _⟩ | ⟨sc, rfl, rfl⟩ |
        ⟨h1, h2, h3, h4, h5, h6, _⟩
      · rfl
      · rfl
      · rfl
      · split
        · next sc' e => cases e; exact absurd rfl (h6 sc')
        · split
          · next sc' e => cases e; exact absurd rfl (h5 sc')
          · rfl
  bind := fun t => by
    unfold SystemState.getTcb?
    rcases h.obj_cases t.toObjId with ⟨ha, hb⟩ | ⟨o, o', ha, hb, hv⟩
    · rw [ha, hb]
    · rw [ha, hb]
      rcases view_eq_cases hv with ⟨u, u', rfl, rfl, e1, e2, _⟩ | ⟨r, r', rfl, rfl, _⟩ |
        ⟨sc, rfl, rfl⟩ | ⟨h1, h2, _⟩
      · simp only [Option.map_some, e1, e2]
      · rfl
      · rfl
      · split
        · next u e => cases e; exact absurd rfl (h2 u)
        · split
          · next u e => cases e; exact absurd rfl (h1 u)
          · rfl
  ipc := fun t hne => by
    have hx : t.toObjId ≠ c.toObjId := fun e => hne (SeLe4n.ThreadId.toObjId_injective _ _ e)
    unfold SystemState.getTcb?
    rcases h.obj_cases t.toObjId with ⟨ha, hb⟩ | ⟨o, o', ha, hb, hv⟩
    · rw [ha, hb]
    · rw [ha, hb]
      rcases view_eq_cases hv with ⟨u, u', rfl, rfl, _, _, e3⟩ | ⟨r, r', rfl, rfl, _⟩ |
        ⟨sc, rfl, rfl⟩ | ⟨h1, h2, _⟩
      · simp only [Option.map_some, e3 hx]
      · rfl
      · rfl
      · split
        · next u e => cases e; exact absurd rfl (h2 u)
        · split
          · next u e => cases e; exact absurd rfl (h1 u)
          · rfl
  ready := hReady
  links := fun r => by
    unfold SystemState.getReply?
    rcases h.obj_cases r.toObjId with ⟨ha, hb⟩ | ⟨o, o', ha, hb, hv⟩
    · rw [ha, hb]
    · rw [ha, hb]
      rcases view_eq_cases hv with ⟨u, u', rfl, rfl, _⟩ | ⟨q, q', rfl, rfl, e1, e2, _⟩ |
        ⟨sc, rfl, rfl⟩ | ⟨_, _, h3, h4, _⟩
      · rfl
      · simp only [Option.map_some, e1, e2]
      · rfl
      · split
        · next u e => cases e; exact absurd rfl (h4 u)
        · split
          · next u e => cases e; exact absurd rfl (h3 u)
          · rfl
  caller := fun r hne => by
    have hx : r.toObjId ≠ rid.toObjId := fun e => hne (SeLe4n.ReplyId.toObjId_injective _ _ e)
    unfold SystemState.getReply?
    rcases h.obj_cases r.toObjId with ⟨ha, hb⟩ | ⟨o, o', ha, hb, hv⟩
    · rw [ha, hb]
    · rw [ha, hb]
      rcases view_eq_cases hv with ⟨u, u', rfl, rfl, _⟩ | ⟨q, q', rfl, rfl, _, _, e3⟩ |
        ⟨sc, rfl, rfl⟩ | ⟨_, _, h3, h4, _⟩
      · rfl
      · simp only [Option.map_some, Reply.caller, e3 hx]
      · rfl
      · split
        · next u e => cases e; exact absurd rfl (h4 u)
        · split
          · next u e => cases e; exact absurd rfl (h3 u)
          · rfl

end LegReadsKept

open LegReadsKept in
/-- **The reply leg keeps what the pop reads**, when the answered reply heads a
stack: the leg wakes the caller ready, clears the reply's caller, and touches
nothing else the pop reads (the cut is the identity on a heading frame). -/
theorem storeReplyLeg_popReadsKept (st : SystemState) (c : SeLe4n.ThreadId) (ct : TCB)
    (rid : SeLe4n.ReplyId) (rp : Reply) (msg : IpcMessage) (server? : Option SeLe4n.ThreadId)
    (sc : SeLe4n.SchedContextId)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hRo : st.objects[rid.toObjId]? = some (.reply rp))
    (hN : rp.next = some (.head sc)) :
    ReplyPopReadsKept ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?) st c rid := by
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
  have hWo := (SystemState.getReply?_eq_some_iff _ _ _).mp hW
  have hCut := cutReplyFrameOutOrSelfInPlace_of_uncut (replyFrameUncut_of_head hWo hN)
  -- the caller after the leg: ready
  obtain ⟨t2, h2, e2⟩ := hA2.get_tcb ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT1)
  have hR2 : t2.ipcState = .ready := by
    have := congrArg TCB.ipcState e2
    exact this.trans hReady
  have hLegC : ∃ t, (storeReplyLeg st c rid msg).objects[c.toObjId]? = some (.tcb t) ∧
      t.ipcState = .ready := by
    unfold storeReplyLeg
    dsimp only
    rw [hCut]
    have h3 : ((enqueueRunnableOnCore (st.updateTcb c (callReceiverTcb msg))
        (determineTargetCore (st.updateTcb c (callReceiverTcb msg)) c) c).modifyObject
          rid.toObjId replyConsumedObject).getTcb? c = some t2 :=
      (SystemState.getTcb?_eq_some_iff _ _ _).mpr
        (by rw [objects_modifyObject_ne _ _ _ _ hNeCQ]; exact h2)
    refine ⟨{ t2 with replyObjectCode := 0 }, ?_, hR2⟩
    rw [SystemState.updateTcb_eq_mapTcbInPlace _ c (fun t => { t with replyObjectCode := 0 })]
    exact (SystemState.getTcb?_eq_some_iff _ _ _).mp
      (by rw [SystemState.mapTcbInPlace_getTcb?_self, h3]; rfl)
  have hLeg : LegReadsKept (storeReplyLeg st c rid msg) st c rid := by
    unfold storeReplyLeg
    dsimp only
    rw [hCut]
    generalize hS1 : st.updateTcb c (callReceiverTcb msg) = S1 at hA2 hWo
    generalize hS2 : enqueueRunnableOnCore S1 (determineTargetCore S1 c) c = S2 at hA2 hWo
    have k1 : LegReadsKept S1 st c rid := by
      rw [← hS1]
      refine updateTcb_caller (fun t => ?_)
      simp [callReceiverTcb, TCB.setIpcState]
    have k2 : LegReadsKept S2 S1 c rid := of_agree hA2
    have k3 : LegReadsKept (S2.modifyObject rid.toObjId replyConsumedObject) S2 c rid :=
      modifyObject_consumed (fun r hr => by rw [hWo] at hr; cases hr; exact ⟨sc, hN⟩)
    have k4 : LegReadsKept ((S2.modifyObject rid.toObjId replyConsumedObject).updateTcb c
        (fun t => { t with replyObjectCode := 0 }))
        (S2.modifyObject rid.toObjId replyConsumedObject) c rid :=
      updateTcb_caller (fun _ => ⟨rfl, rfl⟩)
    exact k4.trans (k3.trans (k2.trans k1))
  have hU := SystemState.unlinkReplyWaiterOpt_objectsAgreeOffRunLinks
    (storeReplyLeg st c rid msg) c server?
  refine ((of_agree hU).trans hLeg).toPop ?_
  intro x hx
  obtain ⟨t, ht, e⟩ := hU.get_tcb' ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx)
  obtain ⟨t', ht', hr⟩ := hLegC
  rw [ht'] at ht; cases ht
  exact (congrArg TCB.ipcState e).trans hr


/-- A pop that refuses on the entry state answers a frame heading a stack. -/
theorem replyPopRefusalPre?_head {st : SystemState} {rid : SeLe4n.ReplyId} {c : SeLe4n.ThreadId}
    {e : KernelError} {rp : Reply} (hE : replyPopRefusalPre? st rid c = some e)
    (hRp : st.getReply? rid = some rp) : ∃ sc, rp.next = some (.head sc) := by
  cases hC : replyFrameHeadContext? st rid with
  | none =>
    unfold replyPopRefusalPre? at hE
    rw [replyFrameHeadHolder?_of_no_head st rid hC, hC] at hE
    cases hE
  | some _ =>
    unfold replyFrameHeadContext? at hC
    rw [hRp] at hC
    dsimp only at hC
    split at hC
    · next sc h => exact ⟨sc, h⟩
    · cases hC

theorem except_eq_error_of_refusalOf {ε α : Type} {x : Except ε α} {e : ε}
    (h : refusalOf x = some e) : x = .error e := by
  cases x with
  | error e' => cases h; rfl
  | ok _ => cases h

/-- **The reply refuses on its entry state when its pop would**: the reply
dispatch, given a caller blocked on reply holding its reply object, answers
`replyPopRefusalPre?`'s refusal and leaves the state as it found it. -/
theorem endpointReplyCrossCoreDispatch_popRefused (st : SystemState)
    (replier c : SeLe4n.ThreadId) (server? : Option SeLe4n.ThreadId)
    (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId) (rp : Reply) (msg : IpcMessage)
    (core : Concurrency.CoreId) (keep : Bool) (e : KernelError) (cv : SeLe4n.ValidThreadId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep server?)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false)
    (hLC : storeLeavesIndexAndTypes st c.toObjId .tcb = true)
    (hRo : st.objects[rid.toObjId]? = some (.reply rp))
    (hCV : SeLe4n.ThreadId.toValid? c = some cv)
    (hSV : ∀ x, server? = some x → (SeLe4n.ThreadId.toValid? x).isSome)
    (hE : replyPopRefusalPre? st rid c = some e) :
    endpointReplyCrossCoreDispatch replier c msg core st keep = (st, .error e) := by
  have hRp : st.getReply? rid = some rp := (SystemState.getReply?_eq_some_iff _ _ _).mpr hRo
  obtain ⟨sc, hN⟩ := replyPopRefusalPre?_head hE hRp
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hK := storeReplyLeg_popReadsKept st c ct rid rp msg server? sc hT hRo hN
  have hRid : ∀ x, st.getReply? rid = some x → ∀ f, x.next ≠ some (.frame f) := by
    intro x hx f; rw [hRp] at hx; cases hx; rw [hN]; simp
  have hPop : ∀ home, applyReplyDonationOnCore
      ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?) rid cv home keep core =
        .error e := by
    intro home
    refine except_eq_error_of_refusalOf ?_
    rw [applyReplyDonationOnCore_refusal, SeLe4n.ThreadId.toValid?_some_val_eq c cv hCV,
      hK.replyPopRefusal? hRid, hE]
  have hAns : answeredReplyObject? st c = some rid := by
    simp [answeredReplyObject?, hTc, hRO]
  have hRec : recordedReplyServer? st c = server? := by
    unfold recordedReplyServer?
    rw [hTc]; dsimp only; rw [hIpc]; cases server? <;> rfl
  unfold endpointReplyCrossCoreDispatch
  rw [replyOnCore_eq_storeLegAll st replier c server? ct ep rid rp msg core hSz hT hIpc hRO hCRes
    hLC hRo]
  dsimp only
  rw [hRec, hAns]
  cases server? with
  | none => simp only [hCV, hPop]
  | some x =>
    obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp (hSV x rfl)
    simp only [hxv, hCV, hPop]

end SeLe4n.Kernel
