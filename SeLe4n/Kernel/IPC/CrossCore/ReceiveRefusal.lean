/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.EndpointReply
import SeLe4n.Kernel.IPC.Operations.DonationRefusal

/-!
# The per-core receive's refusal, read before it writes

WS-SX SX53.3 (checks-first): the refusal `endpointReceiveDualOnCore` answers,
read off the state it is handed (`dualReceiveRefusal?`).  Every read the
receive makes after one of its own writes asks of an object a write left as it
was: an id's kind, a reply object, a thread's reply link, or (after the
pre-receive cleanup) an endpoint and a thread's IPC state and queue links.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- Agreement off the run-queue links keeps every id's kind. -/
theorem kindsAgree_of_offRunLinks {s' s : SystemState} (h : SystemState.objectsAgreeOffRunLinks s' s) :
    kindsAgree s' s := by
  intro x
  have hx := h x
  cases h1 : s'.objects[x]? with
  | none => rw [h1] at hx; cases h2 : s.objects[x]? <;> simp_all
  | some o' =>
    cases h2 : s.objects[x]? with
    | none => rw [h1, h2] at hx; cases hx
    | some o =>
      rw [h1, h2] at hx
      simp only [Option.map_some, Option.some.injEq] at hx ⊢
      cases o' <;> cases o <;> first | rfl | (simp only [KernelObject.withoutRunLinks] at hx; cases hx)

/-- **A wake keeps every id's kind**: it rewrites the woken thread's TCB and
run-queue links. -/
theorem wakeThread_kindsAgree (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId) :
    kindsAgree (wakeThread st tid c).1 st := by
  rw [wakeThread_state_eq_enqueue]
  unfold enqueueRunnableOnCore
  split
  · next tcb h _ =>
    split
    · exact fun _ => rfl
    · intro x
      have k := kindsAgree_of_offRunLinks (SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks
        (st.rewriteObject tid.toObjId (.tcb (tcb.setIpcState .ready))
          (SystemState.rewriteAdmissible_tcb h _)) (determineTargetCore st tid) tid
        tcb.boostedPriority) x
      refine k.trans ?_
      show ((st.objects.insert tid.toObjId (.tcb (tcb.setIpcState .ready)))[x]?).map _ = _
      rw [ObjectStore.getElem?_insert']
      by_cases hE : tid.toObjId = x
      · subst hE
        simp only [beq_self_eq_true, ↓reduceIte, Option.map_some]
        rw [(SystemState.getTcb?_eq_some_iff st tid tcb).mp h]; rfl
      · simp only [beq_iff_eq, hE, ↓reduceIte]
  · exact fun _ => rfl

/-- The migrated cleanup refuses as the checked cleanup does: the migration
never refuses. -/
theorem cleanupPreReceiveDonationMigrated_refusal (st : SystemState) (receiver : SeLe4n.ThreadId) :
    refusalOf (cleanupPreReceiveDonationMigrated st receiver) =
      cleanupPreReceiveRefusal? st receiver := by
  rw [← cleanupPreReceiveDonationChecked_refusal]
  unfold cleanupPreReceiveDonationMigrated
  cases cleanupPreReceiveDonationChecked st receiver <;> rfl

/-- The replenishment migration keeps what the receive reads: it writes only
release links. -/
theorem preReceiveReturnMigration_receiveReadsKept (st stClean : SystemState)
    (receiver : SeLe4n.ThreadId) :
    receiveReadsKept (preReceiveReturnMigration st stClean receiver) stClean := by
  unfold preReceiveReturnMigration
  split
  · exact receiveReadsKept_of_offReleaseLinks (migrateSchedContextReplenishment_agree _ _ _ _)
  · exact .refl _

/-- **The migrated cleanup keeps what the receive reads.** -/
theorem cleanupPreReceiveDonationMigrated_receiveReadsKept {st st' : SystemState}
    {receiver : SeLe4n.ThreadId}
    (h : cleanupPreReceiveDonationMigrated st receiver = .ok st') : receiveReadsKept st' st := by
  unfold cleanupPreReceiveDonationMigrated at h
  split at h
  · cases h
  · next stClean hC =>
    cases h
    exact (preReceiveReturnMigration_receiveReadsKept _ _ _).trans
      (cleanupPreReceiveDonationChecked_receiveReadsKept hC)

/-- **A thread store refuses exactly when the thread does not look up.** -/
theorem storeTcbIpcStateAndMessage_refusal (st : SystemState) (tid : SeLe4n.ThreadId)
    (s : ThreadIpcState) (m : Option IpcMessage) :
    refusalOf (storeTcbIpcStateAndMessage st tid s m) =
      if (lookupTcb st tid).isSome then none else some .objectNotFound := by
  unfold storeTcbIpcStateAndMessage
  cases h : lookupTcb st tid with
  | none => unfold modifyTcb; rw [h]; rfl
  | some t => rw [modifyTcb_eq_stored _ h]; rfl

/-- A thread store keeps every id's kind. -/
theorem storeTcbIpcStateAndMessage_kindsAgree {st st' : SystemState} {tid : SeLe4n.ThreadId}
    {s : ThreadIpcState} {m : Option IpcMessage}
    (h : storeTcbIpcStateAndMessage st tid s m = .ok st') : kindsAgree st' st := by
  unfold storeTcbIpcStateAndMessage at h
  cases hT : lookupTcb st tid with
  | none => unfold modifyTcb at h; rw [hT] at h; cases h
  | some t =>
    rw [modifyTcb_eq_stored _ hT] at h
    cases h
    exact kindsAgree_storedState (o0 := .tcb t) (lookupTcb_some_objects _ _ _ hT) rfl

/-! ## What the reply link reads

The rendezvous links a dequeued caller to the receive's reply object after the
pop and the caller's own store.  The link reads the reply object and the
caller's reply link; the pop writes the endpoint and queue links, the store
the caller's IPC state and message, so both reads are the pre-state's
(`replyReadsKept`). -/

/-- The part of an object the reply link reads: a reply whole, a thread's reply
link, anything else by kind. -/
def replyLinkView : KernelObject → (Reply ⊕ Option SeLe4n.ReplyId) ⊕ KernelObjectType
  | .reply r => .inl (.inl r)
  | .tcb t => .inl (.inr t.replyObject)
  | o => .inr o.objectType

/-- Two states agree on every object the reply link reads. -/
abbrev replyReadsKept (s' s : SystemState) : Prop :=
  ∀ x : SeLe4n.ObjId, (s'.objects[x]?).map replyLinkView = (s.objects[x]?).map replyLinkView

theorem replyReadsKept.trans {a b c : SystemState} (h₂ : replyReadsKept c b)
    (h₁ : replyReadsKept b a) : replyReadsKept c a := fun x => (h₂ x).trans (h₁ x)

theorem replyReadsKept_storedState {st : SystemState} {k : SeLe4n.ObjId} {o o0 : KernelObject}
    (h0 : st.objects[k]? = some o0) (hV : replyLinkView o = replyLinkView o0) :
    replyReadsKept (storedState k o st) st := by
  intro x
  rw [storedState_getElem?]
  by_cases hE : k = x
  · subst hE; simp only [beq_self_eq_true, ↓reduceIte, h0, Option.map_some, hV]
  · simp only [beq_iff_eq, hE, ↓reduceIte]

theorem replyReadsKept.kinds {s' s : SystemState} (h : replyReadsKept s' s) : kindsAgree s' s := by
  intro x
  have hx := h x
  cases h1 : s'.objects[x]? with
  | none => rw [h1] at hx; cases h2 : s.objects[x]? <;> simp_all
  | some o' =>
    cases h2 : s.objects[x]? with
    | none => rw [h1, h2] at hx; cases hx
    | some o =>
      rw [h1, h2] at hx
      simp only [Option.map_some, Option.some.injEq] at hx ⊢
      cases o' <;> cases o <;> first | rfl | (simp only [replyLinkView] at hx; cases hx)

/-- A thread write that keeps the thread's reply link keeps what the link reads. -/
theorem modifyTcb_replyReadsKept {s s' : SystemState} {tid : SeLe4n.ThreadId} {f : TCB → TCB}
    (hF : ∀ t, (f t).replyObject = t.replyObject) (h : modifyTcb s tid f = .ok s') :
    replyReadsKept s' s := by
  cases hT : lookupTcb s tid with
  | none => unfold modifyTcb at h; rw [hT] at h; cases h
  | some t =>
    rw [modifyTcb_eq_stored _ hT] at h
    cases h
    exact replyReadsKept_storedState (o0 := .tcb t) (lookupTcb_some_objects _ _ _ hT)
      (by simp only [replyLinkView, hF])

/-- **The endpoint-queue pop keeps what the reply link reads**: an endpoint
store and two queue-link writes. -/
theorem endpointQueuePopHead_replyReadsKept {eid : SeLe4n.ObjId} {isRecv : Bool}
    {st st' : SystemState} {tid : SeLe4n.ThreadId} {tcb : TCB}
    (hStep : endpointQueuePopHead eid isRecv st = .ok (tid, tcb, st')) :
    replyReadsKept st' st := by
  have hQ : ∀ {s s' : SystemState} {t p pp n},
      storeTcbQueueLinks s t p pp n = .ok s' → replyReadsKept s' s :=
    by intro s s' t p pp n h; unfold storeTcbQueueLinks at h
       exact modifyTcb_replyReadsKept (f := fun tcb => tcbWithQueueLinks tcb p pp n) (fun _ => rfl) h
  unfold endpointQueuePopHead SystemState.getObject? at hStep
  cases hObj : st.objects[eid]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : (if isRecv then ep.receiveQ else ep.sendQ).head with
      | none => simp [hHead] at hStep
      | some headTid =>
        simp only [hHead] at hStep
        cases hLookup : lookupTcb st headTid with
        | none => simp [hLookup] at hStep
        | some htcb =>
          simp only [hLookup, storeObject_eq_storedState] at hStep
          have hV1 : ∀ e : Endpoint, replyReadsKept (storedState eid (.endpoint e) st) st :=
            fun _ => replyReadsKept_storedState hObj rfl
          cases hNext : htcb.queueNext with
          | none =>
            simp only [hNext] at hStep
            split at hStep
            · cases hStep
            · next st3 hFinal =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, _, rfl⟩ := hStep
              exact (hQ hFinal).trans (hV1 _)
          | some nextTid =>
            simp only [hNext] at hStep
            split at hStep
            · cases hStep
            · next st2 hMid =>
              split at hStep
              · cases hStep
              · next st3 hFinal =>
                simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, _, rfl⟩ := hStep
                split at hMid
                · cases hMid
                · next hLink => exact ((hQ hFinal).trans (hQ hMid)).trans (hV1 _)

/-- A thread store keeps what the reply link reads. -/
theorem storeTcbIpcStateAndMessage_replyReadsKept {st st' : SystemState} {tid : SeLe4n.ThreadId}
    {s : ThreadIpcState} {m : Option IpcMessage}
    (h : storeTcbIpcStateAndMessage st tid s m = .ok st') : replyReadsKept st' st :=
  modifyTcb_replyReadsKept (f := fun tcb => TCB.setIpcState { tcb with pendingMessage := m } s)
    (fun _ => rfl) h

/-- **The reply link's refusal is read alike** on two states agreeing on what
the link reads. -/
theorem linkCallerReplyRefusal?_of_replyReadsKept {s' s : SystemState} (h : replyReadsKept s' s)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) :
    linkCallerReplyRefusal? caller rid s' = linkCallerReplyRefusal? caller rid s := by
  have hR : s'.getReply? rid = s.getReply? rid := by
    have hx := h rid.toObjId
    unfold SystemState.getReply?
    cases h1 : s'.objects[rid.toObjId]? with
    | none => rw [h1] at hx; cases h2 : s.objects[rid.toObjId]? <;> simp_all
    | some o' =>
      cases h2 : s.objects[rid.toObjId]? with
      | none => rw [h1, h2] at hx; cases hx
      | some o =>
        rw [h1, h2] at hx
        simp only [Option.map_some, Option.some.injEq] at hx
        cases o' <;> cases o <;> first | rfl | (simp only [replyLinkView] at hx; cases hx; done) |
          (simp only [replyLinkView, Sum.inl.injEq] at hx; cases hx; rfl) |
          (simp only [replyLinkView] at hx; cases hx; rfl)
  have hT : (s'.getTcb? caller).map TCB.replyObject = (s.getTcb? caller).map TCB.replyObject := by
    have hx := h caller.toObjId
    unfold SystemState.getTcb?
    cases h1 : s'.objects[caller.toObjId]? with
    | none => rw [h1] at hx; cases h2 : s.objects[caller.toObjId]? <;> simp_all
    | some o' =>
      cases h2 : s.objects[caller.toObjId]? with
      | none => rw [h1, h2] at hx; cases hx
      | some o =>
        rw [h1, h2] at hx
        simp only [Option.map_some, Option.some.injEq] at hx
        cases o' <;> cases o <;> first | rfl | (simp only [replyLinkView] at hx; cases hx; done) |
          (simp only [replyLinkView, Sum.inl.injEq, Sum.inr.injEq] at hx
           simp only [Option.map_some, hx]) |
          (simp only [replyLinkView] at hx; cases hx; rfl)
  unfold linkCallerReplyRefusal?
  rw [hR]
  cases s.getReply? rid with
  | none => rfl
  | some r =>
    dsimp only
    split
    · cases h1 : s'.getTcb? caller <;> cases h2 : s.getTcb? caller <;> rw [h1, h2] at hT <;>
        simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hT
      all_goals try rfl
      next t' t => simp only [hT]
    · rfl

/-- The reply link keeps every id's kind. -/
theorem linkCallerReply_kindsAgree {st st' : SystemState} {caller : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} (h : SystemState.linkCallerReply caller rid st = .ok ((), st')) :
    kindsAgree st' st := by
  unfold SystemState.linkCallerReply SystemState.linkReply at h
  cases hR : st.getReply? rid with
  | none => rw [hR] at h; cases h
  | some r =>
    have hO := getReply?_some_objects hR
    rw [hR] at h
    dsimp only at h
    by_cases hF : r.isFree = true
    · rw [if_pos hF, (storeObject_eq_storedState _ _ _)] at h
      dsimp only at h
      have k1 := kindsAgree_storedState (o := .reply { r with callerCode := SeLe4n.ThreadId.optCode (some caller) }) hO rfl
      cases hT : (storedState rid.toObjId (.reply { r with callerCode := SeLe4n.ThreadId.optCode (some caller) }) st).getTcb? caller with
      | none => rw [hT] at h; cases h
      | some t =>
        rw [hT] at h
        dsimp only at h
        by_cases hN : t.replyObject.isNone = true
        · rw [if_pos hN, (storeObject_eq_storedState _ _ _)] at h
          cases h
          have hTo := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
          exact (kindsAgree_storedState (o := .tcb { t with replyObjectCode := SeLe4n.ReplyId.optCode (some rid) }) (o0 := .tcb t) hTo rfl).trans k1
        · rw [if_neg hN] at h; cases h
    · rw [if_neg hF] at h; cases h

end SeLe4n.Kernel
