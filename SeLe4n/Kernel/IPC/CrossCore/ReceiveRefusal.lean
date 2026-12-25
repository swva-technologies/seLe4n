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
        tcb.priority) x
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

/-! ## What the reply link reads

The rendezvous links a dequeued caller to the receive's reply object after the
pop and the caller's own store.  The link reads the reply object and the
caller's reply link; the pop writes the endpoint and queue links, the store
the caller's IPC state and message, so both reads are the pre-state's
(`replyReadsKept`). -/

/-- The part of an object the reply link reads: a reply whole, a thread's reply
link, anything else by kind. -/
noncomputable def replyLinkView : KernelObject → (Reply ⊕ Option SeLe4n.ReplyId) ⊕ KernelObjectType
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
    by_cases hF : (r.isFree && !rid.isReserved) = true
    · rw [ite_eq_left hF, (storeObject_eq_storedState _ _ _)] at h
      dsimp only at h
      have k1 := kindsAgree_storedState (o := .reply { r with callerCode := SeLe4n.ThreadId.linkCode (some caller) }) hO rfl
      cases hT : (storedState rid.toObjId (.reply { r with callerCode := SeLe4n.ThreadId.linkCode (some caller) }) st).getTcb? caller with
      | none => rw [hT] at h; cases h
      | some t =>
        rw [hT] at h
        dsimp only at h
        by_cases hN : t.replyObject.isNone = true
        · rw [ite_eq_left hN, (storeObject_eq_storedState _ _ _)] at h
          cases h
          have hTo := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
          exact (kindsAgree_storedState (o := .tcb { t with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) }) (o0 := .tcb t) hTo rfl).trans k1
        · rw [ite_eq_right hN] at h; cases h
    · rw [ite_eq_right hF] at h; cases h

/-- **A successful endpoint-queue append** found the appended thread, and kept
what the reply link reads: an endpoint store and up to two queue-link writes. -/
theorem endpointQueueEnqueue_ok {eid : SeLe4n.ObjId} {isRecv : Bool} {tid : SeLe4n.ThreadId}
    {st st' : SystemState} (h : endpointQueueEnqueue eid isRecv tid st = .ok st') :
    (lookupTcb st tid).isSome ∧ replyReadsKept st' st := by
  have hQ : ∀ {s s' : SystemState} {t p pp n},
      storeTcbQueueLinks s t p pp n = .ok s' → replyReadsKept s' s :=
    by intro s s' t p pp n h; unfold storeTcbQueueLinks at h
       exact modifyTcb_replyReadsKept (f := fun tcb => tcbWithQueueLinks tcb p pp n) (fun _ => rfl) h
  unfold endpointQueueEnqueue SystemState.getObject? at h
  cases hObj : st.objects[eid]? with
  | none => simp [hObj] at h
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at h
    | endpoint ep =>
      simp only [hObj] at h
      have hV1 : ∀ e : Endpoint, replyReadsKept (storedState eid (.endpoint e) st) st :=
        fun _ => replyReadsKept_storedState hObj rfl
      cases hL : lookupTcb st tid with
      | none => simp [hL] at h
      | some t =>
        refine ⟨rfl, ?_⟩
        simp only [hL] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · simp only [storeObject_eq_storedState] at h
              exact (hQ h).trans (hV1 _)
            · split at h
              · cases h
              · simp only [storeObject_eq_storedState] at h
                split at h
                · cases h
                · next st2 hMid => exact ((hQ h).trans (hQ hMid)).trans (hV1 _)

/-- A typed thread write keeps every id's kind. -/
theorem updateTcb_kindsAgree (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB) :
    kindsAgree (st.updateTcb tid f) st := by
  cases hT : st.getTcb? tid with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact fun _ => rfl
  | some t =>
    rw [SystemState.updateTcb_eq_of_some hT]
    intro x
    show ((st.objects.insert tid.toObjId (.tcb (f t)))[x]?).map _ = _
    rw [ObjectStore.getElem?_insert']
    by_cases hE : tid.toObjId = x
    · subst hE
      simp only [beq_self_eq_true, ↓reduceIte, Option.map_some,
        (SystemState.getTcb?_eq_some_iff st tid t).mp hT]
      rfl
    · simp only [beq_iff_eq, hE, ↓reduceIte]

/-- A thread store on a thread that looks up is the stored state. -/
theorem storeTcbIpcStateAndMessage_eq_stored {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    (h : lookupTcb st tid = some t) (s : ThreadIpcState) (m : Option IpcMessage) :
    storeTcbIpcStateAndMessage st tid s m =
      .ok (storedState tid.toObjId (.tcb (TCB.setIpcState { t with pendingMessage := m } s)) st) :=
  modifyTcb_eq_stored _ h

/-- A thread store's refusal, read on any state of the same kinds. -/
theorem storeTcbIpcStateAndMessage_refusal_of_kinds {sx st : SystemState} (k : kindsAgree sx st)
    (tid : SeLe4n.ThreadId) (s : ThreadIpcState) (m : Option IpcMessage) :
    refusalOf (storeTcbIpcStateAndMessage sx tid s m) =
      if (lookupTcb st tid).isSome then none else some .objectNotFound := by
  rw [storeTcbIpcStateAndMessage_refusal, k.lookupTcb]

/-- Whether a thread blocked on a call. -/
@[inline] def ipcStateIsCall : ThreadIpcState → Bool
  | .blockedOnCall _ => true
  | _ => false

-- Its closed terms belong to the compiled reader it is inlined into, so the
-- image holds none under this name.
set_option compiler.extract_closed false in
/-- **The refusal `endpointReceiveDualOnCore` answers**, read off the state it
is handed.  The rendezvous: the pop's refusal, then (a granting caller and a
supplied reply) whether the caller is the receiver itself, the reply link's,
then whether the receiver is a thread.  The
block path: the cleanup's refusal, the enqueue's, then the reply stash's.  Each
read after a write asks what that write kept (`replyReadsKept`, `kindsAgree`,
`receiveReadsKept`).  With `unbound` the receiver is read as holding no
context, as it is after seL4's return (`maybeReturnSchedContext`), so its
cleanup refuses nothing. -/
@[inline] def dualReceiveRefusal? (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId) (st : SystemState) (unbound : Bool := false) :
    Option KernelError :=
  match st.getEndpoint? endpointId with
  | some ep =>
      match ep.sendQ.head with
      | some sender =>
          match popHeadRefusal? endpointId false st with
          | some e => some e
          | none =>
              match lookupTcb st sender with
              | none => none
              | some senderTcb =>
                  let receiverR : Option KernelError :=
                    if (lookupTcb st receiver).isSome then none else some .objectNotFound
                  if ipcStateIsCall senderTcb.ipcState &&
                      (senderTcb.ipcCanGrant || senderTcb.ipcCanGrantReply) && replyId.isSome then
                    if sender == receiver then some .illegalState else
                    match replyId with
                    | some rid =>
                        match linkCallerReplyRefusal? sender rid st with
                        | some e => some e
                        | none => receiverR
                    | none => receiverR
                  else receiverR
      | none =>
          match cond unbound none (cleanupPreReceiveRefusal? st receiver) with
          | some e => some e
          | none =>
              match enqueueRefusal? endpointId true receiver st with
              | some e => some e
              | none => if st.replyStashValid replyId then none else some .replyCapInvalid
  | none => some (if (st.getObject? endpointId).isSome then .invalidCapability 0 else .objectNotFound)

set_option compiler.extract_closed false in
/-- `dualReceiveRefusal?` with the reply object as its code (`0` for none), so no
`some` cell is built for it. -/
@[inline] def dualReceiveRefusalW? (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyCode : UInt64) (st : SystemState) (unbound : Bool := false) :
    Option KernelError :=
  match st.getEndpoint? endpointId with
  | some ep =>
      match ep.sendQ.head with
      | some sender =>
          match popHeadRefusal? endpointId false st with
          | some e => some e
          | none =>
              match lookupTcb st sender with
              | none => none
              | some senderTcb =>
                  let receiverR : Option KernelError :=
                    if (lookupTcb st receiver).isSome then none else some .objectNotFound
                  if ipcStateIsCall senderTcb.ipcState &&
                      (senderTcb.ipcCanGrant || senderTcb.ipcCanGrantReply) && replyCode != 0 then
                    if sender == receiver then some .illegalState else
                    if replyCode = 0 then receiverR else
                    match linkCallerReplyRefusal? sender ⟨replyCode⟩ st with
                    | some e => some e
                    | none => receiverR
                  else receiverR
      | none =>
          match cond unbound none (cleanupPreReceiveRefusal? st receiver) with
          | some e => some e
          | none =>
              match enqueueRefusal? endpointId true receiver st with
              | some e => some e
              | none => if replyStashValidCode st replyCode then none else some .replyCapInvalid
  | none => some (if (st.getObject? endpointId).isSome then .invalidCapability 0 else .objectNotFound)

theorem dualReceiveRefusalW?_eq (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyCode : UInt64) (st : SystemState) (unbound : Bool) :
    dualReceiveRefusalW? endpointId receiver replyCode st unbound =
      dualReceiveRefusal? endpointId receiver (SeLe4n.ReplyId.ofLinkCode replyCode) st unbound := by
  unfold dualReceiveRefusalW? dualReceiveRefusal?
  rw [replyStashValidCode_eq]
  by_cases h : replyCode = 0
  · simp [h]
  · simp [h, SeLe4n.ReplyId.ofLinkCode]

/-- **The per-core receive refuses exactly as `dualReceiveRefusal?` reads**, on
any state. -/
theorem endpointReceiveDualOnCore_refusal (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (replyId : Option SeLe4n.ReplyId) (c : CoreId)
    (st : SystemState) :
    refusalOf (endpointReceiveDualOnCore endpointId receiver replyId c st).2 =
      dualReceiveRefusal? endpointId receiver replyId st := by
  unfold endpointReceiveDualOnCore dualReceiveRefusal?
  cases hE : st.getEndpoint? endpointId with
  | none => dsimp only; split <;> rfl
  | some ep =>
    have hEp : st.objects[endpointId]? = some (.endpoint ep) := by
      unfold SystemState.getEndpoint? at hE; split at hE <;> simp_all
    dsimp only
    cases hH : ep.sendQ.head with
    | some sender =>
      dsimp only
      have hP := endpointQueuePopHead_refusal endpointId false st
      cases hPop : endpointQueuePopHead endpointId false st with
      | error e => rw [hPop] at hP; rw [← hP]; rfl
      | ok res =>
        obtain ⟨s', sTcb, st1⟩ := res
        rw [hPop] at hP; rw [← hP]
        have hHd : (if false = true then ep.receiveQ else ep.sendQ).head = some sender := hH
        have hEq := endpointQueuePopHead_popped_eq_head _ _ _ _ _ _ _ _ hEp hHd hPop
        have hL := endpointQueuePopHead_popped_tcb_eq_lookup _ _ _ _ _ _ _ _ hEp hHd hPop
        subst hEq
        have kPop := endpointQueuePopHead_replyReadsKept hPop
        dsimp only
        rw [hL]
        dsimp only
        have hS1 : (lookupTcb st1 s').isSome := by rw [kPop.kinds.lookupTcb, hL]; rfl
        obtain ⟨t1, hT1⟩ := Option.isSome_iff_exists.mp hS1
        have hO1 := lookupTcb_some_objects _ _ _ hT1
        cases hI : sTcb.ipcState
        case blockedOnCall epc =>
          dsimp only [ipcStateIsCall]
          simp only [Bool.true_and, ↓reduceIte]
          by_cases hG : ((sTcb.ipcCanGrant || sTcb.ipcCanGrantReply) && replyId.isSome) = true
          · rw [ite_eq_left hG, ite_eq_left hG]
            cases replyId with
            | none => simp at hG
            | some rid =>
              by_cases hA : (s' == receiver) = true
              · rw [ite_eq_left hA, ite_eq_left hA]; rfl
              rw [ite_eq_right hA, ite_eq_right hA]
              rw [storeTcbIpcStateAndMessage_eq_stored hT1]
              dsimp only
              have kS := kindsAgree_storedState (o := .tcb (TCB.setIpcState { t1 with pendingMessage := none }
                (.blockedOnReply endpointId))) hO1 rfl
              have rS := (replyReadsKept_storedState (o := .tcb (TCB.setIpcState { t1 with pendingMessage := none }
                (.blockedOnReply endpointId))) hO1 rfl).trans kPop
              have hLR := linkCallerReply_refusal s' rid (storedState s'.toObjId (.tcb (TCB.setIpcState
                { t1 with pendingMessage := none } (.blockedOnReply endpointId))) st1)
              rw [linkCallerReplyRefusal?_of_replyReadsKept rS] at hLR
              cases hLk : SystemState.linkCallerReply s' rid (storedState s'.toObjId (.tcb (TCB.setIpcState
                  { t1 with pendingMessage := none } (.blockedOnReply endpointId))) st1) with
              | error e => rw [hLk] at hLR; rw [← hLR]; rfl
              | ok res =>
                obtain ⟨⟨⟩, stL⟩ := res
                rw [hLk] at hLR; rw [← hLR]
                dsimp only
                have kL := (linkCallerReply_kindsAgree hLk).trans (kS.trans kPop.kinds)
                have hk := storeTcbIpcStateAndMessage_refusal_of_kinds kL receiver .ready
                  (some (blockedSenderMessage st1 s' sTcb))
                cases hX : storeTcbIpcStateAndMessage stL receiver .ready
                    (some (blockedSenderMessage st1 s' sTcb)) with
                | ok s4 => rw [hX] at hk; exact hk
                | error e => rw [hX] at hk; exact hk
          · rw [ite_eq_right hG, ite_eq_right hG]
            rw [storeTcbIpcStateAndMessage_eq_stored hT1]
            dsimp only
            have kS := kindsAgree_storedState (o := .tcb (TCB.setIpcState { t1 with pendingMessage := none }
              .ready)) hO1 rfl
            have kU := (updateTcb_kindsAgree _ s' (TCB.inactiveAfterCall true)).trans (kS.trans kPop.kinds)
            have hk := storeTcbIpcStateAndMessage_refusal_of_kinds kU receiver .ready
              (some (blockedSenderMessage st1 s' sTcb))
            cases hX : storeTcbIpcStateAndMessage ((storedState s'.toObjId (.tcb (TCB.setIpcState
                { t1 with pendingMessage := none } .ready)) st1).updateTcb s' (TCB.inactiveAfterCall true))
                receiver .ready (some (blockedSenderMessage st1 s' sTcb)) with
            | ok s4 => rw [hX] at hk; exact hk
            | error e => rw [hX] at hk; exact hk
        all_goals
          dsimp only [ipcStateIsCall]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [storeTcbIpcStateAndMessage_eq_stored hT1]
          dsimp only
          have kS := kindsAgree_storedState (o := .tcb (TCB.setIpcState { t1 with pendingMessage := none }
            .ready)) hO1 rfl
          have kW := (wakeThread_kindsAgree (storedState s'.toObjId (.tcb (TCB.setIpcState
            { t1 with pendingMessage := none } .ready)) st1) s' c).trans (kS.trans kPop.kinds)
          have hk := storeTcbIpcStateAndMessage_refusal_of_kinds kW receiver .ready
            (some (blockedSenderMessage st1 s' sTcb))
          cases hX : storeTcbIpcStateAndMessage (wakeThread (storedState s'.toObjId (.tcb (TCB.setIpcState
              { t1 with pendingMessage := none } .ready)) st1) s' c).1
              receiver .ready (some (blockedSenderMessage st1 s' sTcb)) with
          | ok s4 => rw [hX] at hk; exact hk
          | error e => rw [hX] at hk; exact hk
    | none =>
      dsimp only [cond]
      have hC := cleanupPreReceiveDonationMigrated_refusal st receiver
      cases hCl : cleanupPreReceiveDonationMigrated st receiver with
      | error e => rw [hCl] at hC; rw [← hC]; rfl
      | ok stC =>
        rw [hCl] at hC; rw [← hC]
        dsimp only
        have kC := cleanupPreReceiveDonationMigrated_receiveReadsKept hCl
        have hQ := endpointQueueEnqueue_refusal endpointId true receiver stC
        rw [enqueueRefusal?_of_receiveReadsKept kC] at hQ
        cases hEn : endpointQueueEnqueue endpointId true receiver stC with
        | error e => rw [hEn] at hQ; rw [← hQ]; rfl
        | ok st' =>
          rw [hEn] at hQ; rw [← hQ]
          dsimp only
          obtain ⟨hRc, rEn⟩ := endpointQueueEnqueue_ok hEn
          have hR' : (lookupTcb st' receiver).isSome := by rw [rEn.kinds.lookupTcb]; exact hRc
          obtain ⟨t', hT'⟩ := Option.isSome_iff_exists.mp hR'
          rw [storeTcbIpcStateAndMessage_eq_stored hT']
          dsimp only
          have hG : (storedState receiver.toObjId (.tcb (TCB.setIpcState { t' with pendingMessage := none }
              (.blockedOnReceive endpointId))) st').getTcb? receiver =
              some (TCB.setIpcState { t' with pendingMessage := none } (.blockedOnReceive endpointId)) := by
            unfold SystemState.getTcb?; rw [storedState_getElem?]; simp
          rw [hG]
          dsimp only
          by_cases hV : st.replyStashValid replyId = true
          · rw [ite_eq_left hV, ite_eq_left hV, (storeObject_eq_storedState _ _ _)]; rfl
          · rw [ite_eq_right hV, ite_eq_right hV]; rfl

end SeLe4n.Kernel
