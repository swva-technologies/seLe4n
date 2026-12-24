/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyDonatedInPlace
import SeLe4n.Kernel.IPC.Operations.UnheldContextPopInPlace

/-!
# The reply to a caller recording no server, written in place

WS-ZA ZA6.34: a caller whose server was finalised is blocked on its reply with
no server recorded (seL4-MCS's `finaliseCap` → `schedContext_unbindTCB`, which
leaves the callers blocked), and a holder of the reply capability may still
answer it (`doReplyTransfer`).  The reply leg wakes the caller and consumes its
reply object (`storeReplyLegReady`);
then, where the reply object heads a context no thread holds, `reply_pop` hands
the context to the caller (`returnUnheldSchedContextInPlace`, settled on the
caller's home core).  Every refusal is ruled out before the first write
(`replyUnheldPopsInPlace`), the pop's own gate is carried across the reply leg
(`unheldPopsInPlace_transport`), and the result is proven equal to the
specification (`replyUnheldPopsInPlace_pop`).  The fault answer and the
capability-transferring reply run these writes; the plain reply writes through
the written pop of every shape (`ReplyPopDelivered`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood SeLe4n.Kernel.Concurrency

section ReplyLeg

end ReplyLeg

section UnheldGate

/-- **A reply to a caller recording no server whose pop may write in place**,
read on the pre-state: the caller `c` an unreserved thread, its slot and its
reply object's local, the reply object heading the stack of context `s` (the
context naming it back), and the unheld pop's own gate passing there
(`unheldPopsInPlace`).  Every read is a code, so the test builds nothing. -/
@[inline] def replyUnheldPopsInPlace (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) : Bool :=
  !c.isReserved &&
  storeLeavesIndexAndTypes st c.toObjId .tcb &&
  st.objects.findsKey c.toObjId &&
  storeLeavesIndexAndTypes st rid.toObjId .reply &&
  st.objects.findsKey rid.toObjId &&
  (match st.getReply? rid with
   | some rp =>
     match rp.next with
     | some (.head s) =>
       (match st.getSchedContext? s with
        | some sc =>
          match sc.scReply with
          | some h => h.word == rid.word
          | none => false
        | none => false) &&
       unheldPopsInPlace st s c
     | _ => false
   | none => false)

/-- **The unheld pop's gate is carried to a state that agrees off a thread and
a reply**: where `T` agrees with `st` off the caller `c` and the reply object
`rid` (up to run-queue links), keeps every slot's index, type and place, keeps
the caller's binding code and the reply object's links, the gate that passes on
`st` passes on `T`. -/
theorem unheldPopsInPlace_transport {st T : SystemState} {s : SeLe4n.SchedContextId}
    {c : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {ct : TCB} {rp : Reply}
    (hT : st.getTcb? c = some ct) (hRp : st.getReply? rid = some rp)
    (hView : ∀ x, x ≠ c.toObjId → x ≠ rid.toObjId →
      (T.objects[x]?).map KernelObject.withoutRunLinks =
        (st.objects[x]?).map KernelObject.withoutRunLinks)
    (hLT : ∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
      storeLeavesIndexAndTypes T id ty = true)
    (hFT : ∀ k, T.objects.findsKey k = st.objects.findsKey k)
    (hTC : ∃ t, T.getTcb? c = some t ∧ t.scBindingScCode = ct.scBindingScCode)
    (hTR : ∃ r, T.getReply? rid = some r ∧ r.next = rp.next ∧ r.prev = rp.prev)
    (hHead : rp.next = some (.head s))
    (hG : unheldPopsInPlace st s c = true) : unheldPopsInPlace T s c = true := by
  have hTo : st.objects[c.toObjId]? = some (.tcb ct) := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  have hRo : st.objects[rid.toObjId]? = some (.reply rp) :=
    (SystemState.getReply?_eq_some_iff _ _ _).mp hRp
  obtain ⟨t, hTt, hTb⟩ := hTC
  obtain ⟨r, hTr, hRn, hRpv⟩ := hTR
  unfold unheldPopsInPlace at hG ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hG ⊢
  obtain ⟨⟨⟨⟨⟨hCRes, hLC⟩, hLsc⟩, hFsc⟩, hCm⟩, hM⟩ := hG
  refine ⟨⟨⟨⟨⟨hCRes, hLT hLC⟩, hLT hLsc⟩, (hFT _).trans hFsc⟩, ?_⟩, ?_⟩
  · rw [hTt]; rw [hT] at hCm; show (t.scBindingScCode == 0) = true; rw [hTb]; exact hCm
  cases hScg : st.getSchedContext? s with
  | none => rw [hScg] at hM; cases hM
  | some sc =>
  rw [hScg] at hM
  have hScO : st.objects[s.toObjId]? = some (.schedContext sc) :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hScg
  have hScC : s.toObjId ≠ c.toObjId := fun e => by rw [e, hTo] at hScO; cases hScO
  have hScR : s.toObjId ≠ rid.toObjId := fun e => by rw [e, hRo] at hScO; cases hScO
  have hScT : T.getSchedContext? s = some sc := (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr
    (agreeAt_of_not_tcb (hView _ hScC hScR) (fun _ e => by cases e) hScO)
  rw [hScT]
  dsimp only at hM ⊢
  simp only [Bool.and_eq_true] at hM ⊢
  obtain ⟨hBT, hM⟩ := hM
  refine ⟨hBT, ?_⟩
  cases hSr : sc.scReply with
  | none => rw [hSr] at hM; cases hM
  | some h =>
  rw [hSr] at hM
  dsimp only at hM ⊢
  simp only [Bool.and_eq_true] at hM ⊢
  obtain ⟨⟨hLh, hFh⟩, hM⟩ := hM
  refine ⟨⟨hLT hLh, (hFT _).trans hFh⟩, ?_⟩
  -- The head reply on `T`: the answered reply object itself, or untouched.
  obtain ⟨hp, hHp, hpN, hpP⟩ : ∃ hp, st.getReply? h = some hp ∧
      (∃ hp', T.getReply? h = some hp' ∧ hp'.next = hp.next ∧ hp'.prev = hp.prev) ∧ True := by
    cases hHg : st.getReply? h with
    | none => rw [hHg] at hM; cases hM
    | some hp =>
      refine ⟨hp, rfl, ?_, trivial⟩
      by_cases hhr : h = rid
      · subst hhr
        rw [hRp] at hHg; cases hHg
        exact ⟨r, hTr, hRn, hRpv⟩
      · have hHo : st.objects[h.toObjId]? = some (.reply hp) :=
          (SystemState.getReply?_eq_some_iff _ _ _).mp hHg
        have hhc : h.toObjId ≠ c.toObjId := fun e => by rw [e, hTo] at hHo; cases hHo
        have hhr' : h.toObjId ≠ rid.toObjId := fun e => hhr (SeLe4n.ReplyId.toObjId_injective _ _ e)
        exact ⟨hp, (SystemState.getReply?_eq_some_iff _ _ _).mpr
          (agreeAt_of_not_tcb (hView _ hhc hhr') (fun _ e => by cases e) hHo), rfl, rfl⟩
  obtain ⟨hp', hTh, hN', hP'⟩ := hpN
  rw [hHp] at hM
  rw [hTh]
  dsimp only at hM ⊢
  simp only [Bool.and_eq_true] at hM ⊢
  obtain ⟨hMn, hMp⟩ := hM
  rw [hN', hP']
  refine ⟨hMn, ?_⟩
  cases hPv : hp.prev with
  | none => rfl
  | some b =>
  rw [hPv] at hMp
  dsimp only at hMp ⊢
  simp only [Bool.and_eq_true] at hMp ⊢
  obtain ⟨⟨⟨hbne, hLb⟩, hFb⟩, hBm⟩ := hMp
  refine ⟨⟨⟨hbne, hLT hLb⟩, (hFT _).trans hFb⟩, ?_⟩
  cases hBg : st.getReply? b with
  | none => rw [hBg] at hBm; cases hBm
  | some bR =>
  rw [hBg] at hBm
  have hBO : st.objects[b.toObjId]? = some (.reply bR) :=
    (SystemState.getReply?_eq_some_iff _ _ _).mp hBg
  have hbc : b.toObjId ≠ c.toObjId := fun e => by rw [e, hTo] at hBO; cases hBO
  -- `b` names a frame above it, and the answered reply object heads a context.
  have hbr : b.toObjId ≠ rid.toObjId := by
    intro e
    have hbe : b = rid := SeLe4n.ReplyId.toObjId_injective _ _ e
    subst hbe
    rw [hRp] at hBg; cases hBg
    dsimp only at hBm
    rw [hHead] at hBm
    simp at hBm
  rw [(SystemState.getReply?_eq_some_iff _ _ _).mpr
    (agreeAt_of_not_tcb (hView _ hbc hbr) (fun _ e => by cases e) hBO)]
  dsimp only at hBm ⊢
  simp only [Bool.and_eq_true] at hBm ⊢
  obtain ⟨⟨hBN, hBC⟩, hOut⟩ := hBm
  refine ⟨⟨hBN, hBC⟩, ?_⟩
  revert hOut
  generalize bR.callerCode = k
  intro hOut
  by_cases ho : k = 0
  · simp [outerCallerAcceptableCode, ho]
  · simp only [outerCallerAcceptableCode, ho, ↓reduceIte, Bool.and_eq_true] at hOut ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hOut
    refine ⟨⟨h1, h2⟩, ?_⟩
    have hoc : (⟨k⟩ : SeLe4n.ThreadId).toObjId ≠ c.toObjId := fun e => by
      have := SeLe4n.ThreadId.toObjId_injective _ _ e
      rw [← this] at h1; simp at h1
    have hor : (⟨k⟩ : SeLe4n.ThreadId).toObjId ≠ rid.toObjId := fun e => by
      unfold outerTestAt at h3
      rw [(show st.getTcb? ⟨k⟩ = none from by
        unfold SystemState.getTcb?; rw [e, hRo])] at h3
      cases h3
    rw [outerTestAt_of_view (hView _ hoc hor)]; exact h3

end UnheldGate

section UnheldPopMoves

/-- **The unheld pop commutes with a delivery**, to the recipient it binds or to
any other thread: the pop reads the recipient's priority, deadline, domain and
budget, none of which a delivery writes. -/
theorem returnUnheldSchedContextInPlace_msg (r : SeLe4n.ThreadId)
    (ρ : SeLe4n.RegisterFile → SeLe4n.RegisterFile) (μ : Option IpcMessage → Option IpcMessage)
    (π : UInt64 → UInt64) (st : SystemState) (owner : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) :
    returnUnheldSchedContextInPlace (st.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) owner scId =
      (returnUnheldSchedContextInPlace st owner scId).mapTcbInPlace r
        (TCB.withMessageSlots ρ μ π) := by
  have hPop : ∀ x : Reply, popOuterCode (st.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) x =
      popOuterCode st x := by
    intro x; unfold popOuterCode; simp only [SystemState.getReply?_mapTcbInPlace]
  unfold returnUnheldSchedContextInPlace
  simp only [Reply.ofLinkCode_prevCode, Reply.ofCodes_nextCodes]
  simp only [SystemState.getSchedContext?_mapTcbInPlace, SystemState.getReply?_mapTcbInPlace,
    hasSufficientBudget_msg, hPop]
  cases st.getSchedContext? scId with
  | none => rfl
  | some sc =>
    try dsimp only
    cases sc.scReply with
    | none => rfl
    | some hr =>
      try dsimp only
      cases st.getReply? hr with
      | none => rfl
      | some rr =>
        try dsimp only
        rcases getTcb?_msg_cases r ρ μ π st owner with h | ⟨_, h⟩ <;> rw [h] <;>
          cases st.getTcb? owner <;> (try simp only [Option.map_none]) <;>
          try (with_reducible rfl)
        all_goals
          try simp only [Option.map_some, TCB.withMessageSlots_priority,
            TCB.withMessageSlots_domain, deadline_withMessageSlots,
            hasSufficientBudget_withMessageSlots]
          try dsimp only
          cases rr.prev with
          | none =>
            try dsimp only
            rw [updateSchedContext_msg r ρ μ π _ _ _,
              modifyObject_msg r ρ μ _ _ _
                (fun o => by cases o <;> rfl),
              updateTcb_msg r ρ μ π _ owner _ ?_,
              markCandidacyGainFor_msg, markKeyChangeParts_msg]
            all_goals (repeat (first | (intro _ _; rfl)))
          | some b =>
            try dsimp only
            rw [updateSchedContext_msg r ρ μ π _ _ _,
              modifyObject_msg r ρ μ _ _ _
                (fun o => by cases o <;> rfl),
              modifyObject_msg r ρ μ _ _ _ (fun o => by cases o <;> rfl),
              updateTcb_msg r ρ μ π _ owner _ ?_,
              markCandidacyGainFor_msg, markKeyChangeParts_msg]
            all_goals (repeat (first | (intro _ _; rfl)))

end UnheldPopMoves

section UnheldReplyDelivered

/-- **The gate carries the pop across the reply leg**: under
`replyUnheldPopsInPlace` the reply object heads the stack of context `scId` (the
code the arm reads), and on the state the reply leg leaves (its writes, the
caller holding message `msg`) the reply's donation step is the in-place unheld
pop, settled on the caller's home core read on the pre-state. -/
theorem replyUnheldPopsInPlace_pop (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (msg : IpcMessage) (ct : TCB)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hG : replyUnheldPopsInPlace st c rid = true) :
    ∃ rp scId, st.objects[rid.toObjId]? = some (.reply rp) ∧ rp.next = some (.head scId) ∧
      replyHeadContextCode st rid = scId.word ∧
      c.isReserved = false ∧
      storeLeavesIndexAndTypes st c.toObjId .tcb = true ∧
      st.objects.findsKey c.toObjId = true ∧
      storeLeavesIndexAndTypes st rid.toObjId .reply = true ∧
      st.objects.findsKey rid.toObjId = true ∧
      replyRecvPopDonation rid c ((storeReplyLegReady st c rid).mapTcbInPlace c (holdMessage msg)) =
        .ok (none, SchedContextOps.settleReturnedContext
          (returnUnheldSchedContextInPlace
            ((storeReplyLegReady st c rid).mapTcbInPlace c (holdMessage msg)) c scId)
          (determineTargetCore st c) scId) ∧
      (∀ (keep : Bool) (core : CoreId) (cv : SeLe4n.ValidThreadId), cv.val = c →
        applyReplyDonationOnCore
            ((storeReplyLegReady st c rid).mapTcbInPlace c (holdMessage msg)) rid cv
            (determineTargetCore
              ((storeReplyLegReady st c rid).mapTcbInPlace c (holdMessage msg)) c) keep core =
          .ok (SchedContextOps.settleReturnedContext
            (returnUnheldSchedContextInPlace
              ((storeReplyLegReady st c rid).mapTcbInPlace c (holdMessage msg)) c scId)
            (determineTargetCore st c) scId)) := by
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  unfold replyUnheldPopsInPlace at hG
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hG
  obtain ⟨⟨⟨⟨⟨hCRes, hLC⟩, hFC⟩, hLR⟩, hFR⟩, hM⟩ := hG
  cases hRg : st.getReply? rid with
  | none => rw [hRg] at hM; cases hM
  | some rp =>
  rw [hRg] at hM
  dsimp only at hM
  have hRp : st.objects[rid.toObjId]? = some (.reply rp) :=
    (SystemState.getReply?_eq_some_iff _ _ _).mp hRg
  cases hN : rp.next with
  | none => rw [hN] at hM; cases hM
  | some l =>
  cases l with
  | frame _ => rw [hN] at hM; cases hM
  | head scId =>
  rw [hN] at hM
  dsimp only at hM
  simp only [Bool.and_eq_true] at hM
  obtain ⟨hSm, hU⟩ := hM
  cases hScg : st.getSchedContext? scId with
  | none => rw [hScg] at hSm; cases hSm
  | some sc =>
  rw [hScg] at hSm
  dsimp only at hSm
  have hHead : sc.scReply = some rid := by
    revert hSm
    cases sc.scReply with
    | none => intro h; cases h
    | some h =>
      intro e
      have : h = rid := by cases h; cases rid; simp only [beq_iff_eq] at e; subst e; rfl
      rw [this]
  have hBT : sc.boundThreadCode = 0 := by
    have hU' := hU
    unfold unheldPopsInPlace at hU'
    rw [hScg] at hU'
    simp only [Bool.and_eq_true] at hU'
    exact beq_iff_eq.mp hU'.2.1
  have hScO : st.objects[scId.toObjId]? = some (.schedContext sc) :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hScg
  refine ⟨rp, scId, hRp, hN, by simp only [replyHeadContextCode, hRg, hN],
    hCRes, hLC, hFC, hLR, hFR, ?_⟩
  -- The state after the reply leg, against the pre-state.
  have hRc : rid.toObjId ≠ c.toObjId := fun e => by rw [e, hT] at hRp; cases hRp
  generalize hS1 : storeReplyLegReady st c rid = S1
  have hUc : replyFrameUncut st rid := replyFrameUncut_of_head hRp hN
  have hAg := fun x hx hy => hS1 ▸ storeReplyLegReady_agree st c rid ct hTc hFC hUc x hx hy
  have hHold : ∀ x, x ≠ c.toObjId →
      (S1.mapTcbInPlace c (holdMessage msg)).objects[x]? = S1.objects[x]? := fun x hx => by
    rw [SystemState.objects_mapTcbInPlace, if_neg (fun h => hx (beq_iff_eq.mp h).symm)]
  have hK : S1.objectsKeepFinds st := hS1 ▸ storeReplyLegReady_keepsFinds st c rid hFC
  obtain ⟨tc1, htc1, hc1⟩ := hS1 ▸ storeReplyLegReady_callerView st c rid ct hTc hFC hRc
  have hR1 : S1.objects[rid.toObjId]? = some (.reply rp.consumed) :=
    hS1 ▸ storeReplyLegReady_reply st c rid ct rp hTc hFC hRp hRc hUc
  generalize hTdef : S1.mapTcbInPlace c (holdMessage msg) = T
  have hTC : T.objects[c.toObjId]? = some (.tcb (holdMessage msg tc1)) := by
    rw [← hTdef, SystemState.objects_mapTcbInPlace, if_pos (beq_self_eq_true _), htc1]; rfl
  have hView : ∀ x, x ≠ c.toObjId → x ≠ rid.toObjId →
      (T.objects[x]?).map KernelObject.withoutRunLinks =
        (st.objects[x]?).map KernelObject.withoutRunLinks := fun x hx hy => by
    rw [← hTdef, hHold _ hx]; exact hAg x hx hy
  have hTR : T.objects[rid.toObjId]? = some (.reply rp.consumed) := by
    rw [← hTdef, hHold _ hRc]; exact hR1
  have hV : ∀ x, T.getObjectType? x = st.getObjectType? x := by
    intro x
    by_cases hxc : x = c.toObjId
    · subst hxc; unfold SystemState.getObjectType?
      rw [hTC, (SystemState.getTcb?_eq_some_iff _ _ _).mp hTc]; rfl
    · by_cases hxr : x = rid.toObjId
      · subst hxr; unfold SystemState.getObjectType?; rw [hTR, hRp]; rfl
      · exact getObjectType?_of_view (hView x hxc hxr)
  have hLT : ∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
      storeLeavesIndexAndTypes T id ty = true := fun h => storeLeavesIndexAndTypes_of_frame hV h
  have hFT : ∀ k, T.objects.findsKey k = st.objects.findsKey k := fun k => by
    rw [← hTdef]; exact ((SystemState.mapTcbInPlace_keepsFinds _ _ _).trans hK) k
  have hRT : T.getReply? rid = some rp.consumed := (SystemState.getReply?_eq_some_iff _ _ _).mpr hTR
  have hNextC : rp.consumed.next = some (.head scId) := by simp only [Reply.consumed, hN]
  have hPrevC : rp.consumed.prev = rp.prev := by simp only [Reply.consumed, hN]
  have hScC : scId.toObjId ≠ c.toObjId := fun e => by rw [e, hT] at hScO; cases hScO
  have hScR : scId.toObjId ≠ rid.toObjId := fun e => by rw [e, hRp] at hScO; cases hScO
  have hScT : T.getSchedContext? scId = some sc := (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr
    (agreeAt_of_not_tcb (hView _ hScC hScR) (fun _ e => by cases e) hScO)
  have hOT : T.getTcb? c = some (holdMessage msg tc1) := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hTC
  have hBC : (holdMessage msg tc1).scBindingScCode = ct.scBindingScCode := by
    have h := congrArg TCB.scBindingScCode hc1; exact h
  have hUT : unheldPopsInPlace T scId c = true :=
    unheldPopsInPlace_transport hTc hRg hView hLT hFT
      ⟨holdMessage msg tc1, hOT, hBC⟩
      ⟨rp.consumed, hRT, by rw [hNextC, hN], hPrevC⟩ hN hU
  have hCtx : replyFrameHeadContext? T rid = some scId := by
    unfold replyFrameHeadContext?
    rw [hRT]
    simp only [hNextC, hScT, hHead, beq_self_eq_true, ↓reduceIte]
  have hHolder : replyFrameHeadHolder? T rid = none := by
    unfold replyFrameHeadHolder?
    rw [hCtx]
    simp only [hScT, Option.bind_some, SchedContext.boundThread, hBT]
    rfl
  have hDT : determineTargetCore T c = determineTargetCore st c := by
    have e : tc1.cpuAffinity = ct.cpuAffinity := by
      have h := congrArg TCB.cpuAffinity hc1; exact h
    unfold determineTargetCore
    rw [hOT, hTc]
    show (match tc1.cpuAffinity with | some c' => c' | none => bootCoreId) = _
    rw [e]
    rfl
  have hPopT : popUnheldReplyHead T rid c (determineTargetCore T c) =
      .ok (SchedContextOps.settleReturnedContext (returnUnheldSchedContextInPlace T c scId)
        (determineTargetCore st c) scId) := by
    rw [hDT, popUnheldReplyHead_eq_impl]
    unfold popUnheldReplyHeadImpl
    rw [hCtx]
    simp only [hUT, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · unfold replyRecvPopDonation
    rw [hHolder]
    simp only [hPopT]
  intro keep core cv hcv
  subst hcv
  unfold applyReplyDonationOnCore
  rw [hHolder]
  simp only []
  exact hPopT

end UnheldReplyDelivered

end SeLe4n.Kernel
