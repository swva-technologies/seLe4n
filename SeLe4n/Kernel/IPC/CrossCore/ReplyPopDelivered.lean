/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReplyPopWritten
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyHeldInPlace
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyUnheldInPlace
import SeLe4n.Kernel.IPC.CrossCore.ReplyUnheldPopFrame

/-!
# A reply on every reply-stack shape, delivered in place

The reply leg's writes, the written pop (`replyPopWritten`, equal to the
specification's pop wherever the pop's refusal read on the entry state answers
nothing), and the frame written into the
caller's saved registers.  `endpointReplyCrossCoreDispatch_written` states the
dispatch; `replyTransferChecked_popWritten` and
`replyTransferChecked_popWritten` state the checked transfer the reply
arm routes to `performReplyPopDelivered` / `performReplyPopDelivered`.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model SeLe4n.Kernel.Concurrency

section ReplyPopLeg

/-- The reply leg makes no Reply where there was none. -/
theorem storeReplyLeg_getReply?_none (st : SystemState) (c : SeLe4n.ThreadId) (ct : TCB)
    (rid : SeLe4n.ReplyId) (msg : IpcMessage)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hN : st.getReply? rid = none) :
    ((storeReplyLeg st c rid msg)).getReply? rid = none := by
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hFC : st.objects.findsKey c.toObjId = true := ObjectStore.findsKey_of_getElem? hT
  have hReady : (callReceiverTcb msg ct).ipcState = .ready := by simp [callReceiverTcb]
  have hW := replyLegWake_getReply? st c ct (callReceiverTcb msg) hTc hFC hReady rid
  rw [hN] at hW
  have hT1 := updateTcb_getTcb?_self_of_findsKey (callReceiverTcb msg) hTc hFC
  have hF1 : (st.updateTcb c (callReceiverTcb msg)).objects.findsKey c.toObjId = true := by
    rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _]
    exact (SystemState.mapTcbInPlace_keepsFinds _ _ _ _).trans hFC
  have hA2 := enqueueRunnableOnCore_agree_of_findsKey _
    (determineTargetCore (st.updateTcb c (callReceiverTcb msg)) c) c _ hT1 hReady hF1
  obtain ⟨ct2, hO2c, -⟩ := hA2.get_tcb ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT1)
  unfold storeReplyLeg; dsimp only
  generalize enqueueRunnableOnCore (st.updateTcb c (callReceiverTcb msg))
    (determineTargetCore (st.updateTcb c (callReceiverTcb msg)) c) c = W at hW hO2c
  have hNW : ∀ r, W.objects[rid.toObjId]? ≠ some (.reply r) := fun r e => by
    rw [(SystemState.getReply?_eq_some_iff _ _ _).mpr e] at hW; cases hW
  have hCut : cutReplyFrameOutOrSelfInPlace W rid = W := by
    unfold cutReplyFrameOutOrSelfInPlace; rw [hW]
  rw [hCut, modifyObject_replyConsumedObject_of_not_reply hNW]
  have hFW : W.objects.findsKey c.toObjId = true := ObjectStore.findsKey_of_getElem? hO2c
  have hTW : W.getTcb? c = some ct2 := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hO2c
  generalize hU : W.updateTcb c (fun t => { t with replyObjectCode := 0 }) = U
  have hNU : U.getReply? rid = none := by
    cases hUr : U.getReply? rid with
    | none => rfl
    | some r =>
      exfalso
      have hUo := (SystemState.getReply?_eq_some_iff _ _ _).mp hUr
      by_cases hk : c.toObjId = rid.toObjId
      · have h0 := updateTcb_getTcb?_self_of_findsKey (fun t => { t with replyObjectCode := 0 }) hTW hFW
        rw [hU, SystemState.getTcb?_eq_some_iff, hk, hUo] at h0; cases h0
      · rw [← hU, updateTcb_get?_ne_of_findsKey _ hTW hFW hk] at hUo
        exact hNW r hUo
  cases hR : (U).getReply? rid with
  | none => rfl
  | some r =>
    have h1 := (SystemState.getReply?_eq_some_iff _ _ _).mp hR
    rw [hR] at hNU; cases hNU

/-- The pop after the leg on a present reply object refuses nothing where the
pop's refusal, read on the entry state, answers nothing. -/
private theorem replyPopRefusal?_leg_none_of_reply (st : SystemState) (c : SeLe4n.ThreadId) (ct : TCB)
    (rid : SeLe4n.ReplyId) (rp : Reply) (msg : IpcMessage)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hRo : st.objects[rid.toObjId]? = some (.reply rp))
    (hPre : replyPopRefusalPre? st rid c = none) :
    replyPopRefusal? ((storeReplyLeg st c rid msg)) rid c = none := by
  cases hH : replyFrameHeadContext? st rid with
  | none =>
    have h := storeReplyLeg_headContext_none st c ct rid rp msg hT hRo hH
    unfold replyPopRefusal?
    rw [replyFrameHeadHolder?_of_no_head _ _ h, h]
  | some s =>
    obtain ⟨r, _, hRp, hN, _, _⟩ := replyFrameHeadContext?_eq_some hH
    have hRp' : st.getReply? rid = some rp := (SystemState.getReply?_eq_some_iff _ _ _).mpr hRo
    rw [hRp'] at hRp
    have hrr : rp = r := Option.some.inj hRp
    rw [← hrr] at hN
    have hK := storeReplyLeg_popReadsKept st c ct rid rp msg s hT hRo hN
    have hRid : ∀ x, st.getReply? rid = some x → ∀ f, x.next ≠ some (.frame f) := by
      intro x hx f; rw [hRp'] at hx; cases hx; rw [hN]; simp
    rw [hK.replyPopRefusal? hRid, hPre]

/-- **The pop after the reply leg refuses nothing** where the pop's refusal,
read on the entry state, answers nothing: on a present reply object as read
there, and on a missing one, which the leg leaves missing. -/
theorem replyPopRefusal?_leg_none (st : SystemState) (c : SeLe4n.ThreadId) (ct : TCB)
    (rid : SeLe4n.ReplyId) (msg : IpcMessage)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hPre : replyPopRefusalPre? st rid c = none) :
    replyPopRefusal? ((storeReplyLeg st c rid msg)) rid c = none := by
  cases hN : st.getReply? rid with
  | some rp =>
    exact replyPopRefusal?_leg_none_of_reply st c ct rid rp msg hT
      ((SystemState.getReply?_eq_some_iff _ _ _).mp hN) hPre
  | none =>
    have h := storeReplyLeg_getReply?_none st c ct rid msg hT hN
    have hC : replyFrameHeadContext? ((storeReplyLeg st c rid msg))
        rid = none := by unfold replyFrameHeadContext?; rw [h]
    unfold replyPopRefusal?
    rw [replyFrameHeadHolder?_of_no_head _ _ hC, hC]

/-- The state the reply's dispatch commits where its pop refuses nothing: the
leg's writes, then the written pop settled on the caller's home. -/
noncomputable def replyDispatchWritten (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (msg : IpcMessage)
    (core : CoreId) (keep : Bool) : SystemState :=
  let S1 := (storeReplyLeg st c rid msg)
  replyPopWritten S1 rid c (determineTargetCore S1 c) keep core

/-- **The reply's dispatch, written**: where the pop's refusal read on the entry
state answers nothing, the dispatch commits `replyDispatchWritten`. -/
theorem endpointReplyCrossCoreDispatch_written (st : SystemState)
    (replier c : SeLe4n.ThreadId)
    (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId) (msg : IpcMessage)
    (core : Concurrency.CoreId) (keep : Bool) (cv : SeLe4n.ValidThreadId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false)
    (hLC : storeLeavesIndexAndTypes st c.toObjId .tcb = true)
    (hCV : SeLe4n.ThreadId.toValid? c = some cv)
    (hPre : replyPopRefusalPre? st rid c = none) :
    ∃ sgi, endpointReplyCrossCoreDispatch replier c msg core st keep =
      (replyDispatchWritten st c rid msg core keep, .ok sgi) := by
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hcv : cv.val = c := SeLe4n.ThreadId.toValid?_some_val_eq c cv hCV
  have hPop : ∀ home, applyReplyDonationOnCore
      ((storeReplyLeg st c rid msg)) rid cv home keep core =
        .ok (replyPopWritten ((storeReplyLeg st c rid msg))
          rid c home keep core) := by
    intro home
    have h := applyReplyDonationOnCore_written
      ((storeReplyLeg st c rid msg)) rid cv home keep core
      (by rw [hcv]; exact replyPopRefusal?_leg_none st c ct rid msg hT hPre)
    rw [h, hcv]
  have hAns : answeredReplyObject? st c = some rid := by
    simp [answeredReplyObject?, hTc, hRO]
  unfold endpointReplyCrossCoreDispatch replyDispatchWritten
  rw [replyOnCore_eq_storeLegAll st replier c ct ep rid msg core hSz hT hIpc hRO hCRes
    hLC]
  dsimp only
  rw [hAns]
  simp only [hCV, hPop]; exact ⟨_, rfl⟩

end ReplyPopLeg

section PopWrittenMsg
variable (r : SeLe4n.ThreadId) (ρ : SeLe4n.RegisterFile → SeLe4n.RegisterFile)
  (μ : Option IpcMessage → Option IpcMessage) (π : UInt32 → UInt32)

theorem severUnheldSchedContextInPlace_msg (st : SystemState) (scId : SeLe4n.SchedContextId) :
    severUnheldSchedContextInPlace (st.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) scId =
      (severUnheldSchedContextInPlace st scId).mapTcbInPlace r (TCB.withMessageSlots ρ μ π) := by
  unfold severUnheldSchedContextInPlace
  simp only [Reply.ofLinkCode_prevCode, Reply.ofCodes_nextCodes]
  simp only [SystemState.getSchedContext?_mapTcbInPlace, SystemState.getReply?_mapTcbInPlace]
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
        cases rr.prev with
        | none =>
          try dsimp only
          rw [updateSchedContext_msg r ρ μ π _ _ _,
            modifyObject_msg r ρ μ _ _ _ (fun o => by cases o <;> rfl)]
        | some b =>
          try dsimp only
          rw [updateSchedContext_msg r ρ μ π _ _ _,
            modifyObject_msg r ρ μ _ _ _ (fun o => by cases o <;> rfl),
            modifyObject_msg r ρ μ _ _ _ (fun o => by cases o <;> rfl)]

theorem recipientAcceptableCode_msg (st : SystemState) (c : SeLe4n.ThreadId) :
    recipientAcceptableCode (st.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) c =
      recipientAcceptableCode st c := by
  unfold recipientAcceptableCode
  rcases getTcb?_msg_cases r ρ μ π st c with h | ⟨_, h⟩ <;> rw [h] <;>
    cases st.getTcb? c <;> rfl

/-- **The written pop commutes with a message write to any thread.** -/
theorem replyPopWritten_msg (st : SystemState) (rid : SeLe4n.ReplyId) (c : SeLe4n.ThreadId)
    (home : CoreId) (keep : Bool) (core : CoreId) :
    replyPopWritten (st.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) rid c home keep core =
      (replyPopWritten st rid c home keep core).mapTcbInPlace r (TCB.withMessageSlots ρ μ π) := by
  unfold replyPopWritten
  simp only [SystemState.getSchedContext?_mapTcbInPlace, SystemState.getReply?_mapTcbInPlace,
    recipientAcceptableCode_msg]
  cases st.getReply? rid with
  | none => rfl
  | some rp =>
    dsimp only
    rcases rp.next with _ | ⟨_ | s⟩
    · rfl
    · rfl
    dsimp only
    cases st.getSchedContext? s with
    | none => rfl
    | some sc =>
      dsimp only
      cases sc.scReply with
      | none => rfl
      | some h =>
        dsimp only
        by_cases hT : (h.word == rid.word) = true
        · simp only [hT, ↓reduceIte]
          by_cases hk0 : sc.boundThreadCode = 0
          · simp only [hk0, ↓reduceIte]
            by_cases hA : recipientAcceptableCode st c = true
            · simp only [hA, ↓reduceIte]
              rw [returnUnheldSchedContextInPlace_msg, settleReturnedContext_msg]
            · simp only [hA, Bool.false_eq_true, ↓reduceIte]
              rw [severUnheldSchedContextInPlace_msg]
          · simp only [hk0, ↓reduceIte]
            by_cases hA : recipientAcceptableCode st c = true
            · simp only [hA, ↓reduceIte]
              exact replyDonationPopInPlace_msg r ρ μ π st c _ s home keep core
            · simp only [hA, Bool.false_eq_true, ↓reduceIte]
              exact keepDonatedSchedContextInPlace_msg r ρ μ π st _ s
        · simp only [hT, Bool.false_eq_true, ↓reduceIte]

/-- **The reply-receive's written pop commutes with a message write to any
thread.** -/
theorem replyRecvPopWritten_msg (st : SystemState) (rid : SeLe4n.ReplyId) (c : SeLe4n.ThreadId)
    (home : CoreId) :
    replyRecvPopWritten (st.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) rid c home =
      (replyRecvPopWritten st rid c home).mapTcbInPlace r (TCB.withMessageSlots ρ μ π) := by
  unfold replyRecvPopWritten
  simp only [SystemState.getSchedContext?_mapTcbInPlace, SystemState.getReply?_mapTcbInPlace,
    recipientAcceptableCode_msg]
  cases st.getReply? rid with
  | none => rfl
  | some rp =>
    dsimp only
    rcases rp.next with _ | ⟨_ | s⟩
    · rfl
    · rfl
    dsimp only
    cases st.getSchedContext? s with
    | none => rfl
    | some sc =>
      dsimp only
      cases sc.scReply with
      | none => rfl
      | some h =>
        dsimp only
        by_cases hT : (h.word == rid.word) = true
        · simp only [hT, ↓reduceIte]
          by_cases hk0 : sc.boundThreadCode = 0
          · simp only [hk0, ↓reduceIte]
            by_cases hA : recipientAcceptableCode st c = true
            · simp only [hA, ↓reduceIte]
              rw [returnUnheldSchedContextInPlace_msg, settleReturnedContext_msg]
            · simp only [hA, Bool.false_eq_true, ↓reduceIte]
              rw [severUnheldSchedContextInPlace_msg]
          · simp only [hk0, ↓reduceIte]
            by_cases hA : recipientAcceptableCode st c = true
            · simp only [hA, ↓reduceIte]
              exact popDonationSettledInPlace_msg r ρ μ π st c _ s home
            · simp only [hA, Bool.false_eq_true, ↓reduceIte]
              exact keepDonatedSchedContextInPlace_msg r ρ μ π st _ s
        · simp only [hT, Bool.false_eq_true, ↓reduceIte]

end PopWrittenMsg

/-! ## The written pops keep every thread's IPC state -/

/-- **The reply leg leaves the answered caller ready**: it is made ready and
woken, and the frame cut, the reply's consumption and the release of its reply
object move no thread's IPC state. -/
theorem storeReplyLegReady_callerReady (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) :
    ∀ t, (storeReplyLegReady st c rid).getTcb? c = some t → t.ipcState = .ready := by
  intro t h
  unfold storeReplyLegReady at h
  dsimp only at h
  rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _, SystemState.mapTcbInPlace_getTcb?_self] at h
  obtain ⟨t4, h4, rfl⟩ := Option.map_eq_some_iff.mp h
  show t4.ipcState = .ready
  rw [getTcb?_modifyObject_eq _ _ _ _ (fun _ => rfl) (fun o t h => by
    cases o with
    | tcb t' => exact h
    | reply _ => cases h
    | _ => exact h)] at h4
  have hS2 := enqueueRunnableOnCore_keepsReady (st.updateTcb c receiverReady)
    (determineTargetCore (st.updateTcb c receiverReady) c) c (by
      rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _]
      exact mapTcbInPlace_makesReady _ _ _ (fun t => by
        simp only [receiverReady, TCB.ipcState_setIpcState]))
  generalize enqueueRunnableOnCore (st.updateTcb c receiverReady)
    (determineTargetCore (st.updateTcb c receiverReady) c) c = S2 at hS2 h4
  have h4' := (SystemState.getTcb?_eq_some_iff _ _ _).mp h4
  by_cases hRp : ∃ r, S2.objects[c.toObjId]? = some (.reply r)
  · obtain ⟨r, hr⟩ := cutReplyFrameOutOrSelfInPlace_replyAt hRp rid
    rw [hr] at h4'; cases h4'
  · rw [cutReplyFrameOutOrSelfInPlace_objects_of_not_reply
      (fun r e => hRp ⟨r, e⟩) rid] at h4'
    exact hS2 t4 ((SystemState.getTcb?_eq_some_iff _ _ _).mpr h4')

/-- Off what a pop writes, every thread's IPC state is the one it was. -/
theorem objectsAgreeOffPop.keepsReady {s' s : SystemState} {r : SeLe4n.ThreadId}
    (h : objectsAgreeOffPop s' s) (hR : ∀ t, s.getTcb? r = some t → t.ipcState = .ready) :
    ∀ t, s'.getTcb? r = some t → t.ipcState = .ready := fun t ht => by
  have e := h r.toObjId
  rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp ht] at e
  cases ho : s.objects[r.toObjId]? with
  | none => rw [ho] at e; cases e
  | some o =>
    rw [ho] at e
    cases o <;> simp only [Option.map_some, Option.some.injEq, popFieldsView,
      KernelObject.tcb.injEq, reduceCtorEq] at e
    rename_i x
    have hI : t.ipcState = x.ipcState := by
      have h' := congrArg TCB.ipcState e
      simp only [TCB.withoutRunLinks] at h'
      exact h'
    rw [hI]
    exact hR x ((SystemState.getTcb?_eq_some_iff _ _ _).mpr ho)

theorem objectsAgreeOffPop.of_runLinks {s' s : SystemState}
    (h : s'.objectsAgreeOffRunLinks s) : objectsAgreeOffPop s' s := fun x =>
  popAgreeAt_of_runLinks (h x)

theorem severUnheldSchedContextInPlace_agreeOffPop (st : SystemState)
    (scId : SeLe4n.SchedContextId) :
    objectsAgreeOffPop (severUnheldSchedContextInPlace st scId) st := by
  unfold severUnheldSchedContextInPlace
  repeat' (first | split | (dsimp only; split))
  all_goals first
    | exact .refl _
    | exact ((popFrame_modifyObject _ _ _ (fun o => by cases o <;> rfl)).trans
        (popFrame_updateSchedContext _ _ _)).2.2.2
    | exact ((popFrame_modifyObject _ _ _ (fun o => by cases o <;> rfl)).trans
        ((popFrame_modifyObject _ _ _ (fun o => by cases o <;> rfl)).trans
        (popFrame_updateSchedContext _ _ _))).2.2.2

theorem returnUnheldSettled_agreeOffPop (st : SystemState) (c : SeLe4n.ThreadId)
    (home : Concurrency.CoreId) (scId : SeLe4n.SchedContextId) :
    objectsAgreeOffPop
      (SchedContextOps.settleReturnedContext (returnUnheldSchedContextInPlace st c scId) home scId)
      st :=
  ((settleReturnedContext_popFrame _ _ _).trans
    (returnUnheldSchedContextInPlace_popFrame _ _ _)).2.2.2

theorem keepDonatedSchedContextInPlace_agreeOffPop (st : SystemState)
    (holder : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) :
    objectsAgreeOffPop (keepDonatedSchedContextInPlace st holder scId) st :=
  (keepDonatedSchedContextInPlace_popFrame _ _ _).2.2.2

theorem popDonationSettledInPlace_agreeOffPop (st : SystemState) (c holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (home : Concurrency.CoreId) :
    objectsAgreeOffPop (popDonationSettledInPlace st c holder scId home) st := by
  unfold popDonationSettledInPlace
  exact ((settleReturnedContext_popFrame _ home scId).trans
    (returnDonatedSchedContextInPlace_popFrame st holder c scId)).2.2.2

theorem replyDonationPopInPlace_agreeOffPop (st : SystemState) (c holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (home : Concurrency.CoreId)
    (keep : Bool := false) (core : Concurrency.CoreId := Concurrency.bootCoreId) :
    objectsAgreeOffPop (replyDonationPopInPlace st c holder scId home keep core) st := by
  have hP := popDonationSettledInPlace_agreeOffPop st c holder scId home
  unfold replyDonationPopInPlace
  refine descheduleReturnedHolder_induct (fun _ b => objectsAgreeOffPop b st) keep core _ holder
    hP ?_
  unfold descheduleAtPlacement descheduleAt
  split
  · exact (objectsAgreeOffPop.of_runLinks (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _)).trans
      hP
  · exact hP

theorem replyPopWritten_agreeOffPop (st : SystemState) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) (home : Concurrency.CoreId) (keep : Bool) (core : Concurrency.CoreId) :
    objectsAgreeOffPop (replyPopWritten st rid c home keep core) st := by
  unfold replyPopWritten
  repeat' (first | split | (dsimp only; split))
  all_goals first
    | with_reducible exact .refl _
    | with_reducible exact returnUnheldSettled_agreeOffPop _ _ _ _
    | with_reducible exact severUnheldSchedContextInPlace_agreeOffPop _ _
    | with_reducible exact replyDonationPopInPlace_agreeOffPop _ _ _ _ _ _ _
    | with_reducible exact keepDonatedSchedContextInPlace_agreeOffPop _ _ _

theorem replyRecvPopWritten_agreeOffPop (st : SystemState) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) (home : Concurrency.CoreId) :
    objectsAgreeOffPop (replyRecvPopWritten st rid c home) st := by
  unfold replyRecvPopWritten
  repeat' (first | split | (dsimp only; split))
  all_goals first
    | with_reducible exact returnUnheldSettled_agreeOffPop _ _ _ _
    | with_reducible exact severUnheldSchedContextInPlace_agreeOffPop _ _
    | with_reducible exact popDonationSettledInPlace_agreeOffPop _ _ _ _ _
    | with_reducible exact keepDonatedSchedContextInPlace_agreeOffPop _ _ _
    | with_reducible exact .refl _

section ReplyPopDelivered

/-- **A reply, delivered**: the reply leg with the caller woken holding no
message, the written pop (`replyPopWritten`, or `replyRecvPopWritten` when
`recv`) settled on the caller's home, then the caller's frame. -/
@[noinline] def performReplyPopDelivered (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) (core : CoreId)
    (keepCurrent : Bool := false) (recv : Bool := false) : SystemState :=
  let S1 := storeReplyLegReady st c rid
  let X := bif recv then replyRecvPopWritten S1 rid c (determineTargetCore S1 c)
    else replyPopWritten S1 rid c (determineTargetCore S1 c) keepCurrent core
  writeDeliveredFrameIfReady X c (Architecture.regMessageFrameW layout rf len badgeWord badged)
    (fun _ => X)

/-- The entry facts a written reply needs, from the caller's TCB and the pop's
refusal code reading nothing. -/
private theorem replyWritten_entry (st : SystemState) (c : SeLe4n.ThreadId) (ct : TCB)
    (rid : SeLe4n.ReplyId) (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hK : replyPopRefusalCode st rid c = 0) :
    st.getTcb? c = some ct ∧ storeLeavesIndexAndTypes st c.toObjId .tcb = true ∧
      replyPopRefusalPre? st rid c = none := by
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  refine ⟨hTc, storeLeavesIndexAndTypes_of_getTcb? hTc, ?_⟩
  rw [← replyPopRefusalCode_eq, hK]; rfl

/-- **The checked reply, written**: under the flow gate, a reply of at most four
words that transfers no capability, to an unfaulted caller blocked on it, the
pop's refusal code reading nothing, commits `performReplyPopDelivered`'s state,
for every reply-stack shape. -/
theorem replyDeliverChecked_popWritten (ctx : LabelingContext) (st : SystemState)
    (replier c : SeLe4n.ThreadId) (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : CoreId) (msg : IpcMessage)
    (grant : Bool)
    (hMsg : msg =
      { registers := Architecture.regMessageBody layout rf len, badge := SeLe4n.Badge.opt badgeWord badged })
    (hSz4 : Architecture.regMessageLength layout len ≤ 4)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false)
    (hK : replyPopRefusalCode st rid c = 0)
    (hNoF : ct.faultWords.isFault = false)
    (hX : replyTransferInert st replier ct grant = true)
    (hFlow : securityFlowsTo (ctx.threadLabelOf replier) (ctx.threadLabelOf c) = true)
    (keep : Bool := false) :
    replyDeliverOnCoreChecked ctx replier c mi regs msg grant core st keep =
      .ok ((), performReplyPopDelivered st c rid layout rf len badgeWord badged core keep) := by
  replace hMsg := hMsg.symm
  obtain ⟨hTc, hLC, hPre⟩ := replyWritten_entry st c ct rid hT hK
  have hSz' : ¬ msg.registers.size > maxMessageRegisters := by
    rw [← hMsg, Architecture.regMessageBody_size]; simp only [maxMessageRegisters]; omega
  obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp ((SeLe4n.ThreadId.toValid?_isSome_iff c).mpr hCRes)
  obtain ⟨sgi, hD⟩ := endpointReplyCrossCoreDispatch_written st replier c ct ep rid
    msg core keep cv hSz' hT hIpc hRO hCRes hLC hcv hPre
  have hPF : ct.pendingFault = none := TCB.pendingFault_eq_none_of_not_isFault hNoF
  have hNF : threadHasPendingFault st c = false := by
    simp only [threadHasPendingFault, hTc, Option.bind_some, hPF, Option.isSome_none]
  unfold replyDeliverOnCoreChecked
  rw [hNF, endpointReplyCrossCoreDispatchChecked_flow_allowed _ _ _ _ _ _ hFlow keep]
  simp only [Bool.false_eq_true, ↓reduceIte,
    replyTransferCaps_of_inert st replier c grant ct hTc hX, CapTransferSummary.capInfo_empty]
  rw [hD]
  simp only []
  unfold replyDispatchWritten performReplyPopDelivered
  rw [storeReplyLeg_eq_hold _ _ _ _]
  subst hMsg
  dsimp only [Bool.cond_false]
  rw [determineTargetCore_msg c id _ id, replyPopWritten_msg c id _ id,
    Architecture.regMessageFrameW_eq,
    stageDeliveredMessage_holdMessage _ _ _
      (by rw [Architecture.regMessageBody_size]; exact hSz4),
    Architecture.returnFrameOfMessage_regMessageBody]
  rw [writeDeliveredFrameIfReady_of_ready _ _ (fun _ => _)
    ((replyPopWritten_agreeOffPop _ _ _ _ _ _).keepsReady (storeReplyLegReady_callerReady _ _ _))]

/-- The checked transfer: the delivery above, then the reply's timeout tail. -/
theorem replyTransferChecked_popWritten (ctx : LabelingContext) (st : SystemState)
    (replier c : SeLe4n.ThreadId) (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : CoreId) (msg : IpcMessage)
    (grant : Bool)
    (hMsg : msg =
      { registers := Architecture.regMessageBody layout rf len, badge := SeLe4n.Badge.opt badgeWord badged })
    (hSz4 : Architecture.regMessageLength layout len ≤ 4)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false)
    (hK : replyPopRefusalCode st rid c = 0)
    (hNoF : ct.faultWords.isFault = false)
    (hX : replyTransferInert st replier ct grant = true)
    (hFlow : securityFlowsTo (ctx.threadLabelOf replier) (ctx.threadLabelOf c) = true)
    (keep : Bool := false) :
    replyTransferOnCoreChecked ctx replier c mi regs msg grant core st keep =
      .ok ((), replyTimeoutTail ctx core
        (performReplyPopDelivered st c rid layout rf len badgeWord badged core keep)
        c (answersTimeoutFault st c)) := by
  rw [replyTransferOnCoreChecked_eq, replyDeliverChecked_popWritten ctx st replier c ct ep rid mi regs layout rf len badgeWord badged core msg grant hMsg hSz4 hT hIpc hRO hCRes hK hNoF hX hFlow keep]
  rfl

end ReplyPopDelivered

end SeLe4n.Kernel
