/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReplyPopWritten
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyHeldInPlace
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyUnheldInPlace

/-!
# A reply on every reply-stack shape, delivered in place

The reply leg's writes, the written pop (`replyPopWritten`, equal to the
specification's pop wherever the pop's refusal read on the entry state answers
nothing), the recorded server's priority walk, and the frame written into the
caller's saved registers.  `endpointReplyCrossCoreDispatch_written` states the
dispatch; `replyTransferChecked_popWritten` and
`replyTransferChecked_popUnheldWritten` state the checked transfer the reply
arm routes to `performReplyPopDelivered` / `performReplyPopUnheldDelivered`.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model SeLe4n.Kernel.RobinHood SeLe4n.Kernel.Concurrency

section ReplyPopLeg

/-- The reply leg makes no Reply where there was none. -/
theorem storeReplyLeg_getReply?_none (st : SystemState) (c : SeLe4n.ThreadId) (ct : TCB)
    (rid : SeLe4n.ReplyId) (msg : IpcMessage) (server? : Option SeLe4n.ThreadId)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hN : st.getReply? rid = none) :
    ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?).getReply? rid = none := by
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
  cases hR : (U.unlinkReplyWaiterOpt c server?).getReply? rid with
  | none => rfl
  | some r =>
    have h1 := (SystemState.getReply?_eq_some_iff _ _ _).mp hR
    have h2 := (SystemState.unlinkReplyWaiterOpt_objectsAgreeOffRunLinks U c server?).get_reply_iff.mp h1
    rw [(SystemState.getReply?_eq_some_iff _ _ _).mpr h2] at hNU; cases hNU

/-- The pop after the leg on a present reply object refuses nothing where the
pop's refusal, read on the entry state, answers nothing. -/
private theorem replyPopRefusal?_leg_none_of_reply (st : SystemState) (c : SeLe4n.ThreadId) (ct : TCB)
    (rid : SeLe4n.ReplyId) (rp : Reply) (msg : IpcMessage) (server? : Option SeLe4n.ThreadId)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hRo : st.objects[rid.toObjId]? = some (.reply rp))
    (hPre : replyPopRefusalPre? st rid c = none) :
    replyPopRefusal? ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?) rid c = none := by
  cases hH : replyFrameHeadContext? st rid with
  | none =>
    have h := storeReplyLeg_headContext_none st c ct rid rp msg server? hT hRo hH
    unfold replyPopRefusal?
    rw [replyFrameHeadHolder?_of_no_head _ _ h, h]
  | some s =>
    obtain ⟨r, _, hRp, hN, _, _⟩ := replyFrameHeadContext?_eq_some hH
    have hRp' : st.getReply? rid = some rp := (SystemState.getReply?_eq_some_iff _ _ _).mpr hRo
    rw [hRp'] at hRp
    have hrr : rp = r := Option.some.inj hRp
    rw [← hrr] at hN
    have hK := storeReplyLeg_popReadsKept st c ct rid rp msg server? s hT hRo hN
    have hRid : ∀ x, st.getReply? rid = some x → ∀ f, x.next ≠ some (.frame f) := by
      intro x hx f; rw [hRp'] at hx; cases hx; rw [hN]; simp
    rw [hK.replyPopRefusal? hRid, hPre]

/-- **The pop after the reply leg refuses nothing** where the pop's refusal,
read on the entry state, answers nothing: on a present reply object as read
there, and on a missing one, which the leg leaves missing. -/
theorem replyPopRefusal?_leg_none (st : SystemState) (c : SeLe4n.ThreadId) (ct : TCB)
    (rid : SeLe4n.ReplyId) (msg : IpcMessage) (server? : Option SeLe4n.ThreadId)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hPre : replyPopRefusalPre? st rid c = none) :
    replyPopRefusal? ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?) rid c = none := by
  cases hN : st.getReply? rid with
  | some rp =>
    exact replyPopRefusal?_leg_none_of_reply st c ct rid rp msg server? hT
      ((SystemState.getReply?_eq_some_iff _ _ _).mp hN) hPre
  | none =>
    have h := storeReplyLeg_getReply?_none st c ct rid msg server? hT hN
    have hC : replyFrameHeadContext? ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?)
        rid = none := by unfold replyFrameHeadContext?; rw [h]
    unfold replyPopRefusal?
    rw [replyFrameHeadHolder?_of_no_head _ _ hC, hC]

/-- The state the reply's dispatch commits where its pop refuses nothing: the
leg's writes, the written pop settled on the caller's home, then the recorded
server's priority walk. -/
noncomputable def replyDispatchWritten (st : SystemState) (c : SeLe4n.ThreadId)
    (server? : Option SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (msg : IpcMessage)
    (core : CoreId) (keep : Bool) : SystemState :=
  let S1 := (storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?
  let S2 := replyPopWritten S1 rid c (determineTargetCore S1 c) keep core
  match server? with
  | some x => (PriorityInheritance.propagatePipChainCrossCore S2 x core).1
  | none => S2

/-- **The reply's dispatch, written**: where the pop's refusal read on the entry
state answers nothing, the dispatch commits `replyDispatchWritten`. -/
theorem endpointReplyCrossCoreDispatch_written (st : SystemState)
    (replier c : SeLe4n.ThreadId) (server? : Option SeLe4n.ThreadId)
    (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId) (msg : IpcMessage)
    (core : Concurrency.CoreId) (keep : Bool) (cv : SeLe4n.ValidThreadId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep server?)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false)
    (hLC : storeLeavesIndexAndTypes st c.toObjId .tcb = true)
    (hCV : SeLe4n.ThreadId.toValid? c = some cv)
    (hSV : ∀ x, server? = some x → (SeLe4n.ThreadId.toValid? x).isSome)
    (hPre : replyPopRefusalPre? st rid c = none) :
    ∃ sgi, endpointReplyCrossCoreDispatch replier c msg core st keep =
      (replyDispatchWritten st c server? rid msg core keep, .ok sgi) := by
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hcv : cv.val = c := SeLe4n.ThreadId.toValid?_some_val_eq c cv hCV
  have hPop : ∀ home, applyReplyDonationOnCore
      ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?) rid cv home keep core =
        .ok (replyPopWritten ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?)
          rid c home keep core) := by
    intro home
    have h := applyReplyDonationOnCore_written
      ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?) rid cv home keep core
      (by rw [hcv]; exact replyPopRefusal?_leg_none st c ct rid msg server? hT hPre)
    rw [h, hcv]
  have hAns : answeredReplyObject? st c = some rid := by
    simp [answeredReplyObject?, hTc, hRO]
  have hRec : recordedReplyServer? st c = server? := by
    unfold recordedReplyServer?
    rw [hTc]; dsimp only; rw [hIpc]; cases server? <;> rfl
  unfold endpointReplyCrossCoreDispatch replyDispatchWritten
  rw [replyOnCore_eq_storeLegAll st replier c server? ct ep rid msg core hSz hT hIpc hRO hCRes
    hLC]
  dsimp only
  rw [hRec, hAns]
  cases server? with
  | none => simp only [hCV, hPop]; exact ⟨_, rfl⟩
  | some x =>
    obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp (hSV x rfl)
    simp only [hxv, hCV, hPop]; exact ⟨_, rfl⟩

end ReplyPopLeg

section PopWrittenMsg
variable (r : SeLe4n.ThreadId) (ρ : SeLe4n.RegisterFile → SeLe4n.RegisterFile)
  (μ : Option IpcMessage → Option IpcMessage) (π : UInt64 → UInt64)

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

section ReplyPopDelivered

/-- **A reply to a caller whose server is recorded, delivered**: the reply leg
with the caller woken holding no message (`storeReplyRendezvousReady`), the
written pop (`replyPopWritten`) settled on the caller's home, the server's
priority walk, then the reply's frame written into the caller's saved
registers.  Every reply-stack shape the pop admits, the context's holder the
caller included. -/
@[noinline] def performReplyPopDelivered (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) (core : CoreId)
    (keepCurrent : Bool := false) (recv : Bool := false) : SystemState :=
  let S1 := storeReplyRendezvousReady st c server rid
  let X := (bif recv then replyRecvPopWritten S1 rid c (determineTargetCore S1 c)
      else (PriorityInheritance.propagatePipChainCrossCore
        (replyPopWritten S1 rid c (determineTargetCore S1 c) keepCurrent core) server core).1)
  writeDeliveredFrameIfReady X c (Architecture.regMessageFrameW layout rf len badgeWord badged)
    (fun _ => holdDeliveredBody X c layout rf len badgeWord badged)

/-- **A reply to a caller recording no server, delivered**: the reply leg, the
written pop, then the frame.  No server's waiters to leave and no boost to
revert. -/
@[noinline] def performReplyPopUnheldDelivered (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) (core : CoreId)
    (keepCurrent : Bool := false) (recv : Bool := false) : SystemState :=
  let S1 := storeReplyLegReady st c rid
  let X := bif recv then replyRecvPopWritten S1 rid c (determineTargetCore S1 c)
    else replyPopWritten S1 rid c (determineTargetCore S1 c) keepCurrent core
  writeDeliveredFrameIfReady X c (Architecture.regMessageFrameW layout rf len badgeWord badged)
    (fun _ => holdDeliveredBody X c layout rf len badgeWord badged)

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

/-- **The checked reply to a caller whose server is recorded, written**: under
the flow gate, a reply of at most four words to an unfaulted caller blocked on
it, the pop's refusal code reading nothing (its reply object present or not),
commits `performReplyPopDelivered`'s state, for every reply-stack shape. -/
theorem replyTransferChecked_popWritten (ctx : LabelingContext) (st : SystemState)
    (replier c server : SeLe4n.ThreadId) (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : CoreId) (msg : IpcMessage)
    (grant : Bool)
    (hMsg : msg =
      { registers := Architecture.regMessageBody layout rf len, badge := SeLe4n.Badge.opt badgeWord badged })
    (hSz4 : Architecture.regMessageLength layout len ≤ 4)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep (some server))
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false) (hSRes : server.isReserved = false)
    (hK : replyPopRefusalCode st rid c = 0)
    (hNoF : ct.faultWords.isFault = false)
    (hX : replyTransferInert st replier ct grant = true)
    (hFlow : securityFlowsTo (ctx.threadLabelOf replier) (ctx.threadLabelOf c) = true)
    (keep : Bool := false) :
    replyTransferOnCoreChecked ctx replier c mi regs msg grant core st keep =
      .ok ((), performReplyPopDelivered st c server rid layout rf len badgeWord badged core keep) := by
  replace hMsg := hMsg.symm
  obtain ⟨hTc, hLC, hPre⟩ := replyWritten_entry st c ct rid hT hK
  have hSz' : ¬ msg.registers.size > maxMessageRegisters := by
    rw [← hMsg, Architecture.regMessageBody_size]; simp only [maxMessageRegisters]; omega
  obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp ((SeLe4n.ThreadId.toValid?_isSome_iff c).mpr hCRes)
  obtain ⟨sgi, hD⟩ := endpointReplyCrossCoreDispatch_written st replier c (some server) ct ep rid
    msg core keep cv hSz' hT hIpc hRO hCRes hLC hcv
    (fun x hx => by cases hx; exact (SeLe4n.ThreadId.toValid?_isSome_iff _).mpr hSRes) hPre
  have hPF : ct.pendingFault = none := TCB.pendingFault_eq_none_of_not_isFault hNoF
  have hNF : threadHasPendingFault st c = false := by
    simp only [threadHasPendingFault, hTc, Option.bind_some, hPF, Option.isSome_none]
  unfold replyTransferOnCoreChecked
  rw [hNF, endpointReplyCrossCoreDispatchChecked_flow_allowed _ _ _ _ _ _ hFlow keep]
  simp only [Bool.false_eq_true, ↓reduceIte,
    replyTransferCaps_of_inert st replier c grant ct hTc hX, CapTransferSummary.capInfo_empty]
  rw [hD]
  simp only []
  unfold replyDispatchWritten performReplyPopDelivered
  simp only [SystemState.unlinkReplyWaiterOpt]
  rw [show (storeReplyLeg st c rid msg).unlinkReplyWaiter c server =
      storeReplyRendezvous st c server rid msg from rfl,
    storeReplyRendezvous_eq_hold _ _ _ _ _]
  subst hMsg
  rw [determineTargetCore_msg c id _ id, replyPopWritten_msg c id _ id,
    Architecture.regMessageFrameW_eq, propagatePipChainCrossCore_msg _ _ _ _ _ _ _,
    stageDeliveredMessage_holdMessage _ _ _
      (by rw [Architecture.regMessageBody_size]; exact hSz4),
    Architecture.returnFrameOfMessage_regMessageBody]
  rfl

/-- **The checked reply to a caller recording no server, written**: as
`replyTransferChecked_popWritten`, committing
`performReplyPopUnheldDelivered`'s state. -/
theorem replyTransferChecked_popUnheldWritten (ctx : LabelingContext) (st : SystemState)
    (replier c : SeLe4n.ThreadId) (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : CoreId) (msg : IpcMessage)
    (grant : Bool)
    (hMsg : msg =
      { registers := Architecture.regMessageBody layout rf len, badge := SeLe4n.Badge.opt badgeWord badged })
    (hSz4 : Architecture.regMessageLength layout len ≤ 4)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep none)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false)
    (hK : replyPopRefusalCode st rid c = 0)
    (hNoF : ct.faultWords.isFault = false)
    (hX : replyTransferInert st replier ct grant = true)
    (hFlow : securityFlowsTo (ctx.threadLabelOf replier) (ctx.threadLabelOf c) = true)
    (keep : Bool := false) :
    replyTransferOnCoreChecked ctx replier c mi regs msg grant core st keep =
      .ok ((), performReplyPopUnheldDelivered st c rid layout rf len badgeWord badged core keep) := by
  replace hMsg := hMsg.symm
  obtain ⟨hTc, hLC, hPre⟩ := replyWritten_entry st c ct rid hT hK
  have hSz' : ¬ msg.registers.size > maxMessageRegisters := by
    rw [← hMsg, Architecture.regMessageBody_size]; simp only [maxMessageRegisters]; omega
  obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp ((SeLe4n.ThreadId.toValid?_isSome_iff c).mpr hCRes)
  obtain ⟨sgi, hD⟩ := endpointReplyCrossCoreDispatch_written st replier c none ct ep rid
    msg core keep cv hSz' hT hIpc hRO hCRes hLC hcv (fun x hx => by cases hx) hPre
  have hPF : ct.pendingFault = none := TCB.pendingFault_eq_none_of_not_isFault hNoF
  have hNF : threadHasPendingFault st c = false := by
    simp only [threadHasPendingFault, hTc, Option.bind_some, hPF, Option.isSome_none]
  unfold replyTransferOnCoreChecked
  rw [hNF, endpointReplyCrossCoreDispatchChecked_flow_allowed _ _ _ _ _ _ hFlow keep]
  simp only [Bool.false_eq_true, ↓reduceIte,
    replyTransferCaps_of_inert st replier c grant ct hTc hX, CapTransferSummary.capInfo_empty]
  rw [hD]
  simp only []
  unfold replyDispatchWritten performReplyPopUnheldDelivered
  simp only [SystemState.unlinkReplyWaiterOpt]
  rw [storeReplyLeg_eq_hold _ _ _ _]
  subst hMsg
  rw [determineTargetCore_msg c id _ id, replyPopWritten_msg c id _ id,
    Architecture.regMessageFrameW_eq,
    stageDeliveredMessage_holdMessage _ _ _
      (by rw [Architecture.regMessageBody_size]; exact hSz4),
    Architecture.returnFrameOfMessage_regMessageBody]
  rfl

end ReplyPopDelivered

end SeLe4n.Kernel
