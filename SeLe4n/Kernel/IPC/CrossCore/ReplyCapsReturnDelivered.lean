-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyUnheldInPlace
import SeLe4n.Kernel.IPC.CrossCore.LongCapsDelivered
import SeLe4n.Kernel.IPC.CrossCore.LongReplyInPlace
import SeLe4n.Kernel.IPC.CrossCore.ReplyPopDelivered

/-!
# A reply that transfers capabilities, delivered in place, whatever it returns

seL4-MCS's `doReplyTransfer` hands a loaned scheduling context back down its
stack (`reply_pop`) when the reply object heads it, then runs `doIPCTransfer`:
`transferCaps`, then the message.  The plain reply on a caller whose server is
recorded (`performReplyPopDelivered`) and on a caller recording none
(`performReplyPopUnheldDelivered`) write the return in place through the
written pop (`replyPopWritten`); here the transfer runs in place after them
(`capTransferK`, `performReplyPopCapsDelivered`,
`performReplyPopUnheldCapsDelivered`) and the frame, or the long frame with its
overflow words, is written last with the transfer's report.

Every shape of the return writes a scheduling context, reply links, thread
bindings, release links and scheduler flags, never a thread's buffer address, a
VSpace root, a CNode or the machine (`ipcBufferReadsAgree_replyPopWritten`), so
the transfer reads every slot and every word where the reply found it.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood
open Architecture.RegisterDecode

/-! ## The return keeps every read -/

theorem ipcBufferReadsAgree_updateSchedContext (X : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SchedContext → SchedContext) :
    ipcBufferReadsAgree (X.updateSchedContext scId f) X := by
  rw [SystemState.updateSchedContext_eq_impl]
  unfold SystemState.updateSchedContextImpl
  split
  · exact ipcBufferReadsAgree_modifyObject X _ _ (fun o => by cases o <;> rfl)
  · exact .refl X

theorem ipcBufferReadsAgree_markCandidacyGainFor (st : SystemState) (tid : SeLe4n.ThreadId)
    (e : Bool) : ipcBufferReadsAgree (markCandidacyGainFor st tid e) st :=
  .of_eq (markCandidacyGainFor_objects st tid e) (markCandidacyGainFor_machine st tid e)

/-- Objects that agree off their release links agree on every view. -/
theorem ipcBufferReadsAgree_of_offReleaseLinks {X X' : SystemState}
    (h : X'.objectsAgreeOffReleaseLinks X) (hM : X'.machine = X.machine) :
    ipcBufferReadsAgree X' X := by
  refine ⟨fun x => ?_, hM⟩
  have hx := congrArg (fun o => o.bind ipcBufferViewOf) (h x)
  have hv : ∀ o : KernelObject, ipcBufferViewOf o.withoutRelease = ipcBufferViewOf o := by
    intro o; cases o <;> rfl
  simp only [Option.bind_map, Function.comp_def, hv] at hx
  exact hx

theorem ipcBufferReadsAgree_settleReturnedContext (st : SystemState) (c : Concurrency.CoreId)
    (s : SeLe4n.SchedContextId) :
    ipcBufferReadsAgree (SchedContextOps.settleReturnedContext st c s) st :=
  ipcBufferReadsAgree_of_offReleaseLinks (SchedContextOps.settleReturnedContext_agree st c s)
    (SchedContextOps.settleReturnedContext_machine st c s)

/-- The writes below a pop's first link: the context, then the reply links. -/
theorem ipcBufferReadsAgree_popLinks (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SchedContext → SchedContext) (hr : SeLe4n.ReplyId) (prev : Option SeLe4n.ReplyId)
    (g h : Reply → Reply) :
    ipcBufferReadsAgree
      (match prev with
        | none => (st.updateSchedContext scId f).modifyObject hr.toObjId (SystemState.mapReplyObject g)
        | some b => ((st.updateSchedContext scId f).modifyObject hr.toObjId
            (SystemState.mapReplyObject g)).modifyObject b.toObjId (SystemState.mapReplyObject h)) st := by
  have a1 := ipcBufferReadsAgree_updateSchedContext st scId f
  have a2 := (ipcBufferReadsAgree_modifyObject _ hr.toObjId (SystemState.mapReplyObject g)
    (fun o => by cases o <;> rfl)).trans a1
  cases prev with
  | none => exact a2
  | some b =>
    exact (ipcBufferReadsAgree_modifyObject _ b.toObjId (SystemState.mapReplyObject h)
      (fun o => by cases o <;> rfl)).trans a2

/-- **The donation pop keeps every read**: it writes the context, the reply
links, the owner's and the holder's bindings and scheduler flags. -/
theorem ipcBufferReadsAgree_returnDonatedSchedContextInPlace (st : SystemState)
    (holder owner : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) :
    ipcBufferReadsAgree (returnDonatedSchedContextInPlace st holder owner scId) st := by
  unfold returnDonatedSchedContextInPlace
  simp only [Reply.ofLinkCode_prevCode, Reply.ofCodes_nextCodes]
  split
  · exact .refl st
  split
  · exact .refl st
  rename_i hr _
  split
  · exact .refl st
  rename_i r _
  split
  · exact .refl st
  split
  · exact .refl st
  refine (ipcBufferReadsAgree_markKeyChangeParts _ _ _ _ _).trans ?_
  refine (ipcBufferReadsAgree_markCandidacyGainFor _ _ _).trans ?_
  refine (ipcBufferReadsAgree_markKeyChangeParts _ _ _ _ _).trans ?_
  refine (ipcBufferReadsAgree_markCandidacyGainFor _ _ _).trans ?_
  refine (ipcBufferReadsAgree_updateTcb _ _ _ ?_).trans
    ((ipcBufferReadsAgree_updateTcb _ _ _ ?_).trans ?_)
  · exact fun _ => ⟨rfl, rfl⟩
  · exact fun _ => ⟨rfl, rfl⟩
  · exact ipcBufferReadsAgree_popLinks st scId _ hr r.prev _ _

/-- **The unheld pop keeps every read**, as the donation pop does. -/
theorem ipcBufferReadsAgree_returnUnheldSchedContextInPlace (st : SystemState)
    (owner : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) :
    ipcBufferReadsAgree (returnUnheldSchedContextInPlace st owner scId) st := by
  unfold returnUnheldSchedContextInPlace
  simp only [Reply.ofLinkCode_prevCode, Reply.ofCodes_nextCodes]
  split
  · exact .refl st
  split
  · exact .refl st
  rename_i hr _
  split
  · exact .refl st
  rename_i r _
  split
  · exact .refl st
  refine (ipcBufferReadsAgree_markKeyChangeParts _ _ _ _ _).trans ?_
  refine (ipcBufferReadsAgree_markCandidacyGainFor _ _ _).trans ?_
  refine (ipcBufferReadsAgree_updateTcb _ _ _ ?_).trans ?_
  · exact fun _ => ⟨rfl, rfl⟩
  · exact ipcBufferReadsAgree_popLinks st scId _ hr r.prev _ _

theorem ipcBufferReadsAgree_replyDonationPopInPlace (st : SystemState) (c holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (home : Concurrency.CoreId)
    (keep : Bool := false) (core : Concurrency.CoreId := Concurrency.bootCoreId) :
    ipcBufferReadsAgree (replyDonationPopInPlace st c holder scId home keep core) st := by
  have hP : ipcBufferReadsAgree (popDonationSettledInPlace st c holder scId home) st :=
    (ipcBufferReadsAgree_settleReturnedContext _ home scId).trans
      (ipcBufferReadsAgree_returnDonatedSchedContextInPlace st holder c scId)
  unfold replyDonationPopInPlace
  refine descheduleReturnedHolder_induct (fun _ b => ipcBufferReadsAgree b st) keep core _ holder hP ?_
  unfold descheduleAtPlacement descheduleAt
  split
  · exact (ipcBufferReadsAgree_removeRunnableOnCore _ _ _).trans hP
  · exact hP

theorem ipcBufferReadsAgree_storeReplyLegReady (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) :
    ipcBufferReadsAgree (storeReplyLegReady st c rid) st := by
  unfold storeReplyLegReady
  dsimp only
  generalize hS1 : st.updateTcb c receiverReady = S1
  have a1 : ipcBufferReadsAgree S1 st :=
    hS1 ▸ ipcBufferReadsAgree_updateTcb st c receiverReady (fun _ => ⟨rfl, rfl⟩)
  generalize hS2 : enqueueRunnableOnCore S1 (determineTargetCore S1 c) c = S2
  have a2 : ipcBufferReadsAgree S2 S1 :=
    hS2 ▸ ipcBufferReadsAgree_enqueueRunnableOnCore S1 _ c
  have a2' := ipcBufferReadsAgree_cutReplyFrameOutOrSelfInPlace S2 rid
  generalize cutReplyFrameOutOrSelfInPlace S2 rid = S2' at a2'
  generalize hS3 : S2'.modifyObject rid.toObjId replyConsumedObject = S3
  have a3 : ipcBufferReadsAgree S3 S2 :=
    (hS3 ▸ ipcBufferReadsAgree_modifyObject S2' rid.toObjId replyConsumedObject
      (fun o => by cases o <;> rfl)).trans a2'
  exact (ipcBufferReadsAgree_updateTcb S3 c (fun t => { t with replyObjectCode := 0 })
    (fun _ => ⟨rfl, rfl⟩)).trans (a3.trans (a2.trans a1))

/-! ## The transfer and the frame after a reply's writes -/

/-- **The specification's reply transfer on a state holding the message is the
in-place one**: on the reply's writes `X`, made in place and reading every slot
and word where the reply found them, the caller holding a message of at most
four words, the transfer on no endpoint then the caller's stage with its report
is the in-place transfer then the frame with the report. -/
theorem replyHeldCaps_eq_delivered (st X : SystemState) (c : SeLe4n.ThreadId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (stcb ct : TCB) (count : Nat)
    (hA : ipcBufferReadsAgree X st)
    (hSz : Architecture.regMessageLength layout len ≤ 4) :
    (match receiveTransferCaps (frameCapRequestOf st stcb count) none (capTargetOf st ct)
        (X.mapTcbInPlace c (holdMessage
          { registers := Architecture.regMessageBody layout rf len,
            badge := SeLe4n.Badge.opt badgeWord badged })) with
      | .ok (s, st'') =>
        (.ok ((), Architecture.stageDeliveredMessage st'' c s.capInfo) :
          Except KernelError (Unit × SystemState))
      | .error e => .error e) =
      .ok ((), capTransferK X c.toObjId stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
        stcb.rootNode stcb.rootGuard stcb.rootGuardSize count
        ct.bufferFrame ct.bufferRights ct.ipcBuffer ct.rootNode ct.rootGuard ct.rootGuardSize
        fun free dcn dsl n a0 b0 a1 b1 a2 b2 =>
        deliverCapsFrame
          (capStepsInfo c.toObjId false a0 b0 a1 b1 a2 b2 dcn dsl X 0 n free 0 0)
          (capStepsApply c.toObjId false ct.bufferFrame ct.bufferRights ct.ipcBuffer a0 b0 a1 b1 a2 b2
            dcn dsl 0 n free X)
          c layout rf len badgeWord badged) := by
  have hK := capTransferK_eq_at X c.toObjId false stcb count ct
    (fun i Y => deliverCapsFrame i Y c layout rf len badgeWord badged)
  simp only [transferEndpoint?, Bool.false_eq_true, ↓reduceIte] at hK
  rw [hK, hA.frameCapRequestOf, hA.capTargetOf]
  rw [receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) c _ _ _ X]
  obtain ⟨s, Y1, hT⟩ := receiveTransferCaps_ok (frameCapRequestOf st stcb count) none
    (capTargetOf st ct) X
  rw [hT]
  simp only [mapStepState]
  rw [stageDeliveredMessage_holdMessage_caps _ _ _ _
      (by rw [Architecture.regMessageBody_size]; exact hSz),
    returnFrameOfMessage_regMessageBody_caps]
  rfl

/-- **As `replyHeldCaps_eq_delivered`, for a message of more than four words**:
the inline words, then the words the replier's buffer holds, which the transfer
leaves where they were (`ipcWordReadsAgree_receiveTransferCaps`). -/
theorem replyHeldCapsLong_eq_delivered (st X : SystemState) (c replier : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (stcb ct : TCB) (count : Nat)
    (hA : ipcBufferReadsAgree X st) (hLen : 4 ≤ len) :
    (match receiveTransferCaps (frameCapRequestOf st stcb count) none (capTargetOf st ct)
        (X.mapTcbInPlace c (holdMessage (longSendMessage SeLe4n.arm64DefaultLayout rf st replier
          len (SeLe4n.Badge.opt badgeWord badged)))) with
      | .ok (s, st'') =>
        (.ok ((), Architecture.stageDeliveredMessage st'' c s.capInfo) :
          Except KernelError (Unit × SystemState))
      | .error e => .error e) =
      .ok ((), capTransferK X c.toObjId stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
        stcb.rootNode stcb.rootGuard stcb.rootGuardSize count
        ct.bufferFrame ct.bufferRights ct.ipcBuffer ct.rootNode ct.rootGuard ct.rootGuardSize
        fun free dcn dsl n a0 b0 a1 b1 a2 b2 =>
        deliverLongCapsFrame
          (capStepsInfo c.toObjId false a0 b0 a1 b1 a2 b2 dcn dsl X 0 n free 0 0)
          (capStepsApply c.toObjId false ct.bufferFrame ct.bufferRights ct.ipcBuffer a0 b0 a1 b1 a2 b2
            dcn dsl 0 n free X)
          c SeLe4n.arm64DefaultLayout rf len replier badgeWord badged) := by
  have hK := capTransferK_eq_at X c.toObjId false stcb count ct
    (fun i Y => deliverLongCapsFrame i Y c SeLe4n.arm64DefaultLayout rf len replier badgeWord
      badged)
  simp only [transferEndpoint?, Bool.false_eq_true, ↓reduceIte] at hK
  rw [hK, hA.frameCapRequestOf, hA.capTargetOf]
  rw [receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) c _ _ _ X]
  obtain ⟨s, Y1, hT⟩ := receiveTransferCaps_ok (frameCapRequestOf st stcb count) none
    (capTargetOf st ct) X
  rw [hT]
  simp only [mapStepState]
  rw [deliverLongCapsFrame_eq Y1 st c replier SeLe4n.arm64DefaultLayout rf len badgeWord badged
    s.capInfo ((ipcWordReadsAgree_receiveTransferCaps _ _ _ hT).trans hA.words) rfl hLen]

/-! ## The written pop keeps every read -/

/-- **The held pop keeps every read**, as the donation pop does: it writes the
context, the reply links and the holder's binding. -/
theorem ipcBufferReadsAgree_keepDonatedSchedContextInPlace (st : SystemState)
    (holder : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) :
    ipcBufferReadsAgree (keepDonatedSchedContextInPlace st holder scId) st := by
  unfold keepDonatedSchedContextInPlace
  simp only [Reply.ofLinkCode_prevCode, Reply.ofCodes_nextCodes]
  split
  · exact .refl st
  split
  · exact .refl st
  rename_i hr _
  split
  · exact .refl st
  rename_i r _
  split
  · exact .refl st
  refine (ipcBufferReadsAgree_updateTcb _ _ _ ?_).trans ?_
  · exact fun _ => ⟨rfl, rfl⟩
  · exact ipcBufferReadsAgree_popLinks st scId _ hr r.prev _ _

/-- **The sever keeps every read**: it writes the context and the reply links. -/
theorem ipcBufferReadsAgree_severUnheldSchedContextInPlace (st : SystemState)
    (scId : SeLe4n.SchedContextId) :
    ipcBufferReadsAgree (severUnheldSchedContextInPlace st scId) st := by
  unfold severUnheldSchedContextInPlace
  simp only [Reply.ofLinkCode_prevCode, Reply.ofCodes_nextCodes]
  split
  · exact .refl st
  split
  · exact .refl st
  rename_i hr _
  split
  · exact .refl st
  rename_i r _
  exact ipcBufferReadsAgree_popLinks st scId _ hr r.prev _ _

/-- **The written pop keeps every read**: each of its shapes writes a context,
reply links, bindings, release links and scheduler flags only. -/
theorem ipcBufferReadsAgree_replyPopWritten (st : SystemState) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) (home : Concurrency.CoreId) (keep : Bool) (core : Concurrency.CoreId) :
    ipcBufferReadsAgree (replyPopWritten st rid c home keep core) st := by
  unfold replyPopWritten
  repeat' (first | split | (dsimp only; split))
  all_goals first
    | exact .refl _
    | exact (ipcBufferReadsAgree_settleReturnedContext _ _ _).trans
        (ipcBufferReadsAgree_returnUnheldSchedContextInPlace _ _ _)
    | exact ipcBufferReadsAgree_severUnheldSchedContextInPlace _ _
    | exact ipcBufferReadsAgree_replyDonationPopInPlace _ _ _ _ _ _ _
    | exact ipcBufferReadsAgree_keepDonatedSchedContextInPlace _ _ _

theorem ipcBufferReadsAgree_replyRecvPopWritten (st : SystemState) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) (home : Concurrency.CoreId) :
    ipcBufferReadsAgree (replyRecvPopWritten st rid c home) st := by
  unfold replyRecvPopWritten
  repeat' (first | split | (dsimp only; split))
  all_goals first
    | exact .refl _
    | exact (ipcBufferReadsAgree_settleReturnedContext _ _ _).trans
        (ipcBufferReadsAgree_returnUnheldSchedContextInPlace _ _ _)
    | exact ipcBufferReadsAgree_severUnheldSchedContextInPlace _ _
    | exact (ipcBufferReadsAgree_settleReturnedContext _ _ _).trans
        (ipcBufferReadsAgree_returnDonatedSchedContextInPlace _ _ _ _)
    | exact ipcBufferReadsAgree_keepDonatedSchedContextInPlace _ _ _

/-! ## The reply that transfers capabilities, on every reply-stack shape -/

/-- **The pop a capability-transferring reply runs before its transfer, for a
caller whose server is recorded**: the reply-receive's written pop
(`replyRecvPopWritten`, the receive leg follows) when `recv`, else the reply's
written pop (`replyPopWritten`) then the server's priority walk.  Out of line,
so the transfer after it reads the popped state as one value rather than as a
join over the two pops, which kept the transfer's slot offsets from folding. -/
@[noinline] def replyCapsHeldPop (S1 : SystemState) (rid : SeLe4n.ReplyId)
    (c server : SeLe4n.ThreadId) (keepCurrent : Bool) (core : Concurrency.CoreId)
    (recv : Bool) : SystemState :=
  bif recv then replyRecvPopWritten S1 rid c (determineTargetCore S1 c)
  else (PriorityInheritance.propagatePipChainCrossCore
    (replyPopWritten S1 rid c (determineTargetCore S1 c) keepCurrent core) server core).1

/-- **The pop a capability-transferring reply runs before its transfer, for a
caller recording no server**: as `replyCapsHeldPop`, with no server to walk. -/
@[noinline] def replyCapsUnheldPop (S1 : SystemState) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) (keepCurrent : Bool) (core : Concurrency.CoreId)
    (recv : Bool) : SystemState :=
  bif recv then replyRecvPopWritten S1 rid c (determineTargetCore S1 c)
  else replyPopWritten S1 rid c (determineTargetCore S1 c) keepCurrent core

/-- **A reply to a caller whose server is recorded that transfers capabilities,
delivered**: the reply leg with the caller woken holding no message, the
written pop (`replyPopWritten`), the server's priority walk, the transfer in
place on no endpoint, then the caller's frame with the transfer's report.  The
replier and the caller enter as the words the transfer reads of them, read
before the reply's writes. -/
@[noinline] def performReplyPopCapsDelivered (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (svf : SeLe4n.ObjId) (svr : AccessRightSet) (sb : SeLe4n.VAddr)
    (srn : SeLe4n.ObjId) (srg : UInt64) (srz : UInt8) (count : Nat)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8)
    (keepCurrent : Bool := false) (recv : Bool := false) : SystemState :=
  let S1 := storeReplyRendezvousReady st c server rid
  let X := replyCapsHeldPop S1 rid c server keepCurrent core recv
  capTransferK X c.toObjId svf svr sb srn srg srz count rvf rvr rb rrn rrg rrz
    fun free dcn dsl n a0 b0 a1 b1 a2 b2 =>
    deliverCapsFrame
      (capStepsInfo c.toObjId false a0 b0 a1 b1 a2 b2 dcn dsl X 0 n free 0 0)
      (capStepsApply c.toObjId false rvf rvr rb a0 b0 a1 b1 a2 b2 dcn dsl 0 n free X)
      c layout rf len badgeWord badged

/-- **A reply to a caller recording no server that transfers capabilities,
delivered**: the reply leg, the written pop, the transfer, then the frame.  No
server's waiters to leave and no boost to revert. -/
@[noinline] def performReplyPopUnheldCapsDelivered (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (svf : SeLe4n.ObjId) (svr : AccessRightSet) (sb : SeLe4n.VAddr)
    (srn : SeLe4n.ObjId) (srg : UInt64) (srz : UInt8) (count : Nat)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8)
    (keepCurrent : Bool := false) (recv : Bool := false) : SystemState :=
  let S1 := storeReplyLegReady st c rid
  let X := replyCapsUnheldPop S1 rid c keepCurrent core recv
  capTransferK X c.toObjId svf svr sb srn srg srz count rvf rvr rb rrn rrg rrz
    fun free dcn dsl n a0 b0 a1 b1 a2 b2 =>
    deliverCapsFrame
      (capStepsInfo c.toObjId false a0 b0 a1 b1 a2 b2 dcn dsl X 0 n free 0 0)
      (capStepsApply c.toObjId false rvf rvr rb a0 b0 a1 b1 a2 b2 dcn dsl 0 n free X)
      c layout rf len badgeWord badged

/-- **The checked reply to a caller whose server is recorded that transfers
capabilities, written**: under the flow gate, a granting reply of at most four
words to an unfaulted caller blocked on it, the pop's refusal code reading
nothing, from a replier whose frame asks for the count its message-info word
names (`ReplyFrameCounted`), commits `performReplyPopCapsDelivered`'s state, for
every reply-stack shape. -/
theorem replyTransferChecked_popCapsWritten (ctx : LabelingContext) (st : SystemState)
    (replier c server : SeLe4n.ThreadId) (ct stcb : TCB) (ep : SeLe4n.ObjId)
    (rid : SeLe4n.ReplyId) (mi : MessageInfo) (regs : Array SeLe4n.RegValue)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId) (msg : IpcMessage)
    (hMsg : msg =
      { registers := Architecture.regMessageBody layout rf len,
        badge := SeLe4n.Badge.opt badgeWord badged })
    (hSz4 : Architecture.regMessageLength layout len ≤ 4)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep (some server))
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false) (hSRes : server.isReserved = false)
    (hK : replyPopRefusalCode st rid c = 0)
    (hNoF : ct.faultWords.isFault = false)
    (hFlow : securityFlowsTo (ctx.threadLabelOf replier) (ctx.threadLabelOf c) = true)
    (hS : st.getTcb? replier = some stcb) (hRq : ReplyFrameCounted st replier)
    (keep : Bool := false) :
    replyTransferOnCoreChecked ctx replier c mi regs msg true core st keep =
      .ok ((), performReplyPopCapsDelivered st c server rid layout rf len badgeWord badged core
        stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
        stcb.rootNode stcb.rootGuard stcb.rootGuardSize
        (routedExtraCaps stcb.registerContext) ct.bufferFrame ct.bufferRights ct.ipcBuffer
          ct.rootNode ct.rootGuard ct.rootGuardSize
        keep) := by
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hLC := storeLeavesIndexAndTypes_of_getTcb? hTc
  have hPre : replyPopRefusalPre? st rid c = none := by
    rw [← replyPopRefusalCode_eq, hK]; rfl
  have hSz' : ¬ msg.registers.size > maxMessageRegisters := by
    rw [hMsg, Architecture.regMessageBody_size]; simp only [maxMessageRegisters]; omega
  obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp ((SeLe4n.ThreadId.toValid?_isSome_iff c).mpr hCRes)
  obtain ⟨sgi, hD⟩ := endpointReplyCrossCoreDispatch_written st replier c (some server) ct ep rid
    msg core keep cv hSz' hT hIpc hRO hCRes hLC hcv
    (fun x hx => by cases hx; exact (SeLe4n.ThreadId.toValid?_isSome_iff _).mpr hSRes) hPre
  have hPF : ct.pendingFault = none := TCB.pendingFault_eq_none_of_not_isFault hNoF
  have hNF : threadHasPendingFault st c = false := by
    simp only [threadHasPendingFault, hTc, Option.bind_some, hPF, Option.isSome_none]
  have hTgt : receiverCapTarget? st c = capTargetOf st ct := by
    unfold receiverCapTarget? capTargetOf; rw [hTc]
  have hAX := (ipcBufferReadsAgree_propagatePipChainCrossCore _ server core).trans
    ((ipcBufferReadsAgree_replyPopWritten _ rid c
      (determineTargetCore (storeReplyRendezvousReady st c server rid) c) keep core).trans
      (ipcBufferReadsAgree_storeReplyRendezvousReady st c server rid))
  unfold replyTransferOnCoreChecked
  rw [hNF, endpointReplyCrossCoreDispatchChecked_flow_allowed _ _ _ _ _ _ hFlow keep]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hD]
  simp only []
  unfold replyDispatchWritten
  simp only [SystemState.unlinkReplyWaiterOpt]
  rw [show (storeReplyLeg st c rid msg).unlinkReplyWaiter c server =
      storeReplyRendezvous st c server rid msg from rfl,
    storeReplyRendezvous_eq_hold _ _ _ _ _]
  rw [determineTargetCore_msg c id _ id, replyPopWritten_msg c id _ id,
    propagatePipChainCrossCore_msg _ _ _ _ _ _ _]
  unfold replyTransferCaps
  rw [hRq stcb hS, hTgt]
  subst hMsg
  unfold performReplyPopCapsDelivered replyCapsHeldPop
  exact replyHeldCaps_eq_delivered st _ c layout rf len badgeWord badged stcb ct _ hAX hSz4

/-- **The checked reply to a caller recording no server that transfers
capabilities, written**: as `replyTransferChecked_popCapsWritten`, committing
`performReplyPopUnheldCapsDelivered`'s state. -/
theorem replyTransferChecked_popUnheldCapsWritten (ctx : LabelingContext) (st : SystemState)
    (replier c : SeLe4n.ThreadId) (ct stcb : TCB) (ep : SeLe4n.ObjId)
    (rid : SeLe4n.ReplyId) (mi : MessageInfo) (regs : Array SeLe4n.RegValue)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId) (msg : IpcMessage)
    (hMsg : msg =
      { registers := Architecture.regMessageBody layout rf len,
        badge := SeLe4n.Badge.opt badgeWord badged })
    (hSz4 : Architecture.regMessageLength layout len ≤ 4)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep none)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false)
    (hK : replyPopRefusalCode st rid c = 0)
    (hNoF : ct.faultWords.isFault = false)
    (hFlow : securityFlowsTo (ctx.threadLabelOf replier) (ctx.threadLabelOf c) = true)
    (hS : st.getTcb? replier = some stcb) (hRq : ReplyFrameCounted st replier)
    (keep : Bool := false) :
    replyTransferOnCoreChecked ctx replier c mi regs msg true core st keep =
      .ok ((), performReplyPopUnheldCapsDelivered st c rid layout rf len badgeWord badged core
        stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer
        stcb.rootNode stcb.rootGuard stcb.rootGuardSize
        (routedExtraCaps stcb.registerContext) ct.bufferFrame ct.bufferRights ct.ipcBuffer
          ct.rootNode ct.rootGuard ct.rootGuardSize
        keep) := by
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hLC := storeLeavesIndexAndTypes_of_getTcb? hTc
  have hPre : replyPopRefusalPre? st rid c = none := by
    rw [← replyPopRefusalCode_eq, hK]; rfl
  have hSz' : ¬ msg.registers.size > maxMessageRegisters := by
    rw [hMsg, Architecture.regMessageBody_size]; simp only [maxMessageRegisters]; omega
  obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp ((SeLe4n.ThreadId.toValid?_isSome_iff c).mpr hCRes)
  obtain ⟨sgi, hD⟩ := endpointReplyCrossCoreDispatch_written st replier c none ct ep rid
    msg core keep cv hSz' hT hIpc hRO hCRes hLC hcv (fun x hx => by cases hx) hPre
  have hPF : ct.pendingFault = none := TCB.pendingFault_eq_none_of_not_isFault hNoF
  have hNF : threadHasPendingFault st c = false := by
    simp only [threadHasPendingFault, hTc, Option.bind_some, hPF, Option.isSome_none]
  have hTgt : receiverCapTarget? st c = capTargetOf st ct := by
    unfold receiverCapTarget? capTargetOf; rw [hTc]
  have hAX := (ipcBufferReadsAgree_replyPopWritten _ rid c
      (determineTargetCore (storeReplyLegReady st c rid) c) keep core).trans
      (ipcBufferReadsAgree_storeReplyLegReady st c rid)
  unfold replyTransferOnCoreChecked
  rw [hNF, endpointReplyCrossCoreDispatchChecked_flow_allowed _ _ _ _ _ _ hFlow keep]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hD]
  simp only []
  unfold replyDispatchWritten
  simp only [SystemState.unlinkReplyWaiterOpt]
  rw [storeReplyLeg_eq_hold _ _ _ _]
  rw [determineTargetCore_msg c id _ id, replyPopWritten_msg c id _ id]
  unfold replyTransferCaps
  rw [hRq stcb hS, hTgt]
  subst hMsg
  unfold performReplyPopUnheldCapsDelivered replyCapsUnheldPop
  exact replyHeldCaps_eq_delivered st _ c layout rf len badgeWord badged stcb ct _ hAX hSz4


/-! ## The request a routed long reply makes -/

/-- The extra-capability count a routed long reply frame names is the count its
message-info word holds (`routedExtraCaps`). -/
theorem routedExtraCaps_eq_of_routedReplyLong {rf : SeLe4n.RegisterFile} {capAddr : SeLe4n.CPtr}
    {mi : MessageInfo}
    (hR : registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyLong capAddr mi) :
    routedExtraCaps rf = mi.extraCaps := by
  unfold registerRoutedSyscall at hR
  split at hR
  · unfold registerRoutedSyscallOf at hR
    dsimp only at hR
    cases hD : decodeMsgInfoWord (SeLe4n.readRegWord rf SeLe4n.arm64DefaultLayout.msgInfoReg) with
    | error e => rw [hD] at hR; cases hR
    | ok m =>
      rw [hD] at hR
      have hm : m = mi := by
        simp only [routedShortTail_eq, routedLongTail_eq] at hR
        by_cases hLen : m.length ≤ SeLe4n.arm64DefaultLayout.msgRegs.size ∨
            Architecture.RegisterDecode.syscallNumberReadsOverflow
              opCode = false <;>
          first | rw [if_pos hLen] at hR | rw [if_neg hLen] at hR
        repeat' split at hR
        all_goals first
          | (cases hR; rfl)
          | (cases hR; done)
          | (rcases unroutedSyscall_eq hR with h | ⟨h, -⟩ <;> cases h)
          | skip
        all_goals done
      subst hm
      unfold decodeMsgInfoWord at hD
      cases hD; rfl
  · cases hR

/-- The extra-capability count a routed long reply-receive frame names is the count its
message-info word holds (`routedExtraCaps`). -/
theorem routedExtraCaps_eq_of_routedReplyRecvLong {rf : SeLe4n.RegisterFile} {capAddr : SeLe4n.CPtr}
    {mi : MessageInfo}
    (hR : registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyRecvLong capAddr mi) :
    routedExtraCaps rf = mi.extraCaps := by
  unfold registerRoutedSyscall at hR
  split at hR
  · unfold registerRoutedSyscallOf at hR
    dsimp only at hR
    cases hD : decodeMsgInfoWord (SeLe4n.readRegWord rf SeLe4n.arm64DefaultLayout.msgInfoReg) with
    | error e => rw [hD] at hR; cases hR
    | ok m =>
      rw [hD] at hR
      have hm : m = mi := by
        simp only [routedShortTail_eq, routedLongTail_eq] at hR
        by_cases hLen : m.length ≤ SeLe4n.arm64DefaultLayout.msgRegs.size ∨
            Architecture.RegisterDecode.syscallNumberReadsOverflow
              opCode = false <;>
          first | rw [if_pos hLen] at hR | rw [if_neg hLen] at hR
        repeat' split at hR
        all_goals first
          | (cases hR; rfl)
          | (cases hR; done)
          | (rcases unroutedSyscall_eq hR with h | ⟨h, -⟩ <;> cases h)
          | skip
        all_goals done
      subst hm
      unfold decodeMsgInfoWord at hD
      cases hD; rfl
  · cases hR

/-- **The request a routed long reply makes**: under the grant right, the
replier's frame asks for the count its message-info word names, its overflow
slots all reading; without it, none. -/
theorem replyCapRequest_of_routedReplyLong (st : SystemState) (replier : SeLe4n.ThreadId)
    (stcb : TCB) (rf : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (sid : SyscallId) (g : Bool)
    (hS : st.getTcb? replier = some stcb) (hRf : stcb.registerContext = rf)
    (hR : (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyLong capAddr mi ∧
        sid = .reply) ∨
      (registerRoutedSyscall opCode SeLe4n.arm64DefaultLayout rf 32 = .replyRecvLong capAddr mi ∧
        sid = .replyRecv))
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st replier j = .ok w) :
    replyCapRequest st replier g =
      frameCapRequestOf st stcb (if g then routedExtraCaps rf else 0) := by
  have hX : routedExtraCaps rf = mi.extraCaps := by
    rcases hR with ⟨h, -⟩ | ⟨h, -⟩
    · exact routedExtraCaps_eq_of_routedReplyLong h
    · exact routedExtraCaps_eq_of_routedReplyRecvLong h
  have h0 : decodeSyscallArgsFromState opCode st replier SeLe4n.arm64DefaultLayout rf 32 =
      .ok (longMessageDecode sid st replier rf capAddr mi) := by
    rcases hR with h | h
    · exact decodeSyscallArgsFromState_of_routedReplyLong_ok st replier rf capAddr mi sid (.inl h)
        hRead
    · exact decodeSyscallArgsFromState_of_routedReplyLong_ok st replier rf capAddr mi sid
        (.inr (.inl h)) hRead
  obtain ⟨s, hD0⟩ := decodeSyscallArgsFromState_blockedSender h0
    (by rcases hR with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl)
  have hD : blockedSenderDecode st replier stcb =
      .ok { longMessageDecode sid st replier rf capAddr mi with syscallId := s } := by
    unfold blockedSenderDecode; rw [hRf]; exact hD0
  unfold replyCapRequest
  rw [hS]
  unfold senderFrameCapRequest
  cases g
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, frameCapRequestOf_zero]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hD, hX]
    rfl

end SeLe4n.Kernel
