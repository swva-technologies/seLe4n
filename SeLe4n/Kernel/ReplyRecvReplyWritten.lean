/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.RefusalCarryingEndpoint

/-!
# The reply-receive's reply step, written

WS-SX SX53.3 (no specification fallback): the reply step of a reply-receive
whose pop is admitted (`replyRecvAnsweringReplyLegR`: the reply leg, the pop,
the reply's capability transfer and the caller's answer) for every shape the
reply arm writes.  Where the reply leg's checks pass and the pop's refusal code
reads nothing on the entry state, the step is the reply leg's writes, the
reply-receive's written pop (`replyRecvPopWritten`) and the step's tail, and it
hands back what the pop returns read on the entry state
(`replyRecvAnsweringReplyLegR_written`).  Each shape is then a reply arm's
delivery form with the reply-receive's pop (`recv := true`).
-/

namespace SeLe4n.Kernel
open SeLe4n.Model SeLe4n.Kernel.RobinHood SeLe4n.Kernel.Concurrency

/-- The entry refusal reads nothing where the pop's refusal code reads
nothing. -/
theorem replyRecvEntryPopRefusal?_of_code {st : SystemState} {rid : SeLe4n.ReplyId}
    {c : SeLe4n.ThreadId} (hK : replyPopRefusalCode st rid c = 0) :
    replyRecvEntryPopRefusal? st rid c = none := by
  unfold replyRecvEntryPopRefusal?
  simp only [hK, ↓reduceIte, ite_self]

/-- **The reply-receive's reply step, written**: on a caller blocked on the
reply holding the reply object `rid`, a message within bounds and the pop's
refusal code reading nothing on the entry state, the step commits the reply
leg's writes, the written pop on the caller's home, then the transfer and the
caller's answer, and hands back what the pop returns read on the entry
state. -/
theorem replyRecvAnsweringReplyLegR_written (answer : Option Architecture.FaultReplyOutcome)
    (tid c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (msg : IpcMessage) (core : CoreId)
    (req : Option (Capability × Array SeLe4n.CPtr)) (target : Option (TCB × Option CSpaceAddr))
    (st : SystemState) (ct : TCB) (ep : SeLe4n.ObjId) (server? : Option SeLe4n.ThreadId)
    (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep server?)
    (hRO : ct.replyObject = some rid)
    (hCRes : c.isReserved = false)
    (hK : replyPopRefusalCode st rid c = 0) :
    replyRecvAnsweringReplyLegR answer tid rid c msg core req target st =
      match receiveTransferCapsDone req none target
          (replyRecvPopWritten ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?) rid c
            (determineTargetCore ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?) c)) with
      | (summary, s) =>
        .ok (replyRecvPopReturned? st rid c, replyRecvAnswerCaller answer s c summary.capInfo) := by
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hLC := storeLeavesIndexAndTypes_of_getTcb? hTc
  have hPre : replyPopRefusalPre? st rid c = none := by
    rw [← replyPopRefusalCode_eq, hK]; rfl
  have hEq := replyOnCore_eq_storeLegAll st tid c server? ct ep rid msg core hSz hT hIpc hRO hCRes
    hLC
  have hPop := replyRecvPopDonation_leg_written (msg := msg) (server? := server?) hT hCRes hPre
  have hPopR := replyRecvPopDonationR_eq rid c
    ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?)
  rw [hPop] at hPopR
  unfold replyRecvAnsweringReplyLegR
  rw [hEq]
  dsimp only
  rw [replyRecvEntryPopRefusal?_of_code hK]
  dsimp only
  revert hPopR
  cases replyRecvPopDonationR rid c ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c server?) with
  | error es => intro h; cases h
  | ok v =>
    intro h
    cases h
    dsimp only
    rw [replyRecvPopReturned?_leg st c ct rid msg server? hT]

/-! ## The step's tail on each shape -/

/-- The result a reply step hands on, read off its transfer's answer. -/
abbrev ReplyStepResult :=
  Except (KernelError × SystemState) (Option (SeLe4n.SchedContextId × SeLe4n.ThreadId) × SystemState)

/-- **The tail of a reply-receive's reply that transfers nothing, to a caller
whose server is recorded**: the transfer moves nothing and the caller's stage
is the frame written over the written pop (`performReplyPopDelivered` with the
reply-receive's pop). -/
theorem replyRecvTail_inert (st : SystemState) (tid c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (ct : TCB) (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (grant : Bool) (core : CoreId) (r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId))
    (msg : IpcMessage)
    (hMsg : msg =
      { registers := Architecture.regMessageBody layout rf len,
        badge := SeLe4n.Badge.opt badgeWord badged })
    (hSz4 : Architecture.regMessageLength layout len ≤ 4)
    (hTc : st.getTcb? c = some ct)
    (hI : replyTransferInert st tid ct grant = true) :
    (match receiveTransferCapsDone (replyCapRequest st tid grant) none (receiverCapTarget? st c)
        (replyRecvPopWritten
          ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c (some server)) rid c
          (determineTargetCore ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c (some server))
            c)) with
      | (summary, s) => (.ok (r, replyRecvAnswerCaller none s c summary.capInfo) : ReplyStepResult)) =
      .ok (r, performReplyPopDelivered st c server rid layout rf len badgeWord badged core false
        true) := by
  have hDone : ∀ P, receiveTransferCapsDone (replyCapRequest st tid grant) none
      (receiverCapTarget? st c) P = ({ results := #[] }, P) := by
    intro P
    have h1 := receiveTransferCaps_eq_done (replyCapRequest st tid grant) none
      (receiverCapTarget? st c) P
    have h2 := replyTransferCaps_of_inert st tid c grant ct hTc hI P
    unfold replyTransferCaps at h2
    exact Except.ok.inj (h1.symm.trans h2)
  rw [hDone]
  simp only [replyRecvAnswerCaller, CapTransferSummary.capInfo_empty, SystemState.unlinkReplyWaiterOpt]
  rw [show (storeReplyLeg st c rid msg).unlinkReplyWaiter c server =
      storeReplyRendezvous st c server rid msg from rfl,
    storeReplyRendezvous_eq_hold _ _ _ _ _]
  subst hMsg
  rw [determineTargetCore_msg c id _ id, replyRecvPopWritten_msg c id _ id,
    stageDeliveredMessage_holdMessage _ _ _
      (by rw [Architecture.regMessageBody_size]; exact hSz4),
    Architecture.returnFrameOfMessage_regMessageBody]
  unfold performReplyPopDelivered
  rw [Architecture.regMessageFrameW_eq]
  rfl

/-- As `replyRecvTail_inert`, to a caller recording no server
(`performReplyPopUnheldDelivered`). -/
theorem replyRecvTail_inertUnheld (st : SystemState) (tid c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (ct : TCB) (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (grant : Bool) (core : CoreId) (r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId))
    (msg : IpcMessage)
    (hMsg : msg =
      { registers := Architecture.regMessageBody layout rf len,
        badge := SeLe4n.Badge.opt badgeWord badged })
    (hSz4 : Architecture.regMessageLength layout len ≤ 4)
    (hTc : st.getTcb? c = some ct)
    (hI : replyTransferInert st tid ct grant = true) :
    (match receiveTransferCapsDone (replyCapRequest st tid grant) none (receiverCapTarget? st c)
        (replyRecvPopWritten
          ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c none) rid c
          (determineTargetCore ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c none)
            c)) with
      | (summary, s) => (.ok (r, replyRecvAnswerCaller none s c summary.capInfo) : ReplyStepResult)) =
      .ok (r, performReplyPopUnheldDelivered st c rid layout rf len badgeWord badged core false
        true) := by
  have hDone : ∀ P, receiveTransferCapsDone (replyCapRequest st tid grant) none
      (receiverCapTarget? st c) P = ({ results := #[] }, P) := by
    intro P
    have h1 := receiveTransferCaps_eq_done (replyCapRequest st tid grant) none
      (receiverCapTarget? st c) P
    have h2 := replyTransferCaps_of_inert st tid c grant ct hTc hI P
    unfold replyTransferCaps at h2
    exact Except.ok.inj (h1.symm.trans h2)
  rw [hDone]
  simp only [replyRecvAnswerCaller, CapTransferSummary.capInfo_empty, SystemState.unlinkReplyWaiterOpt]
  rw [storeReplyLeg_eq_hold _ _ _ _]
  subst hMsg
  rw [determineTargetCore_msg c id _ id, replyRecvPopWritten_msg c id _ id,
    stageDeliveredMessage_holdMessage _ _ _
      (by rw [Architecture.regMessageBody_size]; exact hSz4),
    Architecture.returnFrameOfMessage_regMessageBody]
  unfold performReplyPopUnheldDelivered
  rw [Architecture.regMessageFrameW_eq]
  rfl

/-- **The tail of a reply-receive's reply that transfers capabilities, to a
caller whose server is recorded**: the transfer in place over the written pop,
then the frame (`performReplyPopCapsDelivered` with the reply-receive's pop),
from a replier whose frame asks for the count its message-info word names. -/
theorem replyRecvTail_caps (st : SystemState) (tid c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (ct stcb : TCB) (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : CoreId) (r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId))
    (msg : IpcMessage)
    (hMsg : msg =
      { registers := Architecture.regMessageBody layout rf len,
        badge := SeLe4n.Badge.opt badgeWord badged })
    (hSz4 : Architecture.regMessageLength layout len ≤ 4)
    (hTc : st.getTcb? c = some ct)
    (hS : st.getTcb? tid = some stcb) (hRq : ReplyFrameCounted st tid) :
    (match receiveTransferCapsDone (replyCapRequest st tid true) none (receiverCapTarget? st c)
        (replyRecvPopWritten
          ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c (some server)) rid c
          (determineTargetCore ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c (some server))
            c)) with
      | (summary, s) => (.ok (r, replyRecvAnswerCaller none s c summary.capInfo) : ReplyStepResult)) =
      .ok (r, performReplyPopCapsDelivered st c server rid layout rf len badgeWord badged core
        stcb.spaceCells[2] stcb.ipcBuffer stcb.spaceCells[0]
        (routedExtraCaps stcb.registerContext) ct.spaceCells[2] ct.ipcBuffer ct.spaceCells[0]
        false true) := by
  have hTgt : receiverCapTarget? st c = capTargetOf st ct := by
    unfold receiverCapTarget? capTargetOf; rw [hTc]
  have hAX := (ipcBufferReadsAgree_replyRecvPopWritten _ rid c
      (determineTargetCore (storeReplyRendezvousReady st c server rid) c)).trans
      (ipcBufferReadsAgree_storeReplyRendezvousReady st c server rid)
  simp only [SystemState.unlinkReplyWaiterOpt]
  rw [show (storeReplyLeg st c rid msg).unlinkReplyWaiter c server =
      storeReplyRendezvous st c server rid msg from rfl,
    storeReplyRendezvous_eq_hold _ _ _ _ _]
  rw [determineTargetCore_msg c id _ id, replyRecvPopWritten_msg c id _ id]
  rw [hRq stcb hS, hTgt]
  subst hMsg
  have hH := replyHeldCaps_eq_delivered st _ c layout rf len badgeWord badged stcb ct
    (routedExtraCaps stcb.registerContext) hAX hSz4
  rw [receiveTransferCaps_eq_done] at hH
  generalize receiveTransferCapsDone _ none _ _ = D at hH ⊢
  obtain ⟨summary, s⟩ := D
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hH
  simp only [replyRecvAnswerCaller]
  rw [hH]
  rfl

/-- As `replyRecvTail_caps`, to a caller recording no server
(`performReplyPopUnheldCapsDelivered`). -/
theorem replyRecvTail_capsUnheld (st : SystemState) (tid c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (ct stcb : TCB) (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : CoreId) (r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId))
    (msg : IpcMessage)
    (hMsg : msg =
      { registers := Architecture.regMessageBody layout rf len,
        badge := SeLe4n.Badge.opt badgeWord badged })
    (hSz4 : Architecture.regMessageLength layout len ≤ 4)
    (hTc : st.getTcb? c = some ct)
    (hS : st.getTcb? tid = some stcb) (hRq : ReplyFrameCounted st tid) :
    (match receiveTransferCapsDone (replyCapRequest st tid true) none (receiverCapTarget? st c)
        (replyRecvPopWritten
          ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c none) rid c
          (determineTargetCore ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c none)
            c)) with
      | (summary, s) => (.ok (r, replyRecvAnswerCaller none s c summary.capInfo) : ReplyStepResult)) =
      .ok (r, performReplyPopUnheldCapsDelivered st c rid layout rf len badgeWord badged core
        stcb.spaceCells[2] stcb.ipcBuffer stcb.spaceCells[0]
        (routedExtraCaps stcb.registerContext) ct.spaceCells[2] ct.ipcBuffer ct.spaceCells[0]
        false true) := by
  have hTgt : receiverCapTarget? st c = capTargetOf st ct := by
    unfold receiverCapTarget? capTargetOf; rw [hTc]
  have hAX := (ipcBufferReadsAgree_replyRecvPopWritten _ rid c
      (determineTargetCore (storeReplyLegReady st c rid) c)).trans
      (ipcBufferReadsAgree_storeReplyLegReady st c rid)
  simp only [SystemState.unlinkReplyWaiterOpt]
  rw [storeReplyLeg_eq_hold _ _ _ _]
  rw [determineTargetCore_msg c id _ id, replyRecvPopWritten_msg c id _ id]
  rw [hRq stcb hS, hTgt]
  subst hMsg
  have hH := replyHeldCaps_eq_delivered st _ c layout rf len badgeWord badged stcb ct
    (routedExtraCaps stcb.registerContext) hAX hSz4
  rw [receiveTransferCaps_eq_done] at hH
  generalize receiveTransferCapsDone _ none _ _ = D at hH ⊢
  obtain ⟨summary, s⟩ := D
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hH
  simp only [replyRecvAnswerCaller]
  rw [hH]
  rfl

/-- A request for no capability transfers nothing. -/
theorem receiveTransferCapsDone_none (tgt : Option (TCB × Option CSpaceAddr)) (P : SystemState) :
    receiveTransferCapsDone none none tgt P = ({ results := #[] }, P) :=
  Except.ok.inj ((receiveTransferCaps_eq_done none none tgt P).symm)

/-- The fault answer a reply-receive owes a caller carrying fault `tf`, from a
reply of `len` words in the registers, is the in-place fault answer over those
words. -/
theorem replyRecvFaultAnswer_eq (X : SystemState) (c : SeLe4n.ThreadId) (ct : TCB)
    (tf : ThreadFault) (hPF : ct.pendingFault = some tf) (label : Nat)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (msg : IpcMessage) (hMsg : msg.registers = Architecture.regMessageBody layout rf len) :
    faultReplyApplyOnCore X c (Architecture.decodeFaultReply tf.fault tf.context
        { length := msg.registers.size, extraCaps := 0, label := label } msg.registers) =
      performFaultAnswer X c ct.faultKind label ct.faultIp ct.faultSp ct.faultLr
        ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5 ct.faultX6
        ct.faultX7 layout rf (Architecture.regMessageLength layout len) 0 := by
  rw [hMsg]
  exact faultReplyApplyOnCore_decode_eq_performFaultAnswer X c ct tf hPF _ _ layout rf _ 0
    (by simp only [Architecture.regMessageBody_size, Nat.min_self])
    (fun i h => by
      rw [Nat.add_zero]
      exact wordAt_regMessageBody layout rf len i h)

/-- **The tail of a reply-receive answering a faulted caller whose server is
recorded**: no transfer, then the fault answered over the written pop
(`performFaultReplyPopAnswer` with the reply-receive's pop). -/
theorem replyRecvTail_fault (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (ct : TCB) (tf : ThreadFault) (hPF : ct.pendingFault = some tf)
    (label : Nat) (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (core : CoreId) (r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId))
    (tgt : Option (TCB × Option CSpaceAddr)) (msg : IpcMessage)
    (hMsg : msg.registers = Architecture.regMessageBody layout rf len) :
    (match receiveTransferCapsDone none none tgt
        (replyRecvPopWritten
          ((storeReplyLeg st c rid IpcMessage.empty).unlinkReplyWaiterOpt c (some server)) rid c
          (determineTargetCore
            ((storeReplyLeg st c rid IpcMessage.empty).unlinkReplyWaiterOpt c (some server)) c)) with
      | (summary, s) => (.ok (r, replyRecvAnswerCaller (some (Architecture.decodeFaultReply
          tf.fault tf.context { length := msg.registers.size, extraCaps := 0, label := label }
          msg.registers)) s c summary.capInfo) : ReplyStepResult)) =
      .ok (r, performFaultReplyPopAnswer st c server rid core ct.faultKind label ct.faultIp
        ct.faultSp ct.faultLr ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5
        ct.faultX6 ct.faultX7 layout rf (Architecture.regMessageLength layout len) false true) := by
  rw [receiveTransferCapsDone_none]
  simp only [replyRecvAnswerCaller]
  rw [replyRecvFaultAnswer_eq _ c ct tf hPF label layout rf len msg hMsg]
  rfl

/-- As `replyRecvTail_fault`, to a caller recording no server
(`performFaultReplyPopUnheldAnswer`). -/
theorem replyRecvTail_faultUnheld (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (ct : TCB) (tf : ThreadFault) (hPF : ct.pendingFault = some tf)
    (label : Nat) (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (core : CoreId) (r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId))
    (tgt : Option (TCB × Option CSpaceAddr)) (msg : IpcMessage)
    (hMsg : msg.registers = Architecture.regMessageBody layout rf len) :
    (match receiveTransferCapsDone none none tgt
        (replyRecvPopWritten
          ((storeReplyLeg st c rid IpcMessage.empty).unlinkReplyWaiterOpt c none) rid c
          (determineTargetCore
            ((storeReplyLeg st c rid IpcMessage.empty).unlinkReplyWaiterOpt c none) c)) with
      | (summary, s) => (.ok (r, replyRecvAnswerCaller (some (Architecture.decodeFaultReply
          tf.fault tf.context { length := msg.registers.size, extraCaps := 0, label := label }
          msg.registers)) s c summary.capInfo) : ReplyStepResult)) =
      .ok (r, performFaultReplyPopUnheldAnswer st c rid core ct.faultKind label ct.faultIp
        ct.faultSp ct.faultLr ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5
        ct.faultX6 ct.faultX7 layout rf (Architecture.regMessageLength layout len) false true) := by
  rw [receiveTransferCapsDone_none]
  simp only [replyRecvAnswerCaller]
  rw [replyRecvFaultAnswer_eq _ c ct tf hPF label layout rf len msg hMsg]
  rfl

/-! ## The step, written -/

-- Its own compiled copy is never run (every caller inlines it), so it
-- extracts no boot-time constants into the image.
set_option compiler.extract_closed false in
/-- **The reply-receive's reply leg transfers no capability, decided in place**:
the reply capability lacks the grant right, or the replier `tid`'s frame names
no extra capability, or the answered caller `c` has no IPC buffer the kernel may
write or names no receive slot there (`replyTransferInertW`); a caller with no
TCB takes none.  Every in-place form of the arm answering an unfaulted caller is
taken only then, because none of them runs seL4's `doReplyTransfer` capability
transfer (`replyRecvReplyInertW_spec`, then `replyRecvReplyTransfer_of_inert`).
A word-only reply (no extra capability) passes on the count alone, whatever
receive path the caller configured. -/
@[inline] def replyRecvReplyInertW (st : SystemState) (tid c : SeLe4n.ThreadId) (grant : Bool) :
    Bool :=
  match st.getTcb? c with
  | some ct => replyTransferInertW st tid ct grant
  | none => true

/-- Whether the reply-receive's reply leg transfers no capability
(`replyRecvReplyInertW`), out of line, so the Call take's admission tests and
answers and the written reply step (`replyRecvReplyWritten`) share one copy
rather than each inlining the test into every exit of its own branches. -/
@[noinline] def replyRecvCallTakeReplyInert (st : SystemState) (tid c : SeLe4n.ThreadId)
    (grant : Bool) : Bool :=
  replyRecvReplyInertW st tid c grant

/-- **The reply-receive's reply step, written on a reply of at most four
words**: on the caller `c` blocked on its reply, a faulted caller is answered
from its fault words and the reply's registers (`performFaultReplyPopAnswer`),
an unfaulted one by the message alone where the reply transfers no capability
(`performReplyPopDelivered`) and by the transfer then the frame otherwise
(`performReplyPopCapsOfReplier`), each over the reply leg's writes and the
reply-receive's written pop.  A caller in no such state is left as it is: the
step's checks refuse it first (`replyRecvReplyStepK`).  Out of line, the
caller's words read before the writes, so its TCB is not held across them. -/
@[noinline] def replyRecvReplyWritten (st : SystemState) (tid c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (grant : Bool) (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (len label : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : CoreId) : SystemState :=
  match st.getTcb? c with
  | some ct =>
    let inert := replyRecvCallTakeReplyInert st tid c grant
    match ct.ipcState with
    | .blockedOnReply _ (some server) =>
      if ct.faultWords.isFault then
        performFaultReplyPopAnswer st c server rid core ct.faultKind label ct.faultIp ct.faultSp
          ct.faultLr ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5 ct.faultX6
          ct.faultX7 layout rf (Architecture.regMessageLength layout len) false true
      else if inert then
        performReplyPopDelivered st c server rid layout rf len badgeWord badged core false true
      else
        performReplyPopCapsOfReplier st c server rid layout rf len badgeWord badged core tid
          ct.spaceCells[2] ct.ipcBuffer ct.spaceCells[0] false true
    | .blockedOnReply _ none =>
      if ct.faultWords.isFault then
        performFaultReplyPopUnheldAnswer st c rid core ct.faultKind label ct.faultIp ct.faultSp
          ct.faultLr ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5 ct.faultX6
          ct.faultX7 layout rf (Architecture.regMessageLength layout len) false true
      else if inert then
        performReplyPopUnheldDelivered st c rid layout rf len badgeWord badged core false true
      else
        performReplyPopUnheldCapsOfReplier st c rid layout rf len badgeWord badged core tid
          ct.spaceCells[2] ct.ipcBuffer ct.spaceCells[0] false true
    | _ => st
  | none => st

-- Its own compiled copy is never run (every caller inlines it), so it
-- extracts no boot-time constants into the image.
set_option compiler.extract_closed false in
/-- **The reply-receive's reply step, checks first, in continuation form**: the
reply leg's refusals on the entry state (a caller that is reserved or has no
TCB, one not blocked on a reply, one holding no reply object), then the pop's
refusal read on the entry state, each handed to `kErr`; otherwise `kOk` on the
code of what the pop hands back, read on the entry state
(`replyRecvPopReturnedCode`), and the written step `write` on the entry state
(`replyRecvReplyWritten`, `replyRecvReplyWrittenLong`).  Nothing is built (`replyRecvAnsweringReplyLegR_stepK`). -/
@[inline] def replyRecvReplyStepK {β : Type} (c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (st : SystemState) (write : SystemState → SystemState) (kErr : KernelError → β)
    (kOk : Nat → SystemState → β) : β :=
  if c.isReserved then kErr .objectNotFound else
  match st.getTcb? c with
  | none => kErr .objectNotFound
  | some ct =>
    match ct.ipcState with
    | .blockedOnReply _ _ =>
      match ct.replyObject with
      | none => kErr .illegalState
      | some _ =>
        if replyPopRefusalCode st rid c != 0 then
          kErr (popRefusalError (replyPopRefusalCode st rid c))
        else kOk (replyRecvPopReturnedCode st rid c) (write st)
    | _ => kErr .replyCapInvalid

/-- The reply leg refuses a caller it finds no TCB for, on its entry state. -/
theorem endpointReplyOnCore_noTcb {replier c : SeLe4n.ThreadId} {msg : IpcMessage}
    {core : CoreId} {st : SystemState} (hSz : ¬ msg.registers.size > maxMessageRegisters)
    (h : lookupTcb st c = none) :
    endpointReplyOnCore replier c msg core st = (st, .error .objectNotFound) := by
  unfold endpointReplyOnCore
  rw [if_neg hSz, h]

/-- **The reply-receive's reply step is its written form** on a reply of at
most four words in the registers: where the pop is admitted
(`replyRecvPopAdmits`), the specification's step (`replyRecvAnsweringReplyLegR`,
at the answer, message and request the reply-receive builds for it) refuses on
the entry state exactly where `replyRecvReplyStepK`'s checks do, and otherwise
commits `replyRecvReplyWritten`'s state and hands back what the pop returns
read on the entry state. -/
theorem replyRecvAnsweringReplyLegR_stepK {β : Type} (E : KernelError → SystemState → β)
    (O : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId) → SystemState → β)
    (tid c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (grant : Bool)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len label : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : CoreId) (st : SystemState)
    (msg : IpcMessage)
    (hMsg : msg =
      { registers := Architecture.regMessageBody layout rf len,
        badge := SeLe4n.Badge.opt badgeWord badged })
    (hA : replyRecvPopAdmits st rid c = true) (hL : layout.msgRegs.size ≤ 4)
    (hRq : ReplyFrameCounted st tid) :
    (match replyRecvAnsweringReplyLegR (replyRecvCallerFaultAnswer? st c label msg) tid rid c
        (replyRecvLegMessage (replyRecvCallerFaultAnswer? st c label msg) msg) core
        (if (replyRecvCallerFaultAnswer? st c label msg).isSome then none
         else replyCapRequest st tid grant)
        (receiverCapTarget? st c) st with
      | .error (e, s) => E e s
      | .ok (r, s) => O r s) =
      replyRecvReplyStepK c rid st
        (fun s => replyRecvReplyWritten s tid c rid grant layout rf len label badgeWord badged core)
        (fun e => E e st) (fun _ s => O (replyRecvPopReturned? st rid c) s) := by
  have hSzM : ¬ msg.registers.size > maxMessageRegisters := by
    rw [hMsg, Architecture.regMessageBody_size]; unfold Architecture.regMessageLength; omega
  have hSzE : ¬ IpcMessage.empty.registers.size > maxMessageRegisters := by
    simp [IpcMessage.empty, maxMessageRegisters]
  have hSzL : ∀ a, ¬ (replyRecvLegMessage a msg).registers.size > maxMessageRegisters := by
    intro a; cases a
    · exact hSzM
    · exact hSzE
  have hSz4 := regMessageLength_le_four hL len
  unfold replyRecvReplyStepK
  by_cases hRes : c.isReserved = true
  · rw [if_pos hRes]
    have hLk : lookupTcb st c = none := by simp [lookupTcb, hRes]
    unfold replyRecvAnsweringReplyLegR
    rw [endpointReplyOnCore_noTcb (hSzL _) hLk]
  rw [if_neg hRes]
  have hCRes : c.isReserved = false := by simpa using hRes
  have hLk : ∀ t, st.getTcb? c = t → lookupTcb st c = t := by
    intro t h; simp [lookupTcb, hCRes, h]
  cases hT : st.getTcb? c with
  | none =>
    dsimp only
    unfold replyRecvAnsweringReplyLegR
    rw [endpointReplyOnCore_noTcb (hSzL _) (hLk _ hT)]
  | some ct =>
  dsimp only
  have hT' : st.objects[c.toObjId]? = some (.tcb ct) :=
    (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  cases hI : ct.ipcState with
  | blockedOnReply ep server? =>
    dsimp only
    cases hRO : ct.replyObject with
    | none =>
      dsimp only
      unfold replyRecvAnsweringReplyLegR
      rw [endpointReplyOnCore_noReplyObject_refused _ _ _ _ _ _ _ _ (hSzL _) (hLk _ hT) hI hRO]
    | some r =>
    dsimp only
    have hFr : replyRecvCallerFrameIs st c rid = true := by
      unfold replyRecvPopAdmits at hA
      exact ((Bool.and_eq_true _ _).mp hA).1
    unfold replyRecvCallerFrameIs at hFr
    rw [hLk _ hT] at hFr
    simp only [hRO, Bool.or_eq_true, beq_iff_eq, reduceCtorEq, false_or, Option.some.injEq] at hFr
    subst hFr
    have hAns : answeredReplyObject? st c = some r := by
      simp [answeredReplyObject?, hT, hRO]
    by_cases hK : replyPopRefusalCode st r c = 0
    · have hKb : (replyPopRefusalCode st r c != 0) = false := by simp [hK]
      rw [hKb, if_neg Bool.false_ne_true]
      cases hF : ct.faultWords.isFault with
      | true =>
        obtain ⟨tf, hPF⟩ : ∃ tf, ct.pendingFault = some tf :=
          Option.isSome_iff_exists.mp (by rw [TCB.pendingFault_isSome]; exact hF)
        rw [replyRecvCallerFaultAnswer?_of_fault st c ct tf label msg hT hPF]
        simp only [replyRecvLegMessage, Option.isSome_some, ↓reduceIte]
        rw [replyRecvAnsweringReplyLegR_written _ tid c r IpcMessage.empty core none _ st ct ep
          server? hSzE hT' hI hRO hCRes hK]
        cases server? with
        | some server =>
          rw [replyRecvTail_fault st c server r ct tf hPF label layout rf len core _ _ msg
            (by rw [hMsg])]
          unfold replyRecvReplyWritten
          simp only [hT, hI, hF, ↓reduceIte]
        | none =>
          rw [replyRecvTail_faultUnheld st c r ct tf hPF label layout rf len core _ _ msg
            (by rw [hMsg])]
          unfold replyRecvReplyWritten
          simp only [hT, hI, hF, ↓reduceIte]
      | false =>
        have hPF : ct.pendingFault = none := TCB.pendingFault_eq_none_of_not_isFault hF
        have hNF : threadHasPendingFault st c = false := by
          simp only [threadHasPendingFault, hT, Option.bind_some, hPF, Option.isSome_none]
        rw [replyRecvCallerFaultAnswer?_eq_none st c label msg hNF]
        simp only [replyRecvLegMessage, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [replyRecvAnsweringReplyLegR_written _ tid c r msg core _ _ st ct ep
          server? hSzM hT' hI hRO hCRes hK]
        cases hIn : replyTransferInertW st tid ct grant with
        | true =>
          cases server? with
          | some server =>
            rw [replyRecvTail_inert st tid c server r ct layout rf len badgeWord badged grant core
              _ msg hMsg hSz4 hT (replyTransferInert_of_W hIn)]
            unfold replyRecvReplyWritten
            simp only [replyRecvCallTakeReplyInert, replyRecvReplyInertW, hT, hI, hF, hIn, Bool.false_eq_true, ↓reduceIte]
          | none =>
            rw [replyRecvTail_inertUnheld st tid c r ct layout rf len badgeWord badged grant core
              _ msg hMsg hSz4 hT (replyTransferInert_of_W hIn)]
            unfold replyRecvReplyWritten
            simp only [replyRecvCallTakeReplyInert, replyRecvReplyInertW, hT, hI, hF, hIn, Bool.false_eq_true, ↓reduceIte]
        | false =>
          obtain rfl := grant_of_replyTransferring hIn
          obtain ⟨stcb, hS⟩ := replierTcb_of_replyTransferring hIn
          cases server? with
          | some server =>
            rw [replyRecvTail_caps st tid c server r ct stcb layout rf len badgeWord badged core
              _ msg hMsg hSz4 hT hS hRq]
            unfold replyRecvReplyWritten
            simp only [replyRecvCallTakeReplyInert, replyRecvReplyInertW, hT, hI, hF, hIn, Bool.false_eq_true, ↓reduceIte,
              performReplyPopCapsOfReplier, hS]
          | none =>
            rw [replyRecvTail_capsUnheld st tid c r ct stcb layout rf len badgeWord badged core
              _ msg hMsg hSz4 hT hS hRq]
            unfold replyRecvReplyWritten
            simp only [replyRecvCallTakeReplyInert, replyRecvReplyInertW, hT, hI, hF, hIn, Bool.false_eq_true, ↓reduceIte,
              performReplyPopUnheldCapsOfReplier, hS]
    · have hKb : (replyPopRefusalCode st r c != 0) = true := by simpa using hK
      rw [hKb, if_pos rfl]
      have hE : replyRecvEntryPopRefusal? st r c =
          some (popRefusalError (replyPopRefusalCode st r c)) := by
        unfold replyRecvEntryPopRefusal?
        simp [hAns, hK]
      have hLC := storeLeavesIndexAndTypes_of_getTcb? hT
      unfold replyRecvAnsweringReplyLegR
      rw [replyOnCore_eq_storeLegAll st tid c server? ct ep r _ core (hSzL _) hT' hI hRO hCRes hLC]
      dsimp only
      rw [hE]
  | _ =>
    dsimp only
    unfold replyRecvAnsweringReplyLegR
    rw [endpointReplyOnCore_not_blocked_eq _ _ _ _ _ _ (hSzL _) (hLk _ hT)
      (by intro ep s h; rw [hI] at h; cases h)]

/-! ## The long reply step -/

/-- A replier whose frame asks for the count its message-info word names, its
saved registers `rf`, asks under either grant right for the count the long
reply arm passes (`performReplyPopCapsLongOfReplier`). -/
theorem replyCapRequest_of_counted {st : SystemState} {tid : SeLe4n.ThreadId} {stcb : TCB}
    {rf : SeLe4n.RegisterFile} (hS : st.getTcb? tid = some stcb)
    (hReq : replyCapRequest st tid true = frameCapRequestOf st stcb (routedExtraCaps rf))
    (grant : Bool) :
    replyCapRequest st tid grant =
      frameCapRequestOf st stcb (if grant then routedExtraCaps rf else 0) := by
  cases grant with
  | true => rw [hReq]; rfl
  | false =>
    unfold replyCapRequest
    rw [hS]
    simp only [senderFrameCapRequest, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
      frameCapRequestOf_zero]

/-- **The tail of a long reply-receive's reply, to a caller whose server is
recorded**: the transfer in place over the written pop, then the long frame
(`performReplyPopCapsDeliveredLong` with the reply-receive's pop); a count of
none moves nothing. -/
theorem replyRecvTail_capsLong (st : SystemState) (tid c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (ct stcb : TCB) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (grant : Bool) (core : CoreId)
    (r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (msg : IpcMessage)
    (hMsg : msg =
      { registers := longReplyRecvRegs rf st tid len,
        badge := SeLe4n.Badge.opt badgeWord badged })
    (hLen : 4 ≤ len) (hTc : st.getTcb? c = some ct)
    (hS : st.getTcb? tid = some stcb)
    (hReq : replyCapRequest st tid true = frameCapRequestOf st stcb (routedExtraCaps rf)) :
    (match receiveTransferCapsDone (replyCapRequest st tid grant) none (receiverCapTarget? st c)
        (replyRecvPopWritten
          ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c (some server)) rid c
          (determineTargetCore ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c (some server))
            c)) with
      | (summary, s) => (.ok (r, replyRecvAnswerCaller none s c summary.capInfo) : ReplyStepResult)) =
      .ok (r, performReplyPopCapsDeliveredLong st c server rid rf len tid badgeWord badged core
        stcb.spaceCells[2] stcb.ipcBuffer stcb.spaceCells[0]
        (if grant then routedExtraCaps rf else 0) ct.spaceCells[2] ct.ipcBuffer ct.spaceCells[0]
        false true) := by
  have hTgt : receiverCapTarget? st c = capTargetOf st ct := by
    unfold receiverCapTarget? capTargetOf; rw [hTc]
  have hAX := (ipcBufferReadsAgree_replyRecvPopWritten _ rid c
      (determineTargetCore (storeReplyRendezvousReady st c server rid) c)).trans
      (ipcBufferReadsAgree_storeReplyRendezvousReady st c server rid)
  simp only [SystemState.unlinkReplyWaiterOpt]
  rw [show (storeReplyLeg st c rid msg).unlinkReplyWaiter c server =
      storeReplyRendezvous st c server rid msg from rfl,
    storeReplyRendezvous_eq_hold _ _ _ _ _]
  rw [determineTargetCore_msg c id _ id, replyRecvPopWritten_msg c id _ id]
  rw [replyCapRequest_of_counted hS hReq grant, hTgt]
  subst hMsg
  simp only [longReplyRecvMessage_eq]
  have hH := replyHeldCapsLong_eq_delivered st _ c tid rf len badgeWord badged stcb ct
    (if grant then routedExtraCaps rf else 0) hAX hLen
  rw [receiveTransferCaps_eq_done] at hH
  generalize receiveTransferCapsDone _ none _ _ = D at hH ⊢
  obtain ⟨summary, s⟩ := D
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hH
  simp only [replyRecvAnswerCaller]
  rw [hH]
  rfl

/-- As `replyRecvTail_capsLong`, to a caller recording no server
(`performReplyPopUnheldCapsDeliveredLong`). -/
theorem replyRecvTail_capsLongUnheld (st : SystemState) (tid c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (ct stcb : TCB) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (grant : Bool) (core : CoreId)
    (r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (msg : IpcMessage)
    (hMsg : msg =
      { registers := longReplyRecvRegs rf st tid len,
        badge := SeLe4n.Badge.opt badgeWord badged })
    (hLen : 4 ≤ len) (hTc : st.getTcb? c = some ct)
    (hS : st.getTcb? tid = some stcb)
    (hReq : replyCapRequest st tid true = frameCapRequestOf st stcb (routedExtraCaps rf)) :
    (match receiveTransferCapsDone (replyCapRequest st tid grant) none (receiverCapTarget? st c)
        (replyRecvPopWritten
          ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c none) rid c
          (determineTargetCore ((storeReplyLeg st c rid msg).unlinkReplyWaiterOpt c none)
            c)) with
      | (summary, s) => (.ok (r, replyRecvAnswerCaller none s c summary.capInfo) : ReplyStepResult)) =
      .ok (r, performReplyPopUnheldCapsDeliveredLong st c rid rf len tid badgeWord badged core
        stcb.spaceCells[2] stcb.ipcBuffer stcb.spaceCells[0]
        (if grant then routedExtraCaps rf else 0) ct.spaceCells[2] ct.ipcBuffer ct.spaceCells[0]
        false true) := by
  have hTgt : receiverCapTarget? st c = capTargetOf st ct := by
    unfold receiverCapTarget? capTargetOf; rw [hTc]
  have hAX := (ipcBufferReadsAgree_replyRecvPopWritten _ rid c
      (determineTargetCore (storeReplyLegReady st c rid) c)).trans
      (ipcBufferReadsAgree_storeReplyLegReady st c rid)
  simp only [SystemState.unlinkReplyWaiterOpt]
  rw [storeReplyLeg_eq_hold _ _ _ _]
  rw [determineTargetCore_msg c id _ id, replyRecvPopWritten_msg c id _ id]
  rw [replyCapRequest_of_counted hS hReq grant, hTgt]
  subst hMsg
  simp only [longReplyRecvMessage_eq]
  have hH := replyHeldCapsLong_eq_delivered st _ c tid rf len badgeWord badged stcb ct
    (if grant then routedExtraCaps rf else 0) hAX hLen
  rw [receiveTransferCaps_eq_done] at hH
  generalize receiveTransferCapsDone _ none _ _ = D at hH ⊢
  obtain ⟨summary, s⟩ := D
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hH
  simp only [replyRecvAnswerCaller]
  rw [hH]
  rfl

/-- **The tail of a long reply-receive answering a faulted caller whose server
is recorded**: no transfer, then the fault answered over the written pop, its
words past the fourth read from the replier's IPC buffer
(`performFaultReplyPopAnswerLong` with the reply-receive's pop). -/
theorem replyRecvTail_faultLong (st : SystemState) (tid c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (ct : TCB) (tf : ThreadFault) (hPF : ct.pendingFault = some tf)
    (label : Nat) (rf : SeLe4n.RegisterFile) (len : Nat) (hLen : 4 ≤ len)
    (core : CoreId) (r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId))
    (tgt : Option (TCB × Option CSpaceAddr)) (msg : IpcMessage)
    (hMsg : msg.registers = longReplyRecvRegs rf st tid len) :
    (match receiveTransferCapsDone none none tgt
        (replyRecvPopWritten
          ((storeReplyLeg st c rid IpcMessage.empty).unlinkReplyWaiterOpt c (some server)) rid c
          (determineTargetCore
            ((storeReplyLeg st c rid IpcMessage.empty).unlinkReplyWaiterOpt c (some server)) c)) with
      | (summary, s) => (.ok (r, replyRecvAnswerCaller (some (Architecture.decodeFaultReply
          tf.fault tf.context { length := msg.registers.size, extraCaps := 0, label := label }
          msg.registers)) s c summary.capInfo) : ReplyStepResult)) =
      .ok (r, performFaultReplyPopAnswerLong st c server rid core ct.faultKind label ct.faultIp
        ct.faultSp ct.faultLr ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5
        ct.faultX6 ct.faultX7 tid rf len false true) := by
  rw [receiveTransferCapsDone_none]
  simp only [replyRecvAnswerCaller]
  have hW := ((ipcBufferReadsAgree_replyRecvPopWritten (storeFaultReplyRendezvous st c server rid)
    rid c (determineTargetCore (storeFaultReplyRendezvous st c server rid) c)).trans
    (ipcBufferReadsAgree_storeFaultReplyRendezvous st c server rid)).words
  rw [hMsg]
  exact congrArg (fun s => (Except.ok (r, s) : ReplyStepResult))
    (faultReplyApplyOnCore_decode_eq_performFaultAnswerLong _ c ct tf hPF _ _ tid rf len
      (replyWordOr_longReplyRecvRegs st _ tid rf len label hLen hW))

/-- As `replyRecvTail_faultLong`, to a caller recording no server
(`performFaultReplyPopUnheldAnswerLong`). -/
theorem replyRecvTail_faultLongUnheld (st : SystemState) (tid c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (ct : TCB) (tf : ThreadFault) (hPF : ct.pendingFault = some tf)
    (label : Nat) (rf : SeLe4n.RegisterFile) (len : Nat) (hLen : 4 ≤ len)
    (core : CoreId) (r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId))
    (tgt : Option (TCB × Option CSpaceAddr)) (msg : IpcMessage)
    (hMsg : msg.registers = longReplyRecvRegs rf st tid len) :
    (match receiveTransferCapsDone none none tgt
        (replyRecvPopWritten
          ((storeReplyLeg st c rid IpcMessage.empty).unlinkReplyWaiterOpt c none) rid c
          (determineTargetCore
            ((storeReplyLeg st c rid IpcMessage.empty).unlinkReplyWaiterOpt c none) c)) with
      | (summary, s) => (.ok (r, replyRecvAnswerCaller (some (Architecture.decodeFaultReply
          tf.fault tf.context { length := msg.registers.size, extraCaps := 0, label := label }
          msg.registers)) s c summary.capInfo) : ReplyStepResult)) =
      .ok (r, performFaultReplyPopUnheldAnswerLong st c rid core ct.faultKind label ct.faultIp
        ct.faultSp ct.faultLr ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5
        ct.faultX6 ct.faultX7 tid rf len false true) := by
  rw [receiveTransferCapsDone_none]
  simp only [replyRecvAnswerCaller]
  have hW := ((ipcBufferReadsAgree_replyRecvPopWritten (storeFaultReplyLeg st c rid)
    rid c (determineTargetCore (storeFaultReplyLeg st c rid) c)).trans
    (ipcBufferReadsAgree_storeFaultReplyLeg st c rid)).words
  rw [hMsg]
  exact congrArg (fun s => (Except.ok (r, s) : ReplyStepResult))
    (faultReplyApplyOnCore_decode_eq_performFaultAnswerLong _ c ct tf hPF _ _ tid rf len
      (replyWordOr_longReplyRecvRegs st _ tid rf len label hLen hW))

/-- **The reply-receive's reply step, written on a reply of more than four
words**: as `replyRecvReplyWritten`, a faulted caller answered from its fault
words and the reply's words (`performFaultReplyPopAnswerLong`), the rest by the
transfer then the long frame (`performReplyPopCapsLongOfReplier`, a count of
none where the reply transfers nothing), over the reply leg's writes and the
reply-receive's written pop. -/
@[noinline] def replyRecvReplyWrittenLong (st : SystemState) (tid c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (grant : Bool) (rf : SeLe4n.RegisterFile) (len label : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : CoreId) : SystemState :=
  match st.getTcb? c with
  | some ct =>
    match ct.ipcState with
    | .blockedOnReply _ (some server) =>
      if ct.faultWords.isFault then
        performFaultReplyPopAnswerLong st c server rid core ct.faultKind label ct.faultIp
          ct.faultSp ct.faultLr ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5
          ct.faultX6 ct.faultX7 tid rf len false true
      else
        performReplyPopCapsLongOfReplier st c server rid rf len tid badgeWord badged core
          ct.spaceCells[2] ct.ipcBuffer ct.spaceCells[0] grant false true
    | .blockedOnReply _ none =>
      if ct.faultWords.isFault then
        performFaultReplyPopUnheldAnswerLong st c rid core ct.faultKind label ct.faultIp
          ct.faultSp ct.faultLr ct.faultX0 ct.faultX1 ct.faultX2 ct.faultX3 ct.faultX4 ct.faultX5
          ct.faultX6 ct.faultX7 tid rf len false true
      else
        performReplyPopUnheldCapsLongOfReplier st c rid rf len tid badgeWord badged core
          ct.spaceCells[2] ct.ipcBuffer ct.spaceCells[0] grant false true
    | _ => st
  | none => st

/-- **The long reply-receive's reply step is its written form**: as
`replyRecvAnsweringReplyLegR_stepK`, on a reply of `len` words, at least four,
from a replier `stcb` whose saved registers are `rf` and whose frame asks for
the count its message-info word names, committing
`replyRecvReplyWrittenLong`'s state. -/
theorem replyRecvAnsweringReplyLegR_stepKLong {β : Type} (E : KernelError → SystemState → β)
    (O : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId) → SystemState → β)
    (tid c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (grant : Bool)
    (rf : SeLe4n.RegisterFile) (len label : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : CoreId) (st : SystemState)
    (msg : IpcMessage) (stcb : TCB)
    (hMsg : msg =
      { registers := longReplyRecvRegs rf st tid len,
        badge := SeLe4n.Badge.opt badgeWord badged })
    (hA : replyRecvPopAdmits st rid c = true) (hLen : 4 ≤ len)
    (hSzL : ¬ (longReplyRecvRegs rf st tid len).size > maxMessageRegisters)
    (hS : st.getTcb? tid = some stcb)
    (hReq : replyCapRequest st tid true = frameCapRequestOf st stcb (routedExtraCaps rf)) :
    (match replyRecvAnsweringReplyLegR (replyRecvCallerFaultAnswer? st c label msg) tid rid c
        (replyRecvLegMessage (replyRecvCallerFaultAnswer? st c label msg) msg) core
        (if (replyRecvCallerFaultAnswer? st c label msg).isSome then none
         else replyCapRequest st tid grant)
        (receiverCapTarget? st c) st with
      | .error (e, s) => E e s
      | .ok (r, s) => O r s) =
      replyRecvReplyStepK c rid st
        (fun s => replyRecvReplyWrittenLong s tid c rid grant rf len label badgeWord badged core)
        (fun e => E e st) (fun _ s => O (replyRecvPopReturned? st rid c) s) := by
  have hSzM : ¬ msg.registers.size > maxMessageRegisters := by rw [hMsg]; exact hSzL
  have hSzE : ¬ IpcMessage.empty.registers.size > maxMessageRegisters := by
    simp [IpcMessage.empty, maxMessageRegisters]
  have hSzL' : ∀ a, ¬ (replyRecvLegMessage a msg).registers.size > maxMessageRegisters := by
    intro a; cases a
    · exact hSzM
    · exact hSzE
  have hMR : msg.registers = longReplyRecvRegs rf st tid len := by rw [hMsg]
  unfold replyRecvReplyStepK
  by_cases hRes : c.isReserved = true
  · rw [if_pos hRes]
    have hLk : lookupTcb st c = none := by simp [lookupTcb, hRes]
    unfold replyRecvAnsweringReplyLegR
    rw [endpointReplyOnCore_noTcb (hSzL' _) hLk]
  rw [if_neg hRes]
  have hCRes : c.isReserved = false := by simpa using hRes
  have hLk : ∀ t, st.getTcb? c = t → lookupTcb st c = t := by
    intro t h; simp [lookupTcb, hCRes, h]
  cases hT : st.getTcb? c with
  | none =>
    dsimp only
    unfold replyRecvAnsweringReplyLegR
    rw [endpointReplyOnCore_noTcb (hSzL' _) (hLk _ hT)]
  | some ct =>
  dsimp only
  have hT' : st.objects[c.toObjId]? = some (.tcb ct) :=
    (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  cases hI : ct.ipcState with
  | blockedOnReply ep server? =>
    dsimp only
    cases hRO : ct.replyObject with
    | none =>
      dsimp only
      unfold replyRecvAnsweringReplyLegR
      rw [endpointReplyOnCore_noReplyObject_refused _ _ _ _ _ _ _ _ (hSzL' _) (hLk _ hT) hI hRO]
    | some r =>
    dsimp only
    have hFr : replyRecvCallerFrameIs st c rid = true := by
      unfold replyRecvPopAdmits at hA
      exact ((Bool.and_eq_true _ _).mp hA).1
    unfold replyRecvCallerFrameIs at hFr
    rw [hLk _ hT] at hFr
    simp only [hRO, Bool.or_eq_true, beq_iff_eq, reduceCtorEq, false_or, Option.some.injEq] at hFr
    subst hFr
    have hAns : answeredReplyObject? st c = some r := by
      simp [answeredReplyObject?, hT, hRO]
    by_cases hK : replyPopRefusalCode st r c = 0
    · have hKb : (replyPopRefusalCode st r c != 0) = false := by simp [hK]
      rw [hKb, if_neg Bool.false_ne_true]
      cases hF : ct.faultWords.isFault with
      | true =>
        obtain ⟨tf, hPF⟩ : ∃ tf, ct.pendingFault = some tf :=
          Option.isSome_iff_exists.mp (by rw [TCB.pendingFault_isSome]; exact hF)
        rw [replyRecvCallerFaultAnswer?_of_fault st c ct tf label msg hT hPF]
        simp only [replyRecvLegMessage, Option.isSome_some, ↓reduceIte]
        rw [replyRecvAnsweringReplyLegR_written _ tid c r IpcMessage.empty core none _ st ct ep
          server? hSzE hT' hI hRO hCRes hK]
        cases server? with
        | some server =>
          rw [replyRecvTail_faultLong st tid c server r ct tf hPF label rf len hLen core _ _ msg hMR]
          unfold replyRecvReplyWrittenLong
          simp only [hT, hI, hF, ↓reduceIte]
        | none =>
          rw [replyRecvTail_faultLongUnheld st tid c r ct tf hPF label rf len hLen core _ _ msg
            hMR]
          unfold replyRecvReplyWrittenLong
          simp only [hT, hI, hF, ↓reduceIte]
      | false =>
        have hPF : ct.pendingFault = none := TCB.pendingFault_eq_none_of_not_isFault hF
        have hNF : threadHasPendingFault st c = false := by
          simp only [threadHasPendingFault, hT, Option.bind_some, hPF, Option.isSome_none]
        rw [replyRecvCallerFaultAnswer?_eq_none st c label msg hNF]
        simp only [replyRecvLegMessage, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [replyRecvAnsweringReplyLegR_written _ tid c r msg core _ _ st ct ep
          server? hSzM hT' hI hRO hCRes hK]
        cases server? with
        | some server =>
          rw [replyRecvTail_capsLong st tid c server r ct stcb rf len badgeWord badged grant core
            _ msg hMsg hLen hT hS hReq]
          unfold replyRecvReplyWrittenLong
          simp only [hT, hI, hF, Bool.false_eq_true, ↓reduceIte,
            performReplyPopCapsLongOfReplier, hS]
        | none =>
          rw [replyRecvTail_capsLongUnheld st tid c r ct stcb rf len badgeWord badged grant core
            _ msg hMsg hLen hT hS hReq]
          unfold replyRecvReplyWrittenLong
          simp only [hT, hI, hF, Bool.false_eq_true, ↓reduceIte,
            performReplyPopUnheldCapsLongOfReplier, hS]
    · have hKb : (replyPopRefusalCode st r c != 0) = true := by simpa using hK
      rw [hKb, if_pos rfl]
      have hE : replyRecvEntryPopRefusal? st r c =
          some (popRefusalError (replyPopRefusalCode st r c)) := by
        unfold replyRecvEntryPopRefusal?
        simp [hAns, hK]
      have hLC := storeLeavesIndexAndTypes_of_getTcb? hT
      unfold replyRecvAnsweringReplyLegR
      rw [replyOnCore_eq_storeLegAll st tid c server? ct ep r _ core (hSzL' _) hT' hI hRO hCRes
        hLC]
      dsimp only
      rw [hE]
  | _ =>
    dsimp only
    unfold replyRecvAnsweringReplyLegR
    rw [endpointReplyOnCore_not_blocked_eq _ _ _ _ _ _ (hSzL' _) (hLk _ hT)
      (by intro ep s h; rw [hI] at h; cases h)]

/-! ## The receive leg, at the pop's code -/

/-- **The nothing-received outcome, at the code of what the pop returned**
(`replyRecvPopReturnedCode`: the holder's id, 0 where the pop returned
nothing): `replyRecvNothingReceived` with no context record built. -/
def replyRecvNothingReceivedCode (recordedServer : SeLe4n.ThreadId) (serverCore : CoreId)
    (code : Nat) (st : SystemState) : SystemState :=
  if code = 0 then (PriorityInheritance.propagatePipChainCrossCore st recordedServer serverCore).1
  else (PriorityInheritance.propagatePipChainCrossCore
    (descheduleKeepingCurrentOnCore st ⟨code⟩ serverCore) recordedServer serverCore).1

/-- **The reply-receive's receive leg, at the code of what the pop returned**:
`replyRecvReceiveLegC` reading whether the pop returned a context and its
holder off the code (`replyRecvReceiveLegCode_eq`), so nothing is built. -/
@[inline] def replyRecvReceiveLegCode (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (executingCore : CoreId) (recordedServer : SeLe4n.ThreadId)
    (code : Nat) : RefusalCarrying Unit :=
  fun stA =>
    match replyRecvReceiveLegRefusal? epId tid rid stA with
    | some e =>
        .error (e, replyRecvNothingReceivedCode recordedServer executingCore code
          (receiveReturnSchedContextFast true stA tid.val))
    | none =>
        .ok ((), replyRecvReceiveLegPerform epId tid rid.val executingCore (code != 0)
          (if code = 0 then tid else ⟨code⟩) recordedServer stA)

/-- The receive leg at the pop's code is the receive leg at what the pop
returns, both read on the entry state `st`. -/
theorem replyRecvReceiveLegCode_eq (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (executingCore : CoreId) (recordedServer : SeLe4n.ThreadId)
    (st : SystemState) (c : SeLe4n.ThreadId) (stA : SystemState) :
    replyRecvReceiveLegCode epId tid rid executingCore recordedServer
        (replyRecvPopReturnedCode st rid c) stA =
      replyRecvReceiveLegC epId tid rid executingCore recordedServer
        (replyRecvPopReturned? st rid c) stA := by
  obtain ⟨h1, h2⟩ := replyRecvPopReturned?_of_code st rid c
  generalize replyRecvPopReturned? st rid c = ret at h1 h2
  generalize replyRecvPopReturnedCode st rid c = code at h1 h2
  unfold replyRecvReceiveLegCode replyRecvReceiveLegC
  rcases ret with _ | ⟨sc, h⟩
  · have h0 : code = 0 := by simpa using h1
    subst h0
    simp only [replyRecvNothingReceivedCode, replyRecvNothingReceived, replyRecvReturnedHolder,
      ↓reduceIte, Option.isSome_none, bne_self_eq_false]
    cases replyRecvReceiveLegRefusal? epId tid rid stA <;> rfl
  · have h0 : code ≠ 0 := by simpa using h1
    simp only [Option.map_some, Option.getD_some, h0, ↓reduceIte] at h2
    subst h2
    simp only [replyRecvNothingReceivedCode, replyRecvNothingReceived, replyRecvReturnedHolder,
      h0, ↓reduceIte, Option.isSome_some]
    have hb : (code != 0) = true := by simpa using h0
    rw [hb]
    cases replyRecvReceiveLegRefusal? epId tid rid stA <;> rfl

/-- The step's continuations agree where they are run: on the code of what the
pop returns and the written state, both read on the entry state. -/
theorem replyRecvReplyStepK_congr_ok {β : Type} (c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (st : SystemState) (write : SystemState → SystemState) (kErr : KernelError → β)
    (k k' : Nat → SystemState → β)
    (h : k (replyRecvPopReturnedCode st rid c) (write st) =
      k' (replyRecvPopReturnedCode st rid c) (write st)) :
    replyRecvReplyStepK c rid st write kErr k = replyRecvReplyStepK c rid st write kErr k' := by
  unfold replyRecvReplyStepK
  simp only [h]

/-- The nothing-received outcome at the pop's code is the outcome at what the
pop returns, both read on the entry state `st`. -/
theorem replyRecvNothingReceivedCode_eq (recordedServer : SeLe4n.ThreadId) (serverCore : CoreId)
    (st : SystemState) (rid : SeLe4n.ReplyId) (c : SeLe4n.ThreadId) (stA : SystemState) :
    replyRecvNothingReceivedCode recordedServer serverCore (replyRecvPopReturnedCode st rid c) stA =
      replyRecvNothingReceived recordedServer serverCore (replyRecvPopReturned? st rid c) stA := by
  obtain ⟨h1, h2⟩ := replyRecvPopReturned?_of_code st rid c
  generalize replyRecvPopReturned? st rid c = ret at h1 h2
  generalize replyRecvPopReturnedCode st rid c = code at h1 h2
  unfold replyRecvNothingReceivedCode replyRecvNothingReceived
  rcases ret with _ | ⟨sc, h⟩
  · have h0 : code = 0 := by simpa using h1
    simp [h0]
  · have h0 : code ≠ 0 := by simpa using h1
    simp only [Option.map_some, Option.getD_some, h0, ↓reduceIte] at h2
    subst h2
    simp [h0]

/-- `replyRecvAnsweringReplyLegR_stepK` with its result handed back as it is. -/
theorem replyRecvAnsweringReplyLegR_eq_stepK
    (tid c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (grant : Bool)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len label : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : CoreId) (st : SystemState)
    (msg : IpcMessage)
    (hMsg : msg =
      { registers := Architecture.regMessageBody layout rf len,
        badge := SeLe4n.Badge.opt badgeWord badged })
    (hA : replyRecvPopAdmits st rid c = true) (hL : layout.msgRegs.size ≤ 4)
    (hRq : ReplyFrameCounted st tid) :
    replyRecvAnsweringReplyLegR (replyRecvCallerFaultAnswer? st c label msg) tid rid c
        (replyRecvLegMessage (replyRecvCallerFaultAnswer? st c label msg) msg) core
        (if (replyRecvCallerFaultAnswer? st c label msg).isSome then none
         else replyCapRequest st tid grant)
        (receiverCapTarget? st c) st =
      replyRecvReplyStepK c rid st
        (fun s => replyRecvReplyWritten s tid c rid grant layout rf len label badgeWord badged core)
        (fun e => .error (e, st)) (fun _ s => .ok (replyRecvPopReturned? st rid c, s)) := by
  have h := replyRecvAnsweringReplyLegR_stepK
    (fun e s => (Except.error (e, s) : Except (KernelError × SystemState)
      (Option (SeLe4n.SchedContextId × SeLe4n.ThreadId) × SystemState)))
    (fun r s => .ok (r, s)) tid c rid grant layout rf len label badgeWord badged core st msg hMsg
    hA hL hRq
  dsimp only at h
  rw [← h]
  cases replyRecvAnsweringReplyLegR (replyRecvCallerFaultAnswer? st c label msg) tid rid c
        (replyRecvLegMessage (replyRecvCallerFaultAnswer? st c label msg) msg) core
        (if (replyRecvCallerFaultAnswer? st c label msg).isSome then none
         else replyCapRequest st tid grant)
        (receiverCapTarget? st c) st with
  | error es => obtain ⟨e, s⟩ := es; rfl
  | ok p => obtain ⟨r, s⟩ := p; rfl


/-- `replyRecvAnsweringReplyLegR_stepKLong` with its result handed back as it is. -/
theorem replyRecvAnsweringReplyLegR_eq_stepKLong
    (tid c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (grant : Bool)
    (rf : SeLe4n.RegisterFile) (len label : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : CoreId) (st : SystemState)
    (msg : IpcMessage) (stcb : TCB)
    (hMsg : msg =
      { registers := longReplyRecvRegs rf st tid len,
        badge := SeLe4n.Badge.opt badgeWord badged })
    (hA : replyRecvPopAdmits st rid c = true) (hLen : 4 ≤ len)
    (hSzL : ¬ (longReplyRecvRegs rf st tid len).size > maxMessageRegisters)
    (hS : st.getTcb? tid = some stcb)
    (hReq : replyCapRequest st tid true = frameCapRequestOf st stcb (routedExtraCaps rf)) :
    replyRecvAnsweringReplyLegR (replyRecvCallerFaultAnswer? st c label msg) tid rid c
        (replyRecvLegMessage (replyRecvCallerFaultAnswer? st c label msg) msg) core
        (if (replyRecvCallerFaultAnswer? st c label msg).isSome then none
         else replyCapRequest st tid grant)
        (receiverCapTarget? st c) st =
      replyRecvReplyStepK c rid st
        (fun s => replyRecvReplyWrittenLong s tid c rid grant rf len label badgeWord badged core)
        (fun e => .error (e, st)) (fun _ s => .ok (replyRecvPopReturned? st rid c, s)) := by
  have h := replyRecvAnsweringReplyLegR_stepKLong
    (fun e s => (Except.error (e, s) : Except (KernelError × SystemState)
      (Option (SeLe4n.SchedContextId × SeLe4n.ThreadId) × SystemState)))
    (fun r s => .ok (r, s)) tid c rid grant rf len label badgeWord badged core st msg stcb hMsg
    hA hLen hSzL hS hReq
  dsimp only at h
  rw [← h]
  cases replyRecvAnsweringReplyLegR (replyRecvCallerFaultAnswer? st c label msg) tid rid c
        (replyRecvLegMessage (replyRecvCallerFaultAnswer? st c label msg) msg) core
        (if (replyRecvCallerFaultAnswer? st c label msg).isSome then none
         else replyCapRequest st tid grant)
        (receiverCapTarget? st c) st with
  | error es => obtain ⟨e, s⟩ := es; rfl
  | ok p => obtain ⟨r, s⟩ := p; rfl


end SeLe4n.Kernel
