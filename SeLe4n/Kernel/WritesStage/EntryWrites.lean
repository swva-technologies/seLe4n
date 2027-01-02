-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.DispatchWrites
import SeLe4n.Kernel.WritesStage.RefusalKept
import SeLe4n.Kernel.WritesStage.KernelKept.Tail4
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.EntryContextMatches
import SeLe4n.Kernel.SyscallDispatchEntry
import SeLe4n.Kernel.FaultEntry
import SeLe4n.Kernel.InterruptEntry
import SeLe4n.Kernel.Concurrency.Runtime
import SeLe4n.Kernel.TimeoutTickBracket

/-! # Each kernel entry's physical writes, counted

Every entry starts from a drained ledger and hands the HAL the writes its
commit owes.  This file bounds that list for each entry: the refusal states a
reply-receive reports, the ABI dispatch, the step's return staging and
scheduling point, and the entry around them. -/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Architecture SeLe4n.Kernel.Architecture.IpcBufferRead
namespace WritesStage

/-- A reply-receive that received nothing hands back its lent context: no write. -/
theorem replyRecvNothingReceived (core : Concurrency.CoreId)
    (ret? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (s : SystemState) :
    WritesStage P 0 s (Kernel.replyRecvNothingReceived core ret? s) := by
  unfold Kernel.replyRecvNothingReceived
  cases ret? with
  | none => exact refl _ _ s
  | some p =>
    obtain ⟨_, holder⟩ := p
    dsimp only
    exact of_ledger_eq (by ledger_close) (by ledger_close)

/-- A step that ends owing what it was handed appends nothing. -/
theorem of_ledgerSame {P : PhysicalWrite → Prop} {k : Nat} {st s : SystemState}
    (h : LedgerKept.LedgerSame s st) : WritesStage P k st s := of_ledger_eq h.1 h.2

/-- **A refused reply-receive body's stopped state** (no premise): the reply,
the donation pop, the reply's transfer, the caller's answer and the context's
return, each at most once. -/
theorem endpointReplyRecvAnsweringBodyR_error
    {answer : Option Architecture.FaultReplyOutcome} {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {msg : IpcMessage}
    {core : Concurrency.CoreId}
    {req : Option (Capability × Array SeLe4n.CPtr)} {target : Option (TCB × Option CSpaceAddr)}
    {st s : SystemState} {e : KernelError} (hReq : CapRequestBounded req)
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci))
    (h : endpointReplyRecvAnsweringBodyR answer epId tid rid prevCaller msg core req target st =
      .error (e, s)) :
    WritesStage P (maxExtraCaps + maxOverflowSlots) st s := by
  unfold endpointReplyRecvAnsweringBodyR at h
  have h1 : WritesStage P 0 st (endpointReplyOnCore tid prevCaller msg core st).1 :=
    of_ledger_eq (by ledger_close) (by ledger_close)
  generalize endpointReplyOnCore tid prevCaller msg core st = Rp at h1 h
  obtain ⟨st1, r1⟩ := Rp
  cases r1 with
  | error e1 => cases h; exact h1.mono (Nat.zero_le _)
  | ok sgi =>
  dsimp only at h
  cases hE : replyRecvEntryPopRefusal? st rid prevCaller with
  | some e' => rw [hE] at h; cases h; exact refl _ _ st
  | none =>
  rw [hE] at h
  dsimp only at h
  have hPopS := LedgerKept.replyRecvPopDonationR_ledgerSame rid prevCaller st1
  cases hPop : replyRecvPopDonationR rid prevCaller st1 with
  | error es =>
    rw [hPop] at h; obtain ⟨e2, s2⟩ := es; cases h
    exact (h1.trans (k' := 0) (of_ledgerSame (hPopS.2 _ _ hPop))).mono (Nat.zero_le _)
  | ok r =>
  obtain ⟨ret?, popped⟩ := r
  rw [hPop] at h
  dsimp only at h
  have h2 : WritesStage P 0 st popped := h1.trans (k' := 0) (of_ledgerSame (hPopS.1 _ _ hPop))
  have hXo := receiveTransferCaps_eq_done req none target popped
  generalize receiveTransferCapsDone req none target popped = D at hXo h
  obtain ⟨summary, st1p⟩ := D
  dsimp only at h
  have h3 := h2.trans (receiveTransferCaps hReq hBadge hXo)
  have h4 := h3.trans (replyRecvAnswerCaller answer st1p prevCaller summary.capInfo hStage)
  generalize Kernel.replyRecvAnswerCaller answer st1p prevCaller summary.capInfo = stA at h4 h
  have h5 := h4.trans (k' := 0) (of_ledger_eq (st' := Kernel.receiveReturnSchedContext true stA tid)
    (by ledger_close) (by ledger_close))
  generalize Kernel.receiveReturnSchedContext true stA tid = X at h5 h
  generalize hV : Kernel.endpointReceiveWithCapsOnCore epId tid (some rid) core X = V at h
  obtain ⟨st2, r2⟩ := V
  cases r2 with
  | error e2 =>
    cases h
    rw [endpointReceiveWithCapsOnCore_error_state hV]
    exact (h5.trans (replyRecvNothingReceived _ _ _)).mono (by omega)
  | ok v =>
  obtain ⟨next, summary', sgi'⟩ := v
  dsimp only at h
  cases hQ : replyRecvPostReceiveDonationR tid next ret? st2 with
  | ok u => rw [hQ] at h; obtain ⟨⟨⟩, _⟩ := u; cases h
  | error es =>
    rw [hQ] at h
    obtain ⟨e3, s3⟩ := es
    cases h
    exact (h5.trans (replyRecvNothingReceived _ _ _)).mono (by omega)

/-- **A refused reply-receive's stopped state**: the reply, the donation pop,
the receive's capability transfer, the caller's answer and the context's
return, each run at most once before it stopped. -/
theorem replyRecvTransferStoppedState {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat} {msg : IpcMessage}
    {grant : Bool} {core : Concurrency.CoreId} {st : SystemState}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci)) :
    WritesStage P (maxExtraCaps + maxOverflowSlots) st
      (Kernel.replyRecvTransferStoppedState epId tid rid prevCaller label msg grant core st) := by
  rcases replyRecvTransferStoppedState_cases epId tid rid prevCaller label msg grant core st with
    hE | ⟨-, e, hB⟩
  · rw [hE]; exact refl _ _ st
  have hReq : CapRequestBounded (if (replyRecvCallerFaultAnswer? st prevCaller label msg).isSome
      then none else replyCapRequest st tid grant) := by
    split
    · exact capRequestBounded_none
    · exact replyCapRequest_bounded st tid grant
  exact endpointReplyRecvAnsweringBodyR_error hReq hBadge hStage hB

/-- The answering body's stopped state: the reply, the donation pop, the
transfer, the answer and the context's return, each at most once. -/
theorem endpointReplyRecvAnsweringBodyThenRStopped
    {answer : Option Architecture.FaultReplyOutcome}
    {recvEp : SystemState → Except KernelError SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {msg : IpcMessage}
    {core : Concurrency.CoreId}
    {req : Option (Capability × Array SeLe4n.CPtr)} {target : Option (TCB × Option CSpaceAddr)}
    {st : SystemState} (hReq : CapRequestBounded req)
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci)) :
    WritesStage P (maxExtraCaps + maxOverflowSlots) st
      (_root_.SeLe4n.Kernel.RefusalCarrying.stoppedState (endpointReplyRecvAnsweringBodyThenR
        answer recvEp tid rid prevCaller msg core req target) st) := by
  unfold _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState endpointReplyRecvAnsweringBodyThenR
  have h1 : WritesStage P 0 st (endpointReplyOnCore tid prevCaller msg core st).1 :=
    of_ledger_eq (by ledger_close) (by ledger_close)
  generalize endpointReplyOnCore tid prevCaller msg core st = Rp at h1
  obtain ⟨st1, r1⟩ := Rp
  cases r1 with
  | error e1 => exact h1.mono (Nat.zero_le _)
  | ok sgi =>
  dsimp only
  cases replyRecvEntryPopRefusal? st rid prevCaller with
  | some e' => exact refl _ _ st
  | none =>
  dsimp only
  have hPopS := LedgerKept.replyRecvPopDonationR_ledgerSame rid prevCaller st1
  cases hPop : replyRecvPopDonationR rid prevCaller st1 with
  | error es =>
    obtain ⟨e2, s2⟩ := es
    exact (h1.trans (k' := 0) (of_ledgerSame (hPopS.2 _ _ hPop))).mono (Nat.zero_le _)
  | ok r =>
  obtain ⟨ret?, popped⟩ := r
  dsimp only
  have h2 : WritesStage P 0 st popped := h1.trans (k' := 0) (of_ledgerSame (hPopS.1 _ _ hPop))
  have hXo := receiveTransferCaps_eq_done req none target popped
  generalize receiveTransferCapsDone req none target popped = D at hXo ⊢
  obtain ⟨summary, st1p⟩ := D
  dsimp only
  have h3 := h2.trans (receiveTransferCaps hReq hBadge hXo)
  have h4 := h3.trans (replyRecvAnswerCaller answer st1p prevCaller summary.capInfo hStage)
  generalize Kernel.replyRecvAnswerCaller answer st1p prevCaller summary.capInfo = stA at h4 ⊢
  cases recvEp stA with
  | error e => exact (h4.trans (replyRecvNothingReceived _ _ _)).mono (by omega)
  | ok epId =>
  dsimp only
  have h5 := h4.trans (k' := 0) (of_ledger_eq (st' := Kernel.receiveReturnSchedContext true stA tid)
    (by ledger_close) (by ledger_close))
  generalize Kernel.receiveReturnSchedContext true stA tid = X at h5 ⊢
  generalize hV : Kernel.endpointReceiveWithCapsOnCore epId tid (some rid) core X = V
  obtain ⟨st2, r2⟩ := V
  cases r2 with
  | error e2 =>
    rw [endpointReceiveWithCapsOnCore_error_state hV]
    exact (h5.trans (replyRecvNothingReceived _ _ _)).mono (by omega)
  | ok v =>
  obtain ⟨next, summary', sgi'⟩ := v
  dsimp only
  cases replyRecvPostReceiveDonationR tid next ret? st2 with
  | ok u => exact refl _ _ st
  | error es =>
    obtain ⟨e3, s3⟩ := es
    exact (h5.trans (replyRecvNothingReceived _ _ _)).mono (by omega)

/-- The after-reply transfer arm's stopped state. -/
theorem replyRecvTransferThenRStopped
    {recvEp : SystemState → Except KernelError SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat} {msg : IpcMessage}
    {grant : Bool} {core : Concurrency.CoreId} {st : SystemState}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci)) :
    WritesStage P (maxExtraCaps + maxOverflowSlots) st
      (_root_.SeLe4n.Kernel.RefusalCarrying.stoppedState (replyRecvTransferThenR recvEp tid rid
        prevCaller label msg grant core) st) := by
  by_cases hA : replyRecvPopAdmits st rid prevCaller = true
  · have hReq : CapRequestBounded (if (replyRecvCallerFaultAnswer? st prevCaller label msg).isSome
        then none else replyCapRequest st tid grant) := by
      split
      · exact capRequestBounded_none
      · exact replyCapRequest_bounded st tid grant
    have h := endpointReplyRecvAnsweringBodyThenRStopped (recvEp := recvEp)
      (answer := replyRecvCallerFaultAnswer? st prevCaller label msg)
      (msg := replyRecvLegMessage (replyRecvCallerFaultAnswer? st prevCaller label msg) msg)
      (target := receiverCapTarget? st prevCaller) (core := core) (tid := tid) (rid := rid)
      (prevCaller := prevCaller) (st := st) hReq hBadge hStage
    unfold _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState at h ⊢
    unfold replyRecvTransferThenR
    rw [ite_eq_left hA]
    exact h
  · unfold _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState replyRecvTransferThenR
    rw [ite_eq_right hA]
    exact refl _ _ st

/-- The reply-first composite's stopped state: the signal arm's, or the
transfer arm's. -/
theorem replyRecvAnsweringThenRStopped {ctx : LabelingContext}
    {recvEp : SystemState → Except KernelError SeLe4n.ObjId} {decoded : SyscallDecodeResult}
    {tid : SeLe4n.ThreadId} {core : Concurrency.CoreId} {rid : SeLe4n.ReplyId}
    {prevCaller : SeLe4n.ThreadId} {replyBadge : Option SeLe4n.Badge} {replyGrant : Bool}
    {st : SystemState}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci)) :
    WritesStage P replyTransferWriteBound st
      (_root_.SeLe4n.Kernel.RefusalCarrying.stoppedState (replyRecvAnsweringThenR ctx recvEp
        decoded tid core rid prevCaller replyBadge replyGrant) st) := by
  have hS : WritesStage P replyTransferWriteBound st
      (_root_.SeLe4n.Kernel.RefusalCarrying.stoppedState (replyRecvCompletesSignalArmThenR ctx
        recvEp tid prevCaller decoded.msgInfo.label
        { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs decoded.msgInfo, badge := replyBadge }
        replyGrant core) st) := by
    unfold _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState replyRecvCompletesSignalArmThenR
    cases hT : Kernel.replyTransferOnCoreChecked ctx tid prevCaller (replyRecvReplyMessageInfo decoded.msgInfo.label
        { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs decoded.msgInfo, badge := replyBadge })
        _ _ replyGrant core st true with
    | error e => exact refl _ _ st
    | ok p =>
      obtain ⟨⟨⟩, st1⟩ := p
      have h1 := replyTransferOnCoreChecked hBadge hStage hT
      dsimp only
      cases recvEp st1 with
      | error e => exact h1
      | ok epId =>
        dsimp only
        by_cases hC : (receiveCompletesSignal ctx st1 tid && receiverIpcReady st1 tid &&
          completeSignalAdmits st1 tid) = true
        · rw [ite_eq_left hC]
          cases completeSignalArm ctx tid (receiverBoundNotification st1 tid) core st1 with
          | ok r => exact refl _ _ st
          | error e => exact h1
        · rw [ite_eq_right hC]; exact refl _ _ st
  have hX := replyRecvTransferThenRStopped (recvEp := recvEp) (tid := tid) (rid := rid)
    (prevCaller := prevCaller) (label := decoded.msgInfo.label)
    (msg := { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs decoded.msgInfo, badge := replyBadge }) (grant := replyGrant) (core := core)
    (st := st) hBadge hStage
  unfold _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState at hS hX ⊢
  unfold replyRecvAnsweringThenR
  dsimp only
  by_cases hSig : receiveCompletesSignal ctx st tid = true
  · rw [ite_eq_left hSig]; exact hS
  · rw [ite_eq_right hSig]
    cases hY : replyRecvTransferThenR recvEp tid rid prevCaller decoded.msgInfo.label
        { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs decoded.msgInfo, badge := replyBadge }
        replyGrant core st with
    | error es => rw [hY] at hX; exact hX.mono (by unfold replyTransferWriteBound; omega)
    | ok r => exact refl _ _ st

/-- **The state a refusal of the checked entry reports** appends at most a
reply-receive's writes before it stopped. -/
theorem cancelReceiveBusyReply (ctx : LabelingContext) (e : Concurrency.CoreId)
    {st : SystemState}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci)) :
    WritesStage P replyTransferWriteBound st (Kernel.cancelReceiveBusyReply ctx e st) := by
  rcases cancelReceiveBusyReply_cases_holder ctx e st with h | ⟨_, _, -, -, h⟩ | hA | hB
  · rw [h]; exact refl _ _ st
  · rw [h]; exact of_ledger_eq (by ledger_close) (by ledger_close)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, h⟩ := hA.stopped
    rw [h]
    exact replyRecvEntryRefusalTaint_induct (fun x => WritesStage P replyTransferWriteBound st x)
      (fun _ _ _ h => (h.trans applySyscallTaint).mono (by omega))
      ((replyRecvTransferStoppedState hBadge hStage).mono (by unfold replyTransferWriteBound; omega))
  · obtain ⟨tid, -, decoded, gate, rid, prevCaller, replyBadge, replyGrant, -, -, -, -, -, -, h⟩ := hB
    rw [h]
    exact replyRecvAfterReplyRefusalTaint_induct
      (fun x => WritesStage P replyTransferWriteBound st x)
      (fun _ _ x hx => (hx.trans applySyscallTaint).mono (by omega))
      (replyRecvAnsweringThenRStopped hBadge hStage)

/-- **The checked syscall entry appends at most `armWriteBound` writes**: the
register and decode reads write nothing, then the checked dispatch. -/
theorem syscallEntryChecked {ctx : LabelingContext}
    {layout : SeLe4n.SyscallRegisterLayout} {e : Concurrency.CoreId} {regCount : Nat}
    {st st' : SystemState} (hW : st.pendingPhysicalWrites.length ≤ ledgerCapacity)
    (h : Kernel.syscallEntryChecked ctx layout e regCount st = .ok ((), st')) :
    WritesStage anyWrite armWriteBound st st' := by
  unfold Kernel.syscallEntryChecked at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  exact dispatchSyscallChecked hW h

/-- **The ABI dispatch appends at most `armWriteBound` writes**: the argument
spill writes a register file, then the checked entry, or a refusal's reported
state with a capability-fault delivery or a refusal record. -/
theorem syscallDispatchFromAbi {ctx : LabelingContext} {e : Concurrency.CoreId}
    {syscallNum : UInt32} {x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64}
    {st st' : SystemState} {outcome : Architecture.SyscallOutcome}
    (hW : st.pendingPhysicalWrites.length ≤ ledgerCapacity)
    (h : Platform.FFI.syscallDispatchFromAbi ctx e syscallNum x0 x1 x2 x3 x4 x5
      x6 elr spsr spEl0 x30 st = .ok (outcome, st')) :
    WritesStage anyWrite armWriteBound st st' := by
  unfold Platform.FFI.syscallDispatchFromAbi at h
  split at h
  · cases h; exact refl _ _ _
  rename_i tid hCur
  split at h
  · cases h; exact refl _ _ _
  have hWr : WritesStage anyWrite 0 st
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) :=
    of_ledger_eq (by rw [Platform.FFI.writeFfiRegistersToTcb_eq_updateTcb]; ledger_close)
      (by rw [Platform.FFI.writeFfiRegistersToTcb_eq_updateTcb]; ledger_close)
  have hPop : ∀ s : SystemState, WritesStage anyWrite 0 s s.popEntryReport := fun s =>
    of_ledger_eq (by ledger_close) (by ledger_close)
  have hC : WritesStage anyWrite replyTransferWriteBound st (Kernel.cancelReceiveBusyReply ctx e
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6)).popEntryReport :=
    ((hWr.trans (cancelReceiveBusyReply ctx e badgeAny stageAny)).trans (hPop _)).mono (by omega)
  have hRec : ∀ (s : SystemState) (op : UInt32) (k : KernelError),
      WritesStage anyWrite 0 s (Platform.FFI.recordSyscallRefusal ctx e op tid k x0 s) := fun s op k =>
    of_ledger_eq (by unfold Platform.FFI.recordSyscallRefusal; split <;> (try split) <;> (try split) <;> ledger_close)
      (by unfold Platform.FFI.recordSyscallRefusal; split <;> (try split) <;> (try split) <;> ledger_close)
  have hDrop : ∀ (s : SystemState) (op : UInt32) (f : Fault),
      WritesStage anyWrite 0 s (Platform.FFI.recordDroppedFault ctx e op tid x0 f s) := fun s op f => by
    cases f with
    | capFault a r lf => rw [Platform.FFI.recordDroppedFault_capFault]; exact hRec _ _ _
    | _ => exact refl _ _ _
  dsimp only at h
  split at h
  · split at h
    · split at h
      · cases h
        exact (hC.trans (hDrop _ _ _)).mono (by decide)
      · cases h
        unfold Platform.FFI.deliverSyscallCapFault
        exact ((hC.trans (of_ledger_eq (k := 0) (by ledger_close) (by ledger_close))).trans
          (faultDeliverOnCoreChecked badgeAny stageAny)).mono (by decide)
    · split at h
      · cases h
        exact ((hC.trans (recordErrorOverflow (k := 1) _ _ _ (Nat.le_refl 1)
          (fun _ _ => trivial))).trans (hRec _ _ _)).mono (by decide)
      · cases h
        exact (hC.trans (hRec _ _ _)).mono (by decide)
  · rename_i hE
    cases h
    have hW' : (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5
        x6).pendingPhysicalWrites.length ≤ ledgerCapacity := by
      obtain ⟨ws, eq, l, -⟩ := hWr.mono (Nat.le_refl 0)
      rw [eq, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp l), List.append_nil]; exact hW
    exact ((hWr.trans (syscallEntryChecked hW' hE)).trans (hPop _)).mono (by decide)

/-- From a drained start, a stage's owed list is its appended writes. -/
theorem pending_length_le_of_drained {k : Nat} {st st' : SystemState}
    (h : WritesStage P k st st') (hD : st.pendingPhysicalWrites = []) :
    st'.pendingPhysicalWrites.length ≤ k := by
  obtain ⟨ws, e, l, -⟩ := h
  rw [e, hD, List.nil_append]; exact l

/-- **A syscall hands the HAL at most `armWriteBound` physical writes** from a
drained start: the ABI dispatch, then the return staging, the scheduling point
and the activation, which write none. -/
theorem syscallDispatchCrossCoreStep_ledger {ctx : LabelingContext} {e : Concurrency.CoreId}
    {syscallNum : UInt32} {x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64}
    {st : SystemState} (hD : st.pendingPhysicalWrites = []) :
    (syscallDispatchCrossCoreStep ctx e syscallNum x0 x1 x2 x3 x4 x5
      x6 elr spsr spEl0 x30 st).1.2.2.2.1.toList.length ≤ armWriteBound := by
  obtain ⟨outcome, st', hA⟩ := Platform.FFI.syscallDispatchFromAbi_total ctx e syscallNum
    x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st
  rw [syscallDispatchCrossCoreStep_of_ok hA]
  dsimp only
  rw [SystemState.toList_drainedPhysicalWrites]
  refine pending_length_le_of_drained (P := anyWrite) ?_ hD
  refine ((syscallDispatchFromAbi (by rw [hD]; exact Nat.zero_le _) hA).trans (k' := 0) ?_).mono
    (by decide)
  exact of_ledger_eq (by ledger_close) (by ledger_close)

/-- **The syscall entry's step hands the HAL at most `armWriteBound` physical
writes** from any state that owes none: the entry's frame save, IPC-buffer
sync and heap reading write nothing, so its step starts drained
(`Platform.LedgerRun`). -/
theorem syscallDispatchCrossCoreBracketedStepWords_ledger (ctx : LabelingContext) (e : Concurrency.CoreId)
    (trapped : Architecture.InFlightContext) {st : SystemState}
    (hD : st.pendingPhysicalWrites = []) :
    (syscallDispatchCrossCoreBracketedStepWords ctx e trapped st).1.2.2.2.2.2.2.2.2.2.1.toList.length
      ≤ armWriteBound := by
  have hL := syscallDispatchCrossCoreStep_ledger (ctx := ctx) (e := e)
    (syscallNum := trapped.syscallNum) (x0 := trapped.x0) (x1 := trapped.x1) (x2 := trapped.x2)
    (x3 := trapped.x3) (x4 := trapped.x4) (x5 := trapped.x5) (x6 := trapped.x6)
    (elr := trapped.pc) (spsr := trapped.pstate) (spEl0 := trapped.sp) (x30 := trapped.x30) hD
  rw [syscallDispatchCrossCoreBracketedStepWords_eq_impl]
  unfold syscallDispatchCrossCoreBracketedStepWordsImpl
  rw [syscallDispatchCrossCoreStepWords_eq]
  revert hL
  generalize syscallDispatchCrossCoreStep ctx e trapped.syscallNum trapped.x0 trapped.x1 trapped.x2
    trapped.x3 trapped.x4 trapped.x5 trapped.x6 trapped.pc trapped.pstate trapped.sp trapped.x30 _ = r
  obtain ⟨⟨o, a, b, c, d, f⟩, s⟩ := r
  intro hL
  exact hL

/-- The residency settlement and activation every entry ends with write nothing. -/
theorem entryTail (mid : SystemState) (c : Concurrency.CoreId) :
    WritesStage P 0 mid (activateThreadOnCore (CoreDispatch.settleResidencyOnCore mid c) c) :=
  of_ledger_eq (by ledger_close) (by ledger_close)

/-- A trap-frame save writes nothing. -/
theorem saveCapturedTrapFrame (st : SystemState) (c : Concurrency.CoreId)
    (frame : Option Architecture.InFlightContext) :
    WritesStage P 0 st (Architecture.saveCapturedTrapFrame st c frame) :=
  of_ledger_eq (by ledger_close) (by ledger_close)

/-- **A delivered timeout fault hands the HAL at most one fault delivery's
writes**: the charge writes none, the fault Call at most its capability
transfer's, the woken handler's frame its overflow slots, the record none. -/
theorem timeoutTickDelivered? {st st2 : SystemState} {c : Concurrency.CoreId}
    {tid : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId}
    (h : Kernel.timeoutTickDelivered? st c tid scId = some st2) :
    WritesStage anyWrite (maxExtraCaps + maxOverflowSlots) st st2 := by
  obtain ⟨f, fctx, tgt, st', summary, sgi?, -, hC, rfl⟩ := timeoutTickDelivered?_some h
  have h0 : WritesStage anyWrite 0 st (timeoutChargeState st c scId) :=
    of_ledger_eq (by unfold timeoutChargeState; split <;> ledger_close)
      (by unfold timeoutChargeState; split <;> ledger_close)
  have h1 := endpointCallWithCapsOnCore (P := anyWrite) (endpointId := tgt.endpoint)
    (caller := tid) (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply) (c := c)
    (st := timeoutChargeState st c scId) badgeAny
  rw [hC] at h1
  exact (((h0.trans h1).trans (stageWokenDelivery _ _ _ stageAny)).trans
    (of_ledger_eq (k := 0) (by unfold recordPendingFault; ledger_close)
      (by unfold recordPendingFault; ledger_close))).mono (by omega)

/-- Core `c`'s tick with the timeout fault: the plain tick writes nothing, the
fault arm at most its delivery's writes. -/
theorem timerTickTimeoutOnCore (ctx : LabelingContext) (st : SystemState)
    (c : Concurrency.CoreId) :
    WritesStage anyWrite (maxExtraCaps + maxOverflowSlots) st
      (Kernel.timerTickTimeoutOnCore ctx st c) := by
  rcases timerTickTimeoutOnCore_cases ctx st c with hE | ⟨tid, scId, st2, -, hT, hE⟩ <;> rw [hE]
  · exact (of_ledger_eq (k := 0) (by ledger_close) (by ledger_close)).mono (by omega)
  · exact ((timeoutTickDelivered? hT).trans
      (of_ledger_eq (k := 0) (by unfold timerTickOnCorePrepared; ledger_close)
        (by unfold timerTickOnCorePrepared; ledger_close))).mono (by omega)

set_option maxHeartbeats 800000 in
/-- The per-core timer step with the timeout fault: the clock and the domain
accounting write nothing. -/
theorem perCoreTimerTickTimeoutStep (ctx : LabelingContext) (st : SystemState) (coreId : UInt64) :
    WritesStage anyWrite (maxExtraCaps + maxOverflowSlots) st
      (Kernel.perCoreTimerTickTimeoutStep ctx st coreId).1 := by
  by_cases hc : coreId.toNat < Concurrency.numCores
  · rw [perCoreTimerTickTimeoutStep_state ctx st coreId hc]
    exact (((of_ledger_eq (k := 0) (st' := tickClockedState st ⟨coreId.toNat, hc⟩)
      (by ledger_close) (by ledger_close)).trans (timerTickTimeoutOnCore ctx _ _)).trans
      (of_ledger_eq (k := 0) (by ledger_close) (by ledger_close))).mono (by omega)
  · rw [perCoreTimerTickTimeoutStep_invalid_core ctx st coreId hc]
    exact refl _ _ _

/-- **The timer entry hands the HAL at most one timeout fault's writes** from a
drained start, and none when no timeout fault is delivered. -/
theorem timerTickTimeoutBracket_ledger (lctx : LabelingContext) (coreId : UInt64)
    (c : Concurrency.CoreId) (frame : Option Architecture.InFlightContext) {st : SystemState}
    (hD : st.pendingPhysicalWrites = []) :
    (activateThreadOnCore (CoreDispatch.settleResidencyOnCore
      ((timerTickTimeoutBracket lctx coreId).run (Architecture.saveCapturedTrapFrame st c frame)).2 c)
      c).drainedPhysicalWrites.toList.length ≤ maxExtraCaps + maxOverflowSlots := by
  rw [SystemState.toList_drainedPhysicalWrites]
  exact pending_length_le_of_drained
    ((((saveCapturedTrapFrame st c frame).trans
      (perCoreTimerTickTimeoutStep lctx _ coreId)).trans (entryTail _ c)).mono (by omega)) hD

/-- **The reschedule entry hands the HAL no physical write** from a drained
start; the secondary core's first entry runs the same step. -/
theorem rescheduleBracket_ledger (coreId : UInt64) (c : Concurrency.CoreId)
    (frame : Option Architecture.InFlightContext) {st : SystemState}
    (hD : st.pendingPhysicalWrites = []) :
    (activateThreadOnCore (CoreDispatch.settleResidencyOnCore
      ((rescheduleBracket coreId).run (Architecture.saveCapturedTrapFrame st c frame)).2 c)
      c).drainedPhysicalWrites.toList = [] := by
  rw [SystemState.toList_drainedPhysicalWrites]
  have h := (((saveCapturedTrapFrame (P := anyWrite) st c frame).trans
    (of_ledger_eq (k := 0) (st' := ((rescheduleBracket coreId).run
      (Architecture.saveCapturedTrapFrame st c frame)).2) (by
        rw [rescheduleBracket_run]; ledger_close) (by
        rw [rescheduleBracket_run]; ledger_close))).trans
    (entryTail _ c))
  exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (pending_length_le_of_drained h hD))

/-- An interrupt masks its line: one write, after the signal. -/
theorem handleInterruptOnCore (st : SystemState) (c : Concurrency.CoreId) (line : Nat) :
    WritesStage anyWrite 1 st (Kernel.handleInterruptOnCore st c line) := by
  have hMask : ∀ s : SystemState, WritesStage anyWrite 1 s (Architecture.setInterruptLineMask s line true) :=
    fun s => ⟨[.setInterruptMask line true], setInterruptLineMask_pendingPhysicalWrites s line true,
      Nat.le_refl 1, fun _ _ => trivial⟩
  unfold Kernel.handleInterruptOnCore
  split
  · exact (WritesStage.trans (k := 0) (of_ledger_eq (by unfold interruptSignal; ledger_close)
      (by unfold interruptSignal; ledger_close)) (hMask _)).mono (by decide)
  · exact hMask st

/-- **The interrupt entry hands the HAL at most one physical write**, the
line's mask, from a drained start. -/
theorem interruptBracket_ledger (coreId intId : UInt64) (c : Concurrency.CoreId)
    (frame : Option Architecture.InFlightContext) {st0 : SystemState}
    (hD : st0.pendingPhysicalWrites = []) :
    (activateThreadOnCore (CoreDispatch.settleResidencyOnCore
      ((interruptBracket coreId intId).run (Architecture.saveCapturedTrapFrame st0 c frame)).2 c)
      c).drainedPhysicalWrites.toList.length ≤ 1 := by
  rw [SystemState.toList_drainedPhysicalWrites, interruptBracket_run]
  have hS : WritesStage anyWrite 1 (Architecture.saveCapturedTrapFrame st0 c frame)
      (interruptEntryStep (Architecture.saveCapturedTrapFrame st0 c frame) coreId intId) := by
    unfold interruptEntryStep
    split
    · exact refl _ _ _
    · split
      · exact handleInterruptOnCore _ _ _
      · exact refl _ _ _
  exact pending_length_le_of_drained
    ((((saveCapturedTrapFrame st0 c frame).trans hS).trans (entryTail _ c)).mono (by decide)) hD

/-- The fault delivery both fault entries share: a vacated core's dispatch, or
the register spill, the flow-checked delivery and the scheduling point. -/
theorem faultEntryDeliverState (lctx : LabelingContext) (st : SystemState) (f : Fault)
    (ectx : ExceptionContext) (w : FaultRegisterWindow) (c : Concurrency.CoreId) :
    WritesStage anyWrite (maxExtraCaps + maxOverflowSlots) st
      (Kernel.faultEntryDeliverState lctx st f ectx w c) := by
  unfold Kernel.faultEntryDeliverState
  split
  · exact of_ledger_eq (by ledger_close) (by ledger_close)
  · split
    · exact refl _ _ _
    · unfold Kernel.faultDeliveredState
      dsimp only
      exact (((of_ledger_eq (k := 0) (st' := writeFaultRegistersToTcb st _ w)
        (by ledger_close) (by ledger_close)).trans
        (faultDeliverOnCoreChecked badgeAny stageAny)).trans
        (of_ledger_eq (k := 0) (by ledger_close) (by ledger_close))).mono (by omega)

/-- **The fault entry hands the HAL at most one fault delivery's writes** from
a drained start. -/
theorem faultEntryStepState_ledger (lctx : LabelingContext) (coreId : UInt64) (c : Concurrency.CoreId)
    (frame : Architecture.InFlightContext) (ectx : ExceptionContext) (w : FaultRegisterWindow)
    {st0 : SystemState} (hD : st0.pendingPhysicalWrites = []) :
    (activateThreadOnCore (CoreDispatch.settleResidencyOnCore
      (faultEntryStepState lctx (Architecture.saveCapturedTrapFrame st0 c (some frame)) ectx w coreId) c)
      c).drainedPhysicalWrites.toList.length ≤ maxExtraCaps + maxOverflowSlots := by
  rw [SystemState.toList_drainedPhysicalWrites]
  have hS : ∀ s : SystemState, WritesStage anyWrite (maxExtraCaps + maxOverflowSlots) s
      (faultEntryStepState lctx s ectx w coreId) := by
    intro s
    unfold faultEntryStepState
    split
    · split
      · split
        · exact refl _ _ _
        · exact faultEntryDeliverState _ _ _ _ _ _
      · exact refl _ _ _
    · exact refl _ _ _
  exact pending_length_le_of_drained
    ((((saveCapturedTrapFrame st0 c (some frame)).trans (hS _)).trans (entryTail _ c)).mono
      (by omega)) hD

/-- **The unknown-syscall entry hands the HAL at most one fault delivery's
writes** from a drained start. -/
theorem unknownSyscallEntryStepState_ledger (lctx : LabelingContext) (coreId : UInt64)
    (c : Concurrency.CoreId) (frame : Architecture.InFlightContext) (ectx : ExceptionContext)
    (w : FaultRegisterWindow) {st0 : SystemState} (hD : st0.pendingPhysicalWrites = []) :
    (activateThreadOnCore (CoreDispatch.settleResidencyOnCore
      (unknownSyscallEntryStepState lctx (Architecture.saveCapturedSyscallFrame st0 c (some frame))
        ectx w coreId) c)
      c).drainedPhysicalWrites.toList.length ≤ maxExtraCaps + maxOverflowSlots := by
  rw [SystemState.toList_drainedPhysicalWrites]
  have hS : ∀ s : SystemState, WritesStage anyWrite (maxExtraCaps + maxOverflowSlots) s
      (unknownSyscallEntryStepState lctx s ectx w coreId) := by
    intro s
    unfold unknownSyscallEntryStepState
    split
    · split
      · exact faultEntryDeliverState _ _ _ _ _ _
      · exact refl _ _ _
    · exact refl _ _ _
  exact pending_length_le_of_drained
    ((((of_ledger_eq (k := 0) (by ledger_close) (by ledger_close)).trans (hS _)).trans
      (entryTail _ c)).mono (by omega)) hD

/-- The lazy FP/SIMD switch's state writes the core's owner slot and nothing else. -/
theorem fpAccessStateOnCore_writes (st : SystemState) (c : Concurrency.CoreId) :
    WritesStage P 0 st (Architecture.fpAccessStateOnCore st c) := by
  unfold Architecture.fpAccessStateOnCore
  repeat' split
  all_goals first
    | exact refl _ _ _
    | exact of_ledger_eq (by ledger_close) (by ledger_close)

end WritesStage

namespace Architecture

/-- **The FP/SIMD entry records no physical write**: it commits without a
drain, so it keeps the ledger as drained as it found it. -/
theorem fpAccessStateOnCore_pending (c : Concurrency.CoreId) (frame : Option Architecture.InFlightContext)
    (st0 : SystemState) :
    (activateThreadOnCore (CoreDispatch.settleResidencyOnCore
      (CoreDispatch.dispatchVacatedCore (Architecture.fpAccessStateOnCore
        (Architecture.saveCapturedTrapFrame st0 c frame) c) c) c) c).pendingPhysicalWrites =
      st0.pendingPhysicalWrites := by
  have h : WritesStage WritesStage.anyWrite 0 st0 (activateThreadOnCore (CoreDispatch.settleResidencyOnCore
      (CoreDispatch.dispatchVacatedCore (Architecture.fpAccessStateOnCore
        (Architecture.saveCapturedTrapFrame st0 c frame) c) c) c) c) :=
    (((WritesStage.saveCapturedTrapFrame st0 c frame).trans (WritesStage.fpAccessStateOnCore_writes _ c)).trans
      ((WritesStage.of_ledger_eq (k := 0) (by ledger_close) (by ledger_close)).trans (WritesStage.entryTail _ c))).mono
      (by decide)
  obtain ⟨ws, e, l, -⟩ := h
  rw [e, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp l), List.append_nil]

/-- **The FP owner's release after an entry keeps the ledger**: the take of
the owner's saved context and the release that writes it back record nothing,
so the next entry still starts drained. -/
theorem fpReleaseOnCore_pending (c : Concurrency.CoreId) (live : SeLe4n.FpContext) (st : SystemState) :
    (Architecture.fpReleaseOnCore (Concurrency.fpTakeOwnerCell st c).2 c live).pendingPhysicalWrites =
      st.pendingPhysicalWrites := by
  have hT : WritesStage WritesStage.anyWrite 0 st (Concurrency.fpTakeOwnerCell st c).2 := by
    unfold Concurrency.fpTakeOwnerCell
    repeat' split
    all_goals first
      | exact WritesStage.refl _ _ _
      | exact WritesStage.of_ledger_eq (by ledger_close) (by ledger_close)
  have hR : ∀ s : SystemState, WritesStage WritesStage.anyWrite 0 s (Architecture.fpReleaseOnCore s c live) := by
    intro s
    unfold Architecture.fpReleaseOnCore
    split
    · exact WritesStage.of_ledger_eq (by unfold setFpOwner writeFpContextToTcb; ledger_close)
        (by unfold setFpOwner writeFpContextToTcb; ledger_close)
    · exact WritesStage.refl _ _ _
  obtain ⟨ws, e, l, -⟩ := hT.trans (hR _)
  rw [e, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp l), List.append_nil]

/-- Every committing entry's drain leaves a drained ledger: the start the next
entry's bound needs. -/
theorem clearPhysicalWrites_drains (st : SystemState) :
    (Architecture.clearIcacheMaintenance (Architecture.clearPhysicalWrites st)).pendingPhysicalWrites
      = [] := rfl

end Architecture
end SeLe4n.Kernel
