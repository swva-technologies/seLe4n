-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.MappingRecordStage.Dispatch
import SeLe4n.Kernel.SyscallDispatchEntry
import SeLe4n.Kernel.FaultEntry
import SeLe4n.Kernel.PerCoreTimerEntry
import SeLe4n.Kernel.PerCoreRescheduleEntry
import SeLe4n.Kernel.IPC.CrossCore.InterruptDelivery

/-! # Every committing entry keeps the mappings recorded

The pure step each state-committing entry runs (the syscall, the
timer tick, the reschedule interrupt, the two fault entries and the FP/SIMD
access) is a `MappingStage`: the trap-frame save, the step itself, the local
scheduling point, the residency settlement and the ledger drains, each a stage.
So a state the boot left with every live mapping recorded keeps them recorded
across every entry the kernel commits.

The syscall entries dispatch to the map, the unmap, the deletes and the space
set, which read the capability invariants and the teardown's well-formedness
(`MappingArmPremises`).  Each syscall entry reads them off the state it starts
from and carries them across the writes it makes before the dispatch: the
register spill, the trap-frame save, the IPC-buffer words and the TLB fill
write thread registers or no object, derivation tree or ASID table.  No other
entry reaches those arms, so the others read no premise.
-/

namespace SeLe4n.Kernel

variable {H : Prop}
open SeLe4n.Model
open SeLe4n.Model.SystemState (MappingStage)
open SeLe4n.Kernel.Concurrency (CoreId SgiKind)

/-! ### The scheduler's own steps -/

/-- The outgoing thread's re-enqueue at a domain boundary: the context save,
then the admitted enqueue of core `c`'s current thread. -/
theorem requeueOutgoingOnCore_mappingStage (st : SystemState) (c : CoreId) :
    MappingStage H st (requeueOutgoingOnCore st c) := by
  have hS : MappingStage H _ _ := saveOutgoingContextOnCore_mappingStage st c
  unfold requeueOutgoingOnCore; dsimp only
  split
  · exact hS
  · split
    · split
      · exact hS.trans (runEnqueueAdmitted_mappingStage _ _ _ _)
      · exact hS
    · exact hS

/-- The domain switch: the re-enqueue, then scheduler writes alone. -/
theorem switchDomainOnCore_mappingStage {st st' : SystemState} {c : CoreId}
    (h : switchDomainOnCore st c = .ok st') : MappingStage H st st' := by
  rw [switchDomainOnCore_eq_state] at h
  cases h
  cases hcase : st.scheduler.domainSchedule.toList with
  | nil => rw [switchDomainOnCoreState_nil _ _ hcase]; exact MappingStage.refl _
  | cons hd tl =>
    rw [switchDomainOnCoreState_cons st c hd tl hcase]
    exact (requeueOutgoingOnCore_mappingStage st c).trans (MappingStage.of_objects_eq rfl)

theorem scheduleDomainOnCore_mappingStage {st st' : SystemState} {c : CoreId}
    (h : scheduleDomainOnCore st c = .ok st') : MappingStage H st st' := by
  unfold scheduleDomainOnCore at h
  split at h
  · cases h; exact MappingStage.refl _
  · split at h
    · split at h
      · cases h
      · rename_i stD hD
        exact (switchDomainOnCore_mappingStage hD).trans (scheduleEffectiveOnCore_mappingStage h)
    · cases h
      exact MappingStage.of_objects_eq rfl

/-- The reschedule interrupt's step. -/
theorem perCoreRescheduleStep_mappingStage (st : SystemState) (coreId : UInt64) :
    MappingStage H st (perCoreRescheduleStep st coreId) := by
  unfold perCoreRescheduleStep
  split
  · split
    · rename_i hR; exact handleRescheduleSgiOnCore_mappingStage hR
    · exact MappingStage.refl _
  · exact MappingStage.refl _

/-- WS-ZA ZA6.32: the interrupt step: seL4's `sendSignal` (the bound signal, the
stash clear and the donation), then the mask, which writes no object. -/
theorem interruptEntryStep_mappingStage (st : SystemState) (coreId intId : UInt64) :
    MappingStage H st (interruptEntryStep st coreId intId) :=
  interruptEntryStep_of (P := MappingStage H st) st coreId intId (.refl st) fun c _ _ =>
    handleInterruptOnCore_of (P := MappingStage H st) st c _
      (fun _ h => h.trans (setInterruptLineMask_mappingStage _ _ _)) (.refl st)
      (fun _ _ _ => sendSignalOnCore_mappingStage)

theorem dispatchVacatedCore_mappingStage (st : SystemState) (c : CoreId) :
    MappingStage H st (CoreDispatch.dispatchVacatedCore st c) := by
  unfold CoreDispatch.dispatchVacatedCore
  split
  · exact MappingStage.refl _
  · split
    · rename_i hR; exact handleRescheduleSgiOnCore_mappingStage hR
    · exact MappingStage.refl _

/-- The executing core's scheduling point after a committed step. -/
theorem scheduleLocalSuccessorFrom_mappingStage (caller? : Option SeLe4n.ThreadId)
    (post : SystemState) (c : CoreId) :
    MappingStage H post (CoreDispatch.scheduleLocalSuccessorFrom caller? post c) := by
  unfold CoreDispatch.scheduleLocalSuccessorFrom
  split
  · split
    · rename_i hR; exact handleRescheduleSgiOnCore_mappingStage hR
    · exact MappingStage.refl _
  · exact MappingStage.refl _

/-- A thread resident on another core is not resumed here: core `c` switches
to its idle thread, or drops its current slot. -/
theorem deferResidentElsewhere_mappingStage (st : SystemState) (c : CoreId) :
    MappingStage H st (CoreDispatch.deferResidentElsewhere st c) := by
  unfold CoreDispatch.deferResidentElsewhere
  split
  · rename_i tid _
    have hR : MappingStage H _ _ := restoreIncomingContextOnCore_mappingStage st c tid
    split
    · dsimp only
      split
      · rename_i hS
        exact hR.trans (switchToThreadOnCore_mappingStage hS)
      · exact hR.trans (dropCurrentOnCore_mappingStage _ c)
    · exact MappingStage.refl _
  · exact MappingStage.refl _

/-- Residency settlement: the vacated core's dispatch, the deferral of a thread
resident elsewhere, and the machine's residency record. -/
theorem settleResidencyOnCore_mappingStage (st : SystemState) (c : CoreId) :
    MappingStage H st (CoreDispatch.settleResidencyOnCore st c) := by
  have key : ∀ (X : SystemState) (o n : UInt32),
      MappingStage H X (CoreDispatch.pokeReleasedResident X c o n) := fun X o n =>
    MappingStage.of_objects_eq (CoreDispatch.pokeReleasedResident_objects _ _ _ _)
      (by rcases CoreDispatch.pokeReleasedResident_cases X c o n with h | ⟨_, -, h⟩ <;>
            rw [h] <;> exact ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩)
  have h1 : MappingStage H st (CoreDispatch.deferResidentElsewhere
      (CoreDispatch.dispatchVacatedCore st c) c) :=
    (dispatchVacatedCore_mappingStage st c).trans (deferResidentElsewhere_mappingStage _ c)
  revert h1
  unfold CoreDispatch.settleResidencyOnCore
  generalize CoreDispatch.deferResidentElsewhere
    (CoreDispatch.dispatchVacatedCore st c) c = y
  intro h1
  dsimp only
  refine h1.trans (MappingStage.trans ?_ (key _ _ _))
  exact MappingStage.of_objects_eq rfl

theorem settleResidencyAt_mappingStage (st : SystemState) (coreId : UInt64) :
    MappingStage H st (CoreDispatch.settleResidencyAt st coreId) := by
  unfold CoreDispatch.settleResidencyAt
  split
  · exact settleResidencyOnCore_mappingStage st _
  · exact MappingStage.refl _

/-- WS-ZA ZA6.7: the yield completion rewrites a context and a thread in place. -/
theorem completeYieldTo_mappingStage (st : SystemState) (y : SeLe4n.ThreadId) :
    MappingStage H st (completeYieldTo st y) := by
  unfold completeYieldTo
  split
  · split
    · exact MappingStage.refl _
    · exact (setConsumed_mappingStage _ _ _).trans (cancelYieldTo_mappingStage _ _)
  · exact MappingStage.refl _

/-- WS-ZA ZA6.7: **the activation keeps the mappings recorded**: the yield
completion, and the core's bank, which holds no mapping. -/
theorem activateThreadOnCore_mappingStage (st : SystemState) (c : CoreId) :
    MappingStage H st (activateThreadOnCore st c) := by
  rcases activateThreadOnCore_cases st c with h | ⟨tid, _, _, -, -, -, h⟩ <;> rw [h]
  · exact MappingStage.refl _
  · unfold completeCurrentYield
    split
    · exact (completeYieldTo_mappingStage st tid).trans (MappingStage.of_objects_eq rfl)
    · exact completeYieldTo_mappingStage st tid

theorem activateThreadAt_mappingStage (st : SystemState) (coreId : UInt64) :
    MappingStage H st (activateThreadAt st coreId) := by
  unfold activateThreadAt
  split
  · exact activateThreadOnCore_mappingStage st _
  · exact MappingStage.refl _

/-! ### The trap-frame saves and the ledger drains -/

theorem saveTrapFrameOnCore_mappingStage (st : SystemState) (c : CoreId)
    (rf : SeLe4n.RegisterFile) : MappingStage H st (Architecture.saveTrapFrameOnCore st c rf) := by
  unfold Architecture.saveTrapFrameOnCore
  split
  · split
    next tid _ =>
      split
      · exact (updateTcb_mappingStage st tid _).trans (MappingStage.of_objects_eq rfl)
      · exact MappingStage.refl _
    · exact MappingStage.refl _
  · exact MappingStage.refl _

theorem saveVacatedFrameOnCore_mappingStage (st : SystemState) (c : CoreId)
    (rf saved : SeLe4n.RegisterFile) :
    MappingStage H st (Architecture.saveVacatedFrameOnCore st c rf saved) := by
  unfold Architecture.saveVacatedFrameOnCore
  split
  · split
    · split
      · exact updateTcb_mappingStage _ _ _
      · exact MappingStage.refl _
    · exact MappingStage.refl _
  · exact MappingStage.refl _

theorem saveCapturedTrapFrame_mappingStage (st : SystemState) (c : CoreId)
    (frame : Option Architecture.InFlightContext) :
    MappingStage H st (Architecture.saveCapturedTrapFrame st c frame) := by
  cases frame with
  | none => exact MappingStage.refl _
  | some ic =>
    exact (saveTrapFrameOnCore_mappingStage st c _).trans
      (saveVacatedFrameOnCore_mappingStage _ c _ _)

theorem saveCapturedSyscallFrame_mappingStage (st : SystemState) (c : CoreId)
    (frame : Option Architecture.InFlightContext) :
    MappingStage H st (Architecture.saveCapturedSyscallFrame st c frame) := by
  cases frame with
  | none => exact MappingStage.refl _
  | some ic =>
    exact (saveTrapFrameOnCore_mappingStage st c _).trans
      (saveVacatedFrameOnCore_mappingStage _ c _ _)

theorem saveCapturedTrapFrameAt_mappingStage (st : SystemState) (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) :
    MappingStage H st (Concurrency.saveCapturedTrapFrameAt st coreId frame) := by
  unfold Concurrency.saveCapturedTrapFrameAt
  split
  · exact saveCapturedTrapFrame_mappingStage st _ frame
  · exact MappingStage.refl _

theorem saveCapturedSyscallFrameAt_mappingStage (st : SystemState) (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) :
    MappingStage H st (Concurrency.saveCapturedSyscallFrameAt st coreId frame) := by
  unfold Concurrency.saveCapturedSyscallFrameAt
  split
  · exact saveCapturedSyscallFrame_mappingStage st _ frame
  · exact MappingStage.refl _

/-- The syscall trap-frame save writes thread registers and the core's
registers alone: the arms' premises hold after it. -/
theorem saveCapturedSyscallFrame_mappingArmPremises {st : SystemState} (c : CoreId)
    (frame : Option Architecture.InFlightContext) (P : MappingArmPremises st) :
    MappingArmPremises (Architecture.saveCapturedSyscallFrame st c frame) := by
  have hT : ∀ (s : SystemState) (rf : SeLe4n.RegisterFile), MappingArmPremises s →
      MappingArmPremises (Architecture.saveTrapFrameOnCore s c rf) := fun s rf Q => by
    unfold Architecture.saveTrapFrameOnCore
    split
    · split
      next tid _ =>
        split
        · exact (Q.updateTcb tid _).of_tables_eq rfl rfl rfl rfl
        · exact Q
      · exact Q
    · exact Q
  have hV : ∀ (s : SystemState) (rf saved : SeLe4n.RegisterFile), MappingArmPremises s →
      MappingArmPremises (Architecture.saveVacatedFrameOnCore s c rf saved) := fun s rf saved Q => by
    unfold Architecture.saveVacatedFrameOnCore
    split
    · split
      · split
        · exact Q.updateTcb _ _
        · exact Q
      · exact Q
    · exact Q
  cases frame with
  | none => exact P
  | some ic => exact hV _ _ _ (hT _ _ P)

/-- The two ledger drains every committing entry ends with.  A drain hands the
owed writes to the hardware, so it owes the cleared bytes nothing as a stage:
the hardware run applies them (`HwRunStep`), and the page step of an entry is
stated over the state before its drain. -/
theorem clearLedgers_mappingStage (st : SystemState) :
    MappingStage False st (Architecture.clearIcacheMaintenance (Architecture.clearPhysicalWrites st)) :=
  MappingStage.of_objects_eq_page rfl (by ghosts_kept) .ofFalse

theorem clearLedgers_mappingStage' (st : SystemState) :
    MappingStage False st (Architecture.clearPhysicalWrites (Architecture.clearIcacheMaintenance st)) :=
  MappingStage.of_objects_eq_page rfl (by ghosts_kept) .ofFalse

/-! ### The syscall entry -/

/-- **The checked syscall entry keeps the mappings recorded**: the register read
and the decode read, the IPC-buffer fill writes one core's TLB, and the
dispatch is a stage from the premises the fill keeps. -/
theorem syscallEntryChecked_mappingStage {ctx : LabelingContext}
    {layout : SeLe4n.SyscallRegisterLayout} {e : CoreId} {regCount : Nat}
    {st st' : SystemState} (P : MappingArmPremises st) (hH : H → retypePagePremises st)
    (h : syscallEntryChecked ctx layout e regCount st = .ok ((), st')) :
    MappingStage H st st' := by
  unfold syscallEntryChecked at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i tid hCur
  split at h
  · cases h
  rename_i regs s hLk
  split at h
  · cases h
  rename_i decoded hDec
  exact (MappingStage.of_objects_eq (st := st) (st' := st) rfl
    ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩).trans
    (dispatchSyscallChecked_mappingStage ctx decoded tid e _ st' (P.of_tables_eq rfl rfl rfl rfl) hH h)

/-- **A refused reply-receive keeps the mappings recorded** (WS-SX SX34): every
leg it ran before it stopped does. -/
theorem replyRecvTransferStoppedState_mappingStage {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat} {msg : IpcMessage}
    {grant : Bool} {core : CoreId} {st : SystemState} :
    MappingStage H st
      (replyRecvTransferStoppedState epId tid rid prevCaller label msg grant core st) := fun hInv =>
  replyRecvTransferStoppedState_induct (MappingStage H) (fun s _ => MappingStage.refl s)
    (fun _ _ _ _ h1 h2 => h1.trans h2)
    (fun _ _ _ _ _ _ => endpointReplyOnCore_mappingStage)
    (fun _ _ _ _ _ _ h => replyRecvPopDonation_mappingStage h)
    (fun _ _ _ _ _ _ h => receiveTransferCaps_mappingStage h)
    (fun a s t n _ => replyRecvAnswerCaller_mappingStage a s t n)
    (fun s t _ => receiveReturnSchedContext_mappingStage true s t)
    (fun s t _ => descheduleAtPlacement_mappingStage s t) hInv hInv


/-- The state a refusal of the checked entry reports
(`cancelReceiveBusyReply`) keeps the mappings recorded: the state itself, its
busy reply's holder cancelled, or a reply-receive's stopped state. -/
theorem cancelReceiveBusyReply_mappingStage (ctx : LabelingContext) (e : CoreId)
    (st : SystemState) : MappingStage H st (cancelReceiveBusyReply ctx e st) := by
  rcases cancelReceiveBusyReply_cases_holder ctx e st with h | ⟨_, _, -, -, h⟩ | hA | hB
  · rw [h]; exact MappingStage.refl _
  · rw [h]; exact cancelReplyHolder_mappingStage _ _
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, h⟩ := hA.stopped
    rw [h]
    exact replyRecvEntryRefusalTaint_induct (fun x => MappingStage H st x)
      (fun _ _ _ h => h.trans (MappingStage.of_objectsAgreeOffTaint applySyscallTaint_invExt
        (applySyscallTaint_objectsAgreeOffTaint _ _ _) (applySyscallTaint_ghostsKept _ _ _)
        ((congrArg SystemState.pendingPhysicalWrites (applySyscallTaint_frame _ _ _)).trans rfl)))
      replyRecvTransferStoppedState_mappingStage
  · -- WS-SX SX36.1: a reply-receive whose receive was refused after its reply
    exact fun hInv => hB.induct (MappingStage H) (fun s _ => MappingStage.refl s)
      (fun _ _ _ _ h1 h2 => h1.trans h2)
      (fun _ _ _ _ _ _ => endpointReplyOnCore_mappingStage)
      (fun _ _ _ _ _ _ h => replyRecvPopDonation_mappingStage h)
      (fun _ _ _ _ _ _ h => receiveTransferCaps_mappingStage h)
      (fun a s t n _ => replyRecvAnswerCaller_mappingStage a s t n)
      (fun s t _ => receiveReturnSchedContext_mappingStage true s t)
      (fun s t _ => descheduleAtPlacement_mappingStage s t)
      (fun _ _ _ _ _ _ _ _ _ _ hT => replyTransferOnCoreChecked_mappingStage hT)
      (fun _ _ _ _ h => h.trans (MappingStage.of_objectsAgreeOffTaint applySyscallTaint_invExt
        (applySyscallTaint_objectsAgreeOffTaint _ _ _) (applySyscallTaint_ghostsKept _ _ _)
        ((congrArg SystemState.pendingPhysicalWrites (applySyscallTaint_frame _ _ _)).trans rfl)))
      hInv hInv

/-- **A thread record rewrite that keeps its space slots keeps the retype's page
premises**: a register write. -/
theorem retypePagePremises_updateTcb {st : SystemState} (h : retypePagePremises st)
    (tid : SeLe4n.ThreadId) (f : TCB → TCB)
    (hf : ∀ t, (f t).spaceCells = t.spaceCells ∧ (f t).spaceLinks = t.spaceLinks ∧
      (f t).boundNotificationCode = t.boundNotificationCode := by
      intro _; exact ⟨rfl, rfl, rfl⟩)
    (hW : ∀ t, (f t).taintWords = t.taintWords := by taint_words_kept) :
    retypePagePremises (st.updateTcb tid f) :=
  have hI := h.1.2.2.2.2.1
  retypePagePremises.of_kindPreserving h (SystemState.updateTcb_kindPreservingWrite st tid f hI hf hW)
    (SystemState.updateTcb_cdt _ _ _) (SystemState.updateTcb_preserves_objects_invExt st tid f hI)

/-- The error overflow word: its page step: it stores into the caller's IPC
buffer frame. -/
theorem recordErrorOverflow_pageStep (s : SystemState) (t : SeLe4n.ThreadId) (k : KernelError) :
    SystemState.PageStep H s (Architecture.recordErrorOverflow s t k) := by
  unfold Architecture.recordErrorOverflow Architecture.errorOverflowPAddr?
  split
  · next pa hpa =>
    split at hpa
    · cases hpa
    · split at hpa
      · next tcb _ =>
        unfold Architecture.IpcBufferRead.ipcBufferSlotPAddr? at hpa
        split at hpa
        · exact SystemState.PageStep.of_stores
            (SeLe4n.Kernel.requiredFrom_of_objects_eq rfl) (SeLe4n.Kernel.pagesFrom_of_objects_eq rfl)
            (ws := [.storeUserWord pa (k.payloadWord 4)]) (by simp)
            fun w hw a hs => by
              simp only [List.mem_singleton] at hw; subst hw
              exact objectPage_of_bufferWordStore hpa hs
        · cases hpa
      · cases hpa
  · exact SystemState.PageStep.refl _

/-- **The ABI dispatch keeps the mappings recorded**: the argument spill (a
register write, which keeps the premises), then the checked entry, a
capability-fault delivery, or a refusal record. -/
theorem syscallDispatchFromAbi_mappingStage_of_premises {ctx : LabelingContext} {e : CoreId}
    {syscallNum : UInt32} {x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64}
    {st st' : SystemState} {outcome : Architecture.SyscallOutcome} (P : MappingArmPremises st)
    (hH : H → retypePagePremises st)
    (h : Platform.FFI.syscallDispatchFromAbi ctx e syscallNum x0 x1 x2 x3 x4 x5
      x6 elr spsr spEl0 x30 st = .ok (outcome, st')) :
    MappingStage H st st' := by
  unfold Platform.FFI.syscallDispatchFromAbi at h
  split at h
  · cases h; exact MappingStage.refl _
  rename_i tid hCur
  split at h
  · cases h; exact MappingStage.refl _
  have hW : MappingStage H st
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) := by
    unfold Platform.FFI.writeFfiRegistersToTcb
    exact updateTcb_mappingStage _ _ _
  have P1 : MappingArmPremises
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) := by
    unfold Platform.FFI.writeFfiRegistersToTcb
    exact P.updateTcb _ _
  -- the refusal's reported state: the spill, or its busy reply's holder
  -- cancelled on it, its report slot cleared (a write to no object)
  have hPop : ∀ s : SystemState, MappingStage H s s.popEntryReport := fun s =>
    MappingStage.of_objects_eq_page (SystemState.popEntryReport_objects s)
      ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩
      (.of_objects_eq (SystemState.popEntryReport_objects s) rfl)
  have hC : MappingStage H st (cancelReceiveBusyReply ctx e
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6)).popEntryReport :=
    (hW.trans (cancelReceiveBusyReply_mappingStage ctx e _)).trans (hPop _)
  have hRec : ∀ (s : SystemState) (op : UInt32) (k : KernelError),
      MappingStage H s (Platform.FFI.recordSyscallRefusal ctx e op tid k x0 s) := fun s op k =>
    MappingStage.of_objects_eq_page
      (Platform.FFI.recordSyscallRefusal_objects_eq _ _ _ _ _ _ _)
      (by unfold Platform.FFI.recordSyscallRefusal; split
          · exact ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩
          · split <;> (try split) <;>
              exact ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩)
      (.of_objects_eq (Platform.FFI.recordSyscallRefusal_objects_eq _ _ _ _ _ _ _)
        (by unfold Platform.FFI.recordSyscallRefusal; split
            · rfl
            · split <;> (try split) <;> rfl))
  have hDrop : ∀ (s : SystemState) (op : UInt32) (f : Fault),
      MappingStage H s (Platform.FFI.recordDroppedFault ctx e op tid x0 f s) := fun s op f => by
    cases f with
    | capFault a r lf => rw [Platform.FFI.recordDroppedFault_capFault]; exact hRec _ _ _
    | _ => exact MappingStage.refl _
  dsimp only at h
  split at h
  · split at h
    · -- WS-SX SX7.2: an `NBSend`'s dropped fault resumes, the refusal
      -- recorded in the ledger and nothing else written
      split at h
      · cases h
        exact hC.trans (hDrop _ _ _)
      · cases h
        unfold Platform.FFI.deliverSyscallCapFault
        exact (hC.trans (writeFaultRegistersToTcb_mappingStage _ tid _)).trans
          (faultDeliverOnCoreChecked_mappingStage _ _ tid _ _ e)
    · split at h
      · cases h
        have hOv : ∀ (s : SystemState) (t : SeLe4n.ThreadId) (k : KernelError),
            MappingStage H s (Architecture.recordErrorOverflow s t k) := fun s t k =>
          MappingStage.of_objects_eq_page (Architecture.recordErrorOverflow_objects s t k)
            (by unfold Architecture.recordErrorOverflow; split <;>
                  exact ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩)
            (recordErrorOverflow_pageStep s t k)
        exact (hC.trans (hOv _ _ _)).trans (hRec _ _ _)
      · cases h
        exact hC.trans (hRec _ _ _)
  · rename_i hE
    cases h
    exact (hW.trans (syscallEntryChecked_mappingStage P1
      (fun hh => retypePagePremises_updateTcb (hH hh) _ _) hE)).trans (hPop _)

/-- **The ABI dispatch keeps the mappings recorded**, the page invariant asked
of none of it. -/
theorem syscallDispatchFromAbi_mappingStage {ctx : LabelingContext} {e : CoreId}
    {syscallNum : UInt32} {x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64}
    {st st' : SystemState} {outcome : Architecture.SyscallOutcome} (P : MappingArmPremises st)
    (h : Platform.FFI.syscallDispatchFromAbi ctx e syscallNum x0 x1 x2 x3 x4 x5
      x6 elr spsr spEl0 x30 st = .ok (outcome, st')) :
    MappingStage False st st' :=
  syscallDispatchFromAbi_mappingStage_of_premises P False.elim h

/-- The caller's return staging writes its TCB's return frame and, when it is
still current, the core's registers. -/
theorem stageCallerReturnFor_mappingStage (caller? : Option SeLe4n.ThreadId)
    (post : SystemState) (c : CoreId) (o : Architecture.SyscallOutcome) :
    MappingStage H post (Architecture.stageCallerReturnFor caller? post c o) := by
  cases o with
  | returns f =>
    cases caller? with
    | none => exact MappingStage.refl _
    | some tid =>
      unfold Architecture.stageCallerReturnFor
      dsimp only
      split
      · exact (writeReturnFrameToTcb_mappingStage post tid f).trans (MappingStage.of_objects_eq rfl)
      · exact writeReturnFrameToTcb_mappingStage post tid f
  | blocks => exact MappingStage.refl _
  | faulted => exact MappingStage.refl _
  | resumes => exact MappingStage.refl _
  | restarts =>
    cases caller? with
    | none => exact MappingStage.refl _
    | some tid =>
      unfold Architecture.stageCallerReturnFor
      dsimp only
      split
      · exact (updateTcb_mappingStage post tid _).trans (MappingStage.of_objects_eq rfl)
      · exact updateTcb_mappingStage post tid _

/-- The scheduling point's drop of a caller whose lent context went back
(WS-SX SX36.2) is a run-queue removal on the executing core. -/
theorem dropReturnedContextCaller_mappingStage (returnable : Bool)
    (caller? : Option SeLe4n.ThreadId) (post : SystemState) (c : CoreId) :
    MappingStage H post (dropReturnedContextCaller returnable caller? post c) :=
  dropReturnedContextCaller_induct (fun a b => MappingStage H a b) returnable caller? post c
    (MappingStage.refl post) (fun t => removeRunnableOnCore_mappingStage post t c)

/-- **The syscall step keeps the mappings recorded**: the ABI dispatch, the
caller's return staging, the scheduling point's drop, the local scheduling point, the residency settlement
and the ledger drains. -/
theorem syscallDispatchCrossCoreStep_mappingStage {ctx : LabelingContext} {e : CoreId}
    {syscallNum : UInt32} {x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64}
    {st : SystemState} (P : MappingArmPremises st) :
    MappingStage False st (syscallDispatchCrossCoreStep ctx e syscallNum x0 x1 x2 x3 x4 x5
      x6 elr spsr spEl0 x30 st).2 := by
  obtain ⟨outcome, st', hD⟩ := Platform.FFI.syscallDispatchFromAbi_total ctx e syscallNum
    x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st
  rw [syscallDispatchCrossCoreStep_of_ok hD]
  exact (syscallDispatchFromAbi_mappingStage P hD).trans
    (((((stageCallerReturnFor_mappingStage _ _ e outcome).trans
    (dropReturnedContextCaller_mappingStage _ _ _ e)).trans
    (scheduleLocalSuccessorFrom_mappingStage _ _ e)).trans
    (settleResidencyOnCore_mappingStage _ e)).trans
    ((activateThreadOnCore_mappingStage _ e).trans (clearLedgers_mappingStage' _)))

/-- **The syscall entry's committed state keeps the mappings recorded**: the
trap-frame save, the entry's IPC-buffer words handed to the state, the step,
and the committed state dropping the words.  The premises are read off the
state the entry starts from. -/
theorem syscallDispatchEntryState_mappingStage (ctx : LabelingContext) (e : CoreId)
    (trapped : Architecture.InFlightContext)
    (frame : Option Architecture.InFlightContext) (bytes : ByteArray) (n : Nat)
    (st : SystemState) (P : MappingArmPremises st) :
    MappingStage False st (Architecture.IpcBufferRead.clearUserWords
      (syscallDispatchCrossCoreBracketedStepWords ctx e trapped
        (Architecture.IpcBufferRead.syncUserWords
          (Architecture.saveCapturedSyscallFrame st e frame) bytes n)).2) := by
  have hS : MappingStage False _ _ := (saveCapturedSyscallFrame_mappingStage st e frame).trans
    (MappingStage.of_objects_eq (Architecture.IpcBufferRead.syncUserWords_objects _ bytes n)
      (by unfold Architecture.IpcBufferRead.syncUserWords; split <;> exact ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩)
      (by unfold Architecture.IpcBufferRead.syncUserWords; split <;> rfl))
  have P1 : MappingArmPremises (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n) :=
    (saveCapturedSyscallFrame_mappingArmPremises e frame P).of_tables_eq
      (Architecture.IpcBufferRead.syncUserWords_objects _ _ _)
      (by unfold Architecture.IpcBufferRead.syncUserWords; split <;> rfl)
      (by unfold Architecture.IpcBufferRead.syncUserWords; split <;> rfl)
      (by unfold Architecture.IpcBufferRead.syncUserWords; split <;> rfl)
      (by unfold Architecture.IpcBufferRead.syncUserWords; split <;> ghosts_kept)
  exact (hS.trans (syscallDispatchCrossCoreStep_mappingStage P1)).trans
    (MappingStage.of_objects_eq (Architecture.IpcBufferRead.syncUserWords_objects _ _ _)
      (by unfold Architecture.IpcBufferRead.clearUserWords Architecture.IpcBufferRead.syncUserWords
          exact ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩))

/-- The syscall trap-frame save writes thread registers and the core's
registers alone: the retype's page premises hold after it. -/
theorem saveCapturedSyscallFrame_retypePagePremises {st : SystemState} (c : CoreId)
    (frame : Option Architecture.InFlightContext) (h : retypePagePremises st) :
    retypePagePremises (Architecture.saveCapturedSyscallFrame st c frame) := by
  have hT : ∀ (s : SystemState) (rf : SeLe4n.RegisterFile), retypePagePremises s →
      retypePagePremises (Architecture.saveTrapFrameOnCore s c rf) := fun s rf Q => by
    unfold Architecture.saveTrapFrameOnCore
    split
    · split
      next tid _ =>
        split
        · exact retypePagePremises.of_objects_eq (retypePagePremises_updateTcb Q tid _) rfl rfl
        · exact Q
      · exact Q
    · exact Q
  have hV : ∀ (s : SystemState) (rf saved : SeLe4n.RegisterFile), retypePagePremises s →
      retypePagePremises (Architecture.saveVacatedFrameOnCore s c rf saved) := fun s rf saved Q => by
    unfold Architecture.saveVacatedFrameOnCore
    split
    · split
      · split
        · exact retypePagePremises_updateTcb Q _ _
        · exact Q
      · exact Q
    · exact Q
  cases frame with
  | none => exact h
  | some ic => exact hV _ _ _ (hT _ _ h)

/-- **The syscall step, read before its ledger drain**: the step's state is a
drain of a state the ABI dispatch, the return staging, the scheduling point and
the activation reach as a stage, the page invariant carried from the retype's
page premises of the state it starts from. -/
theorem syscallDispatchCrossCoreStep_mappingStage_of_premises {ctx : LabelingContext}
    {e : CoreId} {syscallNum : UInt32} {x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64}
    {st : SystemState} (P : MappingArmPremises st) (hH : H → retypePagePremises st) :
    ∃ s, (syscallDispatchCrossCoreStep ctx e syscallNum x0 x1 x2 x3 x4 x5
      x6 elr spsr spEl0 x30 st).2 = Architecture.clearPhysicalWrites s ∧ MappingStage H st s := by
  obtain ⟨outcome, st', hD⟩ := Platform.FFI.syscallDispatchFromAbi_total ctx e syscallNum
    x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st
  rw [syscallDispatchCrossCoreStep_of_ok hD]
  exact ⟨_, rfl, (syscallDispatchFromAbi_mappingStage_of_premises P hH hD).trans
    (((((stageCallerReturnFor_mappingStage _ _ e outcome).trans
    (dropReturnedContextCaller_mappingStage _ _ _ e)).trans
    (scheduleLocalSuccessorFrom_mappingStage _ _ e)).trans
    (settleResidencyOnCore_mappingStage _ e)).trans
    ((activateThreadOnCore_mappingStage _ e).trans (MappingStage.of_objects_eq rfl)))⟩

/-- **The syscall entry, read before its ledger drain**: its committed state is
a drain of a state the trap-frame save, the entry words and the step reach as a
stage, the page invariant carried from the retype's page premises of the state
the entry starts from. -/
theorem syscallDispatchEntryState_mappingStage_of_premises (ctx : LabelingContext) (e : CoreId)
    (trapped : Architecture.InFlightContext)
    (frame : Option Architecture.InFlightContext) (bytes : ByteArray) (n : Nat)
    (st : SystemState) (P : MappingArmPremises st) (hH : H → retypePagePremises st) :
    ∃ s, Architecture.IpcBufferRead.clearUserWords
      (syscallDispatchCrossCoreBracketedStepWords ctx e trapped
        (Architecture.IpcBufferRead.syncUserWords
          (Architecture.saveCapturedSyscallFrame st e frame) bytes n)).2 =
        Architecture.clearPhysicalWrites s ∧ MappingStage H st s := by
  have hS : MappingStage H _ _ := (saveCapturedSyscallFrame_mappingStage st e frame).trans
    (MappingStage.of_objects_eq (Architecture.IpcBufferRead.syncUserWords_objects _ bytes n)
      (by unfold Architecture.IpcBufferRead.syncUserWords; split <;> exact ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩)
      (by unfold Architecture.IpcBufferRead.syncUserWords; split <;> rfl))
  have P1 : MappingArmPremises (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n) :=
    (saveCapturedSyscallFrame_mappingArmPremises e frame P).of_tables_eq
      (Architecture.IpcBufferRead.syncUserWords_objects _ _ _)
      (by unfold Architecture.IpcBufferRead.syncUserWords; split <;> rfl)
      (by unfold Architecture.IpcBufferRead.syncUserWords; split <;> rfl)
      (by unfold Architecture.IpcBufferRead.syncUserWords; split <;> rfl)
      (by unfold Architecture.IpcBufferRead.syncUserWords; split <;> ghosts_kept)
  have hH1 : H → retypePagePremises (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n) := fun hh =>
    retypePagePremises.of_objects_eq (saveCapturedSyscallFrame_retypePagePremises e frame (hH hh))
      (Architecture.IpcBufferRead.syncUserWords_objects _ _ _)
      (by unfold Architecture.IpcBufferRead.syncUserWords; split <;> rfl)
  obtain ⟨s, hE, hSt⟩ := syscallDispatchCrossCoreStep_mappingStage_of_premises
    (ctx := ctx) (e := e) (syscallNum := trapped.syscallNum) (x0 := trapped.x0)
    (x1 := trapped.x1) (x2 := trapped.x2) (x3 := trapped.x3) (x4 := trapped.x4)
    (x5 := trapped.x5) (x6 := trapped.x6) (elr := trapped.pc) (spsr := trapped.pstate)
    (spEl0 := trapped.sp) (x30 := trapped.x30) P1 hH1
  refine ⟨Architecture.IpcBufferRead.clearUserWords s, ?_, hS.trans (hSt.trans
    (MappingStage.of_objects_eq (Architecture.IpcBufferRead.syncUserWords_objects _ _ _)
      (by unfold Architecture.IpcBufferRead.clearUserWords Architecture.IpcBufferRead.syncUserWords
          exact ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩)
      (by unfold Architecture.IpcBufferRead.clearUserWords Architecture.IpcBufferRead.syncUserWords; rfl)))⟩
  show Architecture.IpcBufferRead.clearUserWords (syscallDispatchCrossCoreStep ctx e trapped.syscallNum
    trapped.x0 trapped.x1 trapped.x2 trapped.x3 trapped.x4 trapped.x5 trapped.x6 trapped.pc
    trapped.pstate trapped.sp trapped.x30 _).2 = _
  rw [hE]; rfl

/-- **The syscall entry keeps every live mapping recorded**, from the kernel's
invariant bundle and the records every kernel entry carries on the state it
starts from (`MappingArmPremises.of_kernelRecordsSound`). -/
theorem syscallDispatchEntryState_preserves_liveMappingsRecorded (ctx : LabelingContext)
    (e : CoreId) (trapped : Architecture.InFlightContext)
    (frame : Option Architecture.InFlightContext) (bytes : ByteArray) (n : Nat)
    (st : SystemState) (hB : Architecture.proofLayerInvariantBundle st)
    (hR : st.kernelRecordsSound) :
    (Architecture.IpcBufferRead.clearUserWords
      (syscallDispatchCrossCoreBracketedStepWords ctx e trapped
        (Architecture.IpcBufferRead.syncUserWords
          (Architecture.saveCapturedSyscallFrame st e frame) bytes n)).2).liveMappingsRecorded :=
  (syscallDispatchEntryState_mappingStage ctx e trapped frame bytes n st
    (MappingArmPremises.of_kernelRecordsSound hB hR)).preserves
    (objects_invExt_of_capabilityInvariantBundle _ hB.2.1)
    hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **The timeout fault's delivery keeps the mappings recorded**: the charge
and placement, the Call, the woken handler's frame and the fault record. -/
theorem timeoutTickDelivered?_mappingStage {st st2 : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} {scId : SchedContextId}
    (h : timeoutTickDelivered? st c tid scId = some st2) : MappingStage H st st2 := by
  obtain ⟨f, fctx, tgt, st', summary, sgi?, -, hC, rfl⟩ := timeoutTickDelivered?_some h
  have h0 : MappingStage H st (timeoutChargeState st c scId) := by
    unfold timeoutChargeState
    split
    · exact MappingStage.refl _
    · rename_i sc hSc
      exact (MappingStage.rewriteObject_schedContext hSc _ _).trans
        (releasePlace_mappingStage _ c scId)
  have h1 : MappingStage H _ _ := endpointCallWithCapsOnCore_mappingStage (H := H)
    (endpointId := tgt.endpoint) (caller := tid)
    (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply) (executingCore := c)
    (st := timeoutChargeState st c scId)
  rw [hC] at h1
  exact ((h0.trans h1).trans (stageWokenDelivery_mappingStage _ _ _)).trans
    (recordPendingFault_mappingStage _ _ _)

/-- The tick with the timeout fault: the plain tick, or the delivery, the drain
and the core's successor. -/
theorem timerTickTimeoutOnCore_mappingStage (ctx : LabelingContext) (st : SystemState)
    (c : CoreId) : MappingStage H st (timerTickTimeoutOnCore ctx st c) := by
  rcases timerTickTimeoutOnCore_cases ctx st c with hE | ⟨tid, scId, st2, -, hT, hE⟩ <;> rw [hE]
  · exact timerTickOnCore_mappingStage st c
  · exact ((timeoutTickDelivered?_mappingStage hT).trans
      (processReplenishmentsDueOnCore_mappingStage st2 c _)).trans
      (scheduleLocalSuccessorFrom_mappingStage _ _ c)

/-- The per-core timer step with the timeout fault: the boot core's clock, the
tick, the domain accounting. -/
theorem perCoreTimerTickTimeoutStep_mappingStage (ctx : LabelingContext) (st : SystemState)
    (coreId : UInt64) : MappingStage H st (perCoreTimerTickTimeoutStep ctx st coreId).1 := by
  by_cases hc : coreId.toNat < Concurrency.numCores
  · rw [perCoreTimerTickTimeoutStep_state ctx st coreId hc]
    have hClk : MappingStage H st (tickClockedState st ⟨coreId.toNat, hc⟩) :=
      MappingStage.of_objects_eq (tickClockedState_objects _ _)
        (by unfold tickClockedState; split <;> exact ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩)
    exact (hClk.trans (timerTickTimeoutOnCore_mappingStage ctx _ _)).trans
      (scheduleDomainOnCore_mappingStage (scheduleDomainOnCore_eq_state _ _))
  · rw [perCoreTimerTickTimeoutStep_invalid_core ctx st coreId hc]
    exact MappingStage.refl _

/-! ### The timer, reschedule, fault and FP/SIMD entries -/

/-- **The timer entry's committed state keeps the mappings recorded**: the
trap-frame save, the tick, the residency settlement, the activation and the
ledger drains. -/
theorem perCoreTimerTickEntryState_mappingStage (lctx : LabelingContext) (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState) :
    MappingStage False st (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        ((timerTickTimeoutBracket lctx coreId).run
          (Concurrency.saveCapturedTrapFrameAt st coreId frame)).2 coreId) coreId))) :=
  ((saveCapturedTrapFrameAt_mappingStage st coreId frame).trans
    (perCoreTimerTickTimeoutStep_mappingStage lctx _ coreId)).trans
    (((settleResidencyAt_mappingStage _ coreId).trans (activateThreadAt_mappingStage _ coreId)).trans
      (clearLedgers_mappingStage _))

/-- **The reschedule entry's committed state keeps the mappings recorded** (the
secondary core's first entry is this one). -/
theorem perCoreRescheduleEntryState_mappingStage (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState) :
    MappingStage False st (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        ((rescheduleBracket coreId).run
          (Concurrency.saveCapturedTrapFrameAt st coreId frame)).2 coreId) coreId))) :=
  ((((saveCapturedTrapFrameAt_mappingStage st coreId frame).trans
    (perCoreRescheduleStep_mappingStage _ coreId)).trans
    (settleResidencyAt_mappingStage _ coreId)).trans (activateThreadAt_mappingStage _ coreId)).trans
    (clearLedgers_mappingStage _)

/-- WS-ZA ZA6.32: **the interrupt entry's committed state keeps the mappings
recorded**. -/
theorem interruptEntryState_mappingStage (coreId intId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState) :
    MappingStage False st (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (interruptEntryStep (Concurrency.saveCapturedTrapFrameAt st coreId frame) coreId intId)
        coreId) coreId))) :=
  ((((saveCapturedTrapFrameAt_mappingStage st coreId frame).trans
    (interruptEntryStep_mappingStage _ coreId intId)).trans
    (settleResidencyAt_mappingStage _ coreId)).trans (activateThreadAt_mappingStage _ coreId)).trans
    (clearLedgers_mappingStage _)

/-- The register spill, then the flow-checked delivery. -/
theorem faultDeliveredState_mappingStage (lctx : LabelingContext) (st : SystemState)
    (f : Fault) (ectx : Architecture.ExceptionContext) (w : FaultRegisterWindow) (c : CoreId)
    (tid : SeLe4n.ThreadId) :
    MappingStage H st (faultDeliveredState lctx st f ectx w c tid) :=
  (writeFaultRegistersToTcb_mappingStage st tid w).trans
    (faultDeliverOnCoreChecked_mappingStage lctx _ tid f _ c)

/-- The fault delivery both fault entries share: a vacated core's dispatch, or
the delivery and the core's own scheduling point. -/
theorem faultEntryDeliver_mappingStage (lctx : LabelingContext) (st : SystemState)
    (f : Fault) (ectx : Architecture.ExceptionContext) (w : FaultRegisterWindow) (c : CoreId) :
    MappingStage H st (faultEntryDeliver lctx st f ectx w c).2 := by
  unfold faultEntryDeliver
  split
  · exact dispatchVacatedCore_mappingStage st c
  · dsimp only
    split
    · exact MappingStage.refl _
    · exact (faultDeliveredState_mappingStage lctx st f ectx w c _).trans
        (scheduleLocalSuccessorFrom_mappingStage _ _ c)

theorem faultEntryStep_mappingStage (lctx : LabelingContext) (st : SystemState)
    (ectx : Architecture.ExceptionContext) (w : FaultRegisterWindow) (coreId : UInt64) :
    MappingStage H st (faultEntryStep lctx st ectx w coreId).2 := by
  unfold faultEntryStep
  split
  · split
    · split
      · exact MappingStage.refl _
      · exact faultEntryDeliver_mappingStage lctx st _ ectx w _
    · exact MappingStage.refl _
  · exact MappingStage.refl _

theorem unknownSyscallEntryStep_mappingStage (lctx : LabelingContext) (st : SystemState)
    (ectx : Architecture.ExceptionContext) (w : FaultRegisterWindow) (coreId : UInt64) :
    MappingStage H st (unknownSyscallEntryStep lctx st ectx w coreId).2 := by
  unfold unknownSyscallEntryStep
  split
  · split
    · exact faultEntryDeliver_mappingStage lctx st _ (unknownSyscallContext ectx) w _
    · exact MappingStage.refl _
  · exact MappingStage.refl _

/-- **The fault entry's committed state keeps the mappings recorded.** -/
theorem faultEntryState_mappingStage (lctx : LabelingContext) (coreId : UInt64)
    (frame : Architecture.InFlightContext) (ectx : Architecture.ExceptionContext)
    (w : FaultRegisterWindow) (st : SystemState) :
    MappingStage False st (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (faultEntryStep lctx (Concurrency.saveCapturedTrapFrameAt st coreId (some frame)) ectx w
          coreId).2 coreId) coreId))) :=
  ((saveCapturedTrapFrameAt_mappingStage st coreId (some frame)).trans
    (faultEntryStep_mappingStage lctx _ ectx w coreId)).trans
    (((settleResidencyAt_mappingStage _ coreId).trans (activateThreadAt_mappingStage _ coreId)).trans
      (clearLedgers_mappingStage _))

/-- **The unknown-syscall entry's committed state keeps the mappings recorded.** -/
theorem unknownSyscallEntryState_mappingStage (lctx : LabelingContext) (coreId : UInt64)
    (frame : Architecture.InFlightContext) (ectx : Architecture.ExceptionContext)
    (w : FaultRegisterWindow) (st : SystemState) :
    MappingStage False st (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (unknownSyscallEntryStep lctx
        (Concurrency.saveCapturedSyscallFrameAt st coreId (some frame)) ectx w coreId).2
        coreId) coreId))) :=
  ((saveCapturedSyscallFrameAt_mappingStage st coreId (some frame)).trans
    (unknownSyscallEntryStep_mappingStage lctx _ ectx w coreId)).trans
    (((settleResidencyAt_mappingStage _ coreId).trans (activateThreadAt_mappingStage _ coreId)).trans
      (clearLedgers_mappingStage _))

/-- The lazy FP/SIMD switch writes the core's owner slot and nothing else. -/
theorem fpAccessOnCore_mappingStage (st : SystemState) (c : CoreId) :
    MappingStage H st (Architecture.fpAccessOnCore st c).2 := by
  have hSet : ∀ (s : SystemState) (t? : Option SeLe4n.ThreadId), MappingStage H st s →
      MappingStage H st (Architecture.setFpOwner s c t?) := fun s _ h =>
    h.trans (MappingStage.of_objects_eq (st := s) rfl)
  unfold Architecture.fpAccessOnCore
  split
  · exact MappingStage.refl _
  · split
    · exact MappingStage.refl _
    · split
      · exact MappingStage.refl _
      · split
        · exact MappingStage.refl _
        · exact hSet _ _ (MappingStage.refl _)

/-- **The FP/SIMD entry's committed state keeps the mappings recorded.** -/
theorem fpAccessEntryState_mappingStage (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState) :
    MappingStage False st (activateThreadAt (CoreDispatch.settleResidencyAt (fpAccessEntryStep
      (Concurrency.saveCapturedTrapFrameAt st coreId frame) coreId).2 coreId) coreId) := by
  refine (saveCapturedTrapFrameAt_mappingStage st coreId frame).trans ?_
  refine MappingStage.trans ?_ (activateThreadAt_mappingStage _ coreId)
  refine MappingStage.trans ?_ (settleResidencyAt_mappingStage _ coreId)
  unfold fpAccessEntryStep
  split
  · exact MappingStage.refl _
  · exact (fpAccessOnCore_mappingStage _ _).trans (dispatchVacatedCore_mappingStage _ _)

/-! ### The page invariant, through every kernel entry

WS-UC UC8: each entry's committed state is a ledger drain of a state the entry
reaches as a stage, so the page invariant (`pagesBelowFreeIndex`: no page an
object owns lies above the free index of a capability covering it) holds on the
committed state, and the writes the entry hands the hardware keep its cleared
bytes (`ClearedStage`; from a drained start, `HwStepKeepsCleared`, what
`HwEntryObligation.of_keeps` asks).  Only the syscall entry can run a retype,
so only it takes the retype's page premises (`retypePagePremises`: WS-PK's
carry, the premises R1 and R2). -/

/-- **What a kernel entry owes the page invariant**, from the state `st` it
starts from to the state `s` its committed state drains: the committed state
keeps every owned page below every free index, and so every page an address
space maps writable (the user-level fact `HwUserLevel` asks); the entry's writes
are a cleared stage; and from a drained start they carry the hardware's cleared
bytes across, the hardware half of `HwEntryObligation`. -/
def EntryPageStep (st s : SystemState) : Prop :=
  pagesBelowFreeIndex (Architecture.clearPhysicalWrites s) ∧
    mappedWritablePagesBelowFreeIndex (Architecture.clearPhysicalWrites s) ∧
    ClearedStage st s ∧
    (st.pendingPhysicalWrites = [] → ∀ M, hwCleared st M → hwCleared s (hwView M s))

/-- A drain writes no object: the page invariant holds after it. -/
theorem pagesBelowFreeIndex_clearPhysicalWrites {s : SystemState} (h : pagesBelowFreeIndex s) :
    pagesBelowFreeIndex (Architecture.clearPhysicalWrites s) :=
  h.of_from (requiredFrom_of_objects_eq rfl) (pagesFrom_of_objects_eq rfl)

/-- The page invariant and a cleared stage at a stage's end make the entry's
page step. -/
theorem EntryPageStep.of_cleared {st s : SystemState} (hPg : pagesBelowFreeIndex s)
    (hC : ClearedStage st s) : EntryPageStep st s :=
  have hD := pagesBelowFreeIndex_clearPhysicalWrites hPg
  ⟨hD, mappedWritablePagesBelowFreeIndex_of_pagesBelowFreeIndex hD, hC,
    fun hDr _ hM => hwCleared_step hM (hC.keeps_of_drained hDr)⟩

/-- A stage with the page invariant asked for, read off at its end. -/
theorem pageInvariant_of_mappingStage {st s : SystemState} (h : MappingStage True st s)
    (hI : st.objects.invExt) (hPg : pagesBelowFreeIndex st) : EntryPageStep st s :=
  let ⟨hPg', hC⟩ := (h hI).2.2.2 trivial hPg
  .of_cleared hPg' hC

/-- **The syscall entry keeps the page invariant**, from the kernel's invariant
bundle, the records every entry carries and the retype's page premises of the
state it starts from: the committed state holds it, and the entry's writes keep
the hardware's cleared bytes. -/
theorem syscallDispatchCrossCoreBracketedStepWords_pagesBelowFreeIndex (ctx : LabelingContext) (e : CoreId)
    (trapped : Architecture.InFlightContext)
    (frame : Option Architecture.InFlightContext) (bytes : ByteArray) (n : Nat)
    (st : SystemState) (hB : Architecture.proofLayerInvariantBundle st)
    (hR : st.kernelRecordsSound) (hP : retypePagePremises st) (hPg : pagesBelowFreeIndex st) :
    ∃ s, Architecture.IpcBufferRead.clearUserWords
      (syscallDispatchCrossCoreBracketedStepWords ctx e trapped
        (Architecture.IpcBufferRead.syncUserWords
          (Architecture.saveCapturedSyscallFrame st e frame) bytes n)).2 =
        Architecture.clearPhysicalWrites s ∧ EntryPageStep st s := by
  obtain ⟨s, hE, hS⟩ := syscallDispatchEntryState_mappingStage_of_premises (H := True) ctx e
    trapped frame bytes n st (MappingArmPremises.of_kernelRecordsSound hB hR) fun _ => hP
  exact ⟨s, hE, pageInvariant_of_mappingStage hS
    (objects_invExt_of_capabilityInvariantBundle _ hB.2.1) hPg⟩

/-- **The timer entry keeps the page invariant.** -/
theorem timerTickTimeoutBracket_pagesBelowFreeIndex (lctx : LabelingContext) (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState)
    (hI : st.objects.invExt) (hPg : pagesBelowFreeIndex st) :
    ∃ s, Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        ((timerTickTimeoutBracket lctx coreId).run
          (Concurrency.saveCapturedTrapFrameAt st coreId frame)).2 coreId) coreId)) =
        Architecture.clearPhysicalWrites s ∧ EntryPageStep st s :=
  ⟨Architecture.clearIcacheMaintenance _, rfl, pageInvariant_of_mappingStage
    (((saveCapturedTrapFrameAt_mappingStage st coreId frame).trans
      (perCoreTimerTickTimeoutStep_mappingStage lctx _ coreId)).trans
      (((settleResidencyAt_mappingStage _ coreId).trans (activateThreadAt_mappingStage _ coreId)).trans
        (MappingStage.of_objects_eq rfl))) hI hPg⟩

/-- **The reschedule entry keeps the page invariant.** -/
theorem rescheduleBracket_pagesBelowFreeIndex (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState)
    (hI : st.objects.invExt) (hPg : pagesBelowFreeIndex st) :
    ∃ s, Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        ((rescheduleBracket coreId).run
          (Concurrency.saveCapturedTrapFrameAt st coreId frame)).2 coreId) coreId)) =
        Architecture.clearPhysicalWrites s ∧ EntryPageStep st s :=
  ⟨Architecture.clearIcacheMaintenance _, rfl, pageInvariant_of_mappingStage
    (((((saveCapturedTrapFrameAt_mappingStage st coreId frame).trans
      (perCoreRescheduleStep_mappingStage _ coreId)).trans
      (settleResidencyAt_mappingStage _ coreId)).trans (activateThreadAt_mappingStage _ coreId)).trans
      (MappingStage.of_objects_eq rfl)) hI hPg⟩

/-- **The interrupt entry keeps the page invariant.** -/
theorem interruptEntryStep_pagesBelowFreeIndex (coreId intId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState)
    (hI : st.objects.invExt) (hPg : pagesBelowFreeIndex st) :
    ∃ s, Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (interruptEntryStep (Concurrency.saveCapturedTrapFrameAt st coreId frame) coreId intId)
        coreId) coreId)) =
        Architecture.clearPhysicalWrites s ∧ EntryPageStep st s :=
  ⟨Architecture.clearIcacheMaintenance _, rfl, pageInvariant_of_mappingStage
    (((((saveCapturedTrapFrameAt_mappingStage st coreId frame).trans
      (interruptEntryStep_mappingStage _ coreId intId)).trans
      (settleResidencyAt_mappingStage _ coreId)).trans (activateThreadAt_mappingStage _ coreId)).trans
      (MappingStage.of_objects_eq rfl)) hI hPg⟩

/-- **The fault entry keeps the page invariant.** -/
theorem faultEntryStep_pagesBelowFreeIndex (lctx : LabelingContext) (coreId : UInt64)
    (frame : Architecture.InFlightContext) (ectx : Architecture.ExceptionContext)
    (w : FaultRegisterWindow) (st : SystemState)
    (hI : st.objects.invExt) (hPg : pagesBelowFreeIndex st) :
    ∃ s, Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (faultEntryStep lctx (Concurrency.saveCapturedTrapFrameAt st coreId (some frame)) ectx w
          coreId).2 coreId) coreId)) =
        Architecture.clearPhysicalWrites s ∧ EntryPageStep st s :=
  ⟨Architecture.clearIcacheMaintenance _, rfl, pageInvariant_of_mappingStage
    (((saveCapturedTrapFrameAt_mappingStage st coreId (some frame)).trans
      (faultEntryStep_mappingStage lctx _ ectx w coreId)).trans
      (((settleResidencyAt_mappingStage _ coreId).trans (activateThreadAt_mappingStage _ coreId)).trans
        (MappingStage.of_objects_eq rfl))) hI hPg⟩

/-- **The unknown-syscall entry keeps the page invariant.** -/
theorem unknownSyscallEntryStep_pagesBelowFreeIndex (lctx : LabelingContext) (coreId : UInt64)
    (frame : Architecture.InFlightContext) (ectx : Architecture.ExceptionContext)
    (w : FaultRegisterWindow) (st : SystemState)
    (hI : st.objects.invExt) (hPg : pagesBelowFreeIndex st) :
    ∃ s, Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (unknownSyscallEntryStep lctx
        (Concurrency.saveCapturedSyscallFrameAt st coreId (some frame)) ectx w coreId).2
        coreId) coreId)) =
        Architecture.clearPhysicalWrites s ∧ EntryPageStep st s :=
  ⟨Architecture.clearIcacheMaintenance _, rfl, pageInvariant_of_mappingStage
    (((saveCapturedSyscallFrameAt_mappingStage st coreId (some frame)).trans
      (unknownSyscallEntryStep_mappingStage lctx _ ectx w coreId)).trans
      (((settleResidencyAt_mappingStage _ coreId).trans (activateThreadAt_mappingStage _ coreId)).trans
        (MappingStage.of_objects_eq rfl))) hI hPg⟩

/-- **The FP/SIMD entry keeps the page invariant**: it drains nothing, so its
committed state is the stage's end, and holds the invariant itself. -/
theorem fpAccessEntryStep_pagesBelowFreeIndex (coreId : UInt64)
    (frame : Option Architecture.InFlightContext)
    (st : SystemState) (hI : st.objects.invExt) (hPg : pagesBelowFreeIndex st) :
    pagesBelowFreeIndex (activateThreadAt (CoreDispatch.settleResidencyAt (fpAccessEntryStep
      (Concurrency.saveCapturedTrapFrameAt st coreId frame) coreId).2 coreId) coreId) ∧
    EntryPageStep st (activateThreadAt (CoreDispatch.settleResidencyAt (fpAccessEntryStep
      (Concurrency.saveCapturedTrapFrameAt st coreId frame) coreId).2 coreId) coreId) := by
  suffices h : MappingStage True st (activateThreadAt (CoreDispatch.settleResidencyAt
      (fpAccessEntryStep (Concurrency.saveCapturedTrapFrameAt st coreId frame) coreId).2
      coreId) coreId) by
    obtain ⟨hPg', hC⟩ := (h hI).2.2.2 trivial hPg
    exact ⟨hPg', .of_cleared hPg' hC⟩
  refine (saveCapturedTrapFrameAt_mappingStage st coreId frame).trans ?_
  refine MappingStage.trans ?_ (activateThreadAt_mappingStage _ coreId)
  refine MappingStage.trans ?_ (settleResidencyAt_mappingStage _ coreId)
  unfold fpAccessEntryStep
  split
  · exact MappingStage.refl _
  · exact (fpAccessOnCore_mappingStage _ _).trans (dispatchVacatedCore_mappingStage _ _)

/-! ### The bookkeeping, through every kernel entry

WS-UC UC2: each entry's stage keeps the bookkeeping in agreement with the
objects (`MappingStage.bookkeeping`), so the bundle's 22nd component
(`Architecture.proofLayerInvariantBundle.bookkeepingAgrees`) holds on the
committed state of every syscall, timer, reschedule, interrupt, fault,
unknown-syscall and FP/SIMD entry, from the bundle on the state it starts
from. -/

/-- **The syscall entry keeps the bookkeeping in agreement with the objects.** -/
theorem syscallDispatchEntryState_preserves_bookkeepingAgrees (ctx : LabelingContext)
    (e : CoreId) (trapped : Architecture.InFlightContext)
    (frame : Option Architecture.InFlightContext) (bytes : ByteArray) (n : Nat)
    (st : SystemState) (hB : Architecture.proofLayerInvariantBundle st)
    (hR : st.kernelRecordsSound) :
    (Architecture.IpcBufferRead.clearUserWords
      (syscallDispatchCrossCoreBracketedStepWords ctx e trapped
        (Architecture.IpcBufferRead.syncUserWords
          (Architecture.saveCapturedSyscallFrame st e frame) bytes n)).2).bookkeepingAgrees :=
  (syscallDispatchEntryState_mappingStage ctx e trapped frame bytes n st
    (MappingArmPremises.of_kernelRecordsSound hB hR)).bookkeeping
    (objects_invExt_of_capabilityInvariantBundle _ hB.2.1) hB.bookkeepingAgrees

/-- **The timer entry keeps the bookkeeping in agreement with the objects.** -/
theorem perCoreTimerTickEntryState_preserves_bookkeepingAgrees (lctx : LabelingContext)
    (coreId : UInt64) (frame : Option Architecture.InFlightContext) (st : SystemState)
    (hB : Architecture.proofLayerInvariantBundle st) :
    (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        ((timerTickTimeoutBracket lctx coreId).run
          (Concurrency.saveCapturedTrapFrameAt st coreId frame)).2 coreId) coreId))).bookkeepingAgrees :=
  (perCoreTimerTickEntryState_mappingStage lctx coreId frame st).bookkeeping
    (objects_invExt_of_capabilityInvariantBundle _ hB.2.1) hB.bookkeepingAgrees

/-- **The reschedule entry keeps the bookkeeping in agreement with the objects.** -/
theorem perCoreRescheduleEntryState_preserves_bookkeepingAgrees (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState)
    (hB : Architecture.proofLayerInvariantBundle st) :
    (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        ((rescheduleBracket coreId).run
          (Concurrency.saveCapturedTrapFrameAt st coreId frame)).2 coreId) coreId))).bookkeepingAgrees :=
  (perCoreRescheduleEntryState_mappingStage coreId frame st).bookkeeping
    (objects_invExt_of_capabilityInvariantBundle _ hB.2.1) hB.bookkeepingAgrees

/-- **The interrupt entry keeps the bookkeeping in agreement with the objects.** -/
theorem interruptEntryState_preserves_bookkeepingAgrees (coreId intId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState)
    (hB : Architecture.proofLayerInvariantBundle st) :
    (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (interruptEntryStep (Concurrency.saveCapturedTrapFrameAt st coreId frame) coreId intId)
        coreId) coreId))).bookkeepingAgrees :=
  (interruptEntryState_mappingStage coreId intId frame st).bookkeeping
    (objects_invExt_of_capabilityInvariantBundle _ hB.2.1) hB.bookkeepingAgrees

/-- **The fault entry keeps the bookkeeping in agreement with the objects.** -/
theorem faultEntryState_preserves_bookkeepingAgrees (lctx : LabelingContext) (coreId : UInt64)
    (frame : Architecture.InFlightContext) (ectx : Architecture.ExceptionContext)
    (w : FaultRegisterWindow) (st : SystemState)
    (hB : Architecture.proofLayerInvariantBundle st) :
    (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (faultEntryStep lctx (Concurrency.saveCapturedTrapFrameAt st coreId (some frame)) ectx w
          coreId).2 coreId) coreId))).bookkeepingAgrees :=
  (faultEntryState_mappingStage lctx coreId frame ectx w st).bookkeeping
    (objects_invExt_of_capabilityInvariantBundle _ hB.2.1) hB.bookkeepingAgrees

/-- **The unknown-syscall entry keeps the bookkeeping in agreement with the
objects.** -/
theorem unknownSyscallEntryState_preserves_bookkeepingAgrees (lctx : LabelingContext)
    (coreId : UInt64) (frame : Architecture.InFlightContext)
    (ectx : Architecture.ExceptionContext) (w : FaultRegisterWindow) (st : SystemState)
    (hB : Architecture.proofLayerInvariantBundle st) :
    (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (unknownSyscallEntryStep lctx
        (Concurrency.saveCapturedSyscallFrameAt st coreId (some frame)) ectx w coreId).2
        coreId) coreId))).bookkeepingAgrees :=
  (unknownSyscallEntryState_mappingStage lctx coreId frame ectx w st).bookkeeping
    (objects_invExt_of_capabilityInvariantBundle _ hB.2.1) hB.bookkeepingAgrees

/-- **The FP/SIMD entry keeps the bookkeeping in agreement with the objects.** -/
theorem fpAccessEntryState_preserves_bookkeepingAgrees (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState) (hB : Architecture.proofLayerInvariantBundle st) :
    (activateThreadAt (CoreDispatch.settleResidencyAt (fpAccessEntryStep
      (Concurrency.saveCapturedTrapFrameAt st coreId frame) coreId).2 coreId)
      coreId).bookkeepingAgrees :=
  (fpAccessEntryState_mappingStage coreId frame st).bookkeeping
    (objects_invExt_of_capabilityInvariantBundle _ hB.2.1) hB.bookkeepingAgrees

end SeLe4n.Kernel
