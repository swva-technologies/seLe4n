-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.WritesStage.EntryWrites
import SeLe4n.Platform.Boot.LedgerBound
import SeLe4n.Platform.QemuVirt.Deployment
import SeLe4n.Platform.RPi5.Deployment

/-! # Every commit hands the HAL a bounded ledger

The kernel state lives in one reference, and only the seams the commit
census lists write it (`Testing.ExportCommitDisciplineCensus`): the boot
installs, and the entries' atomic commits.  `LedgerCommit` is each commit
closure those seams run under `modifyGetKernelState`, written as the seam
writes it: the state it read, the ledger it hands the HAL (none for the FP
commits, which drain nothing), and the state it installs.

`LedgerRun` is every state the reference can hold: the boot's, then any
sequence of commits.  Each such state owes no physical write
(`LedgerRun.drained`), so every commit starts from a drained ledger and hands
at most its entry's bound (`LedgerCommit.handed_le`), which fits the ledger's
1,024 entries; the HAL then performs exactly the recorded list
(`LedgerRun.complete`).  The boot hands at most eight
(`bootFromPlatformCheckedStartedFor_complete`). -/

namespace SeLe4n.Platform
open SeLe4n.Model SeLe4n.Kernel SeLe4n.Kernel.Architecture

/-- The state every per-core entry restores from: its step's result with the
core's residency settled and its thread activated. -/
noncomputable abbrev entryPost (mid : SystemState) (c : Concurrency.CoreId) : SystemState :=
  activateThreadOnCore (CoreDispatch.settleResidencyOnCore mid c) c

/-- The state an entry that drains installs. -/
noncomputable abbrev drainedInstall (post : SystemState) : SystemState :=
  clearIcacheMaintenance (clearPhysicalWrites post)

/-- **One commit to the kernel state**, as the committing seam's closure runs
it: the state read, the ledger handed to the HAL, the state installed. -/
inductive LedgerCommit : SystemState → Option PhysicalWriteLedger → SystemState → Prop
  /-- `perCoreTimerTickEntry`. -/
  | timer (lctx : LabelingContext) (coreId : UInt64) (c : Concurrency.CoreId)
      (frame : Option InFlightContext) (st : SystemState) :
      LedgerCommit st
        (some (entryPost ((timerTickTimeoutBracket lctx coreId).run (saveCapturedTrapFrame st c frame)).2 c).drainedPhysicalWrites)
        (drainedInstall (entryPost ((timerTickTimeoutBracket lctx coreId).run (saveCapturedTrapFrame st c frame)).2 c))
  /-- `perCoreRescheduleEntry`, and `secondaryKernelMain`, which runs the same
  step on a core coming online. -/
  | reschedule (coreId : UInt64) (c : Concurrency.CoreId) (frame : Option InFlightContext)
      (st : SystemState) :
      LedgerCommit st
        (some (entryPost ((rescheduleBracket coreId).run (saveCapturedTrapFrame st c frame)).2 c).drainedPhysicalWrites)
        (drainedInstall (entryPost ((rescheduleBracket coreId).run (saveCapturedTrapFrame st c frame)).2 c))
  /-- `interruptEntry`. -/
  | interrupt (coreId intId : UInt64) (c : Concurrency.CoreId) (frame : Option InFlightContext)
      (st : SystemState) :
      LedgerCommit st
        (some (entryPost ((interruptBracket coreId intId).run (saveCapturedTrapFrame st c frame)).2 c).drainedPhysicalWrites)
        (drainedInstall (entryPost ((interruptBracket coreId intId).run (saveCapturedTrapFrame st c frame)).2 c))
  /-- `faultEntry`. -/
  | fault (lctx : LabelingContext) (coreId : UInt64) (c : Concurrency.CoreId) (frame : InFlightContext)
      (ectx : ExceptionContext) (w : FaultRegisterWindow) (st : SystemState) :
      LedgerCommit st
        (some (entryPost (faultEntryStepState lctx (saveCapturedTrapFrame st c (some frame)) ectx w coreId) c).drainedPhysicalWrites)
        (drainedInstall (entryPost (faultEntryStepState lctx (saveCapturedTrapFrame st c (some frame)) ectx w coreId) c))
  /-- `unknownSyscallEntry`. -/
  | unknownSyscall (lctx : LabelingContext) (coreId : UInt64) (c : Concurrency.CoreId)
      (frame : InFlightContext) (ectx : ExceptionContext) (w : FaultRegisterWindow) (st : SystemState) :
      LedgerCommit st
        (some (entryPost (unknownSyscallEntryStepState lctx (saveCapturedSyscallFrame st c (some frame)) ectx w coreId) c).drainedPhysicalWrites)
        (drainedInstall (entryPost (unknownSyscallEntryStepState lctx (saveCapturedSyscallFrame st c (some frame)) ectx w coreId) c))
  /-- `syscallDispatchCrossCoreEntry`, its first commit and every successor's. -/
  | syscall (ctx : LabelingContext) (e : Concurrency.CoreId) (trapped : InFlightContext)
      (frame : Option InFlightContext) (bytes : ByteArray) (n : Nat) (heap : UInt64) (st : SystemState) :
      LedgerCommit st
        (some (syscallDispatchCrossCoreBracketedStepWords ctx e trapped
          (SystemState.withKernelHeapFreeBytes
            (IpcBufferRead.syncUserWords (saveCapturedSyscallFrame st e frame) bytes n) heap)).1.2.2.2.2.2.2.2.2.2.1)
        (IpcBufferRead.clearUserWords (syscallDispatchCrossCoreBracketedStepWords ctx e trapped
          (SystemState.withKernelHeapFreeBytes
            (IpcBufferRead.syncUserWords (saveCapturedSyscallFrame st e frame) bytes n) heap)).2)
  /-- `fpAccessEntry`: no drain, no ledger handed. -/
  | fpAccess (c : Concurrency.CoreId) (frame : Option InFlightContext) (st : SystemState) :
      LedgerCommit st none
        (entryPost (CoreDispatch.dispatchVacatedCore (fpAccessStateOnCore (saveCapturedTrapFrame st c frame) c) c) c)
  /-- `releaseSwitchedFpOwnerOnCore`'s first commit: the owner's context taken out. -/
  | fpTake (c : Concurrency.CoreId) (st : SystemState) :
      LedgerCommit st none (Concurrency.fpTakeOwnerCell st c).2
  /-- `releaseSwitchedFpOwnerOnCore`'s second commit: the context written back. -/
  | fpRelease (c : Concurrency.CoreId) (live : SeLe4n.FpContext) (st : SystemState) :
      LedgerCommit st none (fpReleaseOnCore st c live)

/-- **Every state the kernel reference holds**: the one the boot installs, then
any sequence of commits. -/
inductive LedgerRun : SystemState → Prop
  /-- A boot install: every boot seam installs its boot state with the ledger
  drained (`Boot.drainBootPhysicalWrites`). -/
  | boot (ist : IntermediateState) : LedgerRun (Boot.drainBootPhysicalWrites ist).state
  /-- A commit from a held state installs another. -/
  | step {st st' : SystemState} {w : Option PhysicalWriteLedger} (h : LedgerRun st)
      (c : LedgerCommit st w st') : LedgerRun st'

/-- The entry's own reads before its step record no physical write. -/
theorem syscallEntryStart_pending (st : SystemState) (e : Concurrency.CoreId)
    (frame : Option InFlightContext) (bytes : ByteArray) (n : Nat) (heap : UInt64) :
    (SystemState.withKernelHeapFreeBytes
      (IpcBufferRead.syncUserWords (saveCapturedSyscallFrame st e frame) bytes n) heap).pendingPhysicalWrites =
      st.pendingPhysicalWrites := by
  have h : WritesStage WritesStage.anyWrite 0 st (SystemState.withKernelHeapFreeBytes
      (IpcBufferRead.syncUserWords (saveCapturedSyscallFrame st e frame) bytes n) heap) :=
    WritesStage.of_ledger_eq
      (by unfold IpcBufferRead.syncUserWords; split <;> ledger_close)
      (by unfold IpcBufferRead.syncUserWords; split <;> ledger_close)
  obtain ⟨ws, e', l, -⟩ := h
  rw [e', List.eq_nil_of_length_eq_zero (Nat.le_zero.mp l), List.append_nil]

/-- **A commit from a drained state installs a drained state.** -/
theorem LedgerCommit.drained {st st' : SystemState} {w : Option PhysicalWriteLedger}
    (h : LedgerCommit st w st') (hD : st.pendingPhysicalWrites = []) :
    st'.pendingPhysicalWrites = [] := by
  cases h with
  | timer | reschedule | interrupt | fault | unknownSyscall => rfl
  | syscall ctx e trapped frame bytes n heap =>
    rw [syscallDispatchCrossCoreBracketedStepWords_eq_impl]
    unfold syscallDispatchCrossCoreBracketedStepWordsImpl
    rw [syscallDispatchCrossCoreStepWords_eq]
    obtain ⟨-, -, -, hDr, -⟩ := syscallDispatchCrossCoreStep_drains_physicalWrites ctx e
      trapped.syscallNum trapped.x0 trapped.x1 trapped.x2 trapped.x3 trapped.x4 trapped.x5
      trapped.x6 trapped.pc trapped.pstate trapped.sp trapped.x30
      (SystemState.withKernelHeapFreeBytes
        (IpcBufferRead.syncUserWords (saveCapturedSyscallFrame st e frame) bytes n) heap)
    dsimp only
    rw [← hDr]
    unfold SystemState.pendingPhysicalWrites
    have h1 := (fun s => show (IpcBufferRead.clearUserWords s).physicalWrites = s.physicalWrites by
      unfold IpcBufferRead.clearUserWords IpcBufferRead.syncUserWords; split <;> ledger_close)
    have h2 := (fun s => show (IpcBufferRead.clearUserWords s).physicalWritesDrained = s.physicalWritesDrained by
      unfold IpcBufferRead.clearUserWords IpcBufferRead.syncUserWords; split <;> ledger_close)
    rw [h1, h2]
  | fpAccess c frame => exact (fpAccessStateOnCore_pending c frame st).trans hD
  | fpTake c =>
    have h : WritesStage WritesStage.anyWrite 0 st (Concurrency.fpTakeOwnerCell st c).2 := by
      unfold Concurrency.fpTakeOwnerCell
      repeat' split
      all_goals first
        | exact WritesStage.refl _ _ _
        | exact WritesStage.of_ledger_eq (by ledger_close) (by ledger_close)
    obtain ⟨ws, e, l, -⟩ := h
    rw [e, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp l), List.append_nil, hD]
  | fpRelease c live =>
    have h : WritesStage WritesStage.anyWrite 0 st (fpReleaseOnCore st c live) := by
      unfold fpReleaseOnCore
      split
      · exact WritesStage.of_ledger_eq (by unfold setFpOwner writeFpContextToTcb; ledger_close)
          (by unfold setFpOwner writeFpContextToTcb; ledger_close)
      · exact WritesStage.refl _ _ _
    obtain ⟨ws, e, l, -⟩ := h
    rw [e, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp l), List.append_nil, hD]

/-- **A commit from a drained state hands at most `armWriteBound` writes**:
the syscall's bound; the fault deliveries, the timer's timeout fault among
them, hand at most 119, an interrupt one, the reschedule entry none. -/
theorem LedgerCommit.handed_le {st st' : SystemState} {w : PhysicalWriteLedger}
    (h : LedgerCommit st (some w) st') (hD : st.pendingPhysicalWrites = []) :
    w.toList.length ≤ WritesStage.armWriteBound := by
  have hF : maxExtraCaps + IpcBufferRead.maxOverflowSlots ≤ WritesStage.armWriteBound := by
    decide
  cases h with
  | timer lctx coreId c frame =>
    exact Nat.le_trans (WritesStage.timerTickTimeoutBracket_ledger lctx coreId c frame hD) hF
  | reschedule coreId c frame =>
    rw [WritesStage.rescheduleBracket_ledger coreId c frame hD]; exact Nat.zero_le _
  | interrupt coreId intId c frame =>
    exact Nat.le_trans (WritesStage.interruptBracket_ledger coreId intId c frame hD) (by decide)
  | fault lctx coreId c frame ectx w' =>
    exact Nat.le_trans (WritesStage.faultEntryStepState_ledger lctx coreId c frame ectx w' hD) hF
  | unknownSyscall lctx coreId c frame ectx w' =>
    exact Nat.le_trans (WritesStage.unknownSyscallEntryStepState_ledger lctx coreId c frame ectx w' hD) hF
  | syscall ctx e trapped frame bytes n heap =>
    exact WritesStage.syscallDispatchCrossCoreBracketedStepWords_ledger ctx e trapped
      ((syscallEntryStart_pending st e frame bytes n heap).trans hD)

/-- **Every state the kernel reference holds owes no physical write**: the
boot installs a drained state and every commit from a drained state installs
one. -/
theorem LedgerRun.drained {st : SystemState} (h : LedgerRun st) : st.pendingPhysicalWrites = [] := by
  induction h with
  | boot => exact clearPhysicalWrites_pending _
  | step _ c ih => exact c.drained ih

/-- **Every commit the kernel runs hands the HAL a ledger it performs
exactly**: at most `armWriteBound` writes, inside the ledger's 1,024 entries,
so `completePhysicalWrites` performs the recorded list in order. -/
theorem LedgerRun.complete {st st' : SystemState} {w : PhysicalWriteLedger} (h : LedgerRun st)
    (c : LedgerCommit st (some w) st') :
    w.toList.length ≤ WritesStage.armWriteBound ∧
      FFI.completePhysicalWrites w = FFI.performPhysicalWrites w.toList := by
  have hL := c.handed_le h.drained
  exact ⟨hL, FFI.completePhysicalWrites_eq w (Nat.le_trans hL (by decide))⟩

/-- **The boot hands the HAL a ledger it performs exactly**: at most eight
writes. -/
theorem bootFromPlatformCheckedStartedFor_complete (cores : List Concurrency.CoreId)
    (config : Boot.PlatformConfig) (ist : IntermediateState)
    (h : Boot.bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ist.state.drainedPhysicalWrites.toList.length ≤ 8 ∧
      FFI.completePhysicalWrites ist.state.drainedPhysicalWrites =
        FFI.performPhysicalWrites ist.state.drainedPhysicalWrites.toList := by
  have hL : ist.state.drainedPhysicalWrites.toList.length ≤ 8 := by
    rw [SystemState.toList_drainedPhysicalWrites]
    exact Boot.bootFromPlatformCheckedStartedFor_pending_length_le cores config ist h
  exact ⟨hL, FFI.completePhysicalWrites_eq _ (Nat.le_trans hL (by decide))⟩

/-- A boot state owing at most eight writes hands the HAL a ledger it performs
exactly. -/
theorem drainedPhysicalWrites_complete (ist : IntermediateState)
    (h : ist.state.pendingPhysicalWrites.length ≤ 8) :
    ist.state.drainedPhysicalWrites.toList.length ≤ 8 ∧
      FFI.completePhysicalWrites ist.state.drainedPhysicalWrites =
        FFI.performPhysicalWrites ist.state.drainedPhysicalWrites.toList := by
  have hL : ist.state.drainedPhysicalWrites.toList.length ≤ 8 := by
    rw [SystemState.toList_drainedPhysicalWrites]; exact h
  exact ⟨hL, FFI.completePhysicalWrites_eq _ (Nat.le_trans hL (by decide))⟩

/-- **The QEMU `virt` boot hands the HAL at most eight writes**, performed
exactly. -/
theorem qemuVirtDeploymentBootState_complete :
    QemuVirt.qemuVirtDeploymentBootState.state.drainedPhysicalWrites.toList.length ≤ 8 ∧
      FFI.completePhysicalWrites QemuVirt.qemuVirtDeploymentBootState.state.drainedPhysicalWrites =
        FFI.performPhysicalWrites QemuVirt.qemuVirtDeploymentBootState.state.drainedPhysicalWrites.toList :=
  drainedPhysicalWrites_complete _ (Boot.bootStages_pending_length_le _ _ _ _ (Boot.idleStage_pending _ _ _ _))

/-- **The Raspberry Pi 5 boot hands the HAL at most eight writes** on every
variant, performed exactly. -/
theorem rpi5DeploymentBootStateAt_complete (v : RPi5.BCM2712Config) :
    (RPi5.rpi5DeploymentBootStateAt v).state.drainedPhysicalWrites.toList.length ≤ 8 ∧
      FFI.completePhysicalWrites (RPi5.rpi5DeploymentBootStateAt v).state.drainedPhysicalWrites =
        FFI.performPhysicalWrites (RPi5.rpi5DeploymentBootStateAt v).state.drainedPhysicalWrites.toList :=
  drainedPhysicalWrites_complete _ (Boot.bootStages_pending_length_le _ _ _ _ (Boot.idleStage_pending _ _ _ _))

end SeLe4n.Platform
