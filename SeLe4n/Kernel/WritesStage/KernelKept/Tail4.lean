-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.KernelKept.Tail3

/-! # Ledger-keeping steps around the kernel entries

The trap-frame saves, the return staging, the scheduling point, the residency
settlement and activation every entry ends with, and the timer and reschedule
steps. -/

namespace SeLe4n.Kernel.LedgerKept
open SeLe4n.Model SeLe4n.Kernel SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency (CoreId)
-- @@ SeLe4n.Kernel.requeueOutgoingOnCore
set_option maxHeartbeats 600000 in
@[simp] theorem requeueOutgoingOnCore_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.requeueOutgoingOnCore st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.requeueOutgoingOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem requeueOutgoingOnCore_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.requeueOutgoingOnCore st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.requeueOutgoingOnCore; ledger_pure

-- @@ SeLe4n.Kernel.loadDomainEntryOnCore
set_option maxHeartbeats 600000 in
@[simp] theorem loadDomainEntryOnCore_physicalWrites (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Kernel.loadDomainEntryOnCore st a1 a2 a3).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.loadDomainEntryOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem loadDomainEntryOnCore_physicalWritesDrained (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Kernel.loadDomainEntryOnCore st a1 a2 a3).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.loadDomainEntryOnCore; ledger_pure

-- @@ SeLe4n.Kernel.switchDomainOnCoreState
set_option maxHeartbeats 600000 in
@[simp] theorem switchDomainOnCoreState_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.switchDomainOnCoreState st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.switchDomainOnCoreState; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem switchDomainOnCoreState_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.switchDomainOnCoreState st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.switchDomainOnCoreState; ledger_pure

-- @@ SeLe4n.Kernel.decrementDomainTimeOnCore
set_option maxHeartbeats 600000 in
@[simp] theorem decrementDomainTimeOnCore_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.decrementDomainTimeOnCore st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.decrementDomainTimeOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem decrementDomainTimeOnCore_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.decrementDomainTimeOnCore st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.decrementDomainTimeOnCore; ledger_pure

-- @@ SeLe4n.Kernel.completeYieldTo
set_option maxHeartbeats 600000 in
@[simp] theorem completeYieldTo_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.completeYieldTo st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.completeYieldTo; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem completeYieldTo_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.completeYieldTo st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.completeYieldTo; ledger_pure

-- @@ SeLe4n.Kernel.completeCurrentYield
set_option maxHeartbeats 600000 in
@[simp] theorem completeCurrentYield_physicalWrites (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Kernel.completeCurrentYield st a1 a2 a3).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.completeCurrentYield; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem completeCurrentYield_physicalWritesDrained (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Kernel.completeCurrentYield st a1 a2 a3).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.completeCurrentYield; ledger_pure

-- @@ SeLe4n.Kernel.activateThreadOnCore
set_option maxHeartbeats 600000 in
@[simp] theorem activateThreadOnCore_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.activateThreadOnCore st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.activateThreadOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem activateThreadOnCore_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.activateThreadOnCore st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.activateThreadOnCore; ledger_pure

-- @@ SeLe4n.Kernel.CoreDispatch.dispatchVacatedCore
set_option maxHeartbeats 600000 in
@[simp] theorem dispatchVacatedCore_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.CoreDispatch.dispatchVacatedCore st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.CoreDispatch.dispatchVacatedCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem dispatchVacatedCore_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.CoreDispatch.dispatchVacatedCore st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.CoreDispatch.dispatchVacatedCore; ledger_pure

-- @@ SeLe4n.Kernel.switchToThreadOnCore
set_option maxHeartbeats 600000 in
theorem switchToThreadOnCore_physicalWrites {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.switchToThreadOnCore st a1 a2 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.switchToThreadOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (switchToThreadOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem switchToThreadOnCore_physicalWritesDrained {st st' : SystemState} {a1 a2}
    (h : SeLe4n.Kernel.switchToThreadOnCore st a1 a2 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.switchToThreadOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (switchToThreadOnCore_physicalWritesDrained (by assumption)) ?_)

-- SKIP SeLe4n.Kernel.restoreIncomingContextOnCore ['st c tid', '0', 'pure']

-- @@ SeLe4n.Kernel.CoreDispatch.deferResidentElsewhere
set_option maxHeartbeats 600000 in
@[simp] theorem deferResidentElsewhere_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.CoreDispatch.deferResidentElsewhere st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.CoreDispatch.deferResidentElsewhere; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem deferResidentElsewhere_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.CoreDispatch.deferResidentElsewhere st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.CoreDispatch.deferResidentElsewhere; ledger_pure

-- @@ SeLe4n.Kernel.CoreDispatch.settleResidencyOnCore
set_option maxHeartbeats 600000 in
@[simp] theorem settleResidencyOnCore_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.CoreDispatch.settleResidencyOnCore st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.CoreDispatch.settleResidencyOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem settleResidencyOnCore_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.CoreDispatch.settleResidencyOnCore st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.CoreDispatch.settleResidencyOnCore; ledger_pure

-- @@ SeLe4n.Kernel.CoreDispatch.scheduleLocalSuccessorFrom
set_option maxHeartbeats 600000 in
@[simp] theorem scheduleLocalSuccessorFrom_physicalWrites (st : SystemState) (a0 a2) :
    (SeLe4n.Kernel.CoreDispatch.scheduleLocalSuccessorFrom a0 st a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.CoreDispatch.scheduleLocalSuccessorFrom; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem scheduleLocalSuccessorFrom_physicalWritesDrained (st : SystemState) (a0 a2) :
    (SeLe4n.Kernel.CoreDispatch.scheduleLocalSuccessorFrom a0 st a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.CoreDispatch.scheduleLocalSuccessorFrom; ledger_pure

-- @@ SeLe4n.Kernel.dropReturnedContextCaller
set_option maxHeartbeats 600000 in
@[simp] theorem dropReturnedContextCaller_physicalWrites (st : SystemState) (a0 a1 a3) :
    (SeLe4n.Kernel.dropReturnedContextCaller a0 a1 st a3).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.dropReturnedContextCaller; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem dropReturnedContextCaller_physicalWritesDrained (st : SystemState) (a0 a1 a3) :
    (SeLe4n.Kernel.dropReturnedContextCaller a0 a1 st a3).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.dropReturnedContextCaller; ledger_pure

-- @@ SeLe4n.Kernel.Architecture.rewindCurrentCallerToSvc
set_option maxHeartbeats 600000 in
@[simp] theorem rewindCurrentCallerToSvc_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Architecture.rewindCurrentCallerToSvc st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Architecture.rewindCurrentCallerToSvc; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem rewindCurrentCallerToSvc_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Architecture.rewindCurrentCallerToSvc st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Architecture.rewindCurrentCallerToSvc; ledger_pure

-- @@ SeLe4n.Kernel.Architecture.rewindCallerToSvc
set_option maxHeartbeats 600000 in
@[simp] theorem rewindCallerToSvc_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.Architecture.rewindCallerToSvc st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Architecture.rewindCallerToSvc; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem rewindCallerToSvc_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.Architecture.rewindCallerToSvc st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Architecture.rewindCallerToSvc; ledger_pure

-- @@ SeLe4n.Kernel.Architecture.stageCallerReturnFor
set_option maxHeartbeats 600000 in
@[simp] theorem stageCallerReturnFor_physicalWrites (st : SystemState) (a0 a2 a3) :
    (SeLe4n.Kernel.Architecture.stageCallerReturnFor a0 st a2 a3).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Architecture.stageCallerReturnFor; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem stageCallerReturnFor_physicalWritesDrained (st : SystemState) (a0 a2 a3) :
    (SeLe4n.Kernel.Architecture.stageCallerReturnFor a0 st a2 a3).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Architecture.stageCallerReturnFor; ledger_pure

-- @@ SeLe4n.Kernel.activateThreadAt
set_option maxHeartbeats 600000 in
@[simp] theorem activateThreadAt_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.activateThreadAt st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.activateThreadAt; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem activateThreadAt_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.activateThreadAt st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.activateThreadAt; ledger_pure

-- @@ SeLe4n.Kernel.CoreDispatch.settleResidencyAt
set_option maxHeartbeats 600000 in
@[simp] theorem settleResidencyAt_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.CoreDispatch.settleResidencyAt st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.CoreDispatch.settleResidencyAt; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem settleResidencyAt_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.CoreDispatch.settleResidencyAt st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.CoreDispatch.settleResidencyAt; ledger_pure

-- SKIP SeLe4n.Kernel.tickClockedState ['st c', '0', 'pure']

-- SKIP SeLe4n.Kernel.timerTickOnCore ['st c', '0', 'pure']

-- @@ SeLe4n.Kernel.scheduleDomainOnCoreState
set_option maxHeartbeats 600000 in
@[simp] theorem scheduleDomainOnCoreState_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.scheduleDomainOnCoreState st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.scheduleDomainOnCoreState
  split
  · rfl
  split
  · simp only [scheduleEffectiveOnCoreState_physicalWrites, switchDomainOnCoreState_physicalWrites]
  · simp only [decrementDomainTimeOnCore_physicalWrites]

set_option maxHeartbeats 600000 in
@[simp] theorem scheduleDomainOnCoreState_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.scheduleDomainOnCoreState st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.scheduleDomainOnCoreState
  split
  · rfl
  split
  · simp only [scheduleEffectiveOnCoreState_physicalWritesDrained, switchDomainOnCoreState_physicalWritesDrained]
  · simp only [decrementDomainTimeOnCore_physicalWritesDrained]

-- @@ SeLe4n.Kernel.perCoreTimerTickStep
set_option maxHeartbeats 600000 in
@[simp] theorem perCoreTimerTickStep_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.perCoreTimerTickStep st a1).1.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.perCoreTimerTickStep
  split
  · simp only [scheduleDomainOnCoreState_physicalWrites, timerTickOnCore_physicalWrites, tickClockedState_physicalWrites]
  · rfl

set_option maxHeartbeats 600000 in
@[simp] theorem perCoreTimerTickStep_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.perCoreTimerTickStep st a1).1.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.perCoreTimerTickStep
  split
  · simp only [scheduleDomainOnCoreState_physicalWritesDrained, timerTickOnCore_physicalWritesDrained, tickClockedState_physicalWritesDrained]
  · rfl

-- @@ SeLe4n.Kernel.perCoreRescheduleStep
set_option maxHeartbeats 600000 in
@[simp] theorem perCoreRescheduleStep_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.perCoreRescheduleStep st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.perCoreRescheduleStep; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem perCoreRescheduleStep_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.perCoreRescheduleStep st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.perCoreRescheduleStep; ledger_pure

-- @@ SeLe4n.Kernel.Architecture.saveVacatedFrameOnCore
set_option maxHeartbeats 600000 in
@[simp] theorem saveVacatedFrameOnCore_physicalWrites (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Kernel.Architecture.saveVacatedFrameOnCore st a1 a2 a3).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Architecture.saveVacatedFrameOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem saveVacatedFrameOnCore_physicalWritesDrained (st : SystemState) (a1 a2 a3) :
    (SeLe4n.Kernel.Architecture.saveVacatedFrameOnCore st a1 a2 a3).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Architecture.saveVacatedFrameOnCore; ledger_pure

-- @@ SeLe4n.Kernel.Architecture.saveTrapFrameOnCore
set_option maxHeartbeats 600000 in
@[simp] theorem saveTrapFrameOnCore_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Architecture.saveTrapFrameOnCore st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Architecture.saveTrapFrameOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem saveTrapFrameOnCore_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Architecture.saveTrapFrameOnCore st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Architecture.saveTrapFrameOnCore; ledger_pure

-- @@ SeLe4n.Kernel.Architecture.saveCapturedTrapFrame
set_option maxHeartbeats 600000 in
@[simp] theorem saveCapturedTrapFrame_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Architecture.saveCapturedTrapFrame st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Architecture.saveCapturedTrapFrame; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem saveCapturedTrapFrame_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Architecture.saveCapturedTrapFrame st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Architecture.saveCapturedTrapFrame; ledger_pure

-- @@ SeLe4n.Kernel.Concurrency.saveCapturedTrapFrameAt
set_option maxHeartbeats 600000 in
@[simp] theorem saveCapturedTrapFrameAt_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Concurrency.saveCapturedTrapFrameAt st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Concurrency.saveCapturedTrapFrameAt; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem saveCapturedTrapFrameAt_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Concurrency.saveCapturedTrapFrameAt st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Concurrency.saveCapturedTrapFrameAt; ledger_pure

-- @@ SeLe4n.Kernel.Architecture.saveCapturedSyscallFrame
set_option maxHeartbeats 600000 in
@[simp] theorem saveCapturedSyscallFrame_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Architecture.saveCapturedSyscallFrame st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Architecture.saveCapturedSyscallFrame; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem saveCapturedSyscallFrame_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Architecture.saveCapturedSyscallFrame st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Architecture.saveCapturedSyscallFrame; ledger_pure

-- @@ SeLe4n.Kernel.Concurrency.saveCapturedSyscallFrameAt
set_option maxHeartbeats 600000 in
@[simp] theorem saveCapturedSyscallFrameAt_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Concurrency.saveCapturedSyscallFrameAt st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Concurrency.saveCapturedSyscallFrameAt; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem saveCapturedSyscallFrameAt_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Concurrency.saveCapturedSyscallFrameAt st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Concurrency.saveCapturedSyscallFrameAt; ledger_pure

end SeLe4n.Kernel.LedgerKept
