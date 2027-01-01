-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.WritesStage.IpcKept
import SeLe4n.Kernel.SchedContext.SchedControl
import SeLe4n.Kernel.Scheduler.Operations.PerCoreRunLoop
import SeLe4n.Kernel.Scheduler.CoreDispatch

/-!
# The scheduling steps keep the physical-write ledger

Each run-queue, scheduling-context and affinity step below rewrites objects
and the scheduler alone, so it keeps `physicalWrites` and
`physicalWritesDrained`.  The lemmas are `@[simp]`, so `ledger_close` reads
them when a stage built from these steps owes the ledger's equation.
-/

namespace SeLe4n.Kernel.LedgerKept

open SeLe4n.Model SeLe4n.Kernel Concurrency

open SeLe4n.Model SeLe4n.Kernel SeLe4n.Kernel.LedgerKept Concurrency

/-- `descheduleUnboundHolder` keeps `physicalWrites`. -/
@[simp] theorem descheduleUnboundHolder_physicalWrites (a0 : SystemState) (a1 : SystemState) (a2 : SeLe4n.ThreadId) (a3 : TCB) :
    (descheduleUnboundHolder a0 a1 a2 a3).physicalWrites = a1.physicalWrites := by
  first
  | (unfold descheduleUnboundHolder; ledger_pure; done)
  | (unfold descheduleUnboundHolder; (repeat' split) <;> simp_all; done)

/-- `descheduleUnboundHolder` keeps `physicalWritesDrained`. -/
@[simp] theorem descheduleUnboundHolder_physicalWritesDrained (a0 : SystemState) (a1 : SystemState) (a2 : SeLe4n.ThreadId) (a3 : TCB) :
    (descheduleUnboundHolder a0 a1 a2 a3).physicalWritesDrained = a1.physicalWritesDrained := by
  first
  | (unfold descheduleUnboundHolder; ledger_pure; done)
  | (unfold descheduleUnboundHolder; (repeat' split) <;> simp_all; done)

/-- `updateTcbAtCode` keeps `physicalWrites`. -/
@[simp] theorem updateTcbAtCode_physicalWrites (a0 : SystemState) (a1 : UInt32) (a2 : (TCB → TCB)) :
    (SystemState.updateTcbAtCode a0 a1 a2).physicalWrites = a0.physicalWrites := by
  first
  | (unfold SystemState.updateTcbAtCode; ledger_pure; done)
  | (unfold SystemState.updateTcbAtCode; (repeat' split) <;> simp_all; done)

/-- `updateTcbAtCode` keeps `physicalWritesDrained`. -/
@[simp] theorem updateTcbAtCode_physicalWritesDrained (a0 : SystemState) (a1 : UInt32) (a2 : (TCB → TCB)) :
    (SystemState.updateTcbAtCode a0 a1 a2).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold SystemState.updateTcbAtCode; ledger_pure; done)
  | (unfold SystemState.updateTcbAtCode; (repeat' split) <;> simp_all; done)

/-- `mapTcbInPlace` keeps `physicalWrites`. -/
@[simp] theorem mapTcbInPlace_physicalWrites (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : (TCB → TCB)) :
    (SystemState.mapTcbInPlace a0 a1 a2).physicalWrites = a0.physicalWrites := by
  first
  | (unfold SystemState.mapTcbInPlace; ledger_pure; done)
  | (unfold SystemState.mapTcbInPlace; (repeat' split) <;> simp_all; done)

/-- `mapTcbInPlace` keeps `physicalWritesDrained`. -/
@[simp] theorem mapTcbInPlace_physicalWritesDrained (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : (TCB → TCB)) :
    (SystemState.mapTcbInPlace a0 a1 a2).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold SystemState.mapTcbInPlace; ledger_pure; done)
  | (unfold SystemState.mapTcbInPlace; (repeat' split) <;> simp_all; done)

/-- `runSpliceLinks` keeps `physicalWrites`. -/
@[simp] theorem runSpliceLinks_physicalWrites (a0 : SystemState) (a1 : CoreId) (a2 : SeLe4n.ThreadId) (a3 : SeLe4n.Priority) (a4 : UInt32) (a5 : UInt32) :
    (SystemState.runSpliceLinks a0 a1 a2 a3 a4 a5).physicalWrites = a0.physicalWrites := by
  first
  | (unfold SystemState.runSpliceLinks; ledger_pure; done)
  | (unfold SystemState.runSpliceLinks; (repeat' split) <;> simp_all; done)

/-- `runSpliceLinks` keeps `physicalWritesDrained`. -/
@[simp] theorem runSpliceLinks_physicalWritesDrained (a0 : SystemState) (a1 : CoreId) (a2 : SeLe4n.ThreadId) (a3 : SeLe4n.Priority) (a4 : UInt32) (a5 : UInt32) :
    (SystemState.runSpliceLinks a0 a1 a2 a3 a4 a5).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold SystemState.runSpliceLinks; ledger_pure; done)
  | (unfold SystemState.runSpliceLinks; (repeat' split) <;> simp_all; done)

/-- `removeFromNotificationWaitQueue` keeps `physicalWrites`. -/
@[simp] theorem removeFromNotificationWaitQueue_physicalWrites (a0 : SystemState) (a1 : SeLe4n.ThreadId) :
    (removeFromNotificationWaitQueue a0 a1).physicalWrites = a0.physicalWrites := by
  first
  | (unfold removeFromNotificationWaitQueue; ledger_pure; done)
  | (unfold removeFromNotificationWaitQueue; (repeat' split) <;> simp_all; done)

/-- `removeFromNotificationWaitQueue` keeps `physicalWritesDrained`. -/
@[simp] theorem removeFromNotificationWaitQueue_physicalWritesDrained (a0 : SystemState) (a1 : SeLe4n.ThreadId) :
    (removeFromNotificationWaitQueue a0 a1).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold removeFromNotificationWaitQueue; ledger_pure; done)
  | (unfold removeFromNotificationWaitQueue; (repeat' split) <;> simp_all; done)

/-- `runAppendLinks` keeps `physicalWrites`. -/
@[simp] theorem runAppendLinks_physicalWrites (a0 : SystemState) (a1 : CoreId) (a2 : SeLe4n.ThreadId) (a3 : SeLe4n.Priority) :
    (SystemState.runAppendLinks a0 a1 a2 a3).physicalWrites = a0.physicalWrites := by
  first
  | (unfold SystemState.runAppendLinks; ledger_pure; done)
  | (unfold SystemState.runAppendLinks; (repeat' split) <;> simp_all; done)

/-- `runAppendLinks` keeps `physicalWritesDrained`. -/
@[simp] theorem runAppendLinks_physicalWritesDrained (a0 : SystemState) (a1 : CoreId) (a2 : SeLe4n.ThreadId) (a3 : SeLe4n.Priority) :
    (SystemState.runAppendLinks a0 a1 a2 a3).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold SystemState.runAppendLinks; ledger_pure; done)
  | (unfold SystemState.runAppendLinks; (repeat' split) <;> simp_all; done)

/-- `runPrependOnCore` keeps `physicalWrites`. -/
@[simp] theorem runPrependOnCore_physicalWrites (a0 : SystemState) (a1 : CoreId) (a2 : SeLe4n.ThreadId) (a3 : SeLe4n.Priority) :
    (SystemState.runPrependOnCore a0 a1 a2 a3).physicalWrites = a0.physicalWrites := by
  first
  | (unfold SystemState.runPrependOnCore; ledger_pure; done)
  | (unfold SystemState.runPrependOnCore; (repeat' split) <;> simp_all; done)

/-- `runPrependOnCore` keeps `physicalWritesDrained`. -/
@[simp] theorem runPrependOnCore_physicalWritesDrained (a0 : SystemState) (a1 : CoreId) (a2 : SeLe4n.ThreadId) (a3 : SeLe4n.Priority) :
    (SystemState.runPrependOnCore a0 a1 a2 a3).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold SystemState.runPrependOnCore; ledger_pure; done)
  | (unfold SystemState.runPrependOnCore; (repeat' split) <;> simp_all; done)

/-- `updateSchedContext` keeps `physicalWrites`. -/
@[simp] theorem updateSchedContext_physicalWrites (a0 : SystemState) (a1 : SeLe4n.SchedContextId) (a2 : (SchedContext → SchedContext)) :
    (SystemState.updateSchedContext a0 a1 a2).physicalWrites = a0.physicalWrites := by
  first
  | (unfold SystemState.updateSchedContext; ledger_pure; done)
  | (unfold SystemState.updateSchedContext; (repeat' split) <;> simp_all; done)

/-- `updateSchedContext` keeps `physicalWritesDrained`. -/
@[simp] theorem updateSchedContext_physicalWritesDrained (a0 : SystemState) (a1 : SeLe4n.SchedContextId) (a2 : (SchedContext → SchedContext)) :
    (SystemState.updateSchedContext a0 a1 a2).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold SystemState.updateSchedContext; ledger_pure; done)
  | (unfold SystemState.updateSchedContext; (repeat' split) <;> simp_all; done)

/-- `runEnqueueHeadAdmitted` keeps `physicalWrites`. -/
@[simp] theorem runEnqueueHeadAdmitted_physicalWrites (a0 : SystemState) (a1 : CoreId) (a2 : SeLe4n.ThreadId) (a3 : SeLe4n.Priority) :
    (SystemState.runEnqueueHeadAdmitted a0 a1 a2 a3).physicalWrites = a0.physicalWrites := by
  first
  | (unfold SystemState.runEnqueueHeadAdmitted; ledger_pure; done)
  | (unfold SystemState.runEnqueueHeadAdmitted; (repeat' split) <;> simp_all; done)

/-- `runEnqueueHeadAdmitted` keeps `physicalWritesDrained`. -/
@[simp] theorem runEnqueueHeadAdmitted_physicalWritesDrained (a0 : SystemState) (a1 : CoreId) (a2 : SeLe4n.ThreadId) (a3 : SeLe4n.Priority) :
    (SystemState.runEnqueueHeadAdmitted a0 a1 a2 a3).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold SystemState.runEnqueueHeadAdmitted; ledger_pure; done)
  | (unfold SystemState.runEnqueueHeadAdmitted; (repeat' split) <;> simp_all; done)

/-- `dispatchIdleOnCore` keeps `physicalWrites`. -/
@[simp] theorem dispatchIdleOnCore_physicalWrites (a0 : SystemState) (a1 : CoreId) :
    (dispatchIdleOnCore a0 a1).physicalWrites = a0.physicalWrites := by
  first
  | (unfold dispatchIdleOnCore; ledger_pure; done)
  | (unfold dispatchIdleOnCore; (repeat' split) <;> simp_all; done)

/-- `dispatchIdleOnCore` keeps `physicalWritesDrained`. -/
@[simp] theorem dispatchIdleOnCore_physicalWritesDrained (a0 : SystemState) (a1 : CoreId) :
    (dispatchIdleOnCore a0 a1).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold dispatchIdleOnCore; ledger_pure; done)
  | (unfold dispatchIdleOnCore; (repeat' split) <;> simp_all; done)

/-- `refillSchedContext` keeps `physicalWrites`. -/
@[simp] theorem refillSchedContext_physicalWrites (a0 : SystemState) (a1 : SeLe4n.SchedContextId) (a2 : UInt64) :
    (refillSchedContext a0 a1 a2).physicalWrites = a0.physicalWrites := by
  first
  | (unfold refillSchedContext; ledger_pure; done)
  | (unfold refillSchedContext; (repeat' split) <;> simp_all; done)

/-- `refillSchedContext` keeps `physicalWritesDrained`. -/
@[simp] theorem refillSchedContext_physicalWritesDrained (a0 : SystemState) (a1 : SeLe4n.SchedContextId) (a2 : UInt64) :
    (refillSchedContext a0 a1 a2).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold refillSchedContext; ledger_pure; done)
  | (unfold refillSchedContext; (repeat' split) <;> simp_all; done)

/-- `restoreToReadyStaging` keeps `physicalWrites`. -/
@[simp] theorem restoreToReadyStaging_physicalWrites (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : Bool) :
    (Lifecycle.Suspend.restoreToReadyStaging a0 a1 a2).physicalWrites = a0.physicalWrites := by
  first
  | (unfold Lifecycle.Suspend.restoreToReadyStaging; ledger_pure; done)
  | (unfold Lifecycle.Suspend.restoreToReadyStaging; (repeat' split) <;> simp_all; done)

/-- `restoreToReadyStaging` keeps `physicalWritesDrained`. -/
@[simp] theorem restoreToReadyStaging_physicalWritesDrained (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : Bool) :
    (Lifecycle.Suspend.restoreToReadyStaging a0 a1 a2).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold Lifecycle.Suspend.restoreToReadyStaging; ledger_pure; done)
  | (unfold Lifecycle.Suspend.restoreToReadyStaging; (repeat' split) <;> simp_all; done)

/-- `consumeCallerReplyLink` keeps `physicalWrites`. -/
@[simp] theorem consumeCallerReplyLink_physicalWrites (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : SeLe4n.ReplyId) :
    (SystemState.consumeCallerReplyLink a0 a1 a2).physicalWrites = a0.physicalWrites := by
  exact SeLe4n.Kernel.LedgerKept.consumeCallerReply_physicalWrites (SystemState.consumeCallerReply_eq_link a0 a1 a2)

/-- `consumeCallerReplyLink` keeps `physicalWritesDrained`. -/
@[simp] theorem consumeCallerReplyLink_physicalWritesDrained (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : SeLe4n.ReplyId) :
    (SystemState.consumeCallerReplyLink a0 a1 a2).physicalWritesDrained = a0.physicalWritesDrained := by
  exact SeLe4n.Kernel.LedgerKept.consumeCallerReply_physicalWritesDrained (SystemState.consumeCallerReply_eq_link a0 a1 a2)

/-- `returnDonationToCancelledCaller` keeps `physicalWrites`. -/
@[simp] theorem returnDonationToCancelledCaller_physicalWrites (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : TCB) :
    (Lifecycle.Suspend.returnDonationToCancelledCaller a0 a1 a2).physicalWrites = a0.physicalWrites := by
  first
  | (unfold Lifecycle.Suspend.returnDonationToCancelledCaller; ledger_pure; done)
  | (unfold Lifecycle.Suspend.returnDonationToCancelledCaller; (repeat' split) <;> simp_all; done)

/-- `returnDonationToCancelledCaller` keeps `physicalWritesDrained`. -/
@[simp] theorem returnDonationToCancelledCaller_physicalWritesDrained (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : TCB) :
    (Lifecycle.Suspend.returnDonationToCancelledCaller a0 a1 a2).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold Lifecycle.Suspend.returnDonationToCancelledCaller; ledger_pure; done)
  | (unfold Lifecycle.Suspend.returnDonationToCancelledCaller; (repeat' split) <;> simp_all; done)

/-- `cutThreadReplyFrameOut` keeps `physicalWrites`. -/
@[simp] theorem cutThreadReplyFrameOut_physicalWrites (a0 : SystemState) (a1 : TCB) :
    (cutThreadReplyFrameOut a0 a1).physicalWrites = a0.physicalWrites := by
  first
  | (unfold cutThreadReplyFrameOut; ledger_pure; done)
  | (unfold cutThreadReplyFrameOut; (repeat' split) <;> simp_all; done)

/-- `cutThreadReplyFrameOut` keeps `physicalWritesDrained`. -/
@[simp] theorem cutThreadReplyFrameOut_physicalWritesDrained (a0 : SystemState) (a1 : TCB) :
    (cutThreadReplyFrameOut a0 a1).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold cutThreadReplyFrameOut; ledger_pure; done)
  | (unfold cutThreadReplyFrameOut; (repeat' split) <;> simp_all; done)

/-- `restoreToReadyCancelled` keeps `physicalWrites`. -/
@[simp] theorem restoreToReadyCancelled_physicalWrites (a0 : SystemState) (a1 : SeLe4n.ThreadId) :
    (Lifecycle.Suspend.restoreToReadyCancelled a0 a1).physicalWrites = a0.physicalWrites := by
  first
  | (unfold Lifecycle.Suspend.restoreToReadyCancelled; ledger_pure; done)
  | (unfold Lifecycle.Suspend.restoreToReadyCancelled; (repeat' split) <;> simp_all; done)

/-- `restoreToReadyCancelled` keeps `physicalWritesDrained`. -/
@[simp] theorem restoreToReadyCancelled_physicalWritesDrained (a0 : SystemState) (a1 : SeLe4n.ThreadId) :
    (Lifecycle.Suspend.restoreToReadyCancelled a0 a1).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold Lifecycle.Suspend.restoreToReadyCancelled; ledger_pure; done)
  | (unfold Lifecycle.Suspend.restoreToReadyCancelled; (repeat' split) <;> simp_all; done)

/-- `consumeReplyLink` keeps `physicalWrites`. -/
@[simp] theorem consumeReplyLink_physicalWrites (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : TCB) :
    (Lifecycle.Suspend.consumeReplyLink a0 a1 a2).physicalWrites = a0.physicalWrites := by
  first
  | (unfold Lifecycle.Suspend.consumeReplyLink; ledger_pure; done)
  | (unfold Lifecycle.Suspend.consumeReplyLink; (repeat' split) <;> simp_all; done)

/-- `consumeReplyLink` keeps `physicalWritesDrained`. -/
@[simp] theorem consumeReplyLink_physicalWritesDrained (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : TCB) :
    (Lifecycle.Suspend.consumeReplyLink a0 a1 a2).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold Lifecycle.Suspend.consumeReplyLink; ledger_pure; done)
  | (unfold Lifecycle.Suspend.consumeReplyLink; (repeat' split) <;> simp_all; done)

/-- `removeFromBlockingEndpoint` keeps `physicalWrites`. -/
@[simp] theorem removeFromBlockingEndpoint_physicalWrites (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : SeLe4n.ObjId) :
    (removeFromBlockingEndpoint a0 a1 a2).physicalWrites = a0.physicalWrites := by
  first
  | (unfold removeFromBlockingEndpoint; ledger_pure; done)
  | (unfold removeFromBlockingEndpoint; (repeat' split) <;> simp_all; done)

/-- `removeFromBlockingEndpoint` keeps `physicalWritesDrained`. -/
@[simp] theorem removeFromBlockingEndpoint_physicalWritesDrained (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : SeLe4n.ObjId) :
    (removeFromBlockingEndpoint a0 a1 a2).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold removeFromBlockingEndpoint; ledger_pure; done)
  | (unfold removeFromBlockingEndpoint; (repeat' split) <;> simp_all; done)

/-- `cancelIpcBlocking` keeps `physicalWrites`. -/
@[simp] theorem cancelIpcBlocking_physicalWrites (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : TCB) :
    (Lifecycle.Suspend.cancelIpcBlocking a0 a1 a2).physicalWrites = a0.physicalWrites := by
  first
  | (unfold Lifecycle.Suspend.cancelIpcBlocking; ledger_pure; done)
  | (unfold Lifecycle.Suspend.cancelIpcBlocking; (repeat' split) <;> simp_all; done)

/-- `cancelIpcBlocking` keeps `physicalWritesDrained`. -/
@[simp] theorem cancelIpcBlocking_physicalWritesDrained (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : TCB) :
    (Lifecycle.Suspend.cancelIpcBlocking a0 a1 a2).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold Lifecycle.Suspend.cancelIpcBlocking; ledger_pure; done)
  | (unfold Lifecycle.Suspend.cancelIpcBlocking; (repeat' split) <;> simp_all; done)

/-- `cutHeadFrameKeepingContext` keeps `physicalWrites`. -/
@[simp] theorem cutHeadFrameKeepingContext_physicalWrites (a0 : SystemState) (a1 : SeLe4n.ReplyId) :
    (Lifecycle.Suspend.cutHeadFrameKeepingContext a0 a1).physicalWrites = a0.physicalWrites := by
  first
  | (unfold Lifecycle.Suspend.cutHeadFrameKeepingContext; ledger_pure; done)
  | (unfold Lifecycle.Suspend.cutHeadFrameKeepingContext; (repeat' split) <;> simp_all; done)

/-- `cutHeadFrameKeepingContext` keeps `physicalWritesDrained`. -/
@[simp] theorem cutHeadFrameKeepingContext_physicalWritesDrained (a0 : SystemState) (a1 : SeLe4n.ReplyId) :
    (Lifecycle.Suspend.cutHeadFrameKeepingContext a0 a1).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold Lifecycle.Suspend.cutHeadFrameKeepingContext; ledger_pure; done)
  | (unfold Lifecycle.Suspend.cutHeadFrameKeepingContext; (repeat' split) <;> simp_all; done)

/-- `runEnqueueHeadOnCore` keeps `physicalWrites`. -/
@[simp] theorem runEnqueueHeadOnCore_physicalWrites (a0 : SystemState) (a1 : CoreId) (a2 : SeLe4n.ThreadId) (a3 : SeLe4n.Priority) :
    (SystemState.runEnqueueHeadOnCore a0 a1 a2 a3).physicalWrites = a0.physicalWrites := by
  first
  | (unfold SystemState.runEnqueueHeadOnCore; ledger_pure; done)
  | (unfold SystemState.runEnqueueHeadOnCore; (repeat' split) <;> simp_all; done)

/-- `runEnqueueHeadOnCore` keeps `physicalWritesDrained`. -/
@[simp] theorem runEnqueueHeadOnCore_physicalWritesDrained (a0 : SystemState) (a1 : CoreId) (a2 : SeLe4n.ThreadId) (a3 : SeLe4n.Priority) :
    (SystemState.runEnqueueHeadOnCore a0 a1 a2 a3).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold SystemState.runEnqueueHeadOnCore; ledger_pure; done)
  | (unfold SystemState.runEnqueueHeadOnCore; (repeat' split) <;> simp_all; done)

/-- `configureResumeBound` keeps `physicalWrites`. -/
@[simp] theorem configureResumeBound_physicalWrites (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : SchedContext) :
    (SchedContextOps.configureResumeBound a0 a1 a2).physicalWrites = a0.physicalWrites := by
  first
  | (unfold SchedContextOps.configureResumeBound; ledger_pure; done)
  | (unfold SchedContextOps.configureResumeBound; (repeat' split) <;> simp_all; done)

/-- `configureResumeBound` keeps `physicalWritesDrained`. -/
@[simp] theorem configureResumeBound_physicalWritesDrained (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : SchedContext) :
    (SchedContextOps.configureResumeBound a0 a1 a2).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold SchedContextOps.configureResumeBound; ledger_pure; done)
  | (unfold SchedContextOps.configureResumeBound; (repeat' split) <;> simp_all; done)

/-- `idleFallbackOnCore` keeps `physicalWrites`. -/
@[simp] theorem idleFallbackOnCore_physicalWrites (a0 : SystemState) (a1 : CoreId) :
    (idleFallbackOnCore a0 a1).physicalWrites = a0.physicalWrites := by
  first
  | (unfold idleFallbackOnCore; ledger_pure; done)
  | (unfold idleFallbackOnCore; (repeat' split) <;> simp_all; done)

/-- `idleFallbackOnCore` keeps `physicalWritesDrained`. -/
@[simp] theorem idleFallbackOnCore_physicalWritesDrained (a0 : SystemState) (a1 : CoreId) :
    (idleFallbackOnCore a0 a1).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold idleFallbackOnCore; ledger_pure; done)
  | (unfold idleFallbackOnCore; (repeat' split) <;> simp_all; done)

/-- `markRefillKeyChange` keeps `physicalWrites`. -/
@[simp] theorem markRefillKeyChange_physicalWrites (a0 : SystemState) (a1 : SystemState) (a2 : SeLe4n.SchedContextId) :
    (markRefillKeyChange a0 a1 a2).physicalWrites = a1.physicalWrites := by
  first
  | (unfold markRefillKeyChange; ledger_pure; done)
  | (unfold markRefillKeyChange; (repeat' split) <;> simp_all; done)

/-- `markRefillKeyChange` keeps `physicalWritesDrained`. -/
@[simp] theorem markRefillKeyChange_physicalWritesDrained (a0 : SystemState) (a1 : SystemState) (a2 : SeLe4n.SchedContextId) :
    (markRefillKeyChange a0 a1 a2).physicalWritesDrained = a1.physicalWritesDrained := by
  first
  | (unfold markRefillKeyChange; ledger_pure; done)
  | (unfold markRefillKeyChange; (repeat' split) <;> simp_all; done)

/-- `refillWakeOnCore` keeps `physicalWrites`. -/
@[simp] theorem refillWakeOnCore_physicalWrites (a0 : SystemState) (a1 : CoreId) (a2 : SeLe4n.SchedContextId) (a3 : UInt64) :
    (refillWakeOnCore a0 a1 a2 a3).physicalWrites = a0.physicalWrites := by
  first
  | (unfold refillWakeOnCore; ledger_pure; done)
  | (unfold refillWakeOnCore; (repeat' split) <;> simp_all; done)

/-- `refillWakeOnCore` keeps `physicalWritesDrained`. -/
@[simp] theorem refillWakeOnCore_physicalWritesDrained (a0 : SystemState) (a1 : CoreId) (a2 : SeLe4n.SchedContextId) (a3 : UInt64) :
    (refillWakeOnCore a0 a1 a2 a3).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold refillWakeOnCore; ledger_pure; done)
  | (unfold refillWakeOnCore; (repeat' split) <;> simp_all; done)

/-- `schedContextUnbindQueueStage` keeps `physicalWrites`. -/
@[simp] theorem schedContextUnbindQueueStage_physicalWrites (a0 : SystemState) (a1 : CoreId) (a2 : SeLe4n.ThreadId) (a3 : SeLe4n.Priority) (a4 : Bool) :
    (SchedContextOps.schedContextUnbindQueueStage a0 a1 a2 a3 a4).physicalWrites = a0.physicalWrites := by
  first
  | (unfold SchedContextOps.schedContextUnbindQueueStage; ledger_pure; done)
  | (unfold SchedContextOps.schedContextUnbindQueueStage; (repeat' split) <;> simp_all; done)

/-- `schedContextUnbindQueueStage` keeps `physicalWritesDrained`. -/
@[simp] theorem schedContextUnbindQueueStage_physicalWritesDrained (a0 : SystemState) (a1 : CoreId) (a2 : SeLe4n.ThreadId) (a3 : SeLe4n.Priority) (a4 : Bool) :
    (SchedContextOps.schedContextUnbindQueueStage a0 a1 a2 a3 a4).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold SchedContextOps.schedContextUnbindQueueStage; ledger_pure; done)
  | (unfold SchedContextOps.schedContextUnbindQueueStage; (repeat' split) <;> simp_all; done)

/-- `vacateForAffinityChange` keeps `physicalWrites`. -/
@[simp] theorem vacateForAffinityChange_physicalWrites (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : CoreId) (a3 : CoreId) :
    (vacateForAffinityChange a0 a1 a2 a3).physicalWrites = a0.physicalWrites := by
  first
  | (unfold vacateForAffinityChange; ledger_pure; done)
  | (unfold vacateForAffinityChange; (repeat' split) <;> simp_all; done)

/-- `vacateForAffinityChange` keeps `physicalWritesDrained`. -/
@[simp] theorem vacateForAffinityChange_physicalWritesDrained (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : CoreId) (a3 : CoreId) :
    (vacateForAffinityChange a0 a1 a2 a3).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold vacateForAffinityChange; ledger_pure; done)
  | (unfold vacateForAffinityChange; (repeat' split) <;> simp_all; done)

/-- `migrateRunQueueOnAffinityChange` keeps `physicalWrites`. -/
@[simp] theorem migrateRunQueueOnAffinityChange_physicalWrites (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : CoreId) (a3 : CoreId) :
    (migrateRunQueueOnAffinityChange a0 a1 a2 a3).physicalWrites = a0.physicalWrites := by
  first
  | (unfold migrateRunQueueOnAffinityChange; ledger_pure; done)
  | (unfold migrateRunQueueOnAffinityChange; (repeat' split) <;> simp_all; done)

/-- `migrateRunQueueOnAffinityChange` keeps `physicalWritesDrained`. -/
@[simp] theorem migrateRunQueueOnAffinityChange_physicalWritesDrained (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : CoreId) (a3 : CoreId) :
    (migrateRunQueueOnAffinityChange a0 a1 a2 a3).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold migrateRunQueueOnAffinityChange; ledger_pure; done)
  | (unfold migrateRunQueueOnAffinityChange; (repeat' split) <;> simp_all; done)

/-- `requeueVacatedOnNewHome` keeps `physicalWrites`. -/
@[simp] theorem requeueVacatedOnNewHome_physicalWrites (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : CoreId) (a3 : Bool) :
    (requeueVacatedOnNewHome a0 a1 a2 a3).physicalWrites = a0.physicalWrites := by
  first
  | (unfold requeueVacatedOnNewHome; ledger_pure; done)
  | (unfold requeueVacatedOnNewHome; (repeat' split) <;> simp_all; done)

/-- `requeueVacatedOnNewHome` keeps `physicalWritesDrained`. -/
@[simp] theorem requeueVacatedOnNewHome_physicalWritesDrained (a0 : SystemState) (a1 : SeLe4n.ThreadId) (a2 : CoreId) (a3 : Bool) :
    (requeueVacatedOnNewHome a0 a1 a2 a3).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold requeueVacatedOnNewHome; ledger_pure; done)
  | (unfold requeueVacatedOnNewHome; (repeat' split) <;> simp_all; done)

/-- `cancelIpcBlockingMigrated` keeps `physicalWrites`. -/
@[simp] theorem cancelIpcBlockingMigrated_physicalWrites (a0 : SeLe4n.ThreadId) (a1 : TCB) (a2 : SystemState) :
    (cancelIpcBlockingMigrated a0 a1 a2).physicalWrites = a2.physicalWrites := by
  first
  | (unfold cancelIpcBlockingMigrated; ledger_pure; done)
  | (unfold cancelIpcBlockingMigrated; (repeat' split) <;> simp_all; done)

/-- `cancelIpcBlockingMigrated` keeps `physicalWritesDrained`. -/
@[simp] theorem cancelIpcBlockingMigrated_physicalWritesDrained (a0 : SeLe4n.ThreadId) (a1 : TCB) (a2 : SystemState) :
    (cancelIpcBlockingMigrated a0 a1 a2).physicalWritesDrained = a2.physicalWritesDrained := by
  first
  | (unfold cancelIpcBlockingMigrated; ledger_pure; done)
  | (unfold cancelIpcBlockingMigrated; (repeat' split) <;> simp_all; done)

/-- `cancelIpcBlockingReclaimed` keeps `physicalWrites`. -/
@[simp] theorem cancelIpcBlockingReclaimed_physicalWrites (a0 : SeLe4n.ThreadId) (a1 : TCB) (a2 : SystemState) :
    (cancelIpcBlockingReclaimed a0 a1 a2).physicalWrites = a2.physicalWrites := by
  first
  | (unfold cancelIpcBlockingReclaimed; ledger_pure; done)
  | (unfold cancelIpcBlockingReclaimed; (repeat' split) <;> simp_all; done)

/-- `cancelIpcBlockingReclaimed` keeps `physicalWritesDrained`. -/
@[simp] theorem cancelIpcBlockingReclaimed_physicalWritesDrained (a0 : SeLe4n.ThreadId) (a1 : TCB) (a2 : SystemState) :
    (cancelIpcBlockingReclaimed a0 a1 a2).physicalWritesDrained = a2.physicalWritesDrained := by
  first
  | (unfold cancelIpcBlockingReclaimed; ledger_pure; done)
  | (unfold cancelIpcBlockingReclaimed; (repeat' split) <;> simp_all; done)

/-- `tickClockedState` keeps `physicalWrites`. -/
@[simp] theorem tickClockedState_physicalWrites (a0 : SystemState) (a1 : CoreId) :
    (tickClockedState a0 a1).physicalWrites = a0.physicalWrites := by
  first
  | (unfold tickClockedState; ledger_pure; done)
  | (unfold tickClockedState; (repeat' split) <;> simp_all; done)

/-- `tickClockedState` keeps `physicalWritesDrained`. -/
@[simp] theorem tickClockedState_physicalWritesDrained (a0 : SystemState) (a1 : CoreId) :
    (tickClockedState a0 a1).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold tickClockedState; ledger_pure; done)
  | (unfold tickClockedState; (repeat' split) <;> simp_all; done)

/-- `pokeReleasedResident` keeps `physicalWrites`. -/
@[simp] theorem pokeReleasedResident_physicalWrites (a0 : SystemState) (a1 : CoreId) (a2 : UInt32) (a3 : UInt32) :
    (CoreDispatch.pokeReleasedResident a0 a1 a2 a3).physicalWrites = a0.physicalWrites := by
  first
  | (unfold CoreDispatch.pokeReleasedResident; ledger_pure; done)
  | (unfold CoreDispatch.pokeReleasedResident; (repeat' split) <;> simp_all; done)

/-- `pokeReleasedResident` keeps `physicalWritesDrained`. -/
@[simp] theorem pokeReleasedResident_physicalWritesDrained (a0 : SystemState) (a1 : CoreId) (a2 : UInt32) (a3 : UInt32) :
    (CoreDispatch.pokeReleasedResident a0 a1 a2 a3).physicalWritesDrained = a0.physicalWritesDrained := by
  first
  | (unfold CoreDispatch.pokeReleasedResident; ledger_pure; done)
  | (unfold CoreDispatch.pokeReleasedResident; (repeat' split) <;> simp_all; done)

end SeLe4n.Kernel.LedgerKept
