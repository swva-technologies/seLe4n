/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import Lean.Data.Name
import SeLe4n

/-!
# The bound of every loop a kernel entry reaches

The rows `SeLe4n.Testing.LoopBoundCensus` compares with the loops it finds in
the compiled IR.  A loop is named as `LoopAnalysis.loopsFrom` prints it: the
compiled declaration that calls itself, or a cycle's members.  A new loop is
added under the bound that holds for it, with the reason in the group's comment
where it is a new one.
-/

namespace SeLe4n.Testing.LoopBounds

/-- What bounds a loop's turns in one kernel entry. -/
inductive Bound where
  /-- The kernel constant named: at most that many turns, or that many times a
  constant the kernel also fixes. -/
  | turns (constant : Lean.Name)
  /-- A count the boot fixes and no kernel entry changes. -/
  | boot
  /-- The endless loop of a core parked by a fatal halt. -/
  | halted
  /-- A queue seL4 walks in the same place, with no preemption point either. -/
  | asSeL4
  /-- A length a user program sets and seL4 does not walk: registered debt
  (`docs/REGISTERED_DEBT.md`, the loops whose length a user program sets), and
  every row here is to be fixed, never added to. -/
  | owed
  deriving BEq

open SeLe4n.Kernel in
/-- Every loop the kernel entries reach, under its bound. -/
def bounds : List (Bound × List String) := [
  -- one turn a core
  (.turns ``Concurrency.numCores, [
    "List.filterTR.loop._at_.SeLe4n.Kernel.Architecture.shootdownPostedTargetsFrom.spec_0",
    "List.foldl._at_.SeLe4n.Kernel.Architecture.beginShootdownRoundForOnce.spec_0",
    "List.foldl._at_.SeLe4n.Kernel.Architecture.icBroadcastViews.spec_0",
    "List.foldl._at_.SeLe4n.Kernel.Architecture.postShootdownRoundCoalescingOnce.spec_0",
    "List.foldl._at_.SeLe4n.Kernel.Architecture.shootdownCatchUpPerCoreInWindow.spec_0",
    "List.forIn'.loop._at_.SeLe4n.Kernel.completeShootdownRounds.spec_0._redArg",
    "List.forIn'.loop._at_.SeLe4n.Kernel.completeShootdownRounds.spec_1._redArg",
    "List.mapTR.loop._at_.SeLe4n.Model.KernelObject.unshareImpl.spec_0",
    "SeLe4n.Kernel.Architecture.coreListed",
    "SeLe4n.Kernel.Architecture.coresWindowOpsAllEq",
    "SeLe4n.Kernel.Architecture.coresWindowOpsMatch",
    "SeLe4n.Kernel.Architecture.fpOwnedOnCoresImpl",
    "SeLe4n.Kernel.Architecture.tlbDrainAsidOnCores",
    "SeLe4n.Kernel.Architecture.windowWorkExactlyOthers",
    "SeLe4n.Kernel.Concurrency.fireRaisedOver",
    "SeLe4n.Kernel.Concurrency.stallChangedOver",
    "SeLe4n.Kernel.PriorityInheritance.residentElsewhereAmong",
    "SeLe4n.Kernel.affinityRunningElsewhere",
    "SeLe4n.Kernel.markKeyFlagsOver",
    "SeLe4n.Kernel.markQueuedOrCurrent",
    "SeLe4n.Kernel.markRescheduleTargets",
    "SeLe4n.Kernel.nthCoreSome",
    "SeLe4n.Kernel.placedCoreOfOver",
    "SeLe4n.Kernel.runningCoreOfOver",
    "SeLe4n.Kernel.runningOnCoresImpl",
    "SeLe4n.Kernel.threadCurrentOnCores",
    "SeLe4n.MachineState.fpOwnedOnCores",
    "SeLe4n.MachineState.releaseThreadOnCores",
    "SeLe4n.MachineState.residentOnCores",
    "_private.Init.Data.List.Impl.0.List.flatMapTR.go._at_.SeLe4n.Kernel.Architecture.shootdownPostedOpsOfImpl.spec_1"]),
  -- one turn a queued shootdown request, or an operand of one round
  (.turns ``Architecture.maxPendingPerCore, [
    "List.filterTR.loop._at_.SeLe4n.Kernel.Architecture.completeShootdownOnCoreInWindow.spec_0",
    "List.filterTR.loop._at_.SeLe4n.Kernel.Architecture.completeShootdownOnCoreInWindow.spec_1",
    "List.filterTR.loop._at_.SeLe4n.Kernel.Architecture.shootdownPostedOpsOfImpl.spec_0",
    "List.forIn'.loop._at_.SeLe4n.Kernel.publishShootdownOps.spec_0._redArg",
    "List.mapTR.loop._at_.SeLe4n.Kernel.Architecture.tlbShootdownAckOnCore.spec_0",
    "SeLe4n.Kernel.Architecture.allInRoundWindow",
    "SeLe4n.Kernel.Architecture.allPageOps",
    "SeLe4n.Kernel.Architecture.appendCellsOver",
    "SeLe4n.Kernel.Architecture.applyDescriptorOps",
    "SeLe4n.Kernel.Architecture.dropCells",
    "SeLe4n.Kernel.Architecture.eraseDupOpsLoop",
    "SeLe4n.Kernel.Architecture.holdsFullFlush",
    "SeLe4n.Kernel.Architecture.holdsWindowWork",
    "SeLe4n.Kernel.Architecture.opAbsentIn",
    "SeLe4n.Kernel.Architecture.opAt",
    "SeLe4n.Kernel.Architecture.opListed",
    "SeLe4n.Kernel.Architecture.opsOverFrom",
    "SeLe4n.Kernel.Architecture.routeCells",
    "SeLe4n.Kernel.Architecture.routeOpsCells",
    "SeLe4n.Kernel.Architecture.tlbRetireDescriptorsOnCore",
    "SeLe4n.Kernel.Architecture.tlbRetireOpsOnCore",
    "SeLe4n.Kernel.Architecture.windowOpsAllEq",
    "SeLe4n.Kernel.Architecture.windowOpsDistinct",
    "SeLe4n.Kernel.Architecture.windowOpsMatch"]),
  -- one turn a message word or register
  (.turns ``Model.maxMessageRegisters, [
    "List.mapM.loop._at_.SeLe4n.Kernel.Architecture.RegisterDecode.mergeOverflowWords.spec_0",
    "List.mapTR.loop._at_.SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsWith.spec_2",
    "SeLe4n.Kernel.Architecture.IpcBufferRead.nextResolvedSlot",
    "SeLe4n.Kernel.Architecture.IpcBufferRead.runExtent",
    "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW",
    "SeLe4n.Kernel.Architecture.overflowDeliveryWrites",
    "SeLe4n.Kernel.captureOverflowRuns",
    "SeLe4n.Kernel.faultOverflowStore",
    "SeLe4n.Kernel.overflowCopyStore",
    "SeLe4n.Kernel.overflowRegsFrom",
    "SeLe4n.Kernel.overflowSlotsFrom",
    "_private.Init.Data.Array.Basic.0.Array.anyMUnsafe.any._at_.SeLe4n.Kernel.Architecture.RegisterDecode.regsBelow.spec_0",
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Kernel.Architecture.RegisterDecode.clampedFrameDecode.spec_0",
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Kernel.blockedSenderDecode.spec_0"]),
  -- one turn an extra capability
  (.turns ``Model.maxExtraCaps, [
    "SeLe4n.Kernel.capStepsApply",
    "SeLe4n.Kernel.capStepsInfoSummed",
    "SeLe4n.Kernel.extraCapAddrsResolveFrom",
    "SeLe4n.Kernel.extraCapsFailFrom"]),
  -- one turn a recorded physical write or cache operand
  (.turns ``Architecture.ledgerCapacity, [
    "List.foldl._at_.SeLe4n.Kernel.Architecture.recordPhysicalWrites.spec_0",
    "List.foldl._at_.SeLe4n.Kernel.vspaceUnmapWritesAt.spec_0",
    "List.forM._at_.SeLe4n.Platform.FFI.completeIcacheMaintenance.spec_0",
    "SeLe4n.Kernel.Architecture.anyCovers",
    "SeLe4n.Platform.FFI.applyLedgerFrom"]),
  -- one turn an audit entry
  (.turns ``maxDeclassificationAuditEntries, [
    "SeLe4n.Kernel.auditWindowAllVisible",
    "SeLe4n.Kernel.auditWindowCountWord",
    "SeLe4n.Kernel.auditWindowFindWord",
    "SeLe4n.Kernel.originateWindow",
    "SeLe4n.Kernel.seedWordsFrom._at_.SeLe4n.Kernel.declassifySignalBoundPerform.spec_0",
    "SeLe4n.Kernel.seedWordsFrom._at_.SeLe4n.Kernel.declassifySignalBoundPerform.spec_1",
    "SeLe4n.Kernel.seedWordsFrom._at_.SeLe4n.Kernel.declassifySignalStoredPerform.spec_0",
    "SeLe4n.Kernel.seedWordsFrom._at_.SeLe4n.Kernel.declassifySignalStoredPerform.spec_1",
    "SeLe4n.Kernel.seedWordsFrom._at_.SeLe4n.Kernel.declassifySignalWokenPerform.spec_1",
    "SeLe4n.Kernel.seedWordsFrom._at_.SeLe4n.Kernel.declassifySignalWokenPerform.spec_2"]),
  -- one turn a refill
  (.turns ``maxReplenishments, [
    "SeLe4n.Kernel.SchedContext.mergeOverlapping",
    "SeLe4n.Kernel.SchedContext.releaseReadyHeadN"]),
  -- one unit a turn
  (.turns ``deleteWorkUnitLimit, [
    "SeLe4n.Kernel.deleteLoopK._at_.SeLe4n.Kernel.deleteLoopReported.spec_0"]),
  -- one slot down a turn
  (.turns ``deleteDescentLimit, [
    "SeLe4n.Kernel.deleteUnitAt"]),
  -- one slot up a turn
  (.turns ``recorderClimb, [
    "SeLe4n.Kernel.recorderAbove"]),
  -- at least one address bit a turn
  (.turns ``Model.maxCSpaceDepth, [
    "SeLe4n.Kernel.resolveNodeWalk._at_.SeLe4n.Kernel.lookupSlotForCNodeOpImpl.spec_0._redArg",
    "SeLe4n.Kernel.resolveNodeWalk._at_.SeLe4n.Kernel.lookupSlotForCNodeOpImpl.spec_1._redArg",
    "SeLe4n.Kernel.resolveNodeWalk._at_.SeLe4n.Kernel.lookupSlotForCNodeOpImpl.spec_2._redArg",
    "SeLe4n.Kernel.resolveNodeWalk._at_.SeLe4n.Kernel.lookupSlotForCNodeOpImpl.spec_3._redArg"]),
  -- one turn an object of the window
  (.turns ``Concurrency.retypeFanOutLimit, [
    "SeLe4n.Kernel.retypeWindowAddressRefusal",
    "SeLe4n.Kernel.retypeWindowSlotsRefusal",
    "SeLe4n.Kernel.untypedRetypeWindowCode",
    "SeLe4n.Model.ObjIdPool.popN"]),
  -- one turn a pool entry, or a pool slot (`asidPoolCount`, fewer)
  (.turns ``SeLe4n.asidPoolSize, [
    "SeLe4n.Kernel.Architecture.asidFreeSlotWordLoop",
    "SeLe4n.Kernel.Architecture.asidPoolFreeIndexWordLoop"]),
  -- a binary search
  (.turns ``Model.maxInterfaces, [
    "SeLe4n.Model.InterfaceRegistry.searchFrom"]),
  -- halts the kernel when spent
  (.turns ``shootdownRoundLockAcquireFuel, [
    "SeLe4n.Kernel.acquireShootdownRoundLockServicingSelf.go"]),
  -- the memory regions, untypeds and pools the boot configured
  (.boot, [
    "SeLe4n.Kernel.Architecture.SyscallArgDecode.firstRegionIsDevice",
    "SeLe4n.Model.poolIndexWord"]),
  -- the parked core's loop, entered only by a fatal halt
  (.halted, [
    "SeLe4n.Kernel.haltFailClosed"]),
  -- the threads queued on a deleted object, the contexts due, or the release queue's sorted insertion, as seL4 walks them
  (.asSeL4, [
    "SeLe4n.Kernel.cancelEndpointQueueImpl",
    "SeLe4n.Kernel.cancelNotificationQueueImpl",
    "SeLe4n.Kernel.drainDueOnCore",
    "SeLe4n.Model.SystemState.releasePredBefore"]),
  -- the model's TLB and instruction-cache views
  (.owed, [
    "List.filterTR.loop._at_.SeLe4n.Kernel.Architecture.applyICacheInvalidation.spec_0",
    "List.filterTR.loop._at_.SeLe4n.Kernel.Architecture.applyTlbInvalidationSharing.spec_0",
    "List.filterTR.loop._at_.SeLe4n.Model.adapterFlushTlbByAsid.spec_0",
    "List.filterTR.loop._at_.SeLe4n.Model.adapterFlushTlbByVAddr.spec_0",
    "SeLe4n.Kernel.Architecture.anyAsidEntryMatches",
    "SeLe4n.Kernel.Architecture.anyPageEntryMatches",
    "SeLe4n.Kernel.Architecture.anyTlbEntryMatches",
    "SeLe4n.Kernel.Architecture.tlbDrainLoop._at_.SeLe4n.Kernel.Architecture.tlbDrainOperand.spec_0",
    "SeLe4n.Kernel.Architecture.tlbDrainLoop._at_.SeLe4n.Kernel.Architecture.tlbRetireOnCore.spec_0",
    "SeLe4n.Kernel.Architecture.tlbEntriesHoldWalked"]),
  -- an address space's list of page tables
  (.owed, [
    "SeLe4n.Kernel.handRootSpareCellsFuel",
    "SeLe4n.Kernel.rootDetachSplitLoop._redArg",
    "SeLe4n.Kernel.slotPresentKeptIn._redArg",
    "SeLe4n.Kernel.slotTableKeptIn._redArg",
    "SeLe4n.Model.VSpaceRoot.slotHeldInW",
    "SeLe4n.Model.VSpaceRoot.slotPresentInW",
    "SeLe4n.Model.VSpaceRoot.slotTableInW"]),
  -- an untyped's child list and the search for the untyped that records an object
  (.owed, [
    "SeLe4n.Kernel.childListAdoptImpl",
    "SeLe4n.Kernel.childListErase",
    "SeLe4n.Kernel.childListRebase",
    "SeLe4n.Kernel.childListRecords",
    "SeLe4n.Kernel.childListSpliceOnto",
    "SeLe4n.Kernel.reparentChildren",
    "_private.Init.Data.Fin.Fold.0.Fin.foldl.loop._at_.SeLe4n.Kernel.recorderInStore.spec_0"]),
  -- the scheduler's selection, priority and release walks
  (.owed, [
    "SeLe4n.Kernel.PriorityInheritance.maxWaiterCode",
    "SeLe4n.Kernel.PriorityInheritance.propagatePipChainCrossCore",
    "SeLe4n.Kernel.PriorityInheritance.propagatePipChainStateWalk",
    "SeLe4n.Kernel.PriorityInheritance.revertPriorityInheritance",
    "SeLe4n.Kernel.chooseOnLinksCode",
    "SeLe4n.Kernel.orphanReplyWaiters",
    "SeLe4n.Model.SystemState.releasePredOf",
    "SeLe4n.Model.SystemState.runMaxPrioWalk"]),
  -- the admission sum over the object store
  (.owed, [
    "_private.Init.Data.Fin.Fold.0.Fin.foldl.loop._at_.SeLe4n.Kernel.SchedContextOps.admissionUtilizationWordFrom.spec_0"]),
  -- the zero fill of a carved CNode
  (.owed, [
    "SeLe4n.WordArray.pushZeros"])]

end SeLe4n.Testing.LoopBounds
