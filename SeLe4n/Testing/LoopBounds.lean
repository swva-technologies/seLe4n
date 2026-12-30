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
    "List.any._at_.SeLe4n.Kernel.completeShootdownRounds.spec_0",
    "List.foldl._at_.SeLe4n.Kernel.Architecture.shootdownCatchUpPerCoreFromOnce.spec_0",
    "List.foldl._at_.SeLe4n.Kernel.asidReleaseRound.spec_0",
    "List.forIn'.loop._at_.SeLe4n.Kernel.publishShootdownLanes.spec_0._redArg",
    "List.forIn'.loop._at_.SeLe4n.Kernel.tlbiShootdownLanes.spec_0._redArg",
    "List.forIn'.loop._at_.SeLe4n.Kernel.completeShootdownRounds.spec_1._redArg",
    "SeLe4n.Kernel.Architecture.StalledFrameSave.currentElsewhereOver",
    "SeLe4n.Kernel.Architecture.fpOwnedOnCoresImpl",
    "SeLe4n.Kernel.Concurrency.fireRaisedOver",
    "SeLe4n.Kernel.Concurrency.stallChangedOver",
    "SeLe4n.Kernel.CoreDispatch.residentElsewhereAmong",
    "SeLe4n.Kernel.Lifecycle.TcbRegisters.heldCoreCodeOver",
    "SeLe4n.Kernel.Lifecycle.TcbRegisters.heldElsewhereOver",
    "SeLe4n.Kernel.affinityRunningElsewhere",
    "SeLe4n.Kernel.markKeyFlagsOver",
    "SeLe4n.Kernel.markQueuedOrCurrent",
    "SeLe4n.Kernel.nthCoreSome",
    "SeLe4n.Kernel.placedCoreOfOver",
    "SeLe4n.Kernel.runningCoreOfOver",
    "SeLe4n.Kernel.runningOnCoresImpl",
    "SeLe4n.Kernel.threadCurrentOnCores",
    "SeLe4n.MachineState.fpOwnedOnCores",
    "SeLe4n.MachineState.releaseThreadOnCores",
    "SeLe4n.MachineState.residentOnCores"]),
  -- one turn a message word or register
  (.turns ``Model.maxMessageRegisters, [
    "SeLe4n.Kernel.Architecture.IpcBufferRead.nextResolvedSlotW",
    "SeLe4n.Kernel.Architecture.IpcBufferRead.runExtentW",
    "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordLoop",
    "SeLe4n.Kernel.Lifecycle.TcbRegisters.readOverflowLoop",
    "SeLe4n.Kernel.captureOverflowRuns",
    "SeLe4n.Kernel.faultOverflowStoreLoop",
    "SeLe4n.Kernel.overflowCopyLoop",
    "SeLe4n.Kernel.overflowSlotsCount",
    "_private.Init.Data.Array.Basic.0.Array.anyMUnsafe.any._at_.SeLe4n.Kernel.Architecture.RegisterDecode.regsBelow.spec_0"]),
  -- one turn a recorded physical write
  (.turns ``Architecture.ledgerCapacity, [
    "List.foldl._at_.SeLe4n.Kernel.vspaceUnmapWritesAt.spec_0",
    "SeLe4n.Platform.FFI.applyLedgerWords._redArg"]),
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
    "SeLe4n.Kernel.SchedContext.mergeOverlappingW",
    "SeLe4n.Kernel.SchedContext.releaseReadyHeadW"]),
  -- at least one address bit a turn (the compiler names the walk's
  -- specialisations after the first module that instantiates it)
  (.turns ``Model.maxCSpaceDepth, [
    "SeLe4n.Kernel.resolveNodeWalk._at_.SeLe4n.Model.operationCodeOfWordsImpl.spec_0._redArg",
    "SeLe4n.Kernel.resolveNodeWalk._at_.SeLe4n.Model.operationCodeOfWordsImpl.spec_1._redArg",
    "SeLe4n.Kernel.resolveNodeWalk._at_.SeLe4n.Model.operationCodeOfWordsImpl.spec_2._redArg",
    "SeLe4n.Kernel.resolveNodeWalk._at_.SeLe4n.Model.operationCodeOfWordsImpl.spec_3._redArg"]),
  -- one unit a turn; the untyped reset clears one chunk a turn under the same
  -- preemption check (`deletePreemptAfter`)
  (.turns ``deleteWorkUnitLimit, [
    "SeLe4n.Kernel.deleteLoopK._at_.SeLe4n.Kernel.deleteLoopRun.spec_0",
    "SeLe4n.Kernel.untypedResetLoopW"]),
  -- one slot down a turn
  (.turns ``deleteDescentLimit, [
    "SeLe4n.Kernel.deleteUnitAt"]),
  -- one turn an object of the window
  (.turns ``Concurrency.retypeFanOutLimit, [
    "SeLe4n.Kernel.retypeWindowAddressRefusalW",
    "SeLe4n.Kernel.retypeWindowSlotsRefusalW",
    "SeLe4n.Kernel.untypedRetypeWindowCode",
    "SeLe4n.Model.ObjIdPool.popNW"]),
  -- one turn a pool entry, or a pool slot (`asidPoolCount`, fewer); a pool's
  -- delete releases each entry once (seL4's `deleteASIDPool`)
  (.turns ``SeLe4n.asidPoolSize, [
    "SeLe4n.Kernel.Architecture.asidFreeSlotWordLoop",
    "SeLe4n.Kernel.Architecture.asidPoolFreeIndexWordLoop",
    "SeLe4n.Kernel.asidPoolReleaseWordLoop"]),
  -- one run leader a turn: a wait ring holds at most one per priority
  (.turns ``WaitRing.maxPrio, [
    "SeLe4n.Kernel.WaitRing.walkOCode"]),
  -- halts the kernel when spent
  (.turns ``shootdownRoundLockAcquireFuel, [
    "SeLe4n.Kernel.acquireShootdownRoundLockServicingSelf.go"]),
  -- the memory regions, untypeds and pools the boot configured, and the boot
  -- tables' secondary stacks and section boundaries (one per core, a fixed few)
  (.boot, [
    "SeLe4n.Kernel.Architecture.BootTranslation.inSecondaryGuardFrom",
    "SeLe4n.Kernel.Architecture.BootTranslation.slotWalk",
    "SeLe4n.Kernel.Architecture.SyscallArgDecode.firstRegionIsDevice",
    "SeLe4n.Model.poolIndexWord"]),
  -- the parked core's loop, entered only by a fatal halt
  (.halted, [
    "SeLe4n.Kernel.haltFailClosed"]),
  -- the threads queued on a deleted object, the contexts due, or the release queue's sorted insertion, as seL4 walks them
  (.asSeL4, [
    "SeLe4n.Kernel.cancelEndpointQueueW",
    "SeLe4n.Kernel.cancelNotificationQueueW",
    "SeLe4n.Kernel.drainDueOnCoreW",
    "SeLe4n.Model.SystemState.releasePredBeforeW"]),
  -- the zero fill of a fresh array: the ledger's growth (gone with its
  -- fixed-size buffer) and the carve builders (WS-UC UC9's region cells)
  (.owed, [
    "SeLe4n.WordArray.pushZeros"])]

end SeLe4n.Testing.LoopBounds
