/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

/-!
# The allocation sites the kernel entries still reach

The pin of `SeLe4n.Testing.NoAllocationCensus` (WS-SX SX53.3 part 3.7.5): each
row is a failing allocation class, the compiled IR declaration that holds the
sites, and how many it holds, sorted by class then declaration.  The census
requires these rows exactly, so a new site fails and a removed one must leave
the pin: it only shrinks, as later rows of the SX53.3 plan remove sites.
-/

namespace SeLe4n.Testing.NoAllocationPins

/-- (class, declaration, sites). -/
def pins : Array (String × String × Nat) := #[
  ("arrayGrowth", "SeLe4n.Model.TableEntries.zeroPageAt", 1),
  ("arrayGrowth", "SeLe4n.WordArray.pushZeros", 1),
  ("bignum", "SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferCapsOrBadgesWord", 1),
  ("bignum", "SeLe4n.Kernel.Architecture.PhysicalWriteLedger.pushWords._redArg", 27),
  ("bignum", "SeLe4n.Kernel.Architecture.SyscallArgDecode.windowWordOf", 1),
  ("bignum", "SeLe4n.Kernel.Architecture.overflowDeliveryWrites", 1),
  ("bignum", "SeLe4n.Kernel.Architecture.stageDeliveredMessage", 10),
  ("bignum", "SeLe4n.Kernel.cancelEndpointQueueImpl", 1),
  ("bignum", "SeLe4n.Kernel.cancelNotificationQueueImpl", 1),
  ("bignum", "SeLe4n.Kernel.carvedCNodeImpl", 3),
  ("bignum", "SeLe4n.Kernel.copyThreadSpacesZombieReported", 1),
  ("bignum", "SeLe4n.Kernel.decrementDomainTimeOnCore", 1),
  ("bignum", "SeLe4n.Kernel.entryReportCode", 3),
  ("bignum", "SeLe4n.Kernel.faultEntry", 1),
  ("bignum", "SeLe4n.Kernel.faultInfoWord", 3),
  ("bignum", "SeLe4n.Kernel.faultOverflowStore", 2),
  ("bignum", "SeLe4n.Kernel.faultOverflowWord", 1),
  ("bignum", "SeLe4n.Kernel.faultReplyWord", 1),
  ("bignum", "SeLe4n.Kernel.faultReplyWordLong", 1),
  ("bignum", "SeLe4n.Kernel.faultReplyWordLongW", 1),
  ("bignum", "SeLe4n.Kernel.invocationRoutedArm", 13),
  ("bignum", "SeLe4n.Kernel.overflowOneRoutedArm", 1),
  ("bignum", "SeLe4n.Kernel.overflowRegsFrom", 2),
  ("bignum", "SeLe4n.Kernel.overflowedRoutedArm", 7),
  ("bignum", "SeLe4n.Kernel.perCoreRescheduleStepImpl", 1),
  ("bignum", "SeLe4n.Kernel.perCoreTimerTickEntry", 3),
  ("bignum", "SeLe4n.Kernel.replyRecvAfterReplyRouteOn", 1),
  ("bignum", "SeLe4n.Kernel.reportBelowPushFast", 6),
  ("bignum", "SeLe4n.Kernel.reportStackPopFast", 1),
  ("bignum", "SeLe4n.Kernel.syscallDispatchCrossCoreEntry", 10),
  ("bignum", "SeLe4n.Kernel.transferringRoutedArm", 3),
  ("bignum", "SeLe4n.Kernel.unknownSyscallEntry._redArg", 1),
  ("bignum", "SeLe4n.Kernel.untypedRetypePerformCode._redArg", 1),
  ("bignum", "SeLe4n.Kernel.untypedRetypeWindowCode", 5),
  ("bignum", "SeLe4n.Model.ObjectStore.applyObjectUpdate._at_.SeLe4n.Model.ObjectStore.applyCellUpdate._at_.SeLe4n.Model.ObjectStore.mapValueAtImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickOnCore.spec_1.spec_2.spec_4.spec_7", 1),
  ("bignum", "SeLe4n.Model.ObjectStore.slotIndex", 1),
  ("bignum", "SeLe4n.Model.SystemState.popEntryReport", 1),
  ("bignum", "SeLe4n.Model.SystemState.pushEntryReport", 2),
  ("bignum", "SeLe4n.Platform.FFI.applyLedgerFrom", 26),
  ("bignum", "SeLe4n.Platform.FFI.syscallCapFaultOfW", 1),
  ("bignum", "SeLe4n.WordVec.zero._redArg", 1),
  ("boxedWord", "SeLe4n.Kernel.callRoutedArm", 2),
  ("boxedWord", "SeLe4n.Kernel.notificationWaitOnCoreImpl", 1),
  ("boxedWord", "SeLe4n.Kernel.overflowRegsFrom", 1),
  ("boxedWord", "SeLe4n.Kernel.receiveReplyAddr?", 2),
  ("boxedWord", "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Kernel.callRendezvousStaged.spec_0", 1),
  ("fresh", "SeLe4n.Kernel.Architecture.IpcBufferRead.syncUserWords", 1),
  ("fresh", "SeLe4n.Kernel.Architecture.asidControlMakePoolRefusalAt", 2),
  ("fresh", "SeLe4n.Kernel.Architecture.overflowDeliveryWrites", 1),
  ("fresh", "SeLe4n.Kernel.Architecture.readReturnFrame", 1),
  ("fresh", "SeLe4n.Kernel.Architecture.stageDeliveredMessage", 3),
  ("fresh", "SeLe4n.Kernel.CarveRequest.objectW", 15),
  ("fresh", "SeLe4n.Kernel.Concurrency.captureOwnedFp", 2),
  ("fresh", "SeLe4n.Kernel.Reply.empty", 1),
  ("fresh", "SeLe4n.Kernel.SchedContext.empty", 1),
  ("fresh", "SeLe4n.Kernel.SchedContextOps.configuredSchedContextKept", 1),
  ("fresh", "SeLe4n.Kernel.asidControlMakePoolWalkRefusalAt", 2),
  ("fresh", "SeLe4n.Kernel.callDonatingStaged", 3),
  ("fresh", "SeLe4n.Kernel.callRendezvousStaged", 3),
  ("fresh", "SeLe4n.Kernel.carvedCNodeImpl", 3),
  ("fresh", "SeLe4n.Kernel.carvedTcb", 2),
  ("fresh", "SeLe4n.Kernel.donationHeadOfImpl", 1),
  ("fresh", "SeLe4n.Kernel.keepDonatedSchedContextWord", 3),
  ("fresh", "SeLe4n.Kernel.lookupSlotForCNodeOpImpl", 3),
  ("fresh", "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcStateImpl.spec_0", 2),
  ("fresh", "SeLe4n.Kernel.notificationWaitCrossCoreDispatchChecked", 2),
  ("fresh", "SeLe4n.Kernel.notificationWaitOnCoreImpl", 9),
  ("fresh", "SeLe4n.Kernel.overflowRegsFrom", 1),
  ("fresh", "SeLe4n.Kernel.perCoreTimerTickEntry", 1),
  ("fresh", "SeLe4n.Kernel.receiveReplyAddr?", 2),
  ("fresh", "SeLe4n.Kernel.replyRecvAfterReplyRouteOn", 4),
  ("fresh", "SeLe4n.Kernel.replyRecvLongRendezvousW", 5),
  ("fresh", "SeLe4n.Kernel.replyRecvRendezvousW", 5),
  ("fresh", "SeLe4n.Kernel.replyRecvRoutedDecode", 2),
  ("fresh", "SeLe4n.Kernel.retypeWindowRefusal", 4),
  ("fresh", "SeLe4n.Kernel.storeDonationHeadPopImpl", 1),
  ("fresh", "SeLe4n.Kernel.syscallDispatchCrossCoreEntry", 2),
  ("fresh", "SeLe4n.Kernel.tcbBlockingInfo", 4),
  ("fresh", "SeLe4n.Kernel.timeoutBlockedThreadStep", 5),
  ("fresh", "SeLe4n.Kernel.timeoutBlockedThreads", 3),
  ("fresh", "SeLe4n.Kernel.timeoutThreadImpl", 2),
  ("fresh", "SeLe4n.Kernel.untypedNextPageTable", 1),
  ("fresh", "SeLe4n.Kernel.untypedNextVSpaceRoot", 1),
  ("fresh", "SeLe4n.Kernel.untypedRetypeWindowCode", 1),
  ("fresh", "SeLe4n.Model.KernelError.failedLookupBuilt", 7),
  ("fresh", "SeLe4n.Model.ObjectStore.applyObjectUpdate._at_.SeLe4n.Model.ObjectStore.applyCellUpdate._at_.SeLe4n.Model.ObjectStore.mapValueAtImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWithImpl._at_.SeLe4n.Kernel.cutReplyFrameOutOrSelfInPlaceImpl.spec_0.spec_0.spec_1.spec_5.spec_9", 4),
  ("fresh", "SeLe4n.Model.ObjectStore.applyObjectUpdate._at_.SeLe4n.Model.ObjectStore.applyCellUpdate._at_.SeLe4n.Model.ObjectStore.mapValueAtImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_0.spec_0.spec_1.spec_6.spec_11", 1),
  ("fresh", "SeLe4n.Model.ObjectStore.insertNoResizeCold", 1),
  ("fresh", "SeLe4n.Model.ObjectStore.insertNoResizeImpl", 1),
  ("fresh", "SeLe4n.Model.TableEntries.zeroBytes", 1),
  ("fresh", "SeLe4n.Model.storeObjectPresentImpl._redArg", 2),
  ("fresh", "SeLe4n.Platform.FFI.capFaultOfLookupWords", 5),
  ("fresh", "SeLe4n.Platform.FFI.syscallCapFaultOfW", 3),
  ("fresh", "SeLe4n.WordVec.zero._redArg", 1)
]

end SeLe4n.Testing.NoAllocationPins
