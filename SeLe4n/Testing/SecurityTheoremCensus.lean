/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import Lean.Elab.Command
import SeLe4n
import SeLe4n.Platform.Staged
import SeLe4n.Platform.Exerciser
import SeLe4n.Testing.TheoremLiveness

/-!
# The kernel's security theorems, by name

A theorem that states a security property is a claim the project makes, not a
lemma kept for a proof's sake: when nothing names it yet, it has no root, not no
use.  WS-SX SX48 deleted the theorems no root reached, and the security results
among them were restored and listed here; so are the ones the theorem-liveness
gate found unrooted once it stopped crediting the `.ilean`'s collapsed locals.
WS-SX SX49 added the security results that only a Tier 3 anchor kept alive: an
anchor that pins a theorem nothing else uses is no root, and a security result
is not deleted for want of one.

The registry names each theorem with a double-backtick name, so the build fails
the day one is renamed or deleted, and the check below requires of each entry:

* it is a theorem, not a definition that merely shares the name;
* the registry names it once;
* its proof rests on no axiom beyond `propext`, `Quot.sound` and
  `Classical.choice`, so no entry rests on an unproved hole or a new axiom.

Every constant of a `SeLe4n.Testing` module is a root of the theorem-liveness
gate (`tests/TheoremLivenessGate.lean`), so each entry is live through this
registry.  Runs at elaboration: `lake build SeLe4n.Testing.SecurityTheoremCensus`,
wired into `scripts/test_tier1_build.sh` beside the other censuses.
-/

namespace SeLe4n.Testing.SecurityTheoremCensus

open Lean Elab Command

/-- What a caller the observer sees can learn: a call answers alike on two states the observer cannot tell apart; and the premises on CNode slots can hold and are needed. -/
def visibleCallerTheorems : List Name := [
  ``SeLe4n.Kernel.objectObservable_of_flowsToThread,
  ``SeLe4n.Kernel.mintMaskedRights_eq,
  ``SeLe4n.Kernel.vspaceFlush_answersAlike,
  ``SeLe4n.Kernel.pageFlush_answersAlike,
  ``SeLe4n.Kernel.asidPoolAssign_answersAlike,
  ``SeLe4n.Kernel.pageTableMap_answersAlike,
  ``SeLe4n.Kernel.pageTableUnmap_answersAlike,
  ``SeLe4n.Kernel.cspaceCopyChecked_answersAlike,
  ``SeLe4n.Kernel.cspaceMintChecked_answersAlike,
  ``SeLe4n.Kernel.cspaceMoveChecked_answersAlike,
  ``SeLe4n.Kernel.schedContextBind_answersAlike,
  ``SeLe4n.Kernel.schedContextBindNotification_answersAlike,
  ``SeLe4n.Kernel.schedContextUnbindNotificationObject_answersAlike,
  ``SeLe4n.Kernel.irqHandlerAck_answersAlike,
  ``SeLe4n.Kernel.irqControlGet_answersAlike,
  ``SeLe4n.Kernel.mintReplyCapWithCdt_answersAlike,
  ``SeLe4n.Kernel.bindNotificationChecked_answersAlike,
  ``SeLe4n.Kernel.unbindNotification_answersAlike,
  ``SeLe4n.Kernel.pageGetAddressOnCore_answersAlike,
  ``SeLe4n.Kernel.untypedDescribeOnCore_answersAlike,
  ``SeLe4n.Kernel.cnodeSlotOccupiedOnCore_answersAlike,
  ``SeLe4n.Kernel.schedContextConsumedOnCore_answersAlike,
  ``SeLe4n.Kernel.vspaceUnmapFrameCap_answersAlike,
  ``SeLe4n.Kernel.readRegistersOnCore_answersAlike,
  ``SeLe4n.Kernel.writeRegistersOnCore_answersAlike,
  ``SeLe4n.Kernel.copyRegistersOnCore_answersAlike,
  ``SeLe4n.Kernel.cnodePremises_satisfiable,
  ``SeLe4n.Kernel.hiddenSlot_occupancy_differs]

/-- Non-interference: two low-equivalent runs stay low-equivalent, and an operation on what an observer cannot see leaves its projection unchanged. -/
def noninterferenceTheorems : List Name := [
  ``SeLe4n.Kernel.clearReschedulePendingOnCore_preserves_projection,
  ``SeLe4n.Kernel.composedNI_trace,
  ``SeLe4n.Kernel.composedNI_withSwitchDomain,
  ``SeLe4n.Kernel.switchDomainOnCore_lowEquivalent_pair,
  ``SeLe4n.Kernel.cspaceCopy_preserves_lowEquivalent,
  ``SeLe4n.Kernel.cspaceDeleteSlot_preserves_lowEquivalent,
  ``SeLe4n.Kernel.cspaceMove_preserves_lowEquivalent,
  ``SeLe4n.Kernel.endpointCallWithDonation_preserves_lowEquivalent,
  ``SeLe4n.Kernel.endpointCall_preserves_lowEquivalent,
  ``SeLe4n.Kernel.endpointReceive_preserves_lowEquivalent,
  ``SeLe4n.Kernel.endpointReplyRecv_preserves_lowEquivalent,
  ``SeLe4n.Kernel.endpointReply_preserves_lowEquivalent,
  ``SeLe4n.Kernel.lookupThreadRegisterContext_preserves_projection,
  ``SeLe4n.Kernel.lowEquivalent_refl,
  ``SeLe4n.Kernel.lowEquivalent_smp_of_projection_and_confinement_eq_atCore,
  ``SeLe4n.Kernel.lowEquivalent_symm,
  ``SeLe4n.Kernel.markCandidacyGainFor_preserves_projection,
  ``SeLe4n.Kernel.pendingPhysicalWrites_write_preserves_projection,
  ``SeLe4n.Kernel.projectKernelObject_erases_pendingReceiveReply,
  ``SeLe4n.Kernel.projectKernelObject_erases_replyObject,
  ``SeLe4n.Kernel.projectKernelObject_erases_reply_caller,
  ``SeLe4n.Kernel.projectKernelObject_erases_reply_next,
  ``SeLe4n.Kernel.projectKernelObject_erases_reply_prev,
  ``SeLe4n.Kernel.projectKernelObject_normalizes_reply_replyId,
  ``SeLe4n.Kernel.projectMemory_no_ownership,
  ``SeLe4n.Kernel.projectState_scheduler_current_cleared_when_high,
  ``SeLe4n.Kernel.reschedulePending_write_preserves_projection,
  ``SeLe4n.Kernel.runQueue_insert_preserves_projection_at_high,
  ``SeLe4n.Kernel.runQueue_remove_insert_preserves_projection_at_high,
  ``SeLe4n.Kernel.schedContextConfigure_preserves_projection,
  ``SeLe4n.Kernel.schedContextUnbind_preserves_projection,
  ``SeLe4n.Kernel.setIPCBufferOp_preserves_projection,
  ``SeLe4n.Kernel.setTimeoutEndpoint_preserves_projection,
  ``SeLe4n.Kernel.storeTcbPendingMessage_preserves_projection,
  ``SeLe4n.Kernel.vspaceLookup_preserves_lowEquivalent,
  ``SeLe4n.Kernel.vspaceMapPage_preserves_lowEquivalent,
  ``SeLe4n.Kernel.vspaceMapPage_preserves_lowEquivalent_memoryOwnedHigh,
  ``SeLe4n.Kernel.vspaceUnmapPageWithFlush_preserves_projection,
  ``SeLe4n.Kernel.vspaceUnmapPage_preserves_lowEquivalent,
  ``SeLe4n.Kernel.vspaceUnmapPage_preserves_lowEquivalent_memoryOwnedHigh,
  ``SeLe4n.Kernel.bindTail_lowEquivalent_pair,
  ``SeLe4n.Kernel.cancelBoundDonationOnCore_hidden,
  ``SeLe4n.Kernel.cancelDonatedDonationOnCore_hidden,
  ``SeLe4n.Kernel.cancelIpcBlockingMigrated_preserves_projection,
  ``SeLe4n.Kernel.cancelIpcBlockingMigrated_preserves_projectionOnCore,
  ``SeLe4n.Kernel.cancelIpcBlocking_blockedOnReply_preserves_projection,
  ``SeLe4n.Kernel.cancelIpcBlocking_notificationWaiter_hidden,
  ``SeLe4n.Kernel.cancelIpcBlocking_preserves_projectionOnCore_high,
  ``SeLe4n.Kernel.composedNonInterference_step,
  ``SeLe4n.Kernel.composedNonInterference_trace,
  ``SeLe4n.Kernel.consumeReplyLink_preserves_projection_high,
  ``SeLe4n.Kernel.cspaceInsertSlot_preserves_lowEquivalent,
  ``SeLe4n.Kernel.cspaceMint_preserves_lowEquivalent,
  ``SeLe4n.Kernel.cutCancelledCallerHead_hidden,
  ``SeLe4n.Kernel.cutThreadReplyFrameOut_preserves_projection,
  ``SeLe4n.Kernel.descheduleAtPlacement_preserves_projection,
  ``SeLe4n.Kernel.descheduleAtPlacement_preserves_projectionOnCore,
  ``SeLe4n.Kernel.descheduleUnboundHolder_preserves_projection,
  ``SeLe4n.Kernel.descheduleUnboundHolder_preserves_projectionOnCore,
  ``SeLe4n.Kernel.dispatchSyscallArmChecked_preserves_projection,
  ``SeLe4n.Kernel.endpointQueueRemove_preserves_projection,
  ``SeLe4n.Kernel.endpointQueueRemove_preserves_projection_and_invExt,
  ``SeLe4n.Kernel.endpointSendChecked_NI,
  ``SeLe4n.Kernel.finaliseReplyUnheldPop_hidden,
  ``SeLe4n.Kernel.finaliseReplyUnheld_hidden,
  ``SeLe4n.Kernel.finaliseSchedContextCleanupImpl_hidden,
  ``SeLe4n.Kernel.finaliseSchedContextUnbind_hidden,
  ``SeLe4n.Kernel.finaliseThreadCancel_hidden,
  ``SeLe4n.Kernel.finaliseThreadReleaseCores_hidden,
  ``SeLe4n.Kernel.finaliseThreadSuspend_hidden,
  ``SeLe4n.Kernel.finaliseThreadUnbindNotification_hidden,
  ``SeLe4n.Kernel.finaliseThreadUnbindSchedContext_hidden,
  ``SeLe4n.Kernel.hiddenObjectsWrite.projection,
  ``SeLe4n.Kernel.lookupThreadRegisterContext_preserves_lowEquivalent,
  ``SeLe4n.Kernel.lowEquivalent_smp_pair_of_storeAndQueueWrite,
  ``SeLe4n.Kernel.lowEquivalent_trans,
  ``SeLe4n.Kernel.markReschedulePendingOnCore_lowEquivalent_pair,
  ``SeLe4n.Kernel.maybeDonateSchedContext_lowEquivalent_hidden,
  ``SeLe4n.Kernel.niStepCoverage_operational,
  ``SeLe4n.Kernel.nonInterferenceStep_of_notificationWaitChecked,
  ``SeLe4n.Kernel.notificationWait_preserves_lowEquivalent,
  ``SeLe4n.Kernel.notificationWaiterCancel_hidden,
  ``SeLe4n.Kernel.projectKernelObject_idempotent,
  ``SeLe4n.Kernel.receiveCompletesSignal_lowEquivalent,
  ``SeLe4n.Kernel.releasePlace_lowEquivalent_pair,
  ``SeLe4n.Kernel.removeFromBlockingEndpoint_preserves_projection_high,
  ``SeLe4n.Kernel.removeFromNotificationWaitQueue_preserves_projection_high,
  ``SeLe4n.Kernel.restoreToReadyCancelled_preserves_projection_high,
  ``SeLe4n.Kernel.restoreToReadyStaging_preserves_projection_high,
  ``SeLe4n.Kernel.retireFinalisedObject_preserves_projection,
  ``SeLe4n.Kernel.returnDonationToCancelledCaller_preserves_projection,
  ``SeLe4n.Kernel.returnUnheldSchedContext_preserves_projection,
  ``SeLe4n.Kernel.untypedStage_preserves_lowEquivalent,
  ``SeLe4n.Kernel.rewriteObject_lowEquivalent_pair,
  ``SeLe4n.Kernel.runEnqueueOnCore_lowEquivalent_pair,
  ``SeLe4n.Kernel.schedContextBindPerform_lowEquivalent_pair,
  ``SeLe4n.Kernel.schedContextBind_lowEquivalent,
  ``SeLe4n.Kernel.schedContextBind_preserves_projection,
  ``SeLe4n.Kernel.schedContextUnbindReply_hidden,
  ``SeLe4n.Kernel.setIrqLineSignal_preserves_projection,
  ``SeLe4n.Kernel.settleReturnedContext_preserves_projection,
  ``SeLe4n.Kernel.settleReturnedContext_preserves_projectionOnCore,
  ``SeLe4n.Kernel.severUnheldSchedContext_preserves_projection,
  ``SeLe4n.Kernel.stageDeliveredMessage_preserves_projection,
  ``SeLe4n.Kernel.stageWokenDelivery_preserves_projection,
  ``SeLe4n.Kernel.storeDonationFramePush_preserves_projection,
  ``SeLe4n.Kernel.storeEndpointBlockedCancelled_hidden,
  ``SeLe4n.Kernel.storeEndpointWaiterCancelled_hidden,
  ``SeLe4n.Kernel.storeNotificationBlockedCancelled_hidden,
  ``SeLe4n.Kernel.storeObject_at_unobservable_preserves_lowEquivalent,
  ``SeLe4n.Kernel.storeUnbindNotification_hidden,
  ``SeLe4n.Kernel.syscallEntryChecked_error_yields_NI_step,
  ``SeLe4n.Kernel.syscallLookupCap_preserves_projection,
  ``SeLe4n.Kernel.syscallNI_coverage_witness,
  ``SeLe4n.Kernel.updateTcb_lowEquivalent_pair,
  ``SeLe4n.Kernel.updateTcb_high_preserves_projection,
  ``SeLe4n.Kernel.writeDeliveredFrameToTcb_preserves_projection,
  ``SeLe4n.Kernel.activateThreadOnCore_preserves_projection,
  ``SeLe4n.Kernel.applyCallDonation_preserves_projection,
  ``SeLe4n.Kernel.cancelIpcBlockingOnCore_cancellation_NI,
  ``SeLe4n.Kernel.cancelIpcBlockingOnCore_cancellation_NI_smp,
  ``SeLe4n.Kernel.cancelIpcBlockingOnCore_ready_cancellation_NI,
  ``SeLe4n.Kernel.cancelIpcBlockingOnCore_ready_cancellation_NI_smp,
  ``SeLe4n.Kernel.copyThreadSpaces_preserves_projection,
  ``SeLe4n.Kernel.cspaceRevoke_preserves_lowEquivalent,
  ``SeLe4n.Kernel.descheduleThread_cancellation_NI_smp,
  ``SeLe4n.Kernel.dispatchSyscallChecked_preserves_projection,
  ``SeLe4n.Kernel.interruptEntry_commits,
  ``SeLe4n.Kernel.lockContention_elapsed_at_unit_cost,
  ``SeLe4n.Kernel.maybeDonateSchedContext_lowEquivalent_pair_deployment,
  ``SeLe4n.Kernel.notificationWaitChecked_NI,
  ``SeLe4n.Kernel.projectActiveDomainOnCore_bootCore,
  ``SeLe4n.Kernel.projectDomainScheduleIndexOnCore_bootCore,
  ``SeLe4n.Kernel.projectDomainTimeRemainingOnCore_bootCore,
  ``SeLe4n.Kernel.projectKernelObject_schedContext_boundThread_invariant,
  ``SeLe4n.Kernel.restoreToReady_preserves_projection_high,
  ``SeLe4n.Kernel.sendDropsMessage_lowEquivalent,
  ``SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState_reads_only_caller,
  ``SeLe4n.Kernel.consumeCallerReply_preserves_projectionOnCore,
  ``SeLe4n.Kernel.cspaceDeleteSlotFinalising_crossCoreNonInterference,
  ``SeLe4n.Kernel.faultDeliverOnCoreChecked_denied_preserves_projection,
  ``SeLe4n.Kernel.faultSuspendOnCore_preserves_projection,
  ``SeLe4n.Kernel.insert_rq_preserves_projection,
  ``SeLe4n.Kernel.lowEquivalentSliceOnCoreCheckWithRegsByLinks_eq,
  ``SeLe4n.Kernel.onCoreByLinks_eq,
  ``SeLe4n.Kernel.projectObjects_ext_objects,
  ``SeLe4n.Kernel.projectStateByLinks_eq,
  ``SeLe4n.Kernel.projectStateOnCoreByLinks_eq,
  ``SeLe4n.Kernel.projectState_replenishQueue_eq,
  ``SeLe4n.Kernel.recordPendingFault_preserves_projection,
  ``SeLe4n.Kernel.replyRecvTransferOnCore_crossCoreNonInterference,
  ``SeLe4n.Kernel.rotateToBack_preserves_projection,
  ``SeLe4n.Kernel.runQueueOnCore_remove_insert_preserves_projection_at_high,
  ``SeLe4n.Kernel.saveOutgoingContext_preserves_projectObjects,
  ``SeLe4n.Kernel.setReplenishQueueOnCore_preserves_projection,
  ``SeLe4n.Kernel.setReplenishQueueOnCore_preserves_projectionOnCore,
  ``SeLe4n.Kernel.sliceOnCoreByLinks_eq,
  ``SeLe4n.Kernel.dispatchCapabilityOnly_preserves_projection,
  ``SeLe4n.Kernel.nonInterference_perCore_syscallDispatch,
  ``SeLe4n.Kernel.nonInterference_perCore_endpointCallWithDonation,
  ``SeLe4n.Kernel.nonInterference_perCore_endpointReplyWithReversion,
  ``SeLe4n.Kernel.nonInterference_perCore_handleInterrupt,
  ``SeLe4n.Kernel.priorityRescheduleOnCore_lowEquivalent,
  ``SeLe4n.Kernel.applyPriorityChangeOnCore_preserves_projection,
  ``SeLe4n.Kernel.cspaceMintChecked_preserves_projection,
  ``SeLe4n.Kernel.cspaceCopyChecked_preserves_projection,
  ``SeLe4n.Kernel.cspaceMoveChecked_preserves_projection,
  ``SeLe4n.Kernel.schedContextBindNotification_preserves_projection,
  ``SeLe4n.Kernel.schedContextBindLabelGate_preserves_projection,
  ``SeLe4n.Kernel.schedControlConfigure_preserves_projection,
  ``SeLe4n.Kernel.schedContextUnbindAllOnCore_preserves_projection,
  ``SeLe4n.Kernel.vspaceUnmapFrameCap_preserves_projection,
  ``SeLe4n.Kernel.notificationSignalBoundCrossCoreDispatchChecked_lowEquivalent,
  ``SeLe4n.Kernel.notificationSignalBoundCrossCoreDispatchChecked_preserves_projection,
  ``SeLe4n.Kernel.suspendThreadOnCore_preserves_projection,
  ``SeLe4n.Kernel.resumeThreadOnCore_preserves_projection,
  ``SeLe4n.Kernel.restartThreadOnCore_preserves_projection,
  ``SeLe4n.Kernel.cspaceDeleteSlotFinalising_preserves_projection,
  ``SeLe4n.Kernel.cspaceDeleteSlotZombie_leaf_preserves_projection,
  ``SeLe4n.Kernel.receiveResolvedArm_afterBusyReplyCancel_preserves_projection,
  ``SeLe4n.Kernel.receiveResolvedArm_preserves_projection,
  ``SeLe4n.Kernel.completeSignalArm_preserves_projection,
  ``SeLe4n.Kernel.endpointCallOnCore_preserves_projection,
  ``SeLe4n.Kernel.endpointCallCrossCoreDispatchChecked_preserves_projection,
  ``SeLe4n.Kernel.endpointCallCrossCoreDispatchChecked_staged_preserves_projection,
  ``SeLe4n.Kernel.completeSignalArm_unlessWaitFindsNothing_preserves_projection,
  ``SeLe4n.Kernel.endpointReplyOnCore_preserves_projection,
  ``SeLe4n.Kernel.applyReplyDonationOnCore_preserves_projection,
  ``SeLe4n.Kernel.endpointReplyCrossCoreDispatch_preserves_projection,
  ``SeLe4n.Kernel.faultReplyOnCore_preserves_projection,
  ``SeLe4n.Kernel.replyTransferOnCoreChecked_preserves_projection,
  ``SeLe4n.Kernel.schedContextConsumedOnCore_preserves_projection,
  ``SeLe4n.Kernel.schedContextUnbindNotificationObject_preserves_projection,
  ``SeLe4n.Kernel.schedContextUnbindThreadObjectOnCore_preserves_projection,
  ``SeLe4n.Kernel.vspaceMapFromFrameCap_preserves_projection,
  ``SeLe4n.Kernel.vspaceMapOrRemapFromFrameCap_preserves_projection,
  ``SeLe4n.Kernel.untypedRetypeWindow_preserves_projection,
  ``SeLe4n.Kernel.untypedRetypeFromCap_preserves_projection,
  ``SeLe4n.Kernel.untypedRetypeInvoke_preserves_projection,
  ``SeLe4n.Kernel.windowObjId_hidden,
  ``SeLe4n.Kernel.projectFreeIds_drawObjIds,
  ``SeLe4n.Kernel.projectFreeIds_returnObjId,
  ``SeLe4n.Kernel.idPoolsLabelled_deployment,
  ``SeLe4n.Kernel.endpointSendOnCore_preserves_projection,
  ``SeLe4n.Kernel.endpointSendWithCapsOnCore_preserves_projection,
  ``SeLe4n.Kernel.endpointSendCrossCoreDispatchChecked_preserves_projection,
  ``SeLe4n.Kernel.endpointSendCrossCoreDispatchChecked_staged_preserves_projection,
  ``SeLe4n.Kernel.endpointReplyRecvAnsweringOnCore_preserves_projection,
  ``SeLe4n.Kernel.replyRecvTransferOnCore_preserves_projection,
  ``SeLe4n.Kernel.replyRecvCompletesSignalArm_preserves_projection,
  ``SeLe4n.Kernel.dispatchWithCapChecked_replyRecv_preserves_projection,
  ``SeLe4n.Kernel.irqHandlerAck_preserves_projection,
  ``SeLe4n.Kernel.cacheFlushStep_preserves_projection,
  ``SeLe4n.Kernel.pageGetAddressOnCore_preserves_projection,
  ``SeLe4n.Kernel.untypedDescribeOnCore_preserves_projection,
  ``SeLe4n.Kernel.cnodeSlotOccupiedOnCore_preserves_projection,
  ``SeLe4n.Kernel.objectReadLabelGateAfter_admits,
  ``SeLe4n.Kernel.pageTableMap_preserves_projection,
  ``SeLe4n.Kernel.pageTableUnmap_preserves_projection,
  ``SeLe4n.Kernel.pageTableMap_preserves_tableLabelsFollowRoots,
  ``SeLe4n.Kernel.tableLabelsFollowRoots.of_objectsFall,
  ``SeLe4n.Kernel.vspaceMapPage_preserves_tableLabelsFollowRoots,
  ``SeLe4n.Kernel.vspaceMapPageCheckedWithShootdownFromStatePerCore_preserves_tableLabelsFollowRoots,
  ``SeLe4n.Kernel.tagFrameMapping_preserves_projection,
  ``SeLe4n.Kernel.mintReplyCapWithCdt_preserves_projection,
  ``SeLe4n.Kernel.irqControlGet_preserves_projection,
  ``SeLe4n.Kernel.irqControlGetFromCap_preserves_projection,
  ``SeLe4n.Kernel.asidPoolAssign_preserves_projection,
  ``SeLe4n.Kernel.asidPoolAssign_rootHidden_of_poolHidden,
  ``SeLe4n.Kernel.asidControlMakePool_preserves_projection,
  ``SeLe4n.Kernel.projectAsidPools_makePool_hidden,
  ``SeLe4n.Kernel.unbindNotification_preserves_projection,
  ``SeLe4n.Kernel.bindNotification_preserves_projection,
  ``SeLe4n.Kernel.bindNotificationChecked_preserves_projection,
  ``SeLe4n.Kernel.tcbBindNotificationArm_checked_preserves_projection,
  ``SeLe4n.Kernel.setThreadCpuAffinityOnCore_preserves_projection,
  ``SeLe4n.Kernel.schedContextYieldToOnCore_lowEquivalent,
  ``SeLe4n.Kernel.yieldOnCore_lowEquivalent,
  ``SeLe4n.Kernel.setPriorityOnCore_preserves_projection,
  ``SeLe4n.Kernel.setMCPriorityOnCore_preserves_projection,
  ``SeLe4n.Kernel.syscallEntryChecked_preserves_projection,
  ``SeLe4n.Kernel.syscallEntryChecked_preserves_projectionOnCore,
  ``SeLe4n.Kernel.syscallEntryChecked_success_perCore_NI,
  ``SeLe4n.Kernel.syscallEntryChecked_success_yields_NI_step,
  ``SeLe4n.Kernel.syscallEntryUnderLockSet_preserves_projectionOnCore,
  ``SeLe4n.Kernel.syscallEntryUnderLockSet_preserves_projectionOnCore_atCore,
  ``SeLe4n.Kernel.syscallEntryUnderLockSet_preserves_projectionOnCore_of_entry]

/-- Enforcement: a checked operation refuses the flows the policy forbids, leaves the state untouched when it does, and is the unchecked operation when the flow is allowed. -/
def enforcementTheorems : List Name := [
  ``SeLe4n.Kernel.bindNotificationChecked_denied_preserves_state,
  ``SeLe4n.Kernel.checkedDispatch_receive_flow_denied,
  ``SeLe4n.Kernel.checkedDispatch_replyRecv_recv_flow_denied,
  ``SeLe4n.Kernel.checkedDispatch_reply_flow_denied_collapses,
  ``SeLe4n.Kernel.cspaceCopyChecked_denied_preserves_state,
  ``SeLe4n.Kernel.cspaceCopyChecked_eq_cspaceCopy_when_allowed,
  ``SeLe4n.Kernel.cspaceCopyChecked_flowDenied,
  ``SeLe4n.Kernel.cspaceMoveChecked_denied_preserves_state,
  ``SeLe4n.Kernel.cspaceMoveChecked_eq_cspaceMove_when_allowed,
  ``SeLe4n.Kernel.endpointReceiveChecked_NI,
  ``SeLe4n.Kernel.endpointReceiveChecked_denied_preserves_state,
  ``SeLe4n.Kernel.endpointReceiveChecked_eq_endpointReceive_when_allowed,
  ``SeLe4n.Kernel.endpointReceiveChecked_flowDenied,
  ``SeLe4n.Kernel.endpointReplyCrossCoreDispatchChecked_eq_unchecked_of_flow,
  ``SeLe4n.Kernel.enforcementSoundness_bindNotificationChecked,
  ``SeLe4n.Kernel.enforcementSoundness_cspaceCopyChecked,
  ``SeLe4n.Kernel.enforcement_sufficiency_bindNotification,
  ``SeLe4n.Kernel.enforcement_sufficiency_cspaceCopy,
  ``SeLe4n.Kernel.enforcement_sufficiency_cspaceMint,
  ``SeLe4n.Kernel.enforcement_sufficiency_cspaceMove,
  ``SeLe4n.Kernel.enforcement_sufficiency_endpointReceive,
  ``SeLe4n.Kernel.enforcement_sufficiency_endpointSend,
  ``SeLe4n.Kernel.enforcement_sufficiency_notificationSignal,
  ``SeLe4n.Kernel.faultDeliverOnCoreChecked_delivered_flows,
  ``SeLe4n.Kernel.notificationSignalChecked_NI,
  ``SeLe4n.Kernel.notificationSignalChecked_denied_preserves_state,
  ``SeLe4n.Kernel.notificationSignalChecked_eq_notificationSignal_when_allowed,
  ``SeLe4n.Kernel.vspaceMapPageCheckedWithFlushFromState_preserves_projection,
  ``SeLe4n.Kernel.bindNotificationChecked_flowDenied_of_threadAbove,
  ``SeLe4n.Kernel.cspaceMintChecked_denied_preserves_state,
  ``SeLe4n.Kernel.cspaceMintChecked_flowDenied,
  ``SeLe4n.Kernel.endpointAdmissionRefusesMixedLabels,
  ``SeLe4n.Kernel.endpointFlowGate_false_of_dstFlowsToSrc_false,
  ``SeLe4n.Kernel.endpointFlowGate_implies_dstFlowsToSrc,
  ``SeLe4n.Kernel.endpointFlowGate_implies_twoWay,
  ``SeLe4n.Kernel.endpointReceiveChecked_flowDenied_of_receiverAbove,
  ``SeLe4n.Kernel.endpointSendChecked_denied_preserves_state,
  ``SeLe4n.Kernel.endpointSendChecked_flowDenied,
  ``SeLe4n.Kernel.enforcementSoundness_cspaceMintChecked,
  ``SeLe4n.Kernel.enforcementSoundness_endpointCallChecked,
  ``SeLe4n.Kernel.enforcementSoundness_endpointReceiveChecked,
  ``SeLe4n.Kernel.enforcementSoundness_endpointReplyChecked,
  ``SeLe4n.Kernel.enforcementSoundness_endpointReplyRecvChecked,
  ``SeLe4n.Kernel.enforcementSoundness_endpointSendChecked,
  ``SeLe4n.Kernel.enforcementSoundness_notificationSignalChecked,
  ``SeLe4n.Kernel.enforcementSoundness_notificationWaitChecked,
  ``SeLe4n.Kernel.notificationFlowGate_backward,
  ``SeLe4n.Kernel.notificationFlowGate_forward,
  ``SeLe4n.Kernel.notificationWaitChecked_flowDenied_of_waiterAbove,
  ``SeLe4n.Kernel.receiveCompletesSignal_false_of_flowDenied,
  ``SeLe4n.Kernel.sendDropsMessage_false_of_flowDenied,
  ``SeLe4n.Kernel.twoWayLabelGate_false_of_backward_false,
  ``SeLe4n.Kernel.checkedDispatch_flowDenied_preserves_state,
  ``SeLe4n.Kernel.checkedDispatch_receive_flow_denied_of_receiverAbove,
  ``SeLe4n.Kernel.donationFlowFromBlockedDonor,
  ``SeLe4n.Kernel.endpointSendChecked_flowDenied_of_endpointAbove,
  ``SeLe4n.Kernel.endpointFlowPolicyWellFormed_no_overrides,
  ``SeLe4n.Kernel.schedContextBindLabelAdmits_flows]

/-- The flow policy and the labelings: the lattice laws, the endpoint and two-way label gates, and the shipped labeling contexts. -/
def policyTheorems : List Name := [
  ``SeLe4n.Kernel.blockedSenderEndpointObjectHigh,
  ``SeLe4n.Kernel.confidentialityFlowsTo_antisymm,
  ``SeLe4n.Kernel.confinedLabelingContext_valid,
  ``SeLe4n.Kernel.defaultLabelingContext_separates_no_threads,
  ``SeLe4n.Kernel.domainFlowsTo_refl,
  ``SeLe4n.Kernel.domainFlowsTo_trans,
  ``SeLe4n.Kernel.endpointFlowCheck_fallback,
  ``SeLe4n.Kernel.endpointFlowCheck_override,
  ``SeLe4n.Kernel.endpointFlowCheck_reflexive,
  ``SeLe4n.Kernel.endpointFlowCheck_transitive,
  ``SeLe4n.Kernel.harnessLabelingContext_threadLabel_public,
  ``SeLe4n.Kernel.integrityFlowsTo_antisymm,
  ``SeLe4n.Kernel.ipcReachableUnder.donationFlow,
  ``SeLe4n.Kernel.isInsecureDefaultContext_uniformFixtureLabelingContext,
  ``SeLe4n.Kernel.kernelTransition_preserves_ifConfigInvariant,
  ``SeLe4n.Kernel.labelingContextValid_is_deployment_requirement,
  ``SeLe4n.Kernel.labelingContextValid_provides_coherence,
  ``SeLe4n.Kernel.schedContextBindLabelAdmits_holderFlows,
  ``SeLe4n.Kernel.asidPoolAssignLabelAdmits_eq,
  ``SeLe4n.Kernel.asidPoolAssignLabelGate_admits,
  ``SeLe4n.Kernel.tcbRegistersLabelGate_read_admits,
  ``SeLe4n.Kernel.tcbRegistersLabelGate_write_admits,
  ``SeLe4n.Kernel.tcbRegistersLabelGate_copy_admits,
  ``SeLe4n.Kernel.objectReadLabelGate_admits,
  ``SeLe4n.Kernel.objectReadLabelGate_refused,
  ``SeLe4n.Kernel.objectReadWriteLabelGate_admits,
  ``SeLe4n.Kernel.objectReadWriteLabelGate_refused,
  ``SeLe4n.Kernel.asidPoolAssign_preserves_asidBindingsLabelled,
  ``SeLe4n.Kernel.asidBindingsLabelled.of_eq,
  ``SeLe4n.Platform.Boot.bootFromPlatformCheckedStartedFor_asidBindingsLabelled,
  ``SeLe4n.Kernel.securityFlowsTo_antisymm,
  ``SeLe4n.Kernel.securityFlowsTo_lattice_verified,
  ``SeLe4n.Kernel.securityFlowsTo_trans,
  ``SeLe4n.Kernel.testLabelingContext_separates_no_real_threads,
  ``SeLe4n.Kernel.twoWayLabelGate_comm,
  ``SeLe4n.Kernel.twoWayLabelGate_of,
  ``SeLe4n.Kernel.twoWayLabelGate_refl,
  ``SeLe4n.Kernel.applyCallDonationOnCore_preserves_donationOwnerFlowsToHolder,
  ``SeLe4n.Kernel.confinedLabelingContext_confines,
  ``SeLe4n.Kernel.descheduledHolderHigh_of_donationOwnerFlowsToHolder,
  ``SeLe4n.Kernel.donationHolderHigh_of_donorHigh,
  ``SeLe4n.Kernel.donationOwnerFlowsToHolder_of_sameSchedContextBindings,
  ``SeLe4n.Kernel.endpointCallCrossCoreDispatchChecked_preserves_donationOwnerFlowsToHolder,
  ``SeLe4n.Kernel.endpointCallCrossCoreDispatch_preserves_donationOwnerFlowsToHolder,
  ``SeLe4n.Kernel.endpointSendCrossCoreDispatchChecked_preserves_donationOwnerFlowsToHolder,
  ``SeLe4n.Kernel.indexPartitionedDeploymentLabeling_separatedThreads,
  ``SeLe4n.Kernel.isInsecureDefaultContext_confinedLabelingContext,
  ``SeLe4n.Kernel.isInsecureDefaultContext_false_implies_real_witness,
  ``SeLe4n.Kernel.securityFlowsTo_refl,
  ``SeLe4n.Kernel.separationWitnessAdmissible_not_idle,
  ``SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreadsFor_donationOwnerFlowsToHolder,
  ``SeLe4n.Kernel.replyRecvOperandArmR_refuses_unchanged,
  ``SeLe4n.Model.KernelError.ofDiscriminant?_retired_declassificationDeniedAtReceiver,
  ``SeLe4n.Kernel.SecurityDomain.ofNat_injective,
  ``SeLe4n.Kernel.TCB.scBindingScCode_of_returnBinding,
  ``SeLe4n.Kernel.confinedLabelingContext_eq_deploymentLabelingContext,
  ``SeLe4n.Kernel.faultContextOfThread_congr,
  ``SeLe4n.Kernel.faultMessage_of_thread_congr,
  ``SeLe4n.Kernel.niStepCoverage_injective,
  ``SeLe4n.Kernel.onCore_pendingPhysicalWrites,
  ``SeLe4n.Kernel.saveOutgoingContext_irqSignalLines,
  ``SeLe4n.Kernel.saveOutgoingContext_machine,
  ``SeLe4n.Kernel.separationWitnessAdmissible_not_reserved,
  ``SeLe4n.Kernel.two_le_separationBoundary]

/-- Authority: a priority or MCP write never exceeds the caller's MCP, a registration needs the write right, and capability operations keep the capability invariant bundle. -/
def authorityTheorems : List Name := [
  ``SeLe4n.Kernel.capabilityInvariantBundle_of_cdt_update,
  ``SeLe4n.Kernel.cdtShrinkingOps_preserve_acyclicity,
  ``SeLe4n.Kernel.cspaceLookupSlot_preserves_capabilityInvariantBundle,
  ``SeLe4n.Kernel.recordUnwrappedBadge_preserves_capabilityInvariantBundle,
  ``SeLe4n.Kernel.lifecycleAuthorityMonotonicity_holds,
  ``SeLe4n.Kernel.mintDerivedCap_rights_attenuated_with_badge_override,
  ``SeLe4n.Kernel.queueOwnership_respected_by_tcbSetSpace,
  ``SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriorityOnCore_authority_bounded,
  ``SeLe4n.Kernel.SchedContext.PriorityManagement.setPriorityOnCore_authority_bounded,
  ``SeLe4n.Kernel.SchedContext.PriorityManagement.validatePriorityAuthority_ok_bounded,
  ``SeLe4n.Kernel.untypedStage_authority_untyped,
  ``SeLe4n.Kernel.untypedStage_lookupSlotCap_authority,
  ``SeLe4n.Kernel.syscallLookupCap_illegalAuthority_of_resolved,
  ``SeLe4n.Kernel.endpointReplyCrossCoreDispatch_preserves_capabilityInvariantBundle,
  ``SeLe4n.Kernel.untypedStage_authority_leaf,
  ``SeLe4n.Kernel.untypedStage_authority_noUntypedBelow]

/-- Address-space isolation: ASID reuse flushes, distinct ASIDs never share a translation, flushes restore TLB consistency, and a mapping is W^X. -/
def addressSpaceTheorems : List Name := [
  ``SeLe4n.Kernel.Architecture.VSpaceRoot_mapPage_wxCompliant,
  ``SeLe4n.Kernel.Architecture.adapterFlushTlbByAsidHw_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.adapterFlushTlbByAsid_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.adapterFlushTlbHw_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.adapterFlushTlbHw_safe,
  ``SeLe4n.Kernel.Architecture.adapterFlushTlb_restores_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.cross_asid_tlb_isolation,
  ``SeLe4n.Kernel.Architecture.pageTableUpdate_full_coherency_default,
  ``SeLe4n.Model.PagePermissions.readOnly_wxCompliant,
  ``SeLe4n.Kernel.Architecture.vspaceMapPageWithFlush_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.vspaceMapPage_then_flush_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.vspaceMapPage_wxCompliant_of_ok,
  ``SeLe4n.Kernel.Architecture.vspaceUnmapPageWithFlush_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.vspaceUnmapPage_fullFlush_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.vspaceUnmapPage_then_flush_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.wxInvariant_fourLayer_defense,
  ``SeLe4n.Kernel.Architecture.hwDescriptor_wxCompliant_bridge,
  ``SeLe4n.Kernel.Architecture.pageTableUnmap_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.tlbConsistent_of_objects_eq]

/-- Observational atomicity: a cross-core operation under its declared lock footprint is invisible to an observer until it commits. -/
def atomicityTheorems : List Name := [
  ``SeLe4n.Kernel.endpointReplyOnCore_observer_atomic,
  ``SeLe4n.Kernel.notificationSignalOnCore_observer_atomic,
  ``SeLe4n.Kernel.notificationWaitOnCore_observer_atomic,
  ``SeLe4n.Kernel.notificationWaitOnCore_thread_observer_atomic,
  ``SeLe4n.Kernel.endpointReplyRecvOnCore_observer_atomic,
  ``SeLe4n.Kernel.endpointCallOnCore_observer_atomic]

/-- Every entry, with the property it is listed under. -/
def securityTheorems : List (String × Name) :=
  (visibleCallerTheorems.map ("visible caller", ·)) ++
  (noninterferenceTheorems.map ("non-interference", ·)) ++
  (enforcementTheorems.map ("enforcement", ·)) ++
  (policyTheorems.map ("flow policy", ·)) ++
  (authorityTheorems.map ("authority", ·)) ++
  (addressSpaceTheorems.map ("address-space isolation", ·)) ++
  (atomicityTheorems.map ("observational atomicity", ·))

/-- The axioms a security theorem may rest on: Lean's own three. -/
def permittedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

run_cmd do
  let env ← getEnv
  let entries := securityTheorems
  if entries.isEmpty then
    throwError "security-theorem census: the registry is empty; the census would pass vacuously."
  let mut seen : NameSet := {}
  for (_, n) in entries do
    if seen.contains n then
      throwError "security-theorem census: `{n}` is listed twice."
    seen := seen.insert n
    let some ci := env.find? n
      | throwError "security-theorem census: `{n}` is not in the environment."
    unless TheoremLiveness.isTheoremInfo ci do
      throwError "security-theorem census: `{n}` is not a theorem."
  -- One walk over every entry decides the census; only a failure walks the
  -- entries one by one, to name the theorem that rests on the axiom.
  let reached ← liftCoreM (TheoremLiveness.axiomsReachedFromAny (entries.toArray.map (·.2)))
  let failed := reached.any (fun a => !permittedAxioms.contains a)
  for (prop, n) in (if failed then entries else []) do
    let axs ← liftCoreM (collectAxioms n)
    for a in axs do
      unless permittedAxioms.contains a do
        throwError "security-theorem census: the {prop} theorem `{n}` rests on `{a}`, \
          which is not one of Lean's three axioms."
  logInfo s!"security-theorem census: {entries.length} theorems, each a theorem resting \
    on Lean's three axioms at most."

end SeLe4n.Testing.SecurityTheoremCensus
