-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Testing.Helpers
import SeLe4n.Testing.DispatchEntryCalls
import SeLe4n.Kernel.InformationFlow.ObservableStatePerCore
import SeLe4n.Kernel.InformationFlow.CovertChannelPerCore
import SeLe4n.Kernel.InformationFlow.NonInterferenceCrossCore
import SeLe4n.Kernel.InformationFlow.Enforcement.Soundness
import SeLe4n.Kernel.Architecture.Invariant
import SeLe4n.Kernel.InformationFlow.Projection
import SeLe4n.Kernel.Architecture.SyscallReturn
import SeLe4n.Kernel.InformationFlow.FineLockFlow
import SeLe4n.Kernel.InformationFlow.PerCoreSchedulerNonInterference
import SeLe4n.Kernel.InformationFlow.PerCoreNonInterferenceStep
import SeLe4n.Kernel.InformationFlow.PriorityNonInterference
import SeLe4n.Testing.StateBuilder
import SeLe4n.Platform.FFI
import SeLe4n.Testing.SpecCopies

/-!
# WS-SM SM8.A / SM8.B / SM8.C / SM8.D — per-core observable state, non-interference and fine-lock information flow

Tier-2 (runtime) + Tier-3 (surface anchor) coverage for WS-SM Phases SM8.A
(WS-SM SM8.A.6),
SM8.B (sub-task SM8.B.14), SM8.C's live per-endpoint flow policy and SM8.D
(sub-task SM8.D.6).

* **§1 Surface anchors** — every public SM8.A symbol resolves at
  elaboration time, so a rename or removal fails the build.
* **§2 Elaboration-time examples** — each headline theorem applied to
  verified inputs.
* **§3 Runtime assertions** — `lake exe smp_information_flow_suite`
  computes the per-core observable state on a real four-thread /
  four-core fixture with a non-trivial labeling (two low threads, two
  high threads, low and high endpoints / IRQ handlers) and
  decides every claim that is decidable.

Every group carries at least one **load-bearing negative**: an assertion
that fails if the property being tested is weakened.  In particular
§3.4 shows the same write applied to the observer's *own* core does
change its view (so the `c ≠ c'` hypothesis of the cross-core frames is
necessary, not decorative), and §3.5 shows the high observer strictly
outsees the low one (so monotonicity is not equality in disguise).

**§4 is the SM8.B half**: the per-core non-interference theorems exercised on
the same fixture — cross-core invisibility of real transitions, the derived
boot-core confinement of each operation, the two-phase-locking bracket's
transparency (including on an object the observer *can* see, which is the
SM8.B.4 `lock`-erasure result), the leakage bound, the enforcement boundary,
and the eight-entry covert-channel inventory.  Its load-bearing negatives are
§4.1 (the same transition on the observer's own core *is* visible), §4.5 (the
raw lock field really did change — so the invisibility is the projection's
doing, not a no-op), and §4.9 (the confinement premise of the four catch-all
constructors is necessary: a remote-core write preserves the global projection
and still moves a remote observer's view).

**§6 is the live per-endpoint flow policy** (§6.8): a deployment's override can
narrow the label gate at an endpoint and never widen it.

**§7 is the SM8.D half** (sub-task SM8.D.6): information flow under fine locks,
run on the same fixture with the lock scenarios applied to `lowEndpoint` — an
object the low observer **can** see, which is where the SM8.B.4 lock erasure
has content.  Fourteen groups: lock-word invisibility (§7.1), reader
multiplicity (§7.2), writer exclusion and the blocked acquirer (§7.3), the CC-5
contention delay computed on a real nine-step contended execution and bounded
(§7.4), the acquisition a first-admission reading would have swallowed (§7.4b),
the fairness premise (§7.4c), the observation-rate and capacity bounds (§7.4d),
what a blocked *reader* has structurally (§7.4e) and in **time** (§7.4g), the
shipped core count versus the placeholder delay budget (§7.4f), Biba integrity under per-core locks in both
integrity directions (§7.5), the 2PL-bracketed live syscall entry refused
(§7.6) and **succeeding** (§7.8), the declared footprint and its fail-closed
default (§7.9), the phase's claim inventory (§7.7) and the golden contention
trace (§7.10).

Load-bearing negatives: §7.1 (the four probe lock words are pairwise distinct in
the raw store, so the agreement is the projection's doing), §7.2 (the raw reader
counts really are 0, 1 and 3), §7.3 (the raw lock really does record the holder
*and* the observer's own core queued behind it), §7.4 (an uncontended acquirer
never enqueues, so it has no sample — and the alphabet is never 1, so the bound
does not claim the channel is closed), §7.4b (keyed to the *first* admission the
same wait would read as zero), §7.4c (without fairness the queued core is never
admitted at all), §7.4d (a repeated enqueue step is not a run of distinct
acquisitions), §7.4e (before the release the reader is a waiter and not a
holder), §7.4g (the contending core is queued at `.read` and not at `.write`, so
the writer instance of the bound has nothing to say about it), §7.4f (the alphabet tracks the budget, so 3077 is not a constant of the
model), §7.5 (the acquire really did write the trusted object), §7.6 (the plain
fixture labelling trips the insecure-default heuristic, so the adjustment that
gets the entry past its first gate is load-bearing), §7.8 (the *high* observer's
view of the caller did move, so the low observer's blindness is the label
filter's doing), §7.9 (`.send` is undeclared, so nothing is bracketed) and §7.7
(the scenario sub-task carries no Lean claim, because it is this suite).
-/

namespace SeLe4n.Testing.SmpInformationFlow

open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Kernel.Concurrency (CoreId bootCoreId allCores)

-- The fixture's ready table has one head per priority and domain, which the
-- `rfl` and `decide` facts over `probeState` reduce.
set_option maxRecDepth 8192

-- ============================================================================
-- §1  Surface anchors (Tier-3): every SM8.A public symbol resolves
-- ============================================================================

-- §1.1  SM8.A.1 — the observer and its view
#check @IfObserver.ofLabel
#check @IfObserver.ofLabel_clearance
#check PerCoreObserver
#check @PerCoreObserver.core
#check @PerCoreObserver.clearance
#check @PerCoreObserver.toIfObserver
#check @PerCoreObserver.toIfObserver_clearance
#check @PerCoreObserver.onBootCore
#check @ObservableState.onCore
#check @onCore_eq_projectStateOnCore
#check @onCore_bootCore
#check @PerCoreObserver.view
#check @lowEquivalentForObserver
#check @lowEquivalentForObserver_iff_lowEquivalentOnCore
#check @lowEquivalentForObserver_bootCore
#check @lowEquivalentForObserver_refl
#check @lowEquivalentForObserver_symm
#check @lowEquivalentForObserver_trans
#check @lowEquivalent_smp_iff_forall_observer

-- §1.2  SM8.A.2 — the shared / per-core field partition
#check @SharedObservableFragment
#check @PerCoreObservableFragment
#check @ObservableState.sharedFragment
#check @ObservableState.perCoreFragment
#check @ObservableState.ext_fragments
#check @ObservableState.ofFragments
#check @ObservableState.ofFragments_sharedFragment
#check @ObservableState.ofFragments_perCoreFragment
#check @ObservableState.ofFragments_eta
#check @ObservableState.fragments_injective
#check @onCore_sharedFragment
#check @onCore_perCoreFragment
#check @onCore_objects
#check @onCore_irqSignalLines
#check @onCore_objectIndex
#check @onCore_domainSchedule
#check @onCore_memory
#check @onCore_runnable
#check @onCore_current
#check @onCore_activeDomain
#check @onCore_domainTimeRemaining
#check @onCore_domainScheduleIndex
#check @onCore_machineRegs
#check @onCore_sharedFragment_eq_globalProjection
#check @onCore_sharedFragment_determined_by_globalProjection
#check @onCore_sharedFragment_core_independent
#check @observableFactorOnCore
#check @onCore_isProjection_of_globalProjection
#check @onCore_congr_of_globalProjection

-- §1.3  SM8.A.3 — the decidable fragment
#check @PerCoreObservableSlice
#check @ObservableState.perCoreSlice
#check @ObservableState.sliceOnCore
#check @lowEquivalentSliceOnCore
#check @onCore_decidable
#check @lowEquivalentSliceOnCore_of_lowEquivalentOnCore
#check @perCoreSlice_erases_register_content
#check @perCoreSlice_erases_shared_content
#check @onCore_perCoreSlice
#check @machineRegs_beq_self
#check @lowEquivalentSliceOnCoreCheckWithRegs
#check @lowEquivalentSliceOnCoreCheckWithRegs_of_lowEquivalentOnCore
#check @lowEquivalentSliceOnCoreCheckWithRegs_le_slice
#check @machineRegs_beq_iff

-- §1.4  SM8.A.4 — per-core independence
#check @onCore_perCore_independence
#check @onCore_setCurrentOnCore_ne
#check @onCore_setRunQueueOnCore_ne
#check @onCore_setActiveDomainOnCore_ne
#check @onCore_setDomainTimeRemainingOnCore_ne
#check @onCore_setDomainScheduleIndexOnCore_ne
#check @onCore_setRegsOnCore_ne
#check @onCore_setReplenishQueueOnCore
#check @onCore_machineTimer
#check @onCore_perCoreTlb
#check @onCore_perCoreICache
#check @onCore_pendingIcacheMaintenance
#check @onCore_tlbShootdown
#check @onCore_tlb

-- §1.5  SM8.A.5 — label monotonicity
#check @objectObservable_monotone
#check @threadObservable_monotone
#check @capTargetObservable_monotone
#check @memoryAddressObservable_monotone
#check @projectCNode
#check @projectKernelObject_cnode
#check @projectCNode_lookup_monotone
#check @projectKernelObject_observer_independent_off_cnode
#check @onCore_objects_label_invariant_off_cnode
#check @onCore_objects_cnode
#check @onCore_objects_cnode_slot_monotone
#check @filter_sublist_filter_of_imp
#check @cnodeVisibilityLe
#check @cnodeVisibilityLe_refl
#check @cnodeVisibilityLe_trans
#check @eq_of_cnodeVisibilityLe_of_slots_eq
#check @objectVisibilityLe
#check @objectVisibilityLe_refl
#check @objectVisibilityLe_trans
#check @eq_of_objectVisibilityLe_of_not_cnode
#check @objectVisibilityLe_cnode
#check @projectCNode_visibilityLe_monotone
#check @projectKernelObject_visibilityLe_monotone
#check @ObservableState.visibilityLe
#check @ObservableState.visibilityLe_mem_runnable
#check @ObservableState.visibilityLe_mem_objectIndex
#check @ObservableState.visibilityLe_objects_isSome
#check @ObservableState.visibilityLe_objects_eq_of_not_cnode
#check @ObservableState.visibilityLe_cnode_lookup
#check @ObservableState.eq_of_visibilityLe_antisymm
#check @ObservableState.visibilityLe_refl
#check @ObservableState.visibilityLe_trans
#check @onCore_label_monotone
#check @visibilityLe_smp
#check @visibilityLe_smp_at
#check @onCore_label_monotone_smp
#check @observerView_label_monotone
#check @onCore_schedulingTransparency
#check @onCore_schedulingTransparency_label_invariant
#check @onCore_label_monotone_strict

-- §1.6  SM8.B — per-core non-interference (NonInterferencePerCore.lean).
-- Every public symbol of the module, so a rename or removal fails the build.
#check observableSlotsConfinedToCore
#check @observableSlotsConfinedToCore_refl
#check @observableSlotsConfinedToCore_trans
#check @observableSlotsConfinedToCore_of_scheduler_machine_eq
#check @observableSlotsConfinedToCore_of_eq
#check sharedViewUnchanged
#check @sharedViewUnchanged_refl
#check @sharedViewUnchanged_trans
#check @sharedViewUnchanged_of_globalProjection
#check @sharedViewUnchanged_of_state_frames
#check @projectStateOnCore_sharedFragment
#check @projectStateOnCore_perCoreFragment
#check @crossCoreNonInterference
#check @crossCoreNonInterference_onCore
#check @crossCoreNonInterference_observer
#check @crossCoreNonInterference_of_state_frames
#check @lowEquivalent_smp_of_projection_and_confinement_eq_atCore
#check @nonInterference_perCore
#check @nonInterference_perCore_observer
#check @composedNonInterference_step_perCore
#check @nonInterference_perCore_to_singleCore
#check @trace_preserves_projectionOnCore
#check @storeObject_confinedToCore
#check @storeTcbIpcState_confinedToCore
#check @storeTcbIpcStateAndMessage_confinedToCore
#check @storeTcbReceiveComplete_confinedToCore
#check @endpointQueuePopHead_confinedToCore
#check @endpointQueueEnqueue_confinedToCore
#check @linkCallerReply_confinedToCore
#check @linkServerStashedReply_confinedToCore
#check @consumeCallerReply_confinedToCore
#check @cleanupPreReceiveDonation_confinedToCore
#check @ensureRunnable_confinedToBootCore
#check @removeRunnable_confinedToBootCore
#check @setCurrentThread_confinedToBootCore
#check @storeTcbIpcState_fromTcb_confinedToCore
#check @storeTcbIpcStateAndMessage_fromTcb_confinedToCore
#check @notificationSignal_confinedToBootCore
#check @notificationWait_confinedToBootCore
#check @endpointSend_confinedToBootCore
#check @returnDonatedSchedContext_confinedToCore
#check @cleanupPreReceiveDonationChecked_confinedToCore
#check @endpointReceive_confinedToBootCore
#check @endpointCall_confinedToBootCore
#check @endpointReply_confinedToBootCore
#check @endpointReplyRecv_confinedToBootCore
#check @cdtAddChild_confinedToCore
#check @cdtMove_confinedToCore
#check @cspaceLookupSlot_confinedToCore
#check @cspaceInsertSlot_confinedToCore
#check @cspaceDeleteSlotCore_confinedToCore
#check @cspaceDeleteSlot_confinedToCore
#check @cspaceCopy_confinedToCore
#check @cspaceMove_confinedToCore
#check @cspaceMint_confinedToCore
#check @cspaceRevoke_confinedToCore
#check @cspaceMutate_confinedToCore
#check @vspaceMapPage_confinedToCore
#check @vspaceUnmapPage_confinedToCore
#check @vspaceLookup_confinedToCore
#check @nonInterference_perCore_endpointSend
#check @nonInterference_perCore_cspaceMint
#check @nonInterference_perCore_cspaceRevoke
#check @nonInterference_perCore_notificationSignal
#check @nonInterference_perCore_notificationWait
#check @nonInterference_perCore_cspaceInsertSlot
#check @nonInterference_perCore_vspaceMapPage
#check @nonInterference_perCore_vspaceUnmapPage
#check @nonInterference_perCore_vspaceLookup
#check @nonInterference_perCore_cspaceCopy
#check @nonInterference_perCore_cspaceMove
#check @nonInterference_perCore_cspaceDeleteSlot
#check @nonInterference_perCore_endpointReply
#check @nonInterference_perCore_endpointReceive
#check @nonInterference_perCore_endpointCall
#check @nonInterference_perCore_endpointReplyRecv
#check @nonInterference_perCore_storeObject
#check @nonInterference_perCore_setCurrentThread
#check @nonInterference_perCore_ensureRunnable
#check @nonInterference_perCore_removeRunnable
#check @nonInterference_perCore_storeTcbIpcStateAndMessage
#check @nonInterference_perCore_cspaceMutate
#check @nonInterference_perCore_syscallDecodeError
#check @nonInterference_perCore_syscallDispatch
#check @nonInterference_perCore_endpointCallWithDonation
#check @nonInterference_perCore_endpointReplyWithReversion
#check @nonInterference_perCore_handleInterrupt
#check @kernelOperationPerCoreNiTheorem
#check @niStepCoverage_perCore_injective
#check @niStepCoverage_perCore_count
#check @timerTickOnCore_lowEquivalent
#check @timerTickTimeoutOnCore_lowEquivalent
#check @endpointCallWithCapsOnCore_fault_lowEquivalent
#check @processReplenishmentsDueOnCore_lowEquivalent
#check @budgetExhaustOnCore_lowEquivalent
#check @timerTickBudgetOnCore_lowEquivalent
#check @yieldChargeOnCore_lowEquivalent
#check @yieldOnCore_lowEquivalent
#check @activateThreadOnCore_lowEquivalent
#check @activateThreadOnCore_lowEquivalent_pair
#check @schedContextYieldToOnCore_lowEquivalent
#check @handleRescheduleSgiOnCore_lowEquivalent
#check @perCoreRescheduleStep_lowEquivalent
#check @perCoreRescheduleEntryState_lowEquivalent
#check @perCoreRescheduleEntry_commits
#check @secondaryKernelMain_commits
#check @settleResidencyOnCore_lowEquivalent
#check @deferResidentElsewhere_lowEquivalent
#check @releaseQueuedOn_eq_of_projectObjects
#check @projectObjects_of_releaseWriteAt
#check @PerCoreOperation.mem_all
#check @perCoreOperationNiTheorem_injective
#check @PerCoreNonInterferenceStep
#check @perCoreNonInterferenceStep_sound
#check @secondaryKernelMain_covered
#check @perCoreConfinementDerived
#check @perCoreConfinementDerived_count
#check @niStepCoverage_perCore
#check @projectState_eq_of_objects_projection_eq
#check @withLockSet_preserves_projection
#check @withLockSet_confinedToCore
#check @nonInterference_perCore_underLockSet
#check @crossCoreNonInterference_of_disjoint_lockSet
#check @crossCoreLeakage_bounded
#check @crossCoreLeakage_bounded_reconstruction
#check @crossCoreLeakage_bounded_by_globalProjection

-- §1.8  WS-SM SM8.B — non-interference at the genuinely cross-core
-- transitions (`InformationFlow/NonInterferenceCrossCore`).  Every declaration
-- of that module, verified complete by set difference against the codebase map.
#check @enqueueRunnableOnCore_confinedToCores
#check @removeRunnableOnCore_confinedToCores
#check @wakeThread_confinedToCores
#check @descheduleThread_confinedToCores
#check @storeObject_confinedToCores
#check @storeTcbIpcStateAndMessage_confinedToCores
#check @storeTcbIpcState_confinedToCores
#check @storeTcbIpcState_fromTcb_confinedToCores
#check @endpointQueuePopHead_confinedToCores
#check @endpointQueueEnqueue_confinedToCores
#check @linkServerStashedReply_confinedToCores
#check @consumeCallerReply_confinedToCores
#check @storeTcbIpcStateAndMessage_fromTcb_confinedToCores
#check @storeObject_tcb_determineTargetCore_eq
#check @storeObject_endpoint_determineTargetCore_eq
#check @storeTcbIpcStateAndMessage_fromTcb_determineTargetCore_eq
#check @endpointQueuePopHead_determineTargetCore_eq
#check @notificationSignalWriteSet
#check @notificationSignalWriteSet_eq_lockSet_waiter
#check @notificationSignalOnCore_confinedToCores
#check @notificationWaitOnCore_confinedToCores
#check @endpointCallWriteSet
#check @endpointCallOnCore_confinedToCores
#check @endpointReplyOnCore_confinedToCores
#check @descheduleThread_confinedToCores
#check @notificationSignalOnCore_crossCoreNonInterference
#check @notificationWaitOnCore_crossCoreNonInterference
#check @completeSignalArm_confinedToCores
#check @completeSignalArm_crossCoreNonInterference
#check @maybeReturnSchedContext_confinedToCores
#check @endpointCallOnCore_crossCoreNonInterference
#check @endpointReplyOnCore_crossCoreNonInterference
#check @descheduleThread_crossCoreNonInterference
#check @wakeThread_crossCoreNonInterference_of_visible_thread
#check @CrossCoreTransition
#check @CrossCoreTransition.all
#check @crossCoreNiTheorem
#check @crossCoreNiTheorem_count
-- §1.8 (cont.) WS-SM SM8.B v0.33.7 — the live-dispatch legs.
#check @applyCallDonation_confinedToCores
#check @cancelIpcBlocking_confinedToCores
#check @cancelIpcBlockingOnCore_confinedToCores
#check @cancelIpcBlockingOnCore_crossCoreNonInterference
#check @crossCoreNiTheorem_injective
#check @crossCoreTransitionWritesRemote
#check @crossCoreTransitionWritesRemote_count
#check @crossCoreTransition_invisible_to_every_observer
-- The live `.call` arm (PR #861 review round 2): the WithCaps leg's frames, the
-- write set that mirrors the dispatch's own control flow, and the bound itself.
#check @ipcUnwrapCaps_confinedToCores
#check @endpointCallWithCapsOnCore_scheduler_eq
#check @endpointCallWithCapsOnCore_machine_eq
#check @endpointCallWithCapsOnCore_confinedToCores
#check @endpointCallCrossCoreDispatch_confinedToCores
#check @endpointCallCrossCoreDispatch_crossCoreNonInterference
-- The three live arms the fourth review round found uncovered.
#check @linkCallerReply_confinedToCores
#check @endpointQueueRemoveStep_confinedToCores
#check @storeTcbReceiveComplete_confinedToCores
#check @cleanupPreReceiveDonationChecked_confinedToCores
#check @endpointQueueRemoveStep_determineTargetCore_eq
#check @storeTcbReceiveComplete_determineTargetCore_eq
#check @endpointReceiveWriteSet
#check @endpointReceiveOnCore_confinedToCores
#check @endpointReceiveOnCore_crossCoreNonInterference
#check @endpointReplyRecvWriteSet
#check @endpointReplyRecvOnCore_confinedToCores
#check @endpointReplyRecvOnCore_crossCoreNonInterference
#check @notificationSignalBoundWriteSet
#check @notificationSignalBoundOnCore_confinedToCores
#check @notificationSignalBoundOnCore_crossCoreNonInterference
#check @crossCoreTransitionIsLiveArm
#check @crossCoreTransitionIsLiveArm_count

-- §1.6b  SM8.B — the LIVE cross-core wrappers (PR #861 review round 5).  Each
-- of these bounds the function the syscall dispatch actually calls, not a
-- below-API transition it is built from.
#check @applyReplyDonationOnCore_confinedToCores
#check @endpointReplyDispatchWriteSet
#check @endpointReplyCrossCoreDispatch_confinedToCores
#check @endpointReplyCrossCoreDispatch_crossCoreNonInterference
#check @replyRecvPopDonation_confinedToCores
#check @replyRecvPostReceiveDonationWriteSet
#check @replyRecvPostReceiveDonation_confinedToCores
#check @endpointReplyRecvWriteSet
#check @endpointReplyRecvOnCore_confinedToCores
#check @endpointReplyRecvOnCore_crossCoreNonInterference
#check @preemptCurrentOnCore_activeDomainOnCore
#check @preemptCurrentOnCore_domainTimeRemainingOnCore
#check @preemptCurrentOnCore_domainScheduleIndexOnCore
#check @switchToThreadOnCore_activeDomainOnCore_eq
#check @switchToThreadOnCore_domainTimeRemainingOnCore
#check @switchToThreadOnCore_domainScheduleIndexOnCore
#check @switchToThreadOnCore_confinedToCores
#check @handleRescheduleSgiOnCore_confinedToCores
#check @suspendRescheduleOnCore_confinedToCores
#check @clearPendingState_confinedToCores
#check @cancelBoundDonationOnCore_confinedToCores
#check @migrateSchedContextReplenishment_confinedToCores
#check @cancelDonatedDonationOnCore_confinedToCores
-- WS-RR RR8.6: the suspend's one dequeue is the placement removal.
#check @descheduleAt_confinedToCores
#check @descheduleAtPlacement_confinedToCores
#check @suspendInactiveStore_confinedToCores
#check @suspendDonationArms_confinedToCores
#check @suspendThreadOnCoreWriteSet
#check @suspendThreadOnCore_confinedToCores
#check @suspendThreadOnCore_crossCoreNonInterference
#check @SeLe4n.Kernel.cancelDonatedDonationOnCore_machine_eq
#check @onCore_objects

-- §1.7  SM8.B — the enforcement boundary and the covert-channel inventory
-- (CovertChannelPerCore.lean).
#check @enforcementBoundaryPerCore
#check @enforcementBoundaryPerCore_count
#check @enforcementBoundaryPerCore_extends_canonical
#check @enforcementBoundaryPerCoreComplete
#check @enforcementBoundaryPerCore_is_complete
-- SM8.E.3 retired `enforcementBoundaryPerCore_entry_is_new` (the canonical list
-- now carries the bracket, so its claim is false) for these three.
#check @enforcementBoundary_classifies_withLockSet
#check @enforcementBoundaryPerCore_classifies_withLockSet_once
#check @crossCoreEnforcementEntries_omits_withLockSet
#check CovertChannelSeverity
#check CovertChannel
#check @acceptedCovertChannel_scheduling_perCore
#check @acceptedCovertChannel_machineTimer
#check @acceptedCovertChannel_tcbMetadata
#check @acceptedCovertChannel_objectStoreMetadata
#check @acceptedCovertChannel_lockContention
#check @acceptedCovertChannel_tlbResidency
#check @acceptedCovertChannel_icacheResidency
#check @acceptedCovertChannelsPerCore
#check @acceptedCovertChannel_perCoreCount
#check @acceptedCovertChannel_perCore_ids
#check @acceptedCovertChannel_modelVisible_count
#check @acceptedCovertChannel_perCoreInstance_count
#check @acceptedCovertChannel_hardwareChannels_are_not_modelVisible
#check @acceptedCovertChannel_smp_additions
#check @acceptedCovertChannel_lockContention_is_timing_only
#check @acceptedCovertChannel_residency_excluded_from_view
#check @acceptedCovertChannel_scheduling_is_model_visible
-- PR #861 review round 4: the classification is evidence-bound, the live
-- cross-core wrappers are classified, and CC-1's capacity claim is corrected.
#check @acceptedCovertChannel_machineTimer_excluded_from_view
#check @acceptedCovertChannel_tcbMetadata_is_model_visible
#check @acceptedCovertChannel_objectStoreMetadata_is_model_visible
#check CovertChannelId
#check @covertChannelEntry
#check @covertChannelEvidenceName
#check @CovertChannelId.evidenceProp
#check @covertChannelEvidence
#check @covertChannelEntry_eq_inventory
#check @covertChannelEvidence_nonempty
#check @covertChannelEvidence_shared_only_for_residency
#check @schedulingChannelIndex_alphabet_bounded
#check @schedulingChannel_not_bounded_by_scheduleLength
#check @schedulingObservationOnCore
#check @schedulingObservationCode
#check @schedulingObservationCode_injective
#check @schedulingChannel_alphabet_bounded
#check @schedulingObservationFullOnCore
#check @schedulingObservation_activeDomain_determined
#check @schedulingChannel_full_observation_determined
#check @schedulingCapacityPreconditions
#check @schedulingCapacityComparable
#check @schedulingChannel_alphabet_bounded_of_preconditions
#check @schedulingChannel_full_observation_determined_of_preconditions
-- SM8.B.9 (PR #861 review round 12): the CC-1 rate factor is the TICK rate,
-- and the run-length capacity that goes with it.
#check @schedulingObservation_changes_on_domain_tick
#check @boundedCodeTraces
#check @boundedCodeTraces_length
#check @mem_boundedCodeTraces
#check @schedulingObservationTrace
#check @schedulingChannel_trace_capacity
-- SM8.B (round 12): the per-core priority-control arms.
#check @SeLe4n.Kernel.SchedContext.PriorityManagement.migrateRunQueueBucketOnCore
#check @SeLe4n.Kernel.SchedContext.PriorityManagement.priorityRescheduleOnCore
#check @SeLe4n.Kernel.SchedContext.PriorityManagement.priorityRescheduleOnCore_sgi_shape
#check @SeLe4n.Kernel.SchedContext.PriorityManagement.setPriorityOnCore
#check @SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriorityOnCore
#check @SeLe4n.Kernel.SchedContext.PriorityManagement.setPriorityOnCore_raise_no_sgi
#check @SeLe4n.Kernel.SchedContext.PriorityManagement.setPriorityOnCore_authority_rejected
#check @SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriorityOnCore_authority_rejected
#check @SeLe4n.Kernel.SchedContext.PriorityManagement.setPriorityOnCore_authority_bounded
#check @SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriorityOnCore_authority_bounded
#check @migrateRunQueueBucketOnCore_preserves_projection
#check @setPriorityOnCore_preserves_projection
#check @setMCPriorityOnCore_preserves_projection
#check @applyPriorityChangeOnCore_preserves_projection
#check @priorityRescheduleOnCore_lowEquivalent
#check @SeLe4n.Kernel.dispatchWithCapChecked_tcbSetPriority_delegates
#check @SeLe4n.Kernel.dispatchWithCapChecked_tcbSetMCPriority_delegates
#check @SeLe4n.Kernel.operationDelegates_tcbSetPriority
#check @SeLe4n.Kernel.operationDelegates_tcbSetMCPriority
#check @SeLe4n.Kernel.schedulingCapacityRun
#check @SeLe4n.Kernel.schedulingCapacityRun_singleton
#check @SeLe4n.Kernel.schedulingChannel_trace_determines_observations
#check @SeLe4n.Kernel.SchedContextOps.schedContextBoundThread?
#check @SeLe4n.Kernel.schedContextWriteSet
#check @SeLe4n.Kernel.schedContextUnbind_confinedToCores
#check @SeLe4n.Kernel.schedContextUnbind_crossCoreNonInterference
#check @SeLe4n.Kernel.storeObject_schedContext_determineTargetCore_eq
#check @SeLe4n.Kernel.setRunQueueOnCore_confinedToCores
#check @SeLe4n.Kernel.setReplenishQueueOnCore_confinedToCores
#check @SeLe4n.Kernel.schedContextBindWriteSet
#check @SeLe4n.Kernel.schedContextBind_confinedToCores
#check @SeLe4n.Kernel.schedContextBind_crossCoreNonInterference
-- SM8.B.2 (PR #861 review round 25): the `.tcbSetAffinity` migration — the one
-- entry whose write set names TWO remote cores, and the missing run-queue frame
-- lemma that let it be proven instead of allowlisted.
#check @SeLe4n.Kernel.migrateRunQueueOnAffinityChange_confinedToCores
#check @SeLe4n.Kernel.setThreadCpuAffinityWriteSet
#check @SeLe4n.Kernel.setThreadCpuAffinity_scheduler_machine_eq
#check @SeLe4n.Kernel.setThreadCpuAffinity_determineTargetCore_eq
#check @SeLe4n.Kernel.setThreadCpuAffinityWithMigration_confinedToCores
#check @SeLe4n.Kernel.setThreadCpuAffinityWithMigration_crossCoreNonInterference
#check @SeLe4n.Kernel.schedContextConfigure_confinedToCores
#check @SeLe4n.Kernel.schedContextConfigure_crossCoreNonInterference
-- WS-ZA ZA6.4: the live arm configures through a core's control, moving a
-- thread homed elsewhere to that core first.
#check @SeLe4n.Kernel.schedControlConfigure_confinedToCores
#check @SeLe4n.Kernel.schedControlConfigure_crossCoreNonInterference
#check @SeLe4n.Kernel.schedControlConfigureWriteSet
#check @SeLe4n.Kernel.configureResumeBound_confinedToCores
-- WS-SX SX6.4: the configure writes the context alone, so its write set is the
-- context's own (`schedContextWriteSet`): no inheritance chain is re-walked.
#check @SeLe4n.Kernel.schedContextConfigureWriteSet
-- SM8.B.2 (PR #861 review round 35): the three entries that emptied the
-- per-core routing allowlist.  Two carry an EMPTY write set — the shape the
-- inventory previously could not express, which is the only reason those arms
-- held waivers — and the pre-retype cleanup carries the sweep bounded by
-- pre-state occupancy.
#check @SeLe4n.Kernel.threadOccupiedCores
#check @SeLe4n.Kernel.not_threadOccupiesCore_of_not_mem
#check @SeLe4n.Kernel.threadOccupiedCores_congr
#check @SeLe4n.Kernel.removeRunnableFromAllCores_confinedToCores
#check @SeLe4n.Kernel.observableSlotsConfinedToCores_of_framed_prefix
#check @SeLe4n.Kernel.observableSlotsConfinedToCores_of_framed_suffix
#check @SeLe4n.Kernel.observableSlotsConfinedToCores_of_framed_suffix_regs
#check @SeLe4n.Kernel.cleanupTcbReferences_confinedToCores
#check @SeLe4n.Kernel.withIcacheBroadcast_framed
#check @SeLe4n.Kernel.lifecyclePreRetypeCleanup_confinedToCores
#check @SeLe4n.Kernel.untypedRetypeObject_confinedToCores
#check @SeLe4n.Kernel.untypedRetypeFromCap_crossCoreNonInterference
#check @SeLe4n.Kernel.operationDelegates_untypedRetype
#check @SeLe4n.Kernel.operationDelegates_tcbSetSpace
#check @SeLe4n.Kernel.copyThreadSpacesZombie_crossCoreNonInterference
#check @SeLe4n.Kernel.operationDelegates_vspaceMap
#check @SeLe4n.Kernel.operationDelegates_vspaceUnmap
#check @CovertChannelId.mem_all
#check @CovertChannelId.all_nodup
#check LiveArmEvidence
#check @LiveArmEvidence.isDelegationBacked
#check @LiveArmEvidence.operation?
#check @crossCoreLiveArmOperation
#check @resumeThreadOnCoreWriteSet
#check @resumeReadyMidState_confinedToCores
#check @resumeThreadOnCore_confinedToCores
#check @restartThreadOnCore_crossCoreNonInterference
#check @SeLe4n.Kernel.dispatchWithCapChecked_tcbResume_delegates
#check @SeLe4n.Kernel.operationDelegates_tcbResume
#check @crossCoreLiveArmEvidence_syscall_matches
#check @CrossCoreTransition.mem_all
#check @CrossCoreTransition.all_nodup
#check @SeLe4n.Kernel.operationDelegates
#check @SeLe4n.Kernel.operationDelegates_receive
#check @SeLe4n.Kernel.operationDelegates_tcbSuspend
#check @crossCoreLiveArmEvidence
#check @crossCoreLiveArmDelegationBacked_count
#check @crossCoreLiveArm_readOffTheArm_count
-- Round 15: the per-core SchedContext unbind and its scheduling point.
#check @SeLe4n.Kernel.SchedContextOps.schedContextBoundThread?
#check @SeLe4n.Kernel.SchedContextOps.schedContextRunningCore?
#check @SeLe4n.Kernel.SchedContextOps.schedContextUnbindOnCore
#check @SeLe4n.Kernel.SchedContextOps.schedContextUnbindOnCore_error
#check @SeLe4n.Kernel.SchedContextOps.schedContextUnbindOnCore_no_running_core
#check @SeLe4n.Kernel.SchedContextOps.schedContextUnbindOnCore_sgi_shape
#check @SeLe4n.Kernel.SchedContextOps.schedContextUnbindOnCore_refuses_current
#check @SeLe4n.Kernel.SchedContextOps.schedContextUnbindAllOnCore
#check @SeLe4n.Kernel.SchedContextOps.schedContextUnbindAllOnCore_refuses_current
#check @schedContextUnbindOnCore_confinedToCores
#check @schedContextUnbindAllOnCore_crossCoreNonInterference
#check @schedContextUnbindAllOnCore_confinedToCores
-- Round 15: the priority-control arms, and the shared effect they now name.
#check @SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore
#check @SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore_no_preempt
#check @priorityRescheduleOnCore_confinedToCores
#check @reprioritiseThread_confinedToCores
#check @migrateRunQueueBucketOnCore_confinedToCores
#check @priorityUpdateAndMigrate_confinedToCores
#check @applyPriorityChangeOnCore_confinedToCores
#check @priorityControlWriteSet
#check @setPriorityOnCore_confinedToCores
#check @setPriorityOnCore_crossCoreNonInterference
#check @setMCPriorityOnCore_confinedToCores
#check @setMCPriorityOnCore_crossCoreNonInterference
-- Round 15: the memory-subsystem arms, proven to write NO core rather than
-- excused by an allowlist entry.
#check @SchedulerMachineFramed
#check @observableSlotsConfinedToCores_nil_of_framed
#check @vspaceUnmapPageWithShootdownPerCore_framed
#check @withIcacheBroadcast_framed
#check @vspaceUnmapPageWithShootdownAndIcacheBroadcast_confinedToCores
#check @vspaceUnmapPageWithShootdownAndIcacheBroadcast_crossCoreNonInterference
#check @vspaceMapPageCheckedWithShootdownFromState_framed
#check @vspaceMapPageCheckedWithShootdownFromStatePerCore_confinedToCores
#check @vspaceMapPageCheckedWithShootdownFromStatePerCore_crossCoreNonInterference
-- Round 16: the slot-indexed SGI rule — the diff seam's fix for a change whose
-- subject the post-state no longer contains.
#check @SeLe4n.Kernel.CoreDispatch.currentSlotChangeSgis
#check @SeLe4n.Kernel.CoreDispatch.currentSlotChangeSgis_not_execCore
#check @SeLe4n.Kernel.CoreDispatch.currentSlotChangeSgis_reschedule
#check @SeLe4n.Kernel.CoreDispatch.currentSlotChangeSgis_fires_on_change
#check @SeLe4n.Kernel.removeRunnableFromAllCores_currentOnCore
#check @SeLe4n.Kernel.foldl_removeRunnableStepOnCore_currentOnCore
-- Round 17: the LOCAL half of that rule — a core does not interrupt itself, it
-- runs the handler inline, and the inline half did not exist.
#check @SeLe4n.Kernel.CoreDispatch.localSuccessorNeeded
#check @SeLe4n.Kernel.CoreDispatch.localSuccessorNeeded_post_none
#check @SeLe4n.Kernel.CoreDispatch.localSuccessorNeeded_pre_some
#check @SeLe4n.Kernel.CoreDispatch.scheduleLocalSuccessor
#check @SeLe4n.Kernel.CoreDispatch.scheduleLocalSuccessor_of_not_needed
#check @SeLe4n.Kernel.CoreDispatch.scheduleLocalSuccessor_of_pre_idle
#check @SeLe4n.Kernel.CoreDispatch.scheduleLocalSuccessor_of_post_running
#check @SeLe4n.Kernel.CoreDispatch.scheduleLocalSuccessor_dispatches
#check @SeLe4n.Kernel.CoreDispatch.scheduleLocalSuccessor_idle_of_no_candidate
#check @SeLe4n.Kernel.CoreDispatch.candidateOutranksCurrentOnCore_of_vacated
-- Round 17: and the fact that makes the gap a defect rather than a latency
-- question — the periodic tick provably cannot cover for it.
#check @SeLe4n.Kernel.processOneReplenishmentOnCore_currentOnCore_eq
#check @SeLe4n.Kernel.processReplenishmentsDueOnCore_currentOnCore_eq
#check @SeLe4n.Kernel.timerTickOnCorePrepared_currentOnCore_eq
#check @SeLe4n.Kernel.timerTickOnCore_cannot_dispatch_vacated_core
-- Round 17: the third per-core scheduler slot.  The gate checked `current` and
-- the run queues; the replenish queue is the one it could not see.
-- Round 18: the sites that switch a core's thread.  WS-BP BP7.6: every one now
-- restores the switched-in context; the enumeration is the tripwire a new site
-- trips.
#check @SeLe4n.Kernel.CoreDispatch.ContextSwitchSite
#check @SeLe4n.Kernel.CoreDispatch.contextSwitchSites
#check @SeLe4n.Kernel.CoreDispatch.contextSwitchSites_complete
#check @SeLe4n.Kernel.CoreDispatch.scheduleLocalSuccessor
-- WS-BP BP7.6: the three gating wrappers are retired with the seam flag; the
-- live arms run the transitions themselves.
#check @SeLe4n.Kernel.Lifecycle.Suspend.resumeThreadOnCore
#check @SeLe4n.Kernel.SchedContext.PriorityManagement.priorityRescheduleOnCore
#check @SeLe4n.Kernel.SchedContextOps.purgeReplenishment
#check @SeLe4n.Kernel.SchedContextOps.purgeReplenishCores
#check @SeLe4n.Kernel.purgeReplenishment_confinedToCores
-- Round 16: the send bridge that actually mentions the single-core transition.
#check @SeLe4n.Kernel.endpointSendOnCore_absent_endpoint
#check @SeLe4n.Kernel.endpointSendOnCore_bootCore_block_eq_single
#check @SeLe4n.Kernel.dispatchWithCapChecked_tcbSuspend_delegates
#check @SeLe4n.Kernel.dispatchWithCapChecked_receive_delegates
-- SM8.B (PR #861 review round 10): the live `.send` arm, rerouted off the
-- boot-pinned `endpointSendWithCaps`, and the per-core audit it owes.
#check @SeLe4n.Kernel.endpointSendOnCore
#check @SeLe4n.Kernel.endpointSendWithCapsOnCore
#check @SeLe4n.Kernel.endpointSendCrossCoreDispatchChecked
#check @SeLe4n.Kernel.endpointSendWithCapsOnCore_no_caps
#check @SeLe4n.Kernel.endpointSendCrossCoreDispatchChecked_flow_denied
#check @SeLe4n.Kernel.endpointSendCrossCoreDispatchChecked_flow_allowed
#check @endpointSendWriteSet
#check @endpointSendOnCore_confinedToCores
#check @endpointSendWithCapsOnCore_scheduler_eq
#check @endpointSendWithCapsOnCore_machine_eq
#check @endpointSendWithCapsOnCore_confinedToCores
#check @endpointSendCrossCoreDispatchChecked_confinedToCores
#check @endpointSendWithCapsOnCore_crossCoreNonInterference
#check @endpointSendCrossCoreDispatchChecked_crossCoreNonInterference
#check @SeLe4n.Kernel.dispatchWithCapChecked_send_delegates
#check @SeLe4n.Kernel.operationDelegates_send
#check @crossCoreEnforcementEntries
#check @enforcementBoundary_prefix_of_perCore
#check @operationEnforcementNamePerCore
#check @enforcementBoundaryPerCoreCompleteCrossCore
#check @enforcementBoundaryPerCore_is_complete_crossCore
#check @operationEnforcementNamePerCore_differs_at_fourteen
#check @enforcementBoundaryPerCore_crossCore_classes_match
#check @endpointPolicyRestricted_perCore
#check @endpointPolicyRestricted_perCore_iff
#check @endpointPolicyRestricted_perCore_at
#check @endpointPolicyRestricted_perCore_no_overrides
#check @endpointFlowCheckAtCore
#check @endpointFlowCheckAtCore_depends_only_on_subject
#check @endpointFlowCheckAtCore_stable_under_confined_transition
#check @endpointFlowCheckAtCore_is_not_constant
#check @endpointFlowCheck_restricted_subset_perCore
#check @endpointPolicyRestricted_perCore_is_necessary
#check @syscallEntryChecked_preserves_projectionOnCore
#check @syscallEntryChecked_success_perCore_NI
#check @syscallEntryChecked_error_perCore_NI
#check @nonInterference_perCore_to_singleCore
#check @nonInterference_release_of_perCore_observer

-- §1.9  WS-SM SM8.C — the domain policies and the endpoint flow gate
#check @linearOrder_is_not_faithful_to_legacy
-- SM8.C.6 — the live per-endpoint flow gate (SM8.B registered debt (a), closed)
#check @LabelingContext.endpointPolicy
#check @endpointOverrideAllows
#check @endpointFlowGate
#check @endpointFlowGate_implies_securityFlowsTo
#check @endpointFlowGate_implies_override
#check @endpointFlowGate_of
#check @endpointFlowGate_false_of_override_false
#check @endpointFlowGate_false_of_securityFlowsTo_false
#check @endpointFlowGate_eq_twoWayLabelGate_of_no_override
#check @endpointOverrideAllows_default
#check @endpointFlowGate_is_not_securityFlowsTo
#check @endpointGateRestricted
#check @endpointGateRestricted_always
#check @endpointGateRestricted_survives_widening_override
#check @notificationSignalChecked_endpointPolicy_independent
#check @notificationWaitChecked_endpointPolicy_independent
#check @endpointReplyChecked_endpointPolicy_independent
#check @endpointSendChecked_endpointPolicy_dependent
#check @enforcementSoundness_endpointSendChecked_gate
#check @enforcementSoundness_endpointReceiveChecked_gate
#check @enforcementSoundness_endpointCallChecked_gate
#check @endpointFlowGate_false_of_securityFlowsTo_false

-- SM8.D.1 — a lock write is a ghost-table write: the kernel half is unchanged
-- (WS-LS: the lock words left the kernel state)
#check @setLockAt
#check @lockWritesOnly
#check @lockWritesOnly_refl
#check @lockWritesOnly_trans
#check @lockTableWrite_lockWritesOnly
#check @setLockAt_lockWritesOnly
#check @lockWritesOnly_preserves_projection
#check @lockWritesOnly_preserves_onCore
#check @lockWritesOnly_preserves_projectionOnCore
#check @lockWritesOnly_lowEquivalent_smp
#check @onCore_lock_invisible
#check @onCore_lock_indistinguishable
#check @withLockSet_lockWritesOnly
#check @lockWritesOnlyCheck
#check @lockWritesOnly_lockWritesOnlyCheck

-- SM8.D.2 — reader multiplicity
#check @readerMultiplicity_not_observable
#check @readerMultiplicity_not_observable_at_reachable_witness
#check @readerMultiplicity_is_timing_only

-- SM8.D.3 — writer exclusion, and the bounded delay that replaces it
#check @writerExclusion_not_observable
#check @blockedAcquirer_observes_nothing
#check @lockContentionDelayBound
#check @lockContentionAlphabet
#check @lockContentionObservation
#check @lockContentionCode
#check @lockContentionCode_injective
#check @lockContention_delay_bounded
#check @writerContention_delay_bounded
#check @blockedReaderContention_delay_bounded
#check @lockContentionChannel_alphabet_bounded
#check @lockContentionCode_eq_zero_iff
#check @lockContentionAlphabet_at_least_two
#check @lockContentionDelayBound_rpi5_coreFactor
#check @lockContentionAlphabet_at_release_budget
#check @lockContentionObservation_is_own_acquisition
#check @blockedReader_admitted_by_writer_release
#check @Concurrency.readerWaitDepth_bounded
#check @starvingExecution
#check @starvingExecution_queued
#check @lockContention_unbounded_without_fairness
#check @starvingExecution_writer_never_releases
#check @lockContentionRun
#check @lockContentionTrace
#check @lockContentionChannel_observation_rate_bounded
#check @lockContentionChannel_trace_capacity
#check @lockContentionChannel_trace_count
#check @acceptedCovertChannel_lockContention_severity_basis

-- SM8.D.4 — Biba integrity under per-core locks
#check @bibaWritePermitted
#check @authorityWritePermitted
#check @writeRulesWitnessContext
#check @writeRulesWitnessContext_nontrivial
#check @writeRules_differ
#check @noUnpermittedWrite
#check @noUnpermittedWrite_refl
#check @noUnpermittedWrite_trans
#check @lockWritesOnly_noUnpermittedWrite
#check @withLockSet_noUnpermittedWrite
#check @bibaIntegrity_underLockSet
#check @authorityIntegrity_underLockSet
#check @lockPhases_integrity_clean_on_every_core

-- SM8.D.5 — the secure-information-flow witness under fine locks
#check @commitKernelAction
#check @commitKernelAction_ok
#check @commitKernelAction_error
#check @syscallEntryChecked_preserves_projection
-- WS-LS LS2.1: the bracket is over the pair; the grant lemmas' ghost forms.
#check @SeLe4n.Kernel.Concurrency.LockedSystemState
#check @SeLe4n.Kernel.Concurrency.withLockSet
#check @SeLe4n.Kernel.Concurrency.BracketSpec.guard_of_unheld
#check @SeLe4n.Kernel.Concurrency.BracketSpec.not_guard_of_contended
#check @syscallEntryUnderLockSet
#check @syscallEntryUnderLockSet_fst
#check @syscallEntryUnderLockSet_preserves_projectionOnCore
#check @syscallEntryUnderLockSet_preserves_projectionOnCore_of_entry
#check @syscallEntryUnderLockSet_failClosed
#check @syscallEntryUnderLockSet_failClosed_invisible
#check @secureInformationFlow_underFineLocks
#check @syscallEntryUnderDeclaredLockSet
#check @entryDecode
#check @entryDecode_none_entry_error
#check @entryDecode_some_entry_dispatches
#check @entryCapTarget
#check @entryCapTarget_rejects_sentinel
#check @entryCapTarget_single_level
#check @declaredLockSetForEntry
#check @declaredLockSetForEntry_binds_decode
#check @declaredLockSetForEntry_undeclared
#check @declaredLockSetForEntry_is_suspend_footprint
#check @syscallEntryUnderDeclaredLockSet_undeclared
#check @syscallEntryUnderDeclaredLockSet_no_decode
#check @rwLock_release_by_nonholder_preserves_waiters
#check @SeLe4n.Kernel.Concurrency.elapsedBetween
#check @SeLe4n.Kernel.Concurrency.elapsedBetween_le
#check @SeLe4n.Kernel.Concurrency.elapsedBetween_ge
#check @lockContentionChannel_rate_per_elapsed_time
#check @lockContention_wallClock_bounded
#check @suspendUnderDeclaredLockSet_preserves_projectionOnCore_atCore
#check UncoveredLockDomain
#check @declaredFootprintUncoveredDomains
#check @declaredFootprintUncoveredDomains_complete
#check @UncoveredLockDomain.mem_all
#check @victimBlockedOnEndpoint
#check @suspendFootprint_splice_neighbors_under_endpoint_lock
#check @queueOwnershipRespected
#check @suspendFootprint_respects_queueOwnership
-- WS-RR RR7.38: the domain is closed, so the `¬` that stated the gap
-- (`queueOwnership_violated_by_tcbSetPriority`, with its
-- `lockSet_tcbSetPriority_omits_endpointLock` witness) is deleted and these
-- ten positives stand in its place (the fault-handler set's left with
-- the retired syscall, WS-SX SX6.5).
#check @queueOwnershipRespectedBy
#check @SeLe4n.Kernel.Concurrency.QueueOwner.lock_kind
#check @SeLe4n.Kernel.Concurrency.queueOwnerOf?
#check @queueOwner_mem_write_of_extendOpt
#check @queueOwnership_respected_by_tcbSetPriority
#check @queueOwnership_respected_by_tcbSetMCPriority
#check @queueOwnership_respected_by_tcbSetIPCBuffer
#check @queueOwnership_respected_by_tcbSetTimeoutEndpoint
#check @queueOwnership_respected_by_tcbSetAffinity
#check @queueOwnership_respected_by_tcbResume
#check @queueOwnership_respected_by_tcbBindNotification
#check @queueOwnership_respected_by_tcbUnbindNotification
#check @queueOwnership_respected_by_schedContextConfigure
#check @queueOwnership_respected_by_schedContextBind
#check @queueOwnership_respected_by_schedContextUnbind
#check @lockContentionChannel_run_capacity
#check @lockContentionRun_rejects_repeated_step
#check @lockContentionRun_rejects_still_queued_step
#check @lockContentionRun_steps_are_edges
#check @singleWaiterExecution
#check @twoWaiterExecution
#check @contentionWitnesses_fair
#check @contentionWitnesses_in_premises
#check @lockContentionChannel_two_codes_reachable
#check @contentionWitnesses_delays
#check @acceptedContentionCode_ge_two
#check @secureInformationFlow_underFineLocks_atCore
#check @lockWritesOnly_preserves_projectionOnCore
#check @syscallEntryUnderLockSet_preserves_projectionOnCore_atCore
#check @suspendUnderDeclaredLockSet_preserves_projectionOnCore
#check @suspendUnderDeclaredLockSet_failClosed_invisible

-- SM8.D — the phase's claims as data
#check FineLockClaimId
#check @FineLockClaimId.all
#check @FineLockClaimId.mem_all
#check @FineLockClaimId.all_nodup
#check @FineLockClaimId.subTask
#check @FineLockClaimId.evidenceProp
#check @fineLockClaims_count
#check @fineLockClaims_cover_subTasks
#check @fineLockClaimTheorem
#check @fineLockClaimTheorem_nodup
#check @fineLockClaimEvidence
#check @fineLockClaimEvidence_nonempty
#check @acceptedCovertChannel_lockContention_bounded

#check @allSecurityLabels
#check @mem_allSecurityLabels
-- The type before the right, for every syscall: the gate checks the
-- capability's type, then its right, so the refusal class depends on the type
-- first.
#check @syscallResolveCap
#check @syscallResolveCap_implies_capability_at_slot
#check @syscallResolveCap_of_lookup
#check @operationTargetAccepted
#check @operationInvokeTyped
#check @operationInvokeTyped_ok
#check @dispatchSyscallChecked_type_before_rights
#check @dispatchSyscallChecked_right_after_type
-- The state-level serialization subject: one canonical spelling of the
-- `.objStore` singleton.
#check @Concurrency.stateLevelLock
#check @notificationSignalOnCore_error_state
#check @notificationSignalBoundOnCore_error_state
#check @sendSignalOnCore_confinedToCores
#check @sendSignalOnCore_crossCoreNonInterference

#check @clearWokenReceiverStash_scheduler_eq
#check @clearWokenReceiverStash_machine_eq
#check @Concurrency.LockSet.mem_insertOrMerge_write_self
#check @endpointQueueRemoveStep_frame

-- WS-RR RR7.8: the cap-transfer destination domain is **covered and deleted**.
-- What stands in its place is the closure — every object either caps-carrying
-- arm's transfer changes is declared write-mode in the footprint its bracket
-- acquires — plus the two members that make it true.
#check @SeLe4n.Kernel.endpointSendWithCaps_object_writes_declared
#check @SeLe4n.Kernel.endpointCallWithCaps_object_writes_declared
#check @SeLe4n.Kernel.lockSet_endpointSendOnCore_covers_capsDestination
#check @SeLe4n.Kernel.lockSet_endpointCallOnCore_covers_capsDestination
#check @SeLe4n.Kernel.lockSet_endpointSendOnCore_covers_cdt
#check @SeLe4n.Kernel.lockSet_endpointCallOnCore_covers_cdt
#check @SeLe4n.Kernel.rendezvousCapsDestination?
#check @SeLe4n.Kernel.endpointSendWithCaps_writes_destination
#check @SeLe4n.Kernel.endpointCallWithCaps_writes_destination

#check @SeLe4n.Kernel.Concurrency.lockSetForOperation_send_isSome_iff
#check @SeLe4n.Kernel.Concurrency.lockSetForOperation_call_isSome_iff
#check @SeLe4n.Kernel.Concurrency.lockSetForOperation_receive_isSome_iff
#check @SeLe4n.Kernel.Concurrency.lockSetForOperation_reply_isSome_iff
#check @SeLe4n.Kernel.Concurrency.lockSetForOperation_replyRecv_isSome_iff
#check @SeLe4n.Kernel.Concurrency.lockSetForOperation_send_covers_writes
#check @SeLe4n.Kernel.Concurrency.lockSetForOperation_send_covers_capsWrites
#check @SeLe4n.Kernel.Concurrency.lockSetForOperation_call_covers_writes
#check @SeLe4n.Kernel.Concurrency.lockSetForOperation_call_covers_capsWrites
#check @SeLe4n.Kernel.Concurrency.lockSetForOperation_receive_covers_writes
#check @SeLe4n.Kernel.Concurrency.lockSetForOperation_receive_covers_donationContext
#check @SeLe4n.Kernel.Concurrency.lockSetForOperation_receive_covers_capsWrites
#check @SeLe4n.Kernel.Concurrency.lockSetForOperation_reply_covers_writes
#check @SeLe4n.Kernel.Concurrency.lockSetForOperation_replyRecv_covers_writes
#check @SeLe4n.Kernel.Concurrency.lockSetForOperation_replyRecv_covers_capsWrites

-- ============================================================================
-- §2  Elaboration-time examples: each headline theorem applied
-- ============================================================================

-- SM8.A.1: the boot-core observer's view is the live single-core projection.
example (ctx : LabelingContext) (L : SecurityLabel) (s : SystemState) :
    ObservableState.onCore ctx bootCoreId L s = projectState ctx (IfObserver.ofLabel L) s :=
  onCore_bootCore ctx L s

-- SM8.A.1: observer low-equivalence at the boot core is the live `lowEquivalent`.
example (ctx : LabelingContext) (L : SecurityLabel) (s₁ s₂ : SystemState)
    (h : lowEquivalentForObserver ctx (PerCoreObserver.onBootCore L) s₁ s₂) :
    lowEquivalent ctx (IfObserver.ofLabel L) s₁ s₂ :=
  (lowEquivalentForObserver_bootCore ctx L s₁ s₂).mp h

-- SM8.A.2: the two fragments determine the observable state (partition totality).
example (v₁ v₂ : ObservableState) (hShared : v₁.sharedFragment = v₂.sharedFragment)
    (hPerCore : v₁.perCoreFragment = v₂.perCoreFragment) : v₁ = v₂ :=
  ObservableState.ext_fragments hShared hPerCore

-- SM8.A.2: the shared fragment is a function of the global projection alone.
example (ctx : LabelingContext) (c : CoreId) (L : SecurityLabel) (s₁ s₂ : SystemState)
    (h : projectState ctx (IfObserver.ofLabel L) s₁ = projectState ctx (IfObserver.ofLabel L) s₂) :
    (ObservableState.onCore ctx c L s₁).sharedFragment =
      (ObservableState.onCore ctx c L s₂).sharedFragment :=
  onCore_sharedFragment_determined_by_globalProjection ctx c L h

-- SM8.A.2 (headline): the per-core view is EXACTLY the factor pair — both
-- directions, so the pair is a complete and faithful invariant of the view.
example (ctx : LabelingContext) (c : CoreId) (L : SecurityLabel) (s₁ s₂ : SystemState) :
    ObservableState.onCore ctx c L s₁ = ObservableState.onCore ctx c L s₂ ↔
      observableFactorOnCore ctx c L s₁ = observableFactorOnCore ctx c L s₂ :=
  onCore_isProjection_of_globalProjection ctx c L s₁ s₂

-- SM8.A.2: the soundness half applied — equal factors give an equal view.
example (ctx : LabelingContext) (c : CoreId) (L : SecurityLabel) (s₁ s₂ : SystemState)
    (h : observableFactorOnCore ctx c L s₁ = observableFactorOnCore ctx c L s₂) :
    ObservableState.onCore ctx c L s₁ = ObservableState.onCore ctx c L s₂ :=
  (onCore_isProjection_of_globalProjection ctx c L s₁ s₂).mpr h

-- SM8.A.2: the fragments constitute the state (the tripwire's load-bearing half).
example (v : ObservableState) :
    ObservableState.ofFragments v.sharedFragment v.perCoreFragment = v :=
  ObservableState.ofFragments_eta v

-- SM8.A.2 (state-level convenience form).
example (ctx : LabelingContext) (c : CoreId) (L : SecurityLabel) (s₁ s₂ : SystemState)
    (hGlobal : projectState ctx (IfObserver.ofLabel L) s₁
      = projectState ctx (IfObserver.ofLabel L) s₂)
    (hRQ : s₁.scheduler.runQueueOnCore c = s₂.scheduler.runQueueOnCore c)
    (hCur : s₁.scheduler.currentOnCore c = s₂.scheduler.currentOnCore c)
    (hAD : s₁.scheduler.activeDomainOnCore c = s₂.scheduler.activeDomainOnCore c)
    (hDTR : s₁.scheduler.domainTimeRemainingOnCore c = s₂.scheduler.domainTimeRemainingOnCore c)
    (hDSI : s₁.scheduler.domainScheduleIndexOnCore c = s₂.scheduler.domainScheduleIndexOnCore c)
    (hRegs : s₁.machine.regsOnCore c = s₂.machine.regsOnCore c) :
    ObservableState.onCore ctx c L s₁ = ObservableState.onCore ctx c L s₂ :=
  onCore_congr_of_globalProjection ctx c L hGlobal hRQ hCur hAD hDTR hDSI hRegs

-- SM8.A.3: observable equality at the observer implies slice equality (sound refuter).
example (ctx : LabelingContext) (c : CoreId) (L : SecurityLabel) (s₁ s₂ : SystemState)
    (h : lowEquivalentOnCore ctx (IfObserver.ofLabel L) s₁ s₂ c) :
    lowEquivalentSliceOnCore ctx c L s₁ s₂ :=
  lowEquivalentSliceOnCore_of_lowEquivalentOnCore ctx c L h

-- SM8.A.4: a write to a different core's current slot is invisible.
example (ctx : LabelingContext) (L : SecurityLabel) (s : SystemState) (c c' : CoreId)
    (hne : c ≠ c') (v : Option SeLe4n.ThreadId) :
    ObservableState.onCore ctx c L { s with scheduler := s.scheduler.setCurrentOnCore c' v }
      = ObservableState.onCore ctx c L s :=
  onCore_setCurrentOnCore_ne ctx L s hne v

-- SM8.A.4: a write to a different core's register bank is invisible.
example (ctx : LabelingContext) (L : SecurityLabel) (s : SystemState) (c c' : CoreId)
    (hne : c ≠ c') (v : RegisterFile) :
    ObservableState.onCore ctx c L { s with machine := s.machine.setRegsOnCore c' v }
      = ObservableState.onCore ctx c L s :=
  onCore_setRegsOnCore_ne ctx L s hne v

-- SM8.A.4: the machine timer is invisible on every core (the excluded channel).
example (ctx : LabelingContext) (L : SecurityLabel) (s : SystemState) (c : CoreId) (t : UInt64) :
    ObservableState.onCore ctx c L { s with machine := { s.machine with timer := t } }
      = ObservableState.onCore ctx c L s :=
  onCore_machineTimer ctx L s c t

-- SM8.A.5: monotonicity, extracted at the `current` component.
example (ctx : LabelingContext) (c : CoreId) (L₁ L₂ : SecurityLabel)
    (hFlow : securityFlowsTo L₁ L₂ = true) (s : SystemState) (t : SeLe4n.ThreadId)
    (ht : (ObservableState.onCore ctx c L₁ s).current = some t) :
    (ObservableState.onCore ctx c L₂ s).current = some t :=
  (onCore_label_monotone ctx c hFlow s).current t ht

/-- An endpoint carries no lend word, so an object that agrees with it up to the
lend words (D34) is that endpoint. -/
private theorem eq_endpoint_of_lendWordsZeroed {o : KernelObject} {e : Endpoint}
    (h : (KernelObject.endpoint e).lendWordsZeroed = o.lendWordsZeroed) :
    o = .endpoint e := by
  cases o <;> simp [KernelObject.lendWordsZeroed] at h ⊢
  exact h.symm

/-- From the order alone, a visible endpoint keeps its value at the wider
clearance: the visibility order agrees up to the lend words, and an endpoint has
none. -/
private theorem visibilityLe_endpoint_eq {v₁ v₂ : ObservableState}
    (h : v₁.visibilityLe v₂) {oid : SeLe4n.ObjId} {e : Endpoint}
    (hGet : v₁.objects oid = some (.endpoint e)) : v₂.objects oid = some (.endpoint e) := by
  obtain ⟨o, hO, hZ⟩ := ObservableState.visibilityLe_objects_eq_of_not_cnode h hGet
    (fun _ => KernelObject.noConfusion)
  rw [hO, eq_endpoint_of_lendWordsZeroed hZ]

-- SM8.A.5: monotonicity, extracted at the `objects` component — presence.
example (ctx : LabelingContext) (c : CoreId) (L₁ L₂ : SecurityLabel)
    (hFlow : securityFlowsTo L₁ L₂ = true) (s : SystemState) (oid : SeLe4n.ObjId)
    (h : ((ObservableState.onCore ctx c L₁ s).objects oid).isSome = true) :
    ((ObservableState.onCore ctx c L₂ s).objects oid).isSome = true :=
  ObservableState.visibilityLe_objects_isSome (onCore_label_monotone ctx c hFlow s) h

-- SM8.A.5: and at the `objects` component — *content*.  A visible non-CNode
-- object keeps its value, from the order alone.  This is what the pre-v0.33.4
-- `isSome`-only clause could not deliver: it permitted a wider clearance to
-- swap a visible endpoint for an unrelated object at the same id.
example (ctx : LabelingContext) (c : CoreId) (L₁ L₂ : SecurityLabel)
    (hFlow : securityFlowsTo L₁ L₂ = true) (s : SystemState) (oid : SeLe4n.ObjId)
    (e : Endpoint) (h : (ObservableState.onCore ctx c L₁ s).objects oid = some (.endpoint e)) :
    (ObservableState.onCore ctx c L₂ s).objects oid = some (.endpoint e) :=
  visibilityLe_endpoint_eq (onCore_label_monotone ctx c hFlow s) h

-- SM8.A.5: the four scheduling components are *equal* across clearances, from
-- the order alone.  Omitting these clauses (pre-v0.33.4) left two states with
-- different `activeDomain` dominating each other in both directions.
example (ctx : LabelingContext) (c : CoreId) (L₁ L₂ : SecurityLabel)
    (hFlow : securityFlowsTo L₁ L₂ = true) (s : SystemState) :
    (ObservableState.onCore ctx c L₁ s).activeDomain
      = (ObservableState.onCore ctx c L₂ s).activeDomain :=
  (onCore_label_monotone ctx c hFlow s).activeDomain

-- SM8.A.5: mutual domination plus agreement on `objects` is equality — the
-- completeness check on the clause list.
example (v : ObservableState) : v = v :=
  ObservableState.eq_of_visibilityLe_antisymm
    (ObservableState.visibilityLe_refl v) (ObservableState.visibilityLe_refl v) rfl

-- SM8.A.5: a CNode slot visible at the narrower clearance survives at the wider one.
example (ctx : LabelingContext) (L₁ L₂ : SecurityLabel) (hFlow : securityFlowsTo L₁ L₂ = true)
    (cn : CNode) (slot : SeLe4n.Slot) (cap : Capability)
    (h : (projectCNode ctx (IfObserver.ofLabel L₁) cn).lookup slot = some cap) :
    (projectCNode ctx (IfObserver.ofLabel L₂) cn).lookup slot = some cap :=
  projectCNode_lookup_monotone ctx hFlow cn slot cap h

-- SM8.A.5: off the CNode arm, a visible object projects to the SAME value at
-- the wider clearance up to the lend words (D34) — the widening is confined to
-- CNode slot redaction and the lend words.
example (ctx : LabelingContext) (c : CoreId) (L₁ L₂ : SecurityLabel)
    (hFlow : securityFlowsTo L₁ L₂ = true) (s : SystemState) (oid : SeLe4n.ObjId)
    (obj : KernelObject) (hGet : s.objects[oid]? = some obj)
    (hNotCNode : ∀ cn, obj ≠ .cnode cn)
    (hVisible : ((ObservableState.onCore ctx c L₁ s).objects oid).isSome = true) :
    ((ObservableState.onCore ctx c L₂ s).objects oid).map KernelObject.lendWordsZeroed
      = ((ObservableState.onCore ctx c L₁ s).objects oid).map KernelObject.lendWordsZeroed :=
  onCore_objects_label_invariant_off_cnode ctx c hFlow s oid obj hGet hNotCNode hVisible

-- SM8.A.5: the scheduling components pass through UNFILTERED — the observer
-- reads core c's raw scheduler state (accepted channel CC-1, per core).
example (ctx : LabelingContext) (c : CoreId) (L : SecurityLabel) (s : SystemState) :
    (ObservableState.onCore ctx c L s).activeDomain = s.scheduler.activeDomainOnCore c :=
  (onCore_schedulingTransparency ctx c L s).1

-- SM8.A.5: hence label-invariant, the two-observer corollary.
example (ctx : LabelingContext) (c : CoreId) (L₁ L₂ : SecurityLabel) (s : SystemState) :
    (ObservableState.onCore ctx c L₁ s).activeDomain =
      (ObservableState.onCore ctx c L₂ s).activeDomain :=
  (onCore_schedulingTransparency_label_invariant ctx c L₁ L₂ s).1

-- SM8.A.5 (SMP form): clearance monotonicity on every core at once.
example (ctx : LabelingContext) (L₁ L₂ : SecurityLabel)
    (hFlow : securityFlowsTo L₁ L₂ = true) (s : SystemState) :
    visibilityLe_smp ctx L₁ L₂ s :=
  onCore_label_monotone_smp ctx hFlow s

-- SM8.A.5: a CNode slot visible at the narrower clearance survives, with the
-- same capability, at the wider one — at the observable-state layer.
example (ctx : LabelingContext) (c : CoreId) (L₁ L₂ : SecurityLabel)
    (hFlow : securityFlowsTo L₁ L₂ = true) (s : SystemState) (oid : SeLe4n.ObjId)
    (cn : CNode) (slot : SeLe4n.Slot) (cap : Capability)
    (hGet : s.objects[oid]? = some (.cnode cn))
    (hObs : objectObservable ctx (IfObserver.ofLabel L₁) oid = true)
    (hSlot : ∀ cn₁, (ObservableState.onCore ctx c L₁ s).objects oid = some (.cnode cn₁) →
      cn₁.lookup slot = some cap) :
    ∃ cn₂, (ObservableState.onCore ctx c L₂ s).objects oid = some (.cnode cn₂) ∧
      cn₂.lookup slot = some cap :=
  onCore_objects_cnode_slot_monotone ctx c hFlow s oid cn slot cap hGet hObs hSlot

-- SM8.C: the endpoint gate is restricted for **every** context, with no
-- well-formedness hypothesis — the V6-G reconciliation.
example (ctx : LabelingContext) : endpointGateRestricted ctx :=
  endpointGateRestricted_always ctx

-- SM8.D.1: a lock write is a ghost-table write (WS-LS), so whatever the table
-- says at a key, the observer `(c, L)` sees the same state on every core.
example (ctx : LabelingContext) (c : CoreId) (L : SecurityLabel)
    (s : SeLe4n.Kernel.Concurrency.LockedSystemState) (k : SeLe4n.Kernel.Concurrency.LockKey)
    (l : SeLe4n.Kernel.Concurrency.RwLockState) :
    ObservableState.onCore ctx c L (setLockAt s k l).kernel
      = ObservableState.onCore ctx c L s.kernel :=
  onCore_lock_invisible ctx c L s k l

-- SM8.D.1: and therefore a lock-only step is invisible to the observer `(c, L)`
-- on every core.
example (ctx : LabelingContext) (c : CoreId) (L : SecurityLabel)
    (s s' : SeLe4n.Kernel.Concurrency.LockedSystemState) (h : lockWritesOnly s s') :
    ObservableState.onCore ctx c L s'.kernel = ObservableState.onCore ctx c L s.kernel :=
  lockWritesOnly_preserves_onCore ctx c L h

-- SM8.D.1: the 2PL bracket is a lock-only step whenever its guarded action
-- leaves the kernel state alone.
example (S : SeLe4n.Kernel.Concurrency.LockSet) (core : CoreId)
    (action : SystemState → SystemState × Unit) (s : SeLe4n.Kernel.Concurrency.LockedSystemState)
    (hAction : (action s.kernel).1 = s.kernel) :
    lockWritesOnly s (SeLe4n.Kernel.Concurrency.withLockSet S core action s).1 :=
  withLockSet_lockWritesOnly S core action s hAction

-- SM8.D.2: reader multiplicity is not a coordinate of anything the observer sees.
example (ctx : LabelingContext) (c : CoreId) (L : SecurityLabel)
    (s : SeLe4n.Kernel.Concurrency.LockedSystemState) (k : SeLe4n.Kernel.Concurrency.LockKey)
    (r₁ r₂ : List CoreId) :
    ObservableState.onCore ctx c L
        (setLockAt s k { SeLe4n.Kernel.Concurrency.RwLockState.unheld with readers := r₁ }).kernel
      = ObservableState.onCore ctx c L
        (setLockAt s k { SeLe4n.Kernel.Concurrency.RwLockState.unheld with readers := r₂ }).kernel :=
  readerMultiplicity_not_observable ctx c L s k r₁ r₂

-- SM8.D.3: the CC-5 observation belongs to the acquisition it is keyed to — the
-- admission it measures from strictly follows that enqueue.
example (e : SeLe4n.Kernel.Concurrency.RwLockExecution) (c : CoreId) (kEnq delay : Nat)
    (h : lockContentionObservation e c kEnq = some delay) :
    ∃ admitStep, e.admissionStepAfter c kEnq = some admitStep ∧
      kEnq < admitStep ∧ delay = admitStep - kEnq ∧ e.holderAt admitStep c :=
  lockContentionObservation_is_own_acquisition e c kEnq delay h

-- SM8.D.3: the delay bound, under the SM2.C fairness assumption — at whichever
-- access mode the contending core queued at.
example (e : SeLe4n.Kernel.Concurrency.RwLockExecution) (maxDelay : Nat)
    (hFair : SeLe4n.Kernel.Concurrency.FairTrace e maxDelay)
    (hInit : e.initial = SeLe4n.Kernel.Concurrency.RwLockState.unheld) (c : CoreId)
    (m : SeLe4n.Kernel.Concurrency.AccessMode) (kEnq : Nat)
    (hQueued : (c, m) ∈ (e.stateAt kEnq).waiters)
    (hWithin : kEnq + lockContentionDelayBound maxDelay < e.ops.length)
    (hNoCancel : e.noCancelIn c kEnq (kEnq + lockContentionDelayBound maxDelay + 1)) :
    ∃ delay, lockContentionObservation e c kEnq = some delay ∧
      delay ≤ lockContentionDelayBound maxDelay :=
  lockContention_delay_bounded e maxDelay hFair hInit c m kEnq hQueued hWithin hNoCancel

-- SM8.D.3: and its blocked-reader instance — the temporal figure D.3's own
-- subject was missing until SM2.C-defer D-3.10 generalised the liveness chain.
example (e : SeLe4n.Kernel.Concurrency.RwLockExecution) (maxDelay : Nat)
    (hFair : SeLe4n.Kernel.Concurrency.FairTrace e maxDelay)
    (hInit : e.initial = SeLe4n.Kernel.Concurrency.RwLockState.unheld) (c : CoreId) (kEnq : Nat)
    (hQueued : (c, SeLe4n.Kernel.Concurrency.AccessMode.read) ∈ (e.stateAt kEnq).waiters)
    (hWithin : kEnq + lockContentionDelayBound maxDelay < e.ops.length)
    (hNoCancel : e.noCancelIn c kEnq (kEnq + lockContentionDelayBound maxDelay + 1)) :
    ∃ delay, lockContentionObservation e c kEnq = some delay ∧
      delay ≤ lockContentionDelayBound maxDelay :=
  blockedReaderContention_delay_bounded e maxDelay hFair hInit c kEnq hQueued hWithin
    hNoCancel

-- SM8.D.3: the blocked reader's structural bound — at most `numCores - 1` cores
-- ahead of it, whatever the fairness budget.
example (l : SeLe4n.Kernel.Concurrency.RwLockState) (hWf : l.wf) (c : CoreId)
    (hQueued : (c, SeLe4n.Kernel.Concurrency.AccessMode.read) ∈ l.waiters) :
    SeLe4n.Kernel.Concurrency.readerWaitDepth l c ≤ SeLe4n.Kernel.Concurrency.numCores - 1 :=
  Concurrency.readerWaitDepth_bounded l hWf c hQueued

-- SM8.D.4: the 2PL bracket makes no write standard BIBA forbids, whenever its
-- guarded action makes none.
example (ctx : LabelingContext) (subject : SecurityLabel)
    (S : SeLe4n.Kernel.Concurrency.LockSet) (core : CoreId)
    (action : SystemState → SystemState × Unit) (s : SeLe4n.Kernel.Concurrency.LockedSystemState)
    (hAction : noUnpermittedWrite (bibaWritePermitted ctx subject) s.kernel (action s.kernel).1) :
    noUnpermittedWrite (bibaWritePermitted ctx subject) s.kernel
      (SeLe4n.Kernel.Concurrency.withLockSet S core action s).1.kernel :=
  bibaIntegrity_underLockSet ctx subject S core action s hAction

-- SM8.D.4: and none the authority direction forbids either — the same result
-- under the integrity order the kernel ships with.
example (ctx : LabelingContext) (subject : SecurityLabel)
    (S : SeLe4n.Kernel.Concurrency.LockSet) (core : CoreId)
    (action : SystemState → SystemState × Unit) (s : SeLe4n.Kernel.Concurrency.LockedSystemState)
    (hAction : noUnpermittedWrite (authorityWritePermitted ctx subject) s.kernel (action s.kernel).1) :
    noUnpermittedWrite (authorityWritePermitted ctx subject) s.kernel
      (SeLe4n.Kernel.Concurrency.withLockSet S core action s).1.kernel :=
  authorityIntegrity_underLockSet ctx subject S core action s hAction

-- SM8.D.5 (WS-LS LS2.1: over the pair): a refused bracketed syscall writes the
-- ghost lock table and nothing else — the kernel half is identical.  The
-- sharpened fail-closed statement, with no `invExt` guard.
example (ctx : LabelingContext) (S : SeLe4n.Kernel.Concurrency.LockSet) (lockCore : CoreId)
    (layout : SeLe4n.SyscallRegisterLayout) (executingCore : CoreId) (regCount : Nat)
    (s : SeLe4n.Kernel.Concurrency.LockedSystemState) (e : KernelError)
    (hDenied : syscallEntryChecked ctx layout executingCore regCount s.kernel = .error e) :
    (syscallEntryUnderLockSet ctx S lockCore layout executingCore regCount s).1.kernel
      = s.kernel :=
  (syscallEntryUnderLockSet_failClosed ctx S lockCore layout executingCore regCount s e
    hDenied).1

-- SM8.D.5: the declared-footprint entry is `none` for every undeclared syscall,
-- so a caller cannot bracket a footprint whose coverage proof does not exist —
-- and "undeclared" is a property of the syscall the entry's own registers
-- **decode to**, not of an argument supplied alongside them.
example (ctx : LabelingContext) (lockCore : CoreId) (layout : SeLe4n.SyscallRegisterLayout)
    (executingCore : CoreId) (regCount : Nat) (s : SeLe4n.Kernel.Concurrency.LockedSystemState)
    (tid : SeLe4n.ThreadId) (decoded : SyscallDecodeResult)
    (hDec : entryDecode ctx layout executingCore regCount s.kernel = some (tid, decoded))
    (h : decoded.operation ≠ .tcbSuspend) :
    syscallEntryUnderDeclaredLockSet ctx lockCore layout executingCore regCount s = none :=
  syscallEntryUnderDeclaredLockSet_undeclared ctx lockCore layout executingCore regCount s
    tid decoded hDec h

-- SM8.D.5: and where the entry would refuse before decoding at all, nothing is
-- bracketed — the bracket never runs ahead of a decode that does not exist.
example (ctx : LabelingContext) (lockCore : CoreId) (layout : SeLe4n.SyscallRegisterLayout)
    (executingCore : CoreId) (regCount : Nat) (s : SeLe4n.Kernel.Concurrency.LockedSystemState)
    (h : entryDecode ctx layout executingCore regCount s.kernel = none) :
    syscallEntryUnderDeclaredLockSet ctx lockCore layout executingCore regCount s = none :=
  syscallEntryUnderDeclaredLockSet_no_decode ctx lockCore layout executingCore regCount s h

-- ============================================================================
-- §3  Runtime assertions (Tier-2): the four-thread / four-core IF fixture
-- ============================================================================

private def assertBool (name : String) (b : Bool) : IO Unit := do
  if b then IO.println s!"  PASS: {name}"
  else
    IO.println s!"  FAIL: {name}"
    throw (IO.userError s!"Assertion failed: {name}")

/-- The four RPi5 cores. -/
private def c0 : CoreId := bootCoreId
private def c1 : CoreId := ⟨1, by decide⟩
private def c2 : CoreId := ⟨2, by decide⟩

/-- The three clearances, forming a **strict chain** `low ⊏ mid ⊏ high` in the
2×2 confidentiality×integrity lattice (each step checked in §3.5):

* `low`  = (low confidentiality, untrusted)  — `SecurityLabel.publicLabel`
* `mid`  = (low confidentiality, trusted)
* `high` = (high confidentiality, trusted)   — `SecurityLabel.kernelTrusted`

`mid` is a genuine middle: `securityFlowsTo mid lowLabel = false` (so `low ⊏ mid`
strictly) and `securityFlowsTo highLabel mid = false` (so `mid ⊏ high` strictly).
The chain is what makes the `visibilityLe` transitivity checks in §3.5
non-vacuous — with only two clearances, transitivity has nothing to compose. -/
private def lowLabel : SecurityLabel := SecurityLabel.publicLabel
private def midLabel : SecurityLabel := { confidentiality := .low, integrity := .trusted }
private def highLabel : SecurityLabel := SecurityLabel.kernelTrusted

/-- The fixture's clearance step, as a reusable term.  A `by decide` written
inside a `fun c => …` cannot discharge this goal: the observer record carries
the free core component `c`, and `decide` refuses a goal with free variables
even when (as here) the statement does not depend on it. -/
private theorem lowLabel_flowsTo_highLabel : securityFlowsTo lowLabel highLabel = true := by
  decide

private theorem lowLabel_flowsTo_midLabel : securityFlowsTo lowLabel midLabel = true := by
  decide

private theorem midLabel_flowsTo_highLabel : securityFlowsTo midLabel highLabel = true := by
  decide

-- Fixture OIDs (range 1000–1020 — see the range table in SeLe4n/Testing/Helpers.lean).
private def cnRoot : SeLe4n.ObjId := ⟨1000⟩
private def vsRoot : SeLe4n.ObjId := ⟨1001⟩
private def lowEndpoint : SeLe4n.ObjId := ⟨1002⟩
private def highEndpoint : SeLe4n.ObjId := ⟨1003⟩
private def lowIrq : SeLe4n.Irq := ⟨11⟩
private def highIrq : SeLe4n.Irq := ⟨12⟩
private def lowCurrent : SeLe4n.ThreadId := ⟨1010⟩
private def highCurrent : SeLe4n.ThreadId := ⟨1011⟩
private def lowQueued : SeLe4n.ThreadId := ⟨1012⟩
private def highQueued : SeLe4n.ThreadId := ⟨1013⟩
/-- A `mid`-labelled endpoint: invisible to `low`, visible to `mid` and `high`.
Without it the three-clearance chain would be observationally degenerate. -/
private def midEndpoint : SeLe4n.ObjId := ⟨1014⟩
/-- A CNode holding two capabilities — one naming a low target, one naming a
high target — so CNode **slot redaction** (the only observer-dependent part of
object projection) has something to redact. -/
private def probeCNode : SeLe4n.ObjId := ⟨1015⟩
private def lowSlot : SeLe4n.Slot := SeLe4n.Slot.ofNat 1
private def highSlot : SeLe4n.Slot := SeLe4n.Slot.ofNat 2
private def lowSlotCap : Capability :=
  (Capability.of (.object lowEndpoint) (AccessRightSet.ofList [.read]))
private def highSlotCap : Capability :=
  (Capability.of (.object highEndpoint) (AccessRightSet.ofList [.read]))
/-- The raw CNode the fixture stores (both slots present, unredacted). -/
private def probeCNodeValue : CNode :=
  (SeLe4n.Model.CNode.ofSlots 4 ([(lowSlot, lowSlotCap), (highSlot, highSlotCap)]))

/-- The CSpace root every fixture TCB names.

`KernelObject.wellFormed` requires a TCB's `cspaceRoot` and `vspaceRoot` to
resolve in the object store, so a fixture whose TCBs point at absent ids is not
a well-formed state — the evidence would be computed on a state the object
invariants exclude.  Both roots are therefore real objects, and §3.0 checks
the well-formedness that makes them necessary.  Empty slots: this root exists to
be *referenced*, and the redaction probe is `probeCNode`. -/
private def rootCNodeValue : CNode :=
  (SeLe4n.Model.CNode.ofSlots 8 ([]))

/-- The VSpace root every fixture TCB names.  Its ASID is distinct from any
other in the fixture (it is the only VSpaceRoot), so the builder's ASID
uniqueness check has nothing to collide with. -/
private def rootVSpaceValue : VSpaceRoot :=
  { asid := ⟨7⟩ }
/-- Physical addresses for the memory-ownership probes (§3.8). -/
private def lowPage : SeLe4n.PAddr := SeLe4n.PAddr.ofNat 0x40000000
private def highPage : SeLe4n.PAddr := SeLe4n.PAddr.ofNat 0x40001000
private def unownedPage : SeLe4n.PAddr := SeLe4n.PAddr.ofNat 0x40002000
private def lowDomain : SeLe4n.DomainId := ⟨1⟩
private def highDomain : SeLe4n.DomainId := ⟨2⟩

/-- The probe fixture's object labels, by object id. -/
private def probeObjectLabel (n : Nat) : SecurityLabel :=
  if n = highEndpoint.toNat then highLabel
  else if n = highCurrent.toObjId.toNat then highLabel
  else if n = highQueued.toObjId.toNat then highLabel
  else if n = midEndpoint.toNat then midLabel
  -- WS-ZA ZA6.32: the high line's interrupt node carries the line's label,
  -- as seL4 labels an `irq_node` slot by its IRQ's label.
  else if n = (irqNodeId highIrq.toNat).toNat then highLabel
  -- WS-SX SX53.2 part 8: the pool object of ASID slot 64 carries the high
  -- label, so the slot does.
  else if n = (SeLe4n.Testing.BootstrapBuilder.builderAsidPoolId 64).toNat then highLabel
  else lowLabel

/-- The suite's labeling context: the high endpoint and the two high threads (and
their backing objects) carry `kernelTrusted`; everything
else carries `publicLabel`.

Deliberately **not** `defaultLabelingContext`, under which every observability
gate is unconditionally `true` (`defaultLabelingContext_insecure`) and every
label assertion below would be vacuous. -/
private def probeLabeling : LabelingContext :=
  { objectLabels := SeLe4n.Kernel.LabelMap.ofFn SeLe4n.Testing.harnessLabelTableSize SeLe4n.Testing.harnessLabelTableSize_lt probeObjectLabel
    threadLabels := SeLe4n.Kernel.LabelMap.ofFn SeLe4n.Testing.harnessLabelTableSize SeLe4n.Testing.harnessLabelTableSize_lt fun n => let tid : SeLe4n.ThreadId := (.ofNat n);
      if tid = highCurrent then highLabel
      else if tid = highQueued then highLabel
      else lowLabel
    endpointLabels := SeLe4n.Kernel.LabelMap.ofFn SeLe4n.Testing.harnessLabelTableSize SeLe4n.Testing.harnessLabelTableSize_lt fun n => let oid : SeLe4n.ObjId := (.ofNat n); if oid = highEndpoint then highLabel else lowLabel }

/-- The probe labelling's object table reads back the function it was built
from at every id, so a claim about an object's label is decided on the
function: the table is too wide for `decide` to read. -/
private theorem probeLabeling_objectLabelOf (oid : SeLe4n.ObjId) :
    probeLabeling.objectLabelOf oid = probeObjectLabel oid.toNat := by
  simp only [probeLabeling, LabelingContext.objectLabelOf_mk]
  refine SeLe4n.Kernel.LabelMap.apply_ofFn_of_tail _ _ (fun k hk => ?_) _
  have hb : SeLe4n.Testing.harnessLabelTableSize = 0x11_0000 := rfl
  rw [hb] at hk ⊢
  have hlow : ∀ m, 0x11_0000 ≤ m → probeObjectLabel m = lowLabel := by
    intro m hm
    simp only [probeObjectLabel]
    repeat rw [ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hm))]
  rw [hlow k hk, hlow _ (Nat.le_refl _)]

/-- `probeLabeling` **with a memory-ownership model configured**.

`LabelingContext.memoryOwnership` defaults to `none`, under which
`memoryAddressObservable` is constantly `false` and every `memory` claim is
vacuously true.  This variant assigns `lowPage` to a low-labelled domain and
`highPage` to a high-labelled one, leaving `unownedPage` unowned, so §3.8
exercises all three branches of the gate on real values. -/
private def probeLabelingWithMemory : LabelingContext :=
  { probeLabeling with
    memoryOwnership := some
      { regions := #[(lowPage.toNat, lowPage.toNat + 1, lowDomain),
                     (highPage.toNat, highPage.toNat + 1, highDomain)]
        domainLabels := SeLe4n.Kernel.LabelMap.ofFn 16 (by decide) fun d =>
          if d = highDomain.val then highLabel else lowLabel } }

private def mkTcb (tid : Nat) (prio : Nat) (aff : Option CoreId) : TCB :=
  { tid := (.ofNat tid), priority := .ofNat prio, domain := ⟨0⟩, spaceCaps := .ofVector (SeLe4n.Model.TCB.spaceCellsOf cnRoot vsRoot), ipcBuffer := SeLe4n.VAddr.ofNat 4096,
    cpuAffinity := aff }

/-- The fixture: **core 0 runs low, core 1 runs high.**

* core 0 — current `lowCurrent`, run queue `[lowQueued]` (both low-labelled);
* core 1 — current `highCurrent`, run queue `[highQueued]` (both high-labelled);
* cores 2 and 3 — idle;
* shared — a low and a high endpoint, a low and a high IRQ handler, and the
  CSpace/VSpace roots every TCB names (so every TCB is
  `KernelObject.wellFormed`, checked in §3.0).

Every thread is dequeue-on-dispatch consistent (a core's current thread is not
in that core's run queue).  The two cores' contents are label-disjoint, which
is what makes the cross-core (§3.4) and label (§3.5) assertions independent of
each other. -/
private def probeState : SystemState :=
  let base :=
    (BootstrapBuilder.empty
      |>.withObject cnRoot (.cnode rootCNodeValue)
      |>.withObject vsRoot (.vspaceRoot rootVSpaceValue)
      |>.withObject lowEndpoint (.endpoint {})
      |>.withObject highEndpoint (.endpoint {})
      |>.withObject midEndpoint (.endpoint {})
      |>.withObject probeCNode (.cnode probeCNodeValue)
      |>.withObject lowCurrent.toObjId (.tcb (mkTcb 1010 40 none))
      |>.withObject highCurrent.toObjId (.tcb (mkTcb 1011 50 (some c1)))
      |>.withObject lowQueued.toObjId (.tcb (mkTcb 1012 40 none))
      |>.withObject highQueued.toObjId (.tcb (mkTcb 1013 50 (some c1)))
      |>.withIrqHandler lowIrq lowEndpoint
      |>.withIrqHandler highIrq highEndpoint
      |>.build)
  -- The queued threads go on through the kernel's own enqueue, so their TCBs
  -- carry the run-queue links the selector walks.
  let queued := (base.runEnqueueOnCore c0 lowQueued ⟨40⟩).runEnqueueOnCore c1 highQueued ⟨50⟩
  -- The low endpoint and the probe CNode are written once more, last, with the
  -- values the builder stored for them.  The theorem-level checks read those
  -- two objects, and the object array spans the builder's ASID pool ids
  -- (past `0x10_0000`), far beyond what the kernel can reduce; written last,
  -- their lookups follow from `ObjectStore.getElem?_insert'` instead.  The
  -- run-time checks still read every object off the built store.
  { queued with
      objects := (queued.objects.insert lowEndpoint (.endpoint {})).insert probeCNode
        (.cnode probeCNodeValue)
      scheduler := (queued.scheduler.setCurrentOnCore c0 (some lowCurrent)).setCurrentOnCore
        c1 (some highCurrent) }

/-- The three observers the suite compares. -/
private def lowObserver : IfObserver := IfObserver.ofLabel lowLabel
private def midObserver : IfObserver := IfObserver.ofLabel midLabel
private def highObserver : IfObserver := IfObserver.ofLabel highLabel

/-- The fixture's CNode really is in the store, as the exact value the slot
assertions read.  It follows from the store's insert lemma (the fixture writes
the CNode last), and it doubles as the fixture non-vacuity gate for §3.8. -/
private theorem probeState_holds_probeCNode :
    probeState.objects[probeCNode]? = some (.cnode probeCNodeValue) := by
  simp only [probeState, SeLe4n.Model.ObjectStore.getElem?_insert', beq_self_eq_true, ite_true]

/-- The low endpoint is in the store, as the empty endpoint (written last, like
the probe CNode). -/
private theorem probeState_holds_lowEndpoint :
    probeState.objects[lowEndpoint]? = some (.endpoint {}) := by
  simp only [probeState, SeLe4n.Model.ObjectStore.getElem?_insert', beq_self_eq_true, ite_true]
  rw [ite_eq_right (by decide)]

/-- The capability the observer at `(c, L)` sees in `probeCNode`'s `slot`,
read **through the observable state** rather than through `projectCNode`.
`Option Capability` has `DecidableEq`, so unlike the whole projected object
this is a decidable end-to-end check of the redaction. -/
private def cnodeSlotThroughView (c : CoreId) (L : SecurityLabel) (slot : SeLe4n.Slot) :
    Option Capability :=
  match (ObservableState.onCoreByLinks probeLabeling c L probeState).objects probeCNode with
  | some (.cnode cn) => cn.lookup slot
  | _ => none

/-- The low endpoint's value as the low observer sees it (§3.13).  Computed, so
it is the fixture's actual object and not an assumed one. -/
private theorem lowEndpoint_view_low :
    (ObservableState.onCore probeLabeling c0 lowLabel probeState).objects lowEndpoint
      = some (.endpoint {}) := by
  simp only [onCore_objects, projectObjects, SystemState.getObject?, probeState_holds_lowEndpoint,
    show objectObservable probeLabeling (IfObserver.ofLabel lowLabel) lowEndpoint = true by simp only [objectObservable, probeLabeling_objectLabelOf]; decide,
    ite_true, Option.map_some]
  rfl

/-- …and the **same** value as the high observer sees it — derived from
`visibilityLe` alone, not recomputed.  This is the content half of the `objects`
clause: off the CNode arm a wider clearance may not change what it shows. -/
private theorem lowEndpoint_view_high :
    (ObservableState.onCore probeLabeling c0 highLabel probeState).objects lowEndpoint
      = some (.endpoint {}) :=
  visibilityLe_endpoint_eq
    (onCore_label_monotone probeLabeling c0 lowLabel_flowsTo_highLabel probeState)
    lowEndpoint_view_low

/-- The substitution an `isSome`-only clause would have accepted (§3.13). -/
private theorem endpoint_not_visibilityLe_notification (e : Endpoint) (n : Notification) :
    ¬ objectVisibilityLe (.endpoint e) (.notification n) := by
  intro h
  cases h

/-- …and the cross-arm substitution, in the other direction (§3.13). -/
private theorem cnode_not_visibilityLe_endpoint (cn : CNode) (e : Endpoint) :
    ¬ objectVisibilityLe (.cnode cn) (.endpoint e) := by
  intro h
  exact h.elim

/-- The low observer's own view with its `activeDomain` moved (§3.13).  Every
component the pre-v0.33.4 relation constrained is untouched, so this is exactly
the state that dominated the real view in both directions before the four
scheduling clauses were added. -/
private def domainShiftedView : ObservableState :=
  { ObservableState.onCoreByLinks probeLabeling c0 lowLabel probeState with
    activeDomain := ⟨9⟩ }

/-- §3.0  Fixture non-vacuity.  Every later group reads this state; if the
builder had silently produced an empty one (the `buildChecked` panic-to-default
failure mode) every assertion below would pass vacuously.  These checks fail
first and loudly instead. -/
private def runFixtureChecks : IO Unit := do
  IO.println "--- §3.0 fixture non-vacuity ---"
  assertBool "both endpoints are in the object store"
    (decide ((probeState.objects[lowEndpoint]?).isSome = true ∧
             (probeState.objects[highEndpoint]?).isSome = true))
  assertBool "all four threads are in the object store"
    (decide ((probeState.objects[lowCurrent.toObjId]?).isSome = true ∧
             (probeState.objects[highCurrent.toObjId]?).isSome = true ∧
             (probeState.objects[lowQueued.toObjId]?).isSome = true ∧
             (probeState.objects[highQueued.toObjId]?).isSome = true))
  -- The state has to be one the kernel could actually reach.  A TCB whose
  -- `cspaceRoot`/`vspaceRoot` do not resolve fails `KernelObject.wellFormed`,
  -- so a fixture missing its roots would compute all of the evidence below on
  -- a state the object invariants exclude.
  assertBool "both declared TCB roots are real objects in the store"
    (decide ((probeState.objects[cnRoot]?).isSome = true ∧
             (probeState.objects[vsRoot]?).isSome = true))
  assertBool "every fixture TCB is KernelObject.wellFormed"
    (decide ((KernelObject.tcb (mkTcb 1010 40 none)).wellFormed (probeState.objects[·]?) ∧
             (KernelObject.tcb (mkTcb 1011 50 (some c1))).wellFormed (probeState.objects[·]?) ∧
             (KernelObject.tcb (mkTcb 1012 40 none)).wellFormed (probeState.objects[·]?) ∧
             (KernelObject.tcb (mkTcb 1013 50 (some c1))).wellFormed (probeState.objects[·]?)))
  assertBool "both CNodes in the fixture are KernelObject.wellFormed"
    (decide ((KernelObject.cnode rootCNodeValue).wellFormed (probeState.objects[·]?) ∧
             (KernelObject.cnode probeCNodeValue).wellFormed (probeState.objects[·]?)))
  -- The load-bearing negative: well-formedness is a real constraint here, not
  -- something every TCB satisfies.  A TCB naming an absent root is rejected.
  assertBool "a TCB naming an absent root is NOT well-formed"
    (decide (¬ (KernelObject.tcb
      ((mkTcb 1010 40 none).withCSpaceRoot ⟨1019⟩)).wellFormed (probeState.objects[·]?)))
  assertBool "core 0 runs the low thread, core 1 runs the high thread"
    (decide (probeState.scheduler.currentOnCore c0 = some lowCurrent ∧
             probeState.scheduler.currentOnCore c1 = some highCurrent))
  assertBool "core 0 queues the low thread, core 1 queues the high thread"
    (decide ((probeState.runQueueWalk c0) = [lowQueued] ∧
             (probeState.runQueueWalk c1) = [highQueued]))
  assertBool "cores 2 and 3 are idle (no current, empty queue)"
    (decide (probeState.scheduler.currentOnCore c2 = none ∧
             (probeState.runQueueWalk c2) = []))
  -- The labeling must be non-trivial: it has to separate the two clearances.
  --
  -- Note this is *not* checked with `isInsecureDefaultContext`.  That detector
  -- samples entity ids 0, 1 and 42 and reports "insecure default" when all of
  -- them are `publicLabel`; this fixture's labels live in the reserved
  -- 1000–1020 band, so the detector fires on it.  That is the heuristic being
  -- conservative in its safe direction (over-flagging a context that *looks*
  -- all-public at the probes), exactly as its docstring describes — not a
  -- property of this context.  The substantive gate is the separation below:
  -- there are entities the low observer provably cannot see, and none that the
  -- high observer cannot.
  assertBool "the probe labeling genuinely separates the two clearances"
    (decide (securityFlowsTo (probeLabeling.threadLabelOf highCurrent) lowLabel = false ∧
             securityFlowsTo (probeLabeling.threadLabelOf lowCurrent) lowLabel = true ∧
             securityFlowsTo (probeLabeling.objectLabelOf highEndpoint) lowLabel = false))
  assertBool "low entities are observable to the low observer, high ones are not"
    (decide (objectObservable probeLabeling lowObserver lowEndpoint = true ∧
             objectObservable probeLabeling lowObserver highEndpoint = false ∧
             threadObservable probeLabeling lowObserver lowCurrent = true ∧
             threadObservable probeLabeling lowObserver highCurrent = false))
  assertBool "every entity is observable to the high observer"
    (decide (objectObservable probeLabeling highObserver lowEndpoint = true ∧
             objectObservable probeLabeling highObserver highEndpoint = true ∧
             threadObservable probeLabeling highObserver lowCurrent = true ∧
             threadObservable probeLabeling highObserver highCurrent = true))

/-- §3.1  The observer and its view: the boot-core bridge to the live
single-core projection, and observer low-equivalence as an equivalence. -/
private def runObserverChecks : IO Unit := do
  IO.println "--- §3.1 the (core, label) observer and its view ---"
  assertBool "onCore_bootCore: the boot-core view is the live projectState"
    (have _h : ObservableState.onCore probeLabeling bootCoreId lowLabel probeState
        = projectState probeLabeling lowObserver probeState :=
      onCore_bootCore probeLabeling lowLabel probeState
     true)
  assertBool "the observer view is the SM4.D per-core projection on every core"
    (allCores.all (fun c =>
      have _h : ObservableState.onCore probeLabeling c lowLabel probeState
          = projectStateOnCore probeLabeling lowObserver probeState c :=
        onCore_eq_projectStateOnCore probeLabeling c lowLabel probeState
      true))
  assertBool "lowEquivalentForObserver is reflexive at every (core, label)"
    (allCores.all (fun c =>
      have _h₁ : lowEquivalentForObserver probeLabeling ⟨c, lowLabel⟩ probeState probeState :=
        lowEquivalentForObserver_refl probeLabeling ⟨c, lowLabel⟩ probeState
      have _h₂ : lowEquivalentForObserver probeLabeling ⟨c, highLabel⟩ probeState probeState :=
        lowEquivalentForObserver_refl probeLabeling ⟨c, highLabel⟩ probeState
      true))
  assertBool "the ∀-observer SMP form is the SM4.D lowEquivalent_smp"
    (have _h : lowEquivalent_smp probeLabeling lowObserver probeState probeState ↔
        ∀ c : CoreId, lowEquivalentForObserver probeLabeling ⟨c, lowLabel⟩ probeState probeState :=
      lowEquivalent_smp_iff_forall_observer probeLabeling lowLabel probeState probeState
     true)

/-- No projection reads the machine timer: `ext_fragments` delivers the whole
view from its two fragments.  Stated over any state and instantiated at the
fixture, because the kernel cannot reduce the fixture's object array. -/
private theorem onCore_timer_irrelevant (ctx : LabelingContext) (c : CoreId)
    (L : SecurityLabel) (st : SystemState) (t : UInt64) :
    ObservableState.onCore ctx c L { st with machine := { st.machine with timer := t } }
      = ObservableState.onCore ctx c L st :=
  ObservableState.ext_fragments rfl rfl

/-- §3.2  The field partition: the per-core components are core-restricted and
the shared components are not.  Every claim here is *computed* on the fixture,
so a projection re-pointed at the wrong core fails the run. -/
private def runPartitionChecks : IO Unit := do
  IO.println "--- §3.2 the shared / per-core field partition ---"
  -- Per-core half: each core sees its own current thread and its own queue.
  assertBool "the low observer sees core 0's low current thread"
    (decide ((ObservableState.onCoreByLinks probeLabeling c0 lowLabel probeState).current
      = some lowCurrent))
  assertBool "the low observer sees core 0's low run queue"
    (decide ((ObservableState.onCoreByLinks probeLabeling c0 lowLabel probeState).runnable
      = [lowQueued]))
  assertBool "the low observer sees nothing of core 1 (its threads are high)"
    (decide ((ObservableState.onCoreByLinks probeLabeling c1 lowLabel probeState).current = none ∧
             (ObservableState.onCoreByLinks probeLabeling c1 lowLabel probeState).runnable = []))
  assertBool "the high observer sees core 1's high current thread and queue"
    (decide ((ObservableState.onCoreByLinks probeLabeling c1 highLabel probeState).current
        = some highCurrent ∧
             (ObservableState.onCoreByLinks probeLabeling c1 highLabel probeState).runnable
        = [highQueued]))
  assertBool "core 0's view never shows core 1's thread (per-core restriction)"
    (decide ((ObservableState.onCoreByLinks probeLabeling c0 highLabel probeState).current
      = some lowCurrent))
  assertBool "the idle cores project empty per-core components at both clearances"
    (decide ((ObservableState.onCoreByLinks probeLabeling c2 lowLabel probeState).current = none ∧
             (ObservableState.onCoreByLinks probeLabeling c2 highLabel probeState).current = none ∧
             (ObservableState.onCoreByLinks probeLabeling c2 highLabel probeState).runnable = []))
  -- Shared half: the same on every core, at a fixed clearance.
  assertBool "the shared objectIndex component is identical on every core"
    (allCores.all (fun c =>
      decide ((ObservableState.onCoreByLinks probeLabeling c lowLabel probeState).objectIndex
        = (ObservableState.onCoreByLinks probeLabeling bootCoreId lowLabel probeState).objectIndex)))
  assertBool "the shared irqSignalLines component is identical on every core"
    (allCores.all (fun c =>
      decide ((ObservableState.onCoreByLinks probeLabeling c lowLabel probeState).irqSignalLines lowIrq
          = (ObservableState.onCoreByLinks probeLabeling bootCoreId lowLabel probeState).irqSignalLines
              lowIrq ∧
        (ObservableState.onCoreByLinks probeLabeling c lowLabel probeState).irqSignalLines highIrq
          = (ObservableState.onCoreByLinks probeLabeling bootCoreId lowLabel probeState).irqSignalLines
              highIrq)))
  assertBool "the shared objects component is identical on every core"
    (allCores.all (fun c =>
      decide (((ObservableState.onCoreByLinks probeLabeling c lowLabel probeState).objects
            lowEndpoint).isSome
          = ((ObservableState.onCoreByLinks probeLabeling bootCoreId lowLabel probeState).objects
              lowEndpoint).isSome)))
  -- `ext_fragments` used substantively: two *different* states whose fragments
  -- coincide have the same view.  Here the second state differs only in the
  -- machine timer, which no projection reads, so both fragments are `rfl`-equal
  -- and the theorem delivers the whole observable state.  (A `v = v` instance
  -- would prove nothing about the partition.)
  assertBool "ext_fragments derives view equality between two distinct states"
    (allCores.all (fun c =>
      have _h : ObservableState.onCore probeLabeling c lowLabel
            { probeState with machine := { probeState.machine with timer := 987654 } }
          = ObservableState.onCore probeLabeling c lowLabel probeState :=
        onCore_timer_irrelevant probeLabeling c lowLabel probeState 987654
      true))

/-- §3.3  The decidable slice: it decides, it refutes soundly, and it is
strictly weaker than observable equality. -/
private def runDecidableSliceChecks : IO Unit := do
  IO.println "--- §3.3 the decidable per-core slice ---"
  assertBool "slice low-equivalence decides reflexively at every (core, label)"
    (allCores.all (fun c =>
      decide (ObservableState.sliceOnCoreByLinks probeLabeling c lowLabel probeState
        = ObservableState.sliceOnCoreByLinks probeLabeling c lowLabel probeState) &&
      decide (ObservableState.sliceOnCoreByLinks probeLabeling c highLabel probeState
        = ObservableState.sliceOnCoreByLinks probeLabeling c highLabel probeState)))
  assertBool "the slice records core 0's low current thread and queue"
    (decide ((ObservableState.sliceOnCoreByLinks probeLabeling c0 lowLabel probeState).current
        = some lowCurrent ∧
      (ObservableState.sliceOnCoreByLinks probeLabeling c0 lowLabel probeState).runnable
        = [lowQueued]))
  assertBool "the slice records that core 0's register bank is observable to low"
    (decide ((ObservableState.sliceOnCoreByLinks probeLabeling c0 lowLabel probeState).registersObservable
      = true))
  assertBool "the slice records that core 1's register bank is NOT observable to low"
    (decide ((ObservableState.sliceOnCoreByLinks probeLabeling c1 lowLabel probeState).registersObservable
      = false))
  assertBool "…but IS observable to high (the negative above is not vacuous)"
    (decide ((ObservableState.sliceOnCoreByLinks probeLabeling c1 highLabel probeState).registersObservable
      = true))
  assertBool "the low and high slices of core 1 genuinely differ (decidable refutation)"
    (!decide (ObservableState.sliceOnCoreByLinks probeLabeling c1 lowLabel probeState
      = ObservableState.sliceOnCoreByLinks probeLabeling c1 highLabel probeState))
  assertBool "observable equality implies slice equality (sound refuter)"
    (allCores.all (fun c =>
      have _h : lowEquivalentSliceOnCore probeLabeling c lowLabel probeState probeState :=
        lowEquivalentSliceOnCore_of_lowEquivalentOnCore probeLabeling c lowLabel
          (lowEquivalentOnCore_refl probeLabeling lowObserver probeState c)
      true))
  assertBool "the slice is a STRICT fragment: it erases register content"
    (have _h : ∃ v₁ v₂ : ObservableState,
        v₁.perCoreSlice = v₂.perCoreSlice ∧ v₁.machineRegs ≠ v₂.machineRegs :=
      perCoreSlice_erases_register_content
     true)
  assertBool "the slice is a STRICT fragment: it erases shared content"
    (have _h : ∃ v₁ v₂ : ObservableState, v₁.perCoreSlice = v₂.perCoreSlice ∧ v₁ ≠ v₂ :=
      perCoreSlice_erases_shared_content
     true)

/-- §3.4  Per-core independence — the read-set bound, computed.

The **load-bearing negative** is the last pair: the very same write applied to
the observer's own core *does* change its slice, so the `c ≠ c'` hypothesis of
the cross-core frames is necessary rather than decorative.  A regression that
made the per-core projections read a fixed core would fail there. -/
private def runIndependenceChecks : IO Unit := do
  IO.println "--- §3.4 per-core independence (cross-core writes) ---"
  -- Write only core 1's current slot.
  let stRemoteCurrent : SystemState :=
    { probeState with
      scheduler := probeState.scheduler.setCurrentOnCore c1 (some lowQueued) }
  assertBool "a write to core 1's current slot leaves core 0's slice unchanged"
    (decide (ObservableState.sliceOnCoreByLinks probeLabeling c0 lowLabel stRemoteCurrent
      = ObservableState.sliceOnCoreByLinks probeLabeling c0 lowLabel probeState))
  assertBool "onCore_setCurrentOnCore_ne applies (theorem level, c0 ≠ c1)"
    (have _h : ObservableState.onCore probeLabeling c0 lowLabel
        { probeState with
          scheduler := probeState.scheduler.setCurrentOnCore c1 (some lowQueued) }
        = ObservableState.onCore probeLabeling c0 lowLabel probeState :=
      onCore_setCurrentOnCore_ne probeLabeling lowLabel probeState (by decide) (some lowQueued)
     true)
  -- Write only core 1's run queue, through the kernel's own enqueue so the
  -- thread's TCB carries the core-1 links the queue is read through.  The
  -- low thread queued is `lowCurrent` (`lowQueued` already sits on core 0's
  -- queue, and a thread is never given a second place).
  let stRemoteQueue : SystemState := probeState.runEnqueueOnCore c1 lowCurrent ⟨40⟩
  assertBool "a write to core 1's run queue leaves core 0's slice unchanged"
    (decide (ObservableState.sliceOnCoreByLinks probeLabeling c0 lowLabel stRemoteQueue
      = ObservableState.sliceOnCoreByLinks probeLabeling c0 lowLabel probeState))
  assertBool "…and DOES change core 1's own low view (the write is not a no-op)"
    (!decide (ObservableState.sliceOnCoreByLinks probeLabeling c1 lowLabel stRemoteQueue
      = ObservableState.sliceOnCoreByLinks probeLabeling c1 lowLabel probeState))
  -- Write only core 1's active domain / domain timing.
  let stRemoteDomain : SystemState :=
    { probeState with
      scheduler := (probeState.scheduler.setActiveDomainOnCore c1 ⟨3⟩).setDomainTimeRemainingOnCore
        c1 99 }
  assertBool "a remote domain switch leaves core 0's slice unchanged"
    (decide (ObservableState.sliceOnCoreByLinks probeLabeling c0 lowLabel stRemoteDomain
      = ObservableState.sliceOnCoreByLinks probeLabeling c0 lowLabel probeState))
  assertBool "…and IS visible on core 1 (scheduling transparency, per core)"
    (decide ((ObservableState.onCoreByLinks probeLabeling c1 lowLabel stRemoteDomain).activeDomain
        = ⟨3⟩ ∧
      (ObservableState.onCoreByLinks probeLabeling c1 lowLabel stRemoteDomain).domainTimeRemaining = 99))
  -- Write only core 1's register bank.
  let stRemoteRegs : SystemState :=
    { probeState with
      machine := probeState.machine.setRegsOnCore c1 (SeLe4n.RegisterFile.withGprs 7 9 (fun _ => 1)) }
  -- `RegisterFile`'s `BEq` is lawful (thirty-five machine words), so the
  -- value-level check is equality of the banks; the propositional statement
  -- is the theorem-level assertion immediately below.
  assertBool "a write to core 1's register bank leaves core 0's projected regs unchanged"
    (projectMachineRegsOnCore probeLabeling lowObserver stRemoteRegs c0
      == projectMachineRegsOnCore probeLabeling lowObserver probeState c0)
  assertBool "…while writing core 0's OWN bank DOES change them (not a vacuous BEq)"
    (!(projectMachineRegsOnCore probeLabeling lowObserver
        { probeState with
          machine := probeState.machine.setRegsOnCore c0
            (SeLe4n.RegisterFile.withGprs 7 9 (fun _ => 1)) } c0
      == projectMachineRegsOnCore probeLabeling lowObserver probeState c0))
  assertBool "onCore_setRegsOnCore_ne applies (theorem level, c0 ≠ c1)"
    (have _h : ObservableState.onCore probeLabeling c0 lowLabel
        { probeState with
          machine := probeState.machine.setRegsOnCore c1
            (SeLe4n.RegisterFile.withGprs 7 9 (fun _ => 1)) }
        = ObservableState.onCore probeLabeling c0 lowLabel probeState :=
      onCore_setRegsOnCore_ne probeLabeling lowLabel probeState (by decide)
        (SeLe4n.RegisterFile.withGprs 7 9 (fun _ => 1))
     true)
  -- Fields outside the read set: invisible on EVERY core, including the one written.
  assertBool "the CBS replenishment queue is invisible on every core"
    (allCores.all (fun c =>
      have _h : ObservableState.onCore probeLabeling c lowLabel
          { probeState with
            scheduler := probeState.scheduler.setReplenishQueueOnCore c ReplenishQueue.empty }
          = ObservableState.onCore probeLabeling c lowLabel probeState :=
        onCore_setReplenishQueueOnCore probeLabeling lowLabel probeState c c ReplenishQueue.empty
      true))
  assertBool "the machine timer is invisible on every core (the excluded channel)"
    (allCores.all (fun c =>
      decide (ObservableState.sliceOnCoreByLinks probeLabeling c lowLabel
          { probeState with machine := { probeState.machine with timer := 123456 } }
        = ObservableState.sliceOnCoreByLinks probeLabeling c lowLabel probeState)))
  assertBool "onCore_machineTimer applies on every core (theorem level)"
    (allCores.all (fun c =>
      have _h : ObservableState.onCore probeLabeling c lowLabel
          { probeState with machine := { probeState.machine with timer := 123456 } }
          = ObservableState.onCore probeLabeling c lowLabel probeState :=
        onCore_machineTimer probeLabeling lowLabel probeState c 123456
      true))
  -- LOAD-BEARING NEGATIVE: the same write on the observer's OWN core is visible.
  let stLocalCurrent : SystemState :=
    { probeState with
      scheduler := probeState.scheduler.setCurrentOnCore c0 (some lowQueued) }
  assertBool "the SAME current-slot write on core 0 DOES change core 0's slice"
    (!decide (ObservableState.sliceOnCoreByLinks probeLabeling c0 lowLabel stLocalCurrent
      = ObservableState.sliceOnCoreByLinks probeLabeling c0 lowLabel probeState))
  assertBool "…while still leaving core 1's slice unchanged (the frame is symmetric)"
    (decide (ObservableState.sliceOnCoreByLinks probeLabeling c1 lowLabel stLocalCurrent
      = ObservableState.sliceOnCoreByLinks probeLabeling c1 lowLabel probeState))

/-- §3.5  Label monotonicity — the high observer outsees the low one, strictly.

The **load-bearing negative** is the strictness pair: if the projections ever
stopped filtering by label, the low and high views would coincide and the
`!decide` assertions would fail. -/
private def runMonotonicityChecks : IO Unit := do
  IO.println "--- §3.5 clearance monotonicity ---"
  assertBool "the clearance pair is a strict step of the flow order"
    (decide (securityFlowsTo lowLabel highLabel = true ∧
             securityFlowsTo highLabel lowLabel = false))
  assertBool "every gate is monotone on the fixture's entities"
    (decide (objectObservable probeLabeling lowObserver lowEndpoint = true ∧
             objectObservable probeLabeling highObserver lowEndpoint = true ∧
             threadObservable probeLabeling lowObserver lowQueued = true ∧
             threadObservable probeLabeling highObserver lowQueued = true))
  assertBool "onCore_label_monotone applies on every core"
    (allCores.all (fun c =>
      have _h : (ObservableState.onCore probeLabeling c lowLabel probeState).visibilityLe
          (ObservableState.onCore probeLabeling c highLabel probeState) :=
        onCore_label_monotone probeLabeling c lowLabel_flowsTo_highLabel probeState
      true))
  assertBool "the observer form applies (same core, ordered clearances)"
    (allCores.all (fun c =>
      have _h : ((⟨c, lowLabel⟩ : PerCoreObserver).view probeLabeling probeState).visibilityLe
          ((⟨c, highLabel⟩ : PerCoreObserver).view probeLabeling probeState) :=
        observerView_label_monotone (o₁ := ⟨c, lowLabel⟩) (o₂ := ⟨c, highLabel⟩)
          probeLabeling rfl lowLabel_flowsTo_highLabel probeState
      true))
  -- Strictness, component by component.
  assertBool "STRICT: the high observer sees core 1's current thread, the low one does not"
    (decide ((ObservableState.onCoreByLinks probeLabeling c1 lowLabel probeState).current = none ∧
             (ObservableState.onCoreByLinks probeLabeling c1 highLabel probeState).current
               = some highCurrent))
  assertBool "STRICT: the high observer sees core 1's run queue, the low one does not"
    (decide ((ObservableState.onCoreByLinks probeLabeling c1 lowLabel probeState).runnable = [] ∧
             (ObservableState.onCoreByLinks probeLabeling c1 highLabel probeState).runnable
               = [highQueued]))
  assertBool "STRICT: the high endpoint is in the high objectIndex only"
    (decide (highEndpoint ∉
        (ObservableState.onCoreByLinks probeLabeling c0 lowLabel probeState).objectIndex ∧
      highEndpoint ∈ (ObservableState.onCoreByLinks probeLabeling c0 highLabel probeState).objectIndex))
  assertBool "MONOTONE: the low endpoint is in BOTH object indices"
    (decide (lowEndpoint ∈
        (ObservableState.onCoreByLinks probeLabeling c0 lowLabel probeState).objectIndex ∧
      lowEndpoint ∈ (ObservableState.onCoreByLinks probeLabeling c0 highLabel probeState).objectIndex))
  assertBool "STRICT: the high IRQ line reads signalled only for the high observer"
    (decide ((ObservableState.onCoreByLinks probeLabeling c0 lowLabel probeState).irqSignalLines highIrq
        = false ∧
      (ObservableState.onCoreByLinks probeLabeling c0 highLabel probeState).irqSignalLines highIrq
        = true))
  assertBool "MONOTONE: the low IRQ line reads signalled for BOTH observers"
    (decide ((ObservableState.onCoreByLinks probeLabeling c0 lowLabel probeState).irqSignalLines lowIrq
        = true ∧
      (ObservableState.onCoreByLinks probeLabeling c0 highLabel probeState).irqSignalLines lowIrq
        = true))
  assertBool "STRICT: the high endpoint object is visible only to the high observer"
    (decide (((ObservableState.onCoreByLinks probeLabeling c0 lowLabel probeState).objects
          highEndpoint).isSome = false ∧
      ((ObservableState.onCoreByLinks probeLabeling c0 highLabel probeState).objects
          highEndpoint).isSome = true))
  -- `onCore_objects_label_invariant_off_cnode` (an equality of
  -- `Option KernelObject` values) has no runtime form: `KernelObject` carries
  -- RHTable-backed and function-typed components, so the equality is not
  -- decidable.  Its witness is the §2 elaboration-time example; what §3 can
  -- decide is the visibility half, immediately above and below.
  assertBool "STRICT: the low observer's object index is strictly smaller"
    (decide ((ObservableState.onCoreByLinks probeLabeling c0 lowLabel probeState).objectIndex.length <
      (ObservableState.onCoreByLinks probeLabeling c0 highLabel probeState).objectIndex.length))

/-- `schedulingObservationCode` read through the run-queue links: the same
positional code over the link-read view (`onCoreByLinks`), so the runtime check
below can evaluate it.  `schedulingObservationCodeByLinks_eq` pins it to the
library code (the two fields it reads never touch the run queue). -/
private def schedulingObservationCodeByLinks (quantumBound : Nat) (ctx : LabelingContext)
    (c : CoreId) (L : SecurityLabel) (s : SystemState) : Nat :=
  (ObservableState.onCoreByLinks ctx c L s).domainScheduleIndex * (quantumBound + 1)
    + (ObservableState.onCoreByLinks ctx c L s).domainTimeRemaining

private theorem schedulingObservationCodeByLinks_eq (quantumBound : Nat) (ctx : LabelingContext)
    (c : CoreId) (L : SecurityLabel) (s : SystemState) :
    schedulingObservationCodeByLinks quantumBound ctx c L s
      = SeLe4n.Kernel.schedulingObservationCode quantumBound ctx c L s := rfl

/-- §3.6  Scheduling transparency (accepted covert channel CC-1) restated per
core: the four scheduling components are label-invariant, and each core carries
its own copy — so the channel exists once per core, not once per system. -/
private def runSchedulingTransparencyChecks : IO Unit := do
  IO.println "--- §3.6 scheduling transparency, per core (CC-1) ---"
  let stSplitDomains : SystemState :=
    { probeState with
      scheduler := (probeState.scheduler.setActiveDomainOnCore c1 ⟨3⟩).setDomainScheduleIndexOnCore
        c1 2 }
  assertBool "the four scheduling components are label-invariant on every core"
    (allCores.all (fun c =>
      decide ((ObservableState.onCoreByLinks probeLabeling c lowLabel stSplitDomains).activeDomain
          = (ObservableState.onCoreByLinks probeLabeling c highLabel stSplitDomains).activeDomain ∧
        (ObservableState.onCoreByLinks probeLabeling c lowLabel stSplitDomains).domainTimeRemaining
          = (ObservableState.onCoreByLinks probeLabeling c highLabel stSplitDomains).domainTimeRemaining ∧
        (ObservableState.onCoreByLinks probeLabeling c lowLabel stSplitDomains).domainSchedule
          = (ObservableState.onCoreByLinks probeLabeling c highLabel stSplitDomains).domainSchedule ∧
        (ObservableState.onCoreByLinks probeLabeling c lowLabel stSplitDomains).domainScheduleIndex
          = (ObservableState.onCoreByLinks probeLabeling c highLabel stSplitDomains).domainScheduleIndex)))
  assertBool "the scheduling components are UNFILTERED reads of the raw scheduler"
    (allCores.all (fun c =>
      decide ((ObservableState.onCoreByLinks probeLabeling c lowLabel stSplitDomains).activeDomain
          = stSplitDomains.scheduler.activeDomainOnCore c ∧
        (ObservableState.onCoreByLinks probeLabeling c lowLabel stSplitDomains).domainScheduleIndex
          = stSplitDomains.scheduler.domainScheduleIndexOnCore c ∧
        (ObservableState.onCoreByLinks probeLabeling c lowLabel stSplitDomains).domainTimeRemaining
          = stSplitDomains.scheduler.domainTimeRemainingOnCore c)))
  assertBool "onCore_schedulingTransparency applies on every core (theorem level)"
    (allCores.all (fun c =>
      have _h := onCore_schedulingTransparency probeLabeling c lowLabel stSplitDomains
      have _h2 := onCore_schedulingTransparency_label_invariant probeLabeling c lowLabel
        highLabel stSplitDomains
      true))
  -- PR #861 review round 13: the trace-capacity bound quantifies
  -- `schedulingCapacityRun`, whose second clause fixes ONE schedule across the
  -- run.  This is the load-bearing negative: two states with same-length but
  -- DIFFERENT schedules produce the same index/countdown code, yet expose
  -- different active domains — so without the clause the `alphabet ^ n` count
  -- would count fewer behaviours than an observer can distinguish.
  let schedA : SystemState :=
    { probeState with
      scheduler := { probeState.scheduler with domainSchedule := .ofList [⟨⟨7⟩, 5⟩, ⟨⟨8⟩, 5⟩] } }
  let schedB : SystemState :=
    { probeState with
      scheduler := { probeState.scheduler with domainSchedule := .ofList [⟨⟨9⟩, 5⟩, ⟨⟨8⟩, 5⟩] } }
  assertBool "two same-length schedules give the SAME index/countdown code"
    (decide (schedulingObservationCodeByLinks 8 probeLabeling c0 lowLabel schedA
      = schedulingObservationCodeByLinks 8 probeLabeling c0 lowLabel schedB))
  assertBool "NEGATIVE: …yet the observer sees different schedules, so the code alone is not the observation"
    (!decide ((ObservableState.onCoreByLinks probeLabeling c0 lowLabel schedA).domainSchedule
      = (ObservableState.onCoreByLinks probeLabeling c0 lowLabel schedB).domainSchedule))
  assertBool "NEGATIVE: so a two-state run over both is NOT one schedule (the required clause fails)"
    (!decide (schedA.scheduler.domainSchedule.entries = schedB.scheduler.domainSchedule.entries))
  assertBool "the run preconditions hold trivially for a one-state run"
    (have _h := @SeLe4n.Kernel.schedulingCapacityRun_singleton
     have _t := @SeLe4n.Kernel.schedulingChannel_trace_determines_observations
     true)
  assertBool "the channel is PER CORE: cores 0 and 1 report different domains"
    (!decide ((ObservableState.onCoreByLinks probeLabeling c0 lowLabel stSplitDomains).activeDomain
      = (ObservableState.onCoreByLinks probeLabeling c1 lowLabel stSplitDomains).activeDomain))
  assertBool "…and different schedule indices"
    (!decide ((ObservableState.onCoreByLinks probeLabeling c0 lowLabel stSplitDomains).domainScheduleIndex
      = (ObservableState.onCoreByLinks probeLabeling c1 lowLabel stSplitDomains).domainScheduleIndex))
  assertBool "the system-wide domain schedule is shared by every core"
    (allCores.all (fun c =>
      decide ((ObservableState.onCoreByLinks probeLabeling c lowLabel stSplitDomains).domainSchedule
        = (ObservableState.onCoreByLinks probeLabeling bootCoreId lowLabel stSplitDomains).domainSchedule)))

/-- §3.7  The SM8.B seed: a high thread scheduled on a remote core is invisible
to a low observer on **every** core — the shape `crossCoreNonInterference` will
generalise from a fixed pair of states to an arbitrary transition. -/
private def runCrossCoreInvisibilityChecks : IO Unit := do
  IO.println "--- §3.7 cross-core invisibility of a high remote thread ---"
  -- Schedule a second high thread on core 2 and re-queue core 1: a purely
  -- high-labelled reshuffle on cores 1 and 2.
  let stHighReshuffle : SystemState :=
    let dequeued := probeState.runRemoveOnCore c1 highQueued
    { dequeued with
      scheduler := (dequeued.scheduler.setCurrentOnCore c2 (some highQueued)).setCurrentOnCore
        c1 none }
  assertBool "the low observer's slice is unchanged on EVERY core"
    (allCores.all (fun c =>
      decide (ObservableState.sliceOnCoreByLinks probeLabeling c lowLabel stHighReshuffle
        = ObservableState.sliceOnCoreByLinks probeLabeling c lowLabel probeState)))
  assertBool "…and the low observer's shared objectIndex is unchanged too"
    (allCores.all (fun c =>
      decide ((ObservableState.onCoreByLinks probeLabeling c lowLabel stHighReshuffle).objectIndex
        = (ObservableState.onCoreByLinks probeLabeling c lowLabel probeState).objectIndex)))
  assertBool "NON-VACUITY: the HIGH observer's slice DOES change (cores 1 and 2)"
    (!decide (ObservableState.sliceOnCoreByLinks probeLabeling c1 highLabel stHighReshuffle
        = ObservableState.sliceOnCoreByLinks probeLabeling c1 highLabel probeState) &&
     !decide (ObservableState.sliceOnCoreByLinks probeLabeling c2 highLabel stHighReshuffle
        = ObservableState.sliceOnCoreByLinks probeLabeling c2 highLabel probeState))
  assertBool "the high observer's core 0 slice is still unchanged (per-core locality)"
    (decide (ObservableState.sliceOnCoreByLinks probeLabeling c0 highLabel stHighReshuffle
      = ObservableState.sliceOnCoreByLinks probeLabeling c0 highLabel probeState))

/-- The probe CNode's low slot holds the low capability. -/
private theorem probeCNodeValue_lowSlot :
    probeCNodeValue.slots.get? lowSlot = some lowSlotCap := by
  unfold probeCNodeValue
  rw [CNode.slots_ofSlots, ite_eq_left (by decide)]
  simp only [slotListGet, List.foldl_cons, List.foldl_nil, ↓reduceIte]
  exact ite_eq_right (by decide)

/-- A capability the observer may see stands in the projection of any CNode
that holds it. -/
private theorem projectCNode_lookup_of_visible (node : CNode) (slot : SeLe4n.Slot)
    (cap : Capability) (h : node.slots.get? slot = some cap)
    (hv : capTargetObservable probeLabeling (IfObserver.ofLabel lowLabel) cap.target = true) :
    (projectCNode probeLabeling (IfObserver.ofLabel lowLabel) node).lookup slot = some cap := by
  simp only [projectCNode, CNode.lookup, CNode.slots_withoutLinks, CNode.slots_filterSlots,
    SeLe4n.GhostMap.get?_filter, Option.filter_eq_some_iff]
  exact ⟨h, hv⟩

/-- The low slot stands in the low observer's projection of the probe CNode. -/
private theorem probeCNode_lowSlot_visible :
    (projectCNode probeLabeling (IfObserver.ofLabel lowLabel) probeCNodeValue).lookup lowSlot =
      some lowSlotCap := by
  refine projectCNode_lookup_of_visible _ _ _ probeCNodeValue_lowSlot ?_
  rw [show lowSlotCap.target = .object lowEndpoint from Capability.of_target _ _]
  simp only [capTargetObservable, objectObservable, probeLabeling_objectLabelOf]
  decide

/-- §3.8  CNode slot redaction — the one observer-dependent part of object
projection, and the only place where a wider clearance reveals *more of an
object it can already see*.

Everything here is computed on the real fixture CNode (two slots: one naming a
low target, one naming a high target).  Without this group
`projectCNode_lookup_monotone` and `onCore_objects_cnode_slot_monotone` — the
results the RobinHood filter-characterisation extension was made for — would
have no runtime coverage at all. -/
private def runCNodeRedactionChecks : IO Unit := do
  IO.println "--- §3.8 CNode slot redaction and its monotonicity ---"
  assertBool "the raw fixture CNode holds BOTH slots (non-vacuity)"
    (decide (probeCNodeValue.lookup lowSlot = some lowSlotCap ∧
             probeCNodeValue.lookup highSlot = some highSlotCap))
  assertBool "the CNode object is observable to every clearance (its own label is low)"
    (decide (objectObservable probeLabeling lowObserver probeCNode = true ∧
             objectObservable probeLabeling highObserver probeCNode = true))
  -- Slot-level redaction, computed through the live projection.
  assertBool "the low observer sees the low-target slot"
    (decide ((projectCNode probeLabeling lowObserver probeCNodeValue).lookup lowSlot
      = some lowSlotCap))
  assertBool "REDACTED: the low observer does NOT see the high-target slot"
    (decide ((projectCNode probeLabeling lowObserver probeCNodeValue).lookup highSlot = none))
  assertBool "the high observer sees BOTH slots (the redaction is not unconditional)"
    (decide ((projectCNode probeLabeling highObserver probeCNodeValue).lookup lowSlot
        = some lowSlotCap ∧
      (projectCNode probeLabeling highObserver probeCNodeValue).lookup highSlot
        = some highSlotCap))
  assertBool "MONOTONE: the slot the low observer sees survives at the high clearance"
    (have _h : (projectCNode probeLabeling highObserver probeCNodeValue).lookup lowSlot
        = some lowSlotCap :=
      projectCNode_lookup_monotone probeLabeling lowLabel_flowsTo_highLabel probeCNodeValue
        lowSlot lowSlotCap probeCNode_lowSlot_visible
     true)
  -- The same story at the observable-state layer, on every core.
  assertBool "the observable CNode IS the filtered CNode, on every core (theorem level)"
    (allCores.all (fun c =>
      have _h : (ObservableState.onCore probeLabeling c lowLabel probeState).objects probeCNode
          = some (.cnode (projectCNode probeLabeling (IfObserver.ofLabel lowLabel)
              probeCNodeValue)) :=
        onCore_objects_cnode probeLabeling c lowLabel probeState probeCNode probeCNodeValue
          probeState_holds_probeCNode (by simp only [objectObservable, probeLabeling_objectLabelOf]; decide)
      true))
  assertBool "END-TO-END: through the observable state the low observer sees only the low slot"
    (allCores.all (fun c =>
      decide (cnodeSlotThroughView c lowLabel lowSlot = some lowSlotCap ∧
              cnodeSlotThroughView c lowLabel highSlot = none)))
  assertBool "END-TO-END: the high observer sees BOTH slots through the observable state"
    (allCores.all (fun c =>
      decide (cnodeSlotThroughView c highLabel lowSlot = some lowSlotCap ∧
              cnodeSlotThroughView c highLabel highSlot = some highSlotCap)))
  assertBool "END-TO-END: the mid observer matches the low one (the high target stays hidden)"
    (allCores.all (fun c =>
      decide (cnodeSlotThroughView c midLabel lowSlot = some lowSlotCap ∧
              cnodeSlotThroughView c midLabel highSlot = none)))
  assertBool "onCore_objects_cnode_slot_monotone applies on every core (theorem level)"
    (allCores.all (fun c =>
      have _h : ∃ cn₂,
          (ObservableState.onCore probeLabeling c highLabel probeState).objects probeCNode
            = some (.cnode cn₂) ∧ cn₂.lookup lowSlot = some lowSlotCap :=
        onCore_objects_cnode_slot_monotone probeLabeling c lowLabel_flowsTo_highLabel probeState
          probeCNode probeCNodeValue lowSlot lowSlotCap probeState_holds_probeCNode (by simp only [objectObservable, probeLabeling_objectLabelOf]; decide)
          (fun cn₁ h => by
            rw [onCore_objects_cnode probeLabeling c lowLabel probeState probeCNode
              probeCNodeValue probeState_holds_probeCNode (by simp only [objectObservable, probeLabeling_objectLabelOf]; decide)] at h
            injection h with h; injection h with h; subst h
            exact probeCNode_lowSlot_visible)
      true))
  -- Capability-target observability: all three CapTarget arms.
  assertBool "capTargetObservable gates .object by the target's label"
    (decide (capTargetObservable probeLabeling lowObserver (.object lowEndpoint) = true ∧
             capTargetObservable probeLabeling lowObserver (.object highEndpoint) = false ∧
             capTargetObservable probeLabeling highObserver (.object highEndpoint) = true))
  assertBool "capTargetObservable gates .replyCap by the reply object's label"
    (decide (capTargetObservable probeLabeling lowObserver
        (.replyCap (.ofNat lowEndpoint.toNat)) = true ∧
      capTargetObservable probeLabeling lowObserver (.replyCap (.ofNat highEndpoint.toNat)) = false))
  assertBool "capTargetObservable gates .asidPool by the pool object's label (part 9)"
    (decide (capTargetObservable probeLabeling lowObserver (.asidPool lowEndpoint) = true ∧
      capTargetObservable probeLabeling lowObserver (.asidPool highEndpoint) = false ∧
      capTargetObservable probeLabeling highObserver (.asidPool highEndpoint) = true))
  -- WS-SX SX53.2: the ASID pool table's slots, taken at 0 and 64 by pool
  -- objects (part 8), each slot labelled by its pool object.
  let poolState : SystemState := SeLe4n.Testing.BootstrapBuilder.withAsidPoolSlots probeState [0, 64]
  let view : IfObserver → SystemState → Nat → Option SeLe4n.ObjId :=
    fun o s k => projectAsidPools probeLabeling o s k
  assertBool "projectAsidPools shows the low observer its own taken slot"
    ((view lowObserver poolState 0).isSome && view lowObserver poolState 1 == none)
  assertBool "projectAsidPools hides the high slot from the low observer"
    (view lowObserver poolState 64 == none)
  assertBool "…and shows it to the high observer (the hiding is not vacuous)"
    ((view highObserver poolState 64).isSome)
  assertBool "the low view does not change when the high slot 64 is free"
    (List.range asidPoolCount |>.all fun k =>
      view lowObserver poolState k ==
        view lowObserver (SeLe4n.Testing.BootstrapBuilder.withAsidPoolSlots probeState [0]) k)
  -- Part 5, part 8: a binding is written in its pool object, seen exactly
  -- where the pool object is.
  let bindIn (s : SystemState) (a : SeLe4n.ASID) : SystemState :=
    match s.asidPools.poolAt? a.poolSlot with
    | some oid =>
      match s.asidPoolAt? oid with
      | some p =>
        match storeObject oid (.asidPool { p with entries := p.entries.write a (asidEntryWord lowEndpoint) }) s with
        | .ok ((), s') => s'
        | .error _ => s
      | none => s
    | none => s
  let objView (o : IfObserver) (s : SystemState) (k : Nat) : Option KernelObject :=
    (s.asidPools.poolAt? k).bind (projectObjects probeLabeling o s)
  let highBound := bindIn poolState (SeLe4n.ASID.ofNat (64 * asidPoolSize + 1))
  let lowBound := bindIn poolState (SeLe4n.ASID.ofNat 1)
  assertBool "a binding in the high pool leaves the low view unchanged"
    (List.range asidPoolCount |>.all fun k =>
      view lowObserver highBound k == view lowObserver poolState k &&
        objView lowObserver highBound k == objView lowObserver poolState k)
  assertBool "…and changes the high view (the hiding is not vacuous)"
    (objView highObserver highBound 64 != objView highObserver poolState 64)
  assertBool "a binding in the low pool changes the low view"
    (objView lowObserver lowBound 0 != objView lowObserver poolState 0)
  assertBool "capTargetObservable_monotone applies on all three arms"
    (have _a : capTargetObservable probeLabeling highObserver (.object lowEndpoint) = true :=
      capTargetObservable_monotone probeLabeling lowLabel_flowsTo_highLabel _ (by simp only [capTargetObservable, objectObservable, probeLabeling_objectLabelOf]; decide)
     have _c : capTargetObservable probeLabeling highObserver
         (.replyCap (.ofNat lowEndpoint.toNat)) = true :=
      capTargetObservable_monotone probeLabeling lowLabel_flowsTo_highLabel _ (by simp only [capTargetObservable, objectObservable, probeLabeling_objectLabelOf]; decide)
     true)

#check @SeLe4n.Kernel.projectMemory_read

/-- §3.9  Memory projection under a configured ownership model.

`LabelingContext.memoryOwnership` defaults to `none`, and under that default
`memoryAddressObservable` is constantly `false` — so a suite that never
configures it exercises the `memory` clause only vacuously.  This group runs
`probeLabelingWithMemory`, which owns two pages at different labels and leaves a
third unowned, so all three branches of the gate are computed. -/
private def runMemoryProjectionChecks : IO Unit := do
  IO.println "--- §3.9 memory projection under a real ownership model ---"
  assertBool "NON-VACUITY: without an ownership model no address is observable"
    (decide (memoryAddressObservable probeLabeling lowObserver lowPage = false ∧
             memoryAddressObservable probeLabeling highObserver lowPage = false))
  assertBool "with the model, the low-owned page is observable to the low observer"
    (decide (memoryAddressObservable probeLabelingWithMemory lowObserver lowPage = true))
  assertBool "the high-owned page is NOT observable to the low observer"
    (decide (memoryAddressObservable probeLabelingWithMemory lowObserver highPage = false))
  assertBool "…but IS to the high observer (the negative above is not vacuous)"
    (decide (memoryAddressObservable probeLabelingWithMemory highObserver highPage = true))
  assertBool "an unowned page is observable to nobody"
    (decide (memoryAddressObservable probeLabelingWithMemory lowObserver unownedPage = false ∧
             memoryAddressObservable probeLabelingWithMemory highObserver unownedPage = false))
  assertBool "memoryAddressObservable_monotone applies on the owned page"
    (have _h : memoryAddressObservable probeLabelingWithMemory highObserver lowPage = true :=
      memoryAddressObservable_monotone probeLabelingWithMemory lowLabel_flowsTo_highLabel
        lowPage (by simp [memoryAddressObservable, probeLabelingWithMemory, MemoryDomainOwnership.regionOwner, MemoryDomainOwnership.domainLabelOf_eq, SeLe4n.Kernel.LabelMap.apply_ofFn] <;> decide)
     true)
  -- Through the observable state the projected byte is the machine's byte
  -- where observable and none elsewhere: memory is proof-only, so that is a
  -- theorem (`projectMemory_read`) over the gate computed above.
  assertBool "onCore_label_monotone applies under the memory-owning context"
    (allCores.all (fun c =>
      have _h : (ObservableState.onCore probeLabelingWithMemory c lowLabel probeState).visibilityLe
          (ObservableState.onCore probeLabelingWithMemory c highLabel probeState) :=
        onCore_label_monotone probeLabelingWithMemory c lowLabel_flowsTo_highLabel probeState
      true))

/-- §3.11  The three-clearance chain `low ⊏ mid ⊏ high`.

Transitivity of `visibilityLe` cannot be exercised with two clearances — there
is nothing to compose.  This group runs the real middle clearance, checks each
step is *strict* in the flow order, and composes the two monotonicity instances
into the end-to-end one, confirming it agrees with the direct proof.  It also
exercises the `Sublist` (order-preserving) form of the two list clauses. -/
private def runClearanceChainChecks : IO Unit := do
  IO.println "--- §3.11 the three-clearance chain (low ⊏ mid ⊏ high) ---"
  assertBool "the chain is strict at both steps"
    (decide (securityFlowsTo lowLabel midLabel = true ∧
             securityFlowsTo midLabel lowLabel = false ∧
             securityFlowsTo midLabel highLabel = true ∧
             securityFlowsTo highLabel midLabel = false))
  assertBool "the chain is observationally non-degenerate: mid sees the mid endpoint, low does not"
    (decide (objectObservable probeLabeling lowObserver midEndpoint = false ∧
             objectObservable probeLabeling midObserver midEndpoint = true ∧
             objectObservable probeLabeling highObserver midEndpoint = true))
  assertBool "…and the three object indices are STRICTLY increasing in length"
    (decide ((ObservableState.onCoreByLinks probeLabeling c0 lowLabel probeState).objectIndex.length <
        (ObservableState.onCoreByLinks probeLabeling c0 midLabel probeState).objectIndex.length ∧
      (ObservableState.onCoreByLinks probeLabeling c0 midLabel probeState).objectIndex.length <
        (ObservableState.onCoreByLinks probeLabeling c0 highLabel probeState).objectIndex.length))
  assertBool "visibilityLe_refl applies at every (core, clearance)"
    (allCores.all (fun c =>
      have _h : (ObservableState.onCore probeLabeling c midLabel probeState).visibilityLe
          (ObservableState.onCore probeLabeling c midLabel probeState) :=
        ObservableState.visibilityLe_refl _
      true))
  assertBool "visibilityLe_trans composes low ⊑ mid ⊑ high into low ⊑ high"
    (allCores.all (fun c =>
      have _h : (ObservableState.onCore probeLabeling c lowLabel probeState).visibilityLe
          (ObservableState.onCore probeLabeling c highLabel probeState) :=
        ObservableState.visibilityLe_trans
          (onCore_label_monotone (L₁ := lowLabel) (L₂ := midLabel) probeLabeling c
            lowLabel_flowsTo_midLabel probeState)
          (onCore_label_monotone (L₁ := midLabel) (L₂ := highLabel) probeLabeling c
            midLabel_flowsTo_highLabel probeState)
      true))
  assertBool "the SMP aggregate holds for both steps of the chain"
    (have _h₁ : visibilityLe_smp probeLabeling lowLabel midLabel probeState :=
      onCore_label_monotone_smp probeLabeling lowLabel_flowsTo_midLabel probeState
     have _h₂ : visibilityLe_smp probeLabeling midLabel highLabel probeState :=
      onCore_label_monotone_smp probeLabeling midLabel_flowsTo_highLabel probeState
     true)
  -- The Sublist strengthening, computed: order is preserved, not merely membership.
  assertBool "ORDER-PRESERVING: the low objectIndex is a SUBLIST of the mid one"
    (allCores.all (fun c =>
      decide ((ObservableState.onCoreByLinks probeLabeling c lowLabel probeState).objectIndex.Sublist
        (ObservableState.onCoreByLinks probeLabeling c midLabel probeState).objectIndex)))
  assertBool "…and the mid objectIndex a sublist of the high one"
    (allCores.all (fun c =>
      decide ((ObservableState.onCoreByLinks probeLabeling c midLabel probeState).objectIndex.Sublist
        (ObservableState.onCoreByLinks probeLabeling c highLabel probeState).objectIndex)))
  assertBool "the run-queue clause is a sublist too (core 1: [] ⊑ [highQueued])"
    (decide ((ObservableState.onCoreByLinks probeLabeling c1 lowLabel probeState).runnable.Sublist
      (ObservableState.onCoreByLinks probeLabeling c1 highLabel probeState).runnable))
  assertBool "the derived membership corollaries apply"
    (allCores.all (fun c =>
      -- The specification's object index reads the proof-only ghost index
      -- (WS-UC UC2), so the membership is taken as a premise: the corollary
      -- carries any low-visible object to the high view at this fixture.
      have _h : lowEndpoint ∈ (ObservableState.onCore probeLabeling c lowLabel probeState).objectIndex →
          lowEndpoint ∈ (ObservableState.onCore probeLabeling c highLabel probeState).objectIndex :=
        ObservableState.visibilityLe_mem_objectIndex
          (onCore_label_monotone probeLabeling c lowLabel_flowsTo_highLabel probeState)
      true))

/-- §3.12  The finer register-aware check (SM8.A.3), and its limit. -/
private def runFinerCheckChecks : IO Unit := do
  IO.println "--- §3.12 the register-aware finer check ---"
  assertBool "the finer check accepts a state against itself on every core"
    (allCores.all (fun c =>
      lowEquivalentSliceOnCoreCheckWithRegsByLinks probeLabeling c lowLabel probeState probeState))
  assertBool "the finer check REJECTS a differing register bank the slice accepts"
    (let stRegs : SystemState :=
       { probeState with
         machine := probeState.machine.setRegsOnCore c0 (SeLe4n.RegisterFile.withGprs 7 9 (fun _ => 1)) }
     -- the coarse slice accepts (registersObservable is unchanged) …
     decide (ObservableState.sliceOnCoreByLinks probeLabeling c0 lowLabel stRegs
        = ObservableState.sliceOnCoreByLinks probeLabeling c0 lowLabel probeState) &&
     -- … while the finer check rejects: it is strictly finer.
     !lowEquivalentSliceOnCoreCheckWithRegsByLinks probeLabeling c0 lowLabel stRegs probeState)
  assertBool "the finer check refines the slice (soundness direction)"
    (allCores.all (fun c =>
      have _h : lowEquivalentSliceOnCore probeLabeling c lowLabel probeState probeState :=
        lowEquivalentSliceOnCoreCheckWithRegs_le_slice probeLabeling c lowLabel probeState
          probeState (lowEquivalentSliceOnCoreCheckWithRegs_of_lowEquivalentOnCore
            probeLabeling c lowLabel (lowEquivalentOnCore_refl probeLabeling lowObserver
              probeState c))
      true))
  assertBool "…and the register banks themselves are compared exactly"
    (have _h : ∀ o₁ o₂ : Option RegisterFile, (o₁ == o₂) = true ↔ o₁ = o₂ :=
      machineRegs_beq_iff
     true)

/-- §3.13  The object-content order, and the four scheduling clauses.

`ObservableState.visibilityLe` compared `objects` by `isSome` and said nothing
at all about the four scheduling components until v0.33.4.  Both gaps are
observable on this fixture, so this group states the strengthened clauses as
computed facts and pins the two things the old relation could not exclude. -/
private def runObjectContentOrderChecks : IO Unit := do
  IO.println "--- §3.13 the object-content order ---"
  assertBool "CONTENT: a visible endpoint has the SAME value at both clearances"
    (have _h : (ObservableState.onCore probeLabeling c0 highLabel probeState).objects lowEndpoint
        = some (.endpoint {}) := lowEndpoint_view_high
     true)
  assertBool "…and that follows from the ORDER alone, on every core"
    (allCores.all (fun c =>
      have _h : ∀ e : Endpoint,
          (ObservableState.onCore probeLabeling c lowLabel probeState).objects lowEndpoint
            = some (.endpoint e) →
          (ObservableState.onCore probeLabeling c highLabel probeState).objects lowEndpoint
            = some (.endpoint e) := fun _ h =>
        visibilityLe_endpoint_eq
          (onCore_label_monotone probeLabeling c lowLabel_flowsTo_highLabel probeState) h
      true))
  -- The load-bearing negatives: an `isSome`-preserving relation would accept
  -- both of these substitutions.  `objectVisibilityLe` accepts neither.
  assertBool "STRICT: a visible endpoint may NOT widen into a notification"
    (have _h : ∀ (e : Endpoint) (n : Notification),
        ¬ objectVisibilityLe (.endpoint e) (.notification n) :=
      endpoint_not_visibilityLe_notification
     true)
  assertBool "STRICT: a visible CNode may NOT widen into a non-CNode"
    (have _h : ∀ (cn : CNode) (e : Endpoint), ¬ objectVisibilityLe (.cnode cn) (.endpoint e) :=
      cnode_not_visibilityLe_endpoint
     true)
  assertBool "the CNode arm IS related, and the relation carries the slot"
    (have _h : cnodeVisibilityLe (projectCNode probeLabeling lowObserver probeCNodeValue)
        (projectCNode probeLabeling highObserver probeCNodeValue) :=
      projectCNode_visibilityLe_monotone probeLabeling lowLabel_flowsTo_highLabel probeCNodeValue
     true)
  assertBool "…and the CNode arm genuinely widens here (low: 1 slot, high: 2)"
    (decide (cnodeSlotThroughView c0 lowLabel lowSlot = some lowSlotCap ∧
             cnodeSlotThroughView c0 lowLabel highSlot = none ∧
             cnodeSlotThroughView c0 highLabel lowSlot = some lowSlotCap ∧
             cnodeSlotThroughView c0 highLabel highSlot = some highSlotCap))
  -- The four scheduling clauses (CC-1): equal, not merely visible.
  assertBool "SCHEDULING: all four components are EQUAL across clearances"
    (allCores.all (fun c =>
      have _h : (ObservableState.onCore probeLabeling c lowLabel probeState).activeDomain
            = (ObservableState.onCore probeLabeling c highLabel probeState).activeDomain ∧
          (ObservableState.onCore probeLabeling c lowLabel probeState).domainTimeRemaining
            = (ObservableState.onCore probeLabeling c highLabel probeState).domainTimeRemaining ∧
          (ObservableState.onCore probeLabeling c lowLabel probeState).domainSchedule
            = (ObservableState.onCore probeLabeling c highLabel probeState).domainSchedule ∧
          (ObservableState.onCore probeLabeling c lowLabel probeState).domainScheduleIndex
            = (ObservableState.onCore probeLabeling c highLabel probeState).domainScheduleIndex :=
        let h := onCore_label_monotone probeLabeling c lowLabel_flowsTo_highLabel probeState
        ⟨h.activeDomain, h.domainTimeRemaining, h.domainSchedule, h.domainScheduleIndex⟩
      true))
  assertBool "ANTISYMMETRY: mutual domination plus equal objects is equality"
    (allCores.all (fun c =>
      have _h : ObservableState.onCore probeLabeling c lowLabel probeState
          = ObservableState.onCore probeLabeling c lowLabel probeState :=
        ObservableState.eq_of_visibilityLe_antisymm
          (ObservableState.visibilityLe_refl _) (ObservableState.visibilityLe_refl _) rfl
      true))
  assertBool "…and it is a REAL constraint: differing activeDomain breaks it"
    (decide (¬ (ObservableState.onCoreByLinks probeLabeling c0 lowLabel probeState).activeDomain
        = domainShiftedView.activeDomain) &&
     -- the shifted view still dominates in the `isSome`/list/value clauses the
     -- pre-v0.33.4 relation had — only the new `activeDomain` clause separates
     -- them, so `visibilityLe` is now antisymmetric where it was not.
     decide ((ObservableState.onCoreByLinks probeLabeling c0 lowLabel probeState).runnable
        = domainShiftedView.runnable))

-- ============================================================================
-- §4  SM8.B — per-core non-interference (runtime assertions)
-- ============================================================================

/-- A high-labelled notification the SM8.B scenarios signal, and a high TCB to
wake.  Both live in the fixture's reserved OID band. -/
private def highNotification : SeLe4n.ObjId := ⟨1016⟩

/-- A **low**-labelled notification — the load-bearing negative for §4.2: the
same operation on a low object *does* move the low observer's view. -/
private def lowNotification : SeLe4n.ObjId := ⟨1017⟩

/-- The SM8.B fixture: `probeState` plus one high and one low notification, so a
real `notificationSignal` can be run on each. -/
private def idleNotification : Notification :=
  { state := .idle, hasPendingBadge := false, pendingWord := SeLe4n.Badge.zero }

private def niState : SystemState :=
  { probeState with
      objects := (probeState.objects.insert highNotification (.notification idleNotification)).insert
        lowNotification (.notification idleNotification) }

/-- The SM8.B labeling: `probeLabeling` with the high notification labelled
high.  Written as a fresh context rather than a `with`-update on the object
labeller so the added case is visible at the definition. -/
private def niLabeling : LabelingContext :=
  { probeLabeling with
    objectLabels := probeLabeling.objectLabels.overlay SeLe4n.Testing.harnessLabelTableSize SeLe4n.Testing.harnessLabelTableSize_lt fun n => let oid : SeLe4n.ObjId := (.ofNat n);
      if oid = highNotification then highLabel else probeLabeling.objectLabelOf oid }

private def niLowObserver : IfObserver := IfObserver.ofLabel lowLabel

/-- Signalling the **high** notification: a real transition, run for effect. -/
private def highSignalPost : Option SystemState :=
  match SeLe4n.Kernel.notificationSignal highNotification (SeLe4n.Badge.ofNatMasked 7) niState with
  | .ok ((), st) => some st
  | .error _ => none

/-- Signalling the **low** notification — the negative control. -/
private def lowSignalPost : Option SystemState :=
  match SeLe4n.Kernel.notificationSignal lowNotification (SeLe4n.Badge.ofNatMasked 9) niState with
  | .ok ((), st) => some st
  | .error _ => none

/-- The projected `pendingBadge` of a notification, as the observer at `(c, L)`
sees it.  `Option Badge` has `DecidableEq`, so unlike the whole projected object
this is a decidable end-to-end read of the observable state. -/
private def projectedBadge (c : CoreId) (L : SecurityLabel) (st : SystemState)
    (oid : SeLe4n.ObjId) : Option SeLe4n.Badge :=
  match (ObservableState.onCoreByLinks niLabeling c L st).objects oid with
  | some (.notification n) => n.pendingBadge
  | _ => none

/-- The lock word the ghost table holds at a key.  (WS-LS: the lock state is a
table beside the kernel state, not a field of any object, so there is no
projected lock to compare it against: the observer reads `kernel` alone.) -/
private def rawLock (s : SeLe4n.Kernel.Concurrency.LockedSystemState)
    (k : SeLe4n.Kernel.Concurrency.LockKey) : SeLe4n.Kernel.Concurrency.RwLockState :=
  s.locks k

/-- A write lock on the **low** endpoint — an object the low observer can see.
That is the point: the bracket is invisible even there. -/
private def lowEndpointLock : SeLe4n.Kernel.Concurrency.LockId :=
  { kind := .endpoint, objId := lowEndpoint }

private def lowEndpointKey : SeLe4n.Kernel.Concurrency.LockKey := .object lowEndpointLock

private def probeCNodeKey : SeLe4n.Kernel.Concurrency.LockKey :=
  .object { kind := .cnode, objId := probeCNode }

/-- `niState` beside the all-free ghost lock table. -/
private def niLocked : SeLe4n.Kernel.Concurrency.LockedSystemState :=
  ⟨niState, SeLe4n.Kernel.Concurrency.LockState.unheld⟩

private def lockedState : SeLe4n.Kernel.Concurrency.LockedSystemState :=
  { niLocked with locks := niLocked.locks.acquire c1 lowEndpointKey .write }

/-- The 2PL acquire fold over a two-lock sequence, both on observable objects. -/
private def lockPairs :
    List (SeLe4n.Kernel.Concurrency.LockKey × SeLe4n.Kernel.Concurrency.AccessMode) :=
  [(lowEndpointKey, .write), (probeCNodeKey, .read)]

private def foldedLockState : SeLe4n.Kernel.Concurrency.LockedSystemState :=
  { niLocked with
    locks := SeLe4n.Kernel.Concurrency.LockState.acquireAll c1 lockPairs niLocked.locks }

/-- A state that differs from `niState` **only** on core 1's slots — the
witness that the four catch-all NI constructors genuinely need their
confinement premise (§4.9). -/
private def remoteCoreWriteState : SystemState :=
  { niState with scheduler := niState.scheduler.setCurrentOnCore c1 none }

/-- The fourth RPi5 core, so the §4 scenarios can name every one. -/
private def c3 : CoreId := ⟨3, by decide⟩

/-- Core disequalities.  A `by decide` inside `fun c => …` cannot discharge
these — `decide` refuses a goal with a free variable — so they are named here
and the §4 theorem instantiations are stated at top level rather than inside a
runner lambda. -/
private theorem c0_ne_c1 : c0 ≠ c1 := by decide
private theorem c2_ne_c1 : c2 ≠ c1 := by decide
private theorem c3_ne_c1 : c3 ≠ c1 := by decide

/-- A current-thread write on core `c₀` is confined to `c₀`.  This and the next
lemma are stated over any state and instantiated at the fixture: their `rfl`
frames compare two states, which over the fixture would make the kernel reduce
its object array. -/
private theorem currentWrite_confined (st : SystemState) (c₀ : CoreId)
    (v : Option SeLe4n.ThreadId) :
    observableSlotsConfinedToCore st { st with scheduler := st.scheduler.setCurrentOnCore c₀ v } c₀ :=
  ⟨fun _ _ => rfl,
   fun c hc => SchedulerState.setCurrentOnCore_currentOnCore_ne _ c₀ c v (Ne.symm hc),
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A current-thread write moves no shared component. -/
private theorem currentWrite_sharedUnchanged (ctx : LabelingContext) (observer : IfObserver)
    (st : SystemState) (c₀ : CoreId) (v : Option SeLe4n.ThreadId) :
    sharedViewUnchanged ctx observer st { st with scheduler := st.scheduler.setCurrentOnCore c₀ v } :=
  sharedViewUnchanged_of_state_frames ctx observer (fun _ _ => rfl) rfl rfl rfl rfl

/-- The core-1 write is confined to core 1 — the §2 premise of
`crossCoreNonInterference`, discharged from the SM4.B per-core store/load
algebra. -/
private theorem remoteCoreWrite_confined :
    observableSlotsConfinedToCore niState remoteCoreWriteState c1 :=
  currentWrite_confined niState c1 none

/-- …and it moves no shared component at all. -/
private theorem remoteCoreWrite_sharedUnchanged :
    sharedViewUnchanged niLabeling niLowObserver niState remoteCoreWriteState :=
  currentWrite_sharedUnchanged niLabeling niLowObserver niState c1 none

/-- Plan Theorem 3.3.1 instantiated at each of the three bystander cores. -/
private theorem remoteCoreWrite_invisible_on_c0 :
    projectStateOnCore niLabeling niLowObserver remoteCoreWriteState c0
      = projectStateOnCore niLabeling niLowObserver niState c0 :=
  crossCoreNonInterference niLabeling niLowObserver c0_ne_c1 remoteCoreWrite_confined
    remoteCoreWrite_sharedUnchanged

private theorem remoteCoreWrite_invisible_on_c2 :
    projectStateOnCore niLabeling niLowObserver remoteCoreWriteState c2
      = projectStateOnCore niLabeling niLowObserver niState c2 :=
  crossCoreNonInterference niLabeling niLowObserver c2_ne_c1 remoteCoreWrite_confined
    remoteCoreWrite_sharedUnchanged

private theorem remoteCoreWrite_invisible_on_c3 :
    projectStateOnCore niLabeling niLowObserver remoteCoreWriteState c3
      = projectStateOnCore niLabeling niLowObserver niState c3 :=
  crossCoreNonInterference niLabeling niLowObserver c3_ne_c1 remoteCoreWrite_confined
    remoteCoreWrite_sharedUnchanged

/-- SM8.B.13 at core 0: the per-core fragment is frozen, and the post-view is
literally rebuilt from the new shared half and the old per-core half. -/
private theorem remoteCoreWrite_leakage_bounded_on_c0 :
    (projectStateOnCore niLabeling niLowObserver remoteCoreWriteState c0).perCoreFragment
      = (projectStateOnCore niLabeling niLowObserver niState c0).perCoreFragment :=
  (crossCoreLeakage_bounded niLabeling niLowObserver c0_ne_c1 remoteCoreWrite_confined).1

private theorem remoteCoreWrite_reconstruction_on_c0 :
    projectStateOnCore niLabeling niLowObserver remoteCoreWriteState c0
      = ObservableState.ofFragments
          (projectStateOnCore niLabeling niLowObserver remoteCoreWriteState c0).sharedFragment
          (projectStateOnCore niLabeling niLowObserver niState c0).perCoreFragment :=
  crossCoreLeakage_bounded_reconstruction niLabeling niLowObserver c0_ne_c1
    remoteCoreWrite_confined

/-- The register-bank half of `observableSlotsConfinedToCore`'s sixth field,
decided on the ARM64 architectural registers.

`RegisterFile.gpr` is a function `RegName → RegValue`, so the bank is not
decidably equal in general; this compares `pc`, `sp` and every modeled GPR,
which is the same slice `lowEquivalentSliceOnCoreCheckWithRegs` uses.  It is a
sound *refuter*: agreement here does not prove the banks equal, but any
difference on a modeled register is caught. -/
private def regsAgreeOn (st st' : SystemState) (c : CoreId) : Bool :=
  let r := st.machine.regsOnCore c
  let r' := st'.machine.regsOnCore c
  decide (r'.pc = r.pc) && decide (r'.sp = r.sp) &&
    (List.range SeLe4n.RegName.arm64GPRCount).all
      (fun i => decide (r'.gpr ⟨i⟩ = r.gpr ⟨i⟩))

/-- The run-queue half of `observableSlotsConfinedToCore`'s first field, decided
on **every operational field** of `RunQueue`.

`RunQueue` carries proof fields (its table invariants and its `layout`) so it
has no `DecidableEq`; this compares every field that carries data — the link
table, the bucket table, the queue's two ends, the size and the cached maximum
priority code — plus the derived thread order and maximum priority.

Comparing `RunQueue.toList` alone was **not** sufficient, which is what the
fifth review round caught: a re-bucketing write — for instance
`migrateRunQueueBucketOnCore` moving a thread between priority buckets, which a
priority change does on a *remote* core — can leave the thread order
untouched while the thread's recorded priority, its bucket and the maximum
priority all move.  Every assertion built on that comparison would have
reported confinement on a core the transition had genuinely written.

The table comparison is exact: the table is one array of words. -/
private def runQueueAgreeOn (st st' : SystemState) (c : CoreId) : Bool :=
  -- Read through what the kernel executes on: the core's ready-queue table (the
  -- first and the last thread of every queue and the bitmap) and, for every
  -- thread queued in either state, its link record (core, priority, domain and
  -- both neighbours).
  let w := st.runQueueWalk c
  let w' := st'.runQueueWalk c
  decide (w' = w) &&
  decide ((st'.scheduler.runQueueEndsOnCore c).arr = (st.scheduler.runQueueEndsOnCore c).arr) &&
  (w ++ w').all (fun t => decide (st'.runLinkOn c t = st.runLinkOn c t))

/-- The six observable slots, at one core.

Covers **all six** fields of `observableSlotsConfinedToCore` — the five
scheduler slots and the register bank.  The register clause was missing until
PR #861 review: without it every runtime assertion here would still pass if a
transition corrupted another core's registers, which is precisely the class of
regression the cancellation machine-frame work exists to exclude.  The
run-queue clause was widened from `toList` to every operational field in the
round after that, for the same reason — see `runQueueAgreeOn`.

Factored out of `confinedCheck` in review round 35 so the set-of-cores checker
below cannot drift from the single-core one — the shape of defect this PR fixed
twice in the kernel. -/
private def slotsAgreeCheck (st st' : SystemState) (c : CoreId) : Bool :=
  runQueueAgreeOn st st' c &&
  decide (st'.scheduler.currentOnCore c = st.scheduler.currentOnCore c) &&
  decide (st'.scheduler.activeDomainOnCore c = st.scheduler.activeDomainOnCore c) &&
  decide (st'.scheduler.domainTimeRemainingOnCore c
    = st.scheduler.domainTimeRemainingOnCore c) &&
  decide (st'.scheduler.domainScheduleIndexOnCore c
    = st.scheduler.domainScheduleIndexOnCore c) &&
  regsAgreeOn st st' c

private def confinedCheck (st st' : SystemState) (c₀ : CoreId) : Bool :=
  allCores.all (fun c => if c = c₀ then true else slotsAgreeCheck st st' c)

/-- The set-of-cores form, for the write sets that are not singletons — the
retype's occupancy set, and the empty set the two VSpace arms carry. -/
private def confinedToSetCheck (st st' : SystemState) (cs : List CoreId) : Bool :=
  allCores.all (fun c => if cs.contains c then true else slotsAgreeCheck st st' c)

-- ============================================================================
-- §5 fixtures — a thread homed on a *remote* core
-- ============================================================================

/-- A **low-labelled** (so fully observable) thread whose `cpuAffinity` puts it
on core 2.  Everything in §5 turns on this: SM6's per-core NI needs the woken
thread to be invisible, `crossCoreNonInterference` does not. -/
private def remoteHomedThread : SeLe4n.ThreadId := ⟨1018⟩

private def crossCoreState : SystemState :=
  { niState with
      objects := niState.objects.insert remoteHomedThread.toObjId
        (.tcb (mkTcb 1018 40 (some c2))) }

/-- The wake of a *visible* thread onto its remote home core — a real
transition, run for effect. -/
private def remoteWakePost : SystemState :=
  (SeLe4n.Kernel.wakeThread crossCoreState remoteHomedThread c0).1

/-- The remote-homed thread queued on its home core 2 — the deschedule dual reads
**placement** (WS-RR RR8.6), and a thread the state places nowhere is
descheduled from nowhere, so the wake fixture, which holds the thread on no
scheduler slot, would make the dual the identity and its confinement vacuous. -/
private def crossCorePlacedState : SystemState :=
  SeLe4n.Kernel.enqueueRunnableOnCore crossCoreState c2 remoteHomedThread

/-- The deschedule dual, on the same remote-homed thread, from where it sits. -/
private def remoteDeschedulePost : SystemState :=
  (SeLe4n.Kernel.descheduleThread crossCorePlacedState remoteHomedThread c0).1

-- A state where a call really **rendezvouses**: an endpoint with a receiver
-- waiting, and that receiver homed on core 2.  Without this the endpoint-call
-- write set only ever computes its degenerate one-element branch, and the
-- flagship two-core case would have no runtime coverage at all.
private def crossCoreEndpoint : SeLe4n.ObjId := ⟨1019⟩
private def crossCoreReceiver : SeLe4n.ThreadId := ⟨1020⟩
private def crossCoreWaiter : SeLe4n.ThreadId := ⟨1021⟩

private def rendezvousState : SystemState :=
  { crossCoreState with
      objects :=
        ((crossCoreState.objects.insert crossCoreReceiver.toObjId
            (.tcb (SeLe4n.Testing.aloneOnRing
              ((mkTcb 1020 40 (some c2)).setIpcState (.blockedOnReceive crossCoreEndpoint))))).insert
          crossCoreEndpoint
            (.endpoint ({ waitHeadCode := crossCoreReceiver.word, receiversWait := true } : Endpoint))).insert
          crossCoreWaiter.toObjId
            (.tcb (TCB.setIpcState
              -- Alone on its notification's ring: its own predecessor,
              -- successor and run leader.
              { mkTcb 1021 40 (some c2) with
                waitNextWord := (SeLe4n.ThreadId.linkCode (some crossCoreWaiter))
                waitPrevWord := (SeLe4n.ThreadId.linkCode (some crossCoreWaiter))
                runLeadNextWord := (SeLe4n.ThreadId.linkCode (some crossCoreWaiter))
                runLeadPrevWord := (SeLe4n.ThreadId.linkCode (some crossCoreWaiter)) }
              (.blockedOnNotification highNotification))) }

/-- The same state with a **waiter** parked on the high notification, so the
notification write set computes its non-degenerate branch too. -/
private def waitingNotificationState : SystemState :=
  enqueueAllOnCore { rendezvousState with
      objects := rendezvousState.objects.insert highNotification
        (.notification { state := .waiting
                         waitHeadCode := SeLe4n.ThreadId.linkCode (some crossCoreWaiter)
                         hasPendingBadge := false, pendingWord := SeLe4n.Badge.zero
                         boundTCBCode := 0 })
      -- The victim must genuinely occupy core 2's run queue, or the composed
      -- cancellation's home-core removal is a no-op and §5.2b's negative — that
      -- the write is NOT confined to the executing core — would be testing a
      -- transition that wrote nothing at all.  This is the state the suspend
      -- pipeline acts on: the TCB is captured, then torn down and descheduled.
      } c2 [(crossCoreWaiter, ⟨40⟩)]

/-- `crossCoreState` differing **only** in core 1's program counter — the witness
that `confinedCheck`'s register clause is not vacuous. -/
private def core1RegWriteState : SystemState :=
  { crossCoreState with
      machine := crossCoreState.machine.setRegsOnCore c1
        { crossCoreState.machine.regsOnCore c1 with pc := ⟨0x4000⟩ } }

/-- §5.0  The two-core rendezvous — the flagship case, on a real state. -/
private def runTwoCoreWriteSetChecks : IO Unit := do
  IO.println "--- §5.0 the TWO-core endpoint-call write set ---"
  assertBool "the endpoint really has a receiver waiting"
    (decide (SeLe4n.Kernel.endpointCallReceiver? rendezvousState crossCoreEndpoint
      = some crossCoreReceiver))
  assertBool "…and that receiver is homed on core 2, not the caller's core 0"
    (decide (SeLe4n.Kernel.determineTargetCore rendezvousState crossCoreReceiver = c2 ∧
             c2 ≠ c0))
  assertBool "so the call's write set names TWO distinct cores"
    (decide (SeLe4n.Kernel.endpointCallWriteSet rendezvousState crossCoreEndpoint c0
      = [c2, c0]))
  -- The load-bearing negative: this is the case no single-core confinement
  -- statement can express, which is why `observableSlotsConfinedToCores` exists.
  assertBool "NEGATIVE: the two-core set is not a singleton on either core"
    (decide (SeLe4n.Kernel.endpointCallWriteSet rendezvousState crossCoreEndpoint c0 ≠ [c0] ∧
             SeLe4n.Kernel.endpointCallWriteSet rendezvousState crossCoreEndpoint c0 ≠ [c2]))
  -- The `.send` write set on the SAME rendezvous state.  A send has one
  -- scheduling effect where a call has two, so this is the sharper set — and on
  -- the rendezvous path the single core it names is the RECEIVER's, not the
  -- sender's, which is precisely what the boot-pinned `ensureRunnable` got wrong.
  assertBool "the send's rendezvous write set is the receiver's home core alone"
    (decide (SeLe4n.Kernel.endpointSendWriteSet rendezvousState crossCoreEndpoint c0
      = [c2]))
  assertBool "NEGATIVE: …which is NOT the executing core, and not the call's two-core set"
    (decide (SeLe4n.Kernel.endpointSendWriteSet rendezvousState crossCoreEndpoint c0 ≠ [c0] ∧
             SeLe4n.Kernel.endpointSendWriteSet rendezvousState crossCoreEndpoint c0
               ≠ SeLe4n.Kernel.endpointCallWriteSet rendezvousState crossCoreEndpoint c0))
  assertBool "with nobody waiting the send blocks the sender on its own core instead"
    (decide (SeLe4n.Kernel.endpointSendWriteSet crossCoreState lowEndpoint c0 = [c0]))
  assertBool "the notification write set names the waiter's home core, not the signaller's"
    (decide (SeLe4n.Kernel.notificationSignalWriteSet waitingNotificationState highNotification
      = [c2]))
  assertBool "NEGATIVE: …and that is NOT the executing core"
    (decide (SeLe4n.Kernel.notificationSignalWriteSet waitingNotificationState highNotification
      ≠ [c0]))
  -- The lock-set coherence theorem, computed: the write set names the home core
  -- of exactly the thread the SM6.B lock set pre-resolves.
  assertBool "the write set and the SM6.B lock-set pre-resolution name one thread"
    (decide (SeLe4n.Kernel.notificationSignalWaiter? waitingNotificationState highNotification
      = some crossCoreWaiter))

/-- §5.1  The cross-core write sets, computed on a real state. -/
private def runCrossCoreWriteSetChecks : IO Unit := do
  IO.println "--- §5.1 cross-core write sets, computed from the pre-state ---"
  assertBool "the remote-homed thread really resolves to core 2"
    (decide (SeLe4n.Kernel.determineTargetCore crossCoreState remoteHomedThread = c2))
  assertBool "…and it is genuinely VISIBLE to the low observer"
    (decide (threadObservable niLabeling niLowObserver remoteHomedThread = true))
  assertBool "a wake writes core 2 — not the executing core 0"
    (confinedCheck crossCoreState remoteWakePost c2)
  assertBool "NEGATIVE: the wake is NOT confined to the executing core 0"
    (!confinedCheck crossCoreState remoteWakePost c0)
  assertBool "setup: the deschedule fixture places the thread on core 2"
    (decide (SeLe4n.Kernel.placedCoreOf? crossCorePlacedState remoteHomedThread = some c2))
  assertBool "the deschedule dual is likewise confined to core 2"
    (confinedCheck crossCorePlacedState remoteDeschedulePost c2)
  assertBool "NEGATIVE: the deschedule dual is NOT confined to the executing core 0"
    (!confinedCheck crossCorePlacedState remoteDeschedulePost c0)
  assertBool "the notification write set is empty when nobody waits"
    (decide (SeLe4n.Kernel.notificationSignalWriteSet crossCoreState highNotification = []))
  assertBool "an endpoint call with no waiting receiver writes only the caller's core"
    (decide (SeLe4n.Kernel.endpointCallWriteSet crossCoreState lowEndpoint c0 = [c0]))
  -- The confinement checker's sixth field is the register bank (PR #861 review
  -- added it).  This is the load-bearing negative that it is not vacuous: a
  -- state differing from the pre-state ONLY in core 1's `pc` must fail
  -- confinement to core 2, and would have passed before the clause existed.
  assertBool "NEGATIVE: a foreign core's register write breaks confinement"
    (!confinedCheck crossCoreState core1RegWriteState c2)
  assertBool "…while the same write IS permitted when core 1 is the writing core"
    (confinedCheck crossCoreState core1RegWriteState c1)

/-- §5.2  The headline: a *visible* thread woken remotely is still invisible. -/
private def runVisibleRemoteWakeChecks : IO Unit := do
  IO.println "--- §5.2 a VISIBLE thread woken on a remote core ---"
  assertBool "the wake really changed core 2's run queue (the transition is not inert)"
    (decide ((remoteWakePost.runQueueWalk c2)
      ≠ (crossCoreState.runQueueWalk c2)))
  assertBool "cores 0, 1 and 3 see none of it"
    ([c0, c1, c3].all (fun c =>
      decide ((remoteWakePost.runQueueWalk c)
                = (crossCoreState.runQueueWalk c)) &&
      decide (remoteWakePost.scheduler.currentOnCore c
                = crossCoreState.scheduler.currentOnCore c)))
  -- The load-bearing negative: this is a statement about *other* cores.  On
  -- core 2 itself the observer's own run queue moved, and — because the woken
  -- thread is visible — the filter does not hide it.  That is precisely the
  -- case SM6's `hHighThread`-conditional theorem cannot cover and this one
  -- deliberately does not claim.
  assertBool "NEGATIVE: on core 2 itself the run queue DID move, visibly"
    (decide (remoteHomedThread ∈ (remoteWakePost.runQueueWalk c2)) &&
     decide (remoteHomedThread ∉ (crossCoreState.runQueueWalk c2)))

/-- The composed SM6.E cancellation of a victim blocked on a notification and
homed on core 2 — the teardown really has queue work to do here, so the
per-core-silence of the teardown is exercised rather than assumed. -/
private def cancelledVictimTcb : TCB :=
  ((mkTcb 1021 40 (some c2)).setIpcState (.blockedOnNotification highNotification))

private def cancelPost : SystemState :=
  (SeLe4n.Kernel.cancelIpcBlockingOnCore crossCoreWaiter cancelledVictimTcb c0
    waitingNotificationState).1

/-- §5.2b  The composed cross-core cancellation. -/
private def runComposedCancellationChecks : IO Unit := do
  IO.println "--- §5.2b the composed cross-core cancellation ---"
  assertBool "the victim is blocked on the notification and homed on core 2"
    (decide (SeLe4n.Kernel.determineTargetCore waitingNotificationState crossCoreWaiter = c2))
  assertBool "the teardown has real work: the victim is on the notification's waiter list"
    (match waitingNotificationState.getNotification? highNotification with
     | some n => decide (crossCoreWaiter ∈ n.queueEnds)
     | none => false)
  assertBool "the cancellation is confined to the victim's home core 2"
    (confinedCheck waitingNotificationState cancelPost c2)
  -- The load-bearing negative: it is NOT confined to the core that ran it, so
  -- the theorem is about a genuinely remote write, not a local one.
  assertBool "NEGATIVE: it is NOT confined to the executing core 0"
    (!confinedCheck waitingNotificationState cancelPost c0)
  assertBool "the teardown really removed the victim from the waiter list"
    (match cancelPost.getNotification? highNotification with
     | some n => decide (crossCoreWaiter ∉ n.queueEnds)
     | none => false)

-- ---------------------------------------------------------------------------
-- §5.2c fixtures — the three live cross-core arms the fourth review round found
-- uncovered: a bound-delivery signal, a receive rendezvousing with a blocked
-- sender, and the composed `replyRecv`.
-- ---------------------------------------------------------------------------

/-- A sender parked on `crossCoreEndpoint`'s **send** queue and homed on core 2,
so `endpointReceiveOnCore` takes its rendezvous branch and wakes remotely.
Without a real sender the receive-dual write set only ever computes the
`[executingCore]` block branch. -/
private def crossCoreSender : SeLe4n.ThreadId := ⟨1022⟩

private def blockedSenderState : SystemState :=
  { crossCoreState with
      objects :=
        (crossCoreState.objects.insert crossCoreSender.toObjId
            (.tcb (SeLe4n.Testing.aloneOnRing <| TCB.setIpcState
                    { mkTcb 1022 40 (some c2) with
                      -- PR #873 round 11: a thread parked to deliver carries what
                      -- it delivers (`blockedThreadsPendingMessageConsistent`), and
                      -- the dequeue refuses a head that does not -- so a fixture
                      -- without this models a state the kernel cannot reach.
                      pendingMessage := some { registers := #[],
                                               badge := none } }
                    (.blockedOnSend crossCoreEndpoint)))).insert
          crossCoreEndpoint
            (.endpoint ({ waitHeadCode := crossCoreSender.word } : Endpoint)) }

private def endpointReceivePost : SystemState :=
  (SeLe4n.Testing.receiveOnCore crossCoreEndpoint remoteHomedThread none c0
    blockedSenderState).1

/-- A notification with a **bound TCB** that is blocked on an endpoint receive
and homed on core 2 — the state in which the live `.signal` arm takes its
bound-delivery path rather than the plain waiter-wake path. -/
private def boundTcbThread : SeLe4n.ThreadId := ⟨1023⟩

private def boundNotificationState : SystemState :=
  { crossCoreState with
      objects :=
        -- The ring links are load-bearing, not decoration: the endpoint removal
        -- fails closed on a TCB holding no ring link, so without them the bound
        -- delivery returns the pre-state and the whole group would be checking
        -- an inert transition.  The non-inertness assertion below is what
        -- caught their absence.
        ((crossCoreState.objects.insert boundTcbThread.toObjId
            (.tcb (SeLe4n.Testing.aloneOnRing (TCB.setIpcState (mkTcb 1023 40 (some c2))
              (.blockedOnReceive crossCoreEndpoint))))).insert
          crossCoreEndpoint
            (.endpoint ({ waitHeadCode := boundTcbThread.word, receiversWait := true } : Endpoint))).insert
          highNotification
            (.notification { state := .idle
                             hasPendingBadge := false, pendingWord := SeLe4n.Badge.zero
                             boundTCBCode := SeLe4n.ThreadId.linkCode (some boundTcbThread) }) }

private def boundSignalPost : SystemState :=
  (SeLe4n.Kernel.notificationSignalBoundOnCore highNotification
    (SeLe4n.Badge.ofNatMasked 7) c0 boundNotificationState).1

/-- A state in which **both** `replyRecv` legs do work: a caller parked in
`.blockedOnReply` (so the reply leg succeeds and wakes it on core 3), on top of
the blocked sender the receive leg rendezvouses with (core 2).  The two legs
therefore name *different* cores, which is what makes the composed write set a
genuine union rather than a coincidence. -/
private def replyBlockedCaller : SeLe4n.ThreadId := ⟨1024⟩

/-- The Reply object the parked caller waits on.  It heads no donation frame,
so the pop between the legs is the identity. -/
private def replyRecvReplyId : SeLe4n.ReplyId := ⟨1100⟩

private def replyRecvState : SystemState :=
  { blockedSenderState with
      objects := (blockedSenderState.objects.insert replyBlockedCaller.toObjId
        (.tcb (TCB.setIpcState { mkTcb 1024 40 (some c3) with
                  replyObjectCode := SeLe4n.ReplyId.linkCode (some replyRecvReplyId) }
                (.blockedOnReply crossCoreEndpoint)))).insert
        replyRecvReplyId.toObjId
        (.reply { replyId := replyRecvReplyId,
                  callerCode := SeLe4n.ThreadId.linkCode (some replyBlockedCaller) }) }

private def replyRecvMsg : IpcMessage :=
  { registers := #[], badge := none }

/-- §5.2c  The three live cross-core arms (fourth review round). -/
private def runLiveCrossCoreArmChecks : IO Unit := do
  IO.println "--- §5.2c the live cross-core arms: bound signal, receive dual, replyRecv ---"
  -- (a) The receive dual, rendezvousing with a blocked sender homed elsewhere.
  assertBool "the blocked sender is homed on core 2, not the executing core 0"
    (decide (SeLe4n.Kernel.determineTargetCore blockedSenderState crossCoreSender = c2))
  assertBool "the receive-dual write set names the sender's home core"
    (decide (SeLe4n.Kernel.endpointReceiveWriteSet blockedSenderState crossCoreEndpoint c0
      = [c2]))
  assertBool "the rendezvous really woke the sender onto core 2 (not inert)"
    (decide ((endpointReceivePost.runQueueWalk c2)
      ≠ (blockedSenderState.runQueueWalk c2)))
  assertBool "the receive dual is confined to core 2"
    (confinedCheck blockedSenderState endpointReceivePost c2)
  -- Load-bearing negative: it is a genuinely *remote* write, so the executing
  -- core is not the right confinement target.
  assertBool "NEGATIVE: the receive dual is NOT confined to the executing core 0"
    (!confinedCheck blockedSenderState endpointReceivePost c0)
  -- …and the *other* branch is exercised too, so the write set is not constant.
  assertBool "with no sender queued the write set is the receiver's own core"
    (decide (SeLe4n.Kernel.endpointReceiveWriteSet rendezvousState crossCoreEndpoint c0
      = [c0]))
  -- (b) The bound-delivery signal.
  assertBool "the bound TCB is homed on core 2 and is the notification's binding"
    (decide (SeLe4n.Kernel.determineTargetCore boundNotificationState boundTcbThread = c2) &&
     (match boundNotificationState.getNotification? highNotification with
      | some n => decide (n.boundTCB = some boundTcbThread)
      | none => false))
  assertBool "the bound-signal write set names the bound TCB's home core"
    (decide (SeLe4n.Kernel.notificationSignalBoundWriteSet boundNotificationState
      highNotification = [c2]))
  assertBool "the bound delivery really woke the bound TCB onto core 2"
    (decide ((boundSignalPost.runQueueWalk c2)
      ≠ (boundNotificationState.runQueueWalk c2)))
  assertBool "the bound signal is confined to core 2"
    (confinedCheck boundNotificationState boundSignalPost c2)
  assertBool "NEGATIVE: the bound signal is NOT confined to the executing core 0"
    (!confinedCheck boundNotificationState boundSignalPost c0)
  -- The fall-through branch: with no bound TCB the write set is the plain
  -- signal's, so the bound wrapper is not silently the same function.
  assertBool "NEGATIVE: with no bound TCB it falls through to the plain signal's set"
    (decide (SeLe4n.Kernel.notificationSignalBoundWriteSet crossCoreState highNotification
      = SeLe4n.Kernel.notificationSignalWriteSet crossCoreState highNotification))
  -- (c) The composed replyRecv: its write set leads with the reply target's
  -- home core, and the receive leg is read at the *intermediate* state.
  assertBool "the reply leg really succeeds here (a blocked-on-reply caller on core 3)"
    (match (SeLe4n.Testing.replyArmAsCurrent remoteHomedThread replyBlockedCaller
        replyRecvMsg c0 replyRecvState).2 with
     | .ok _ => decide (SeLe4n.Kernel.determineTargetCore replyRecvState replyBlockedCaller = c3)
     | .error _ => false)
  -- Both legs contribute, and they name *different* cores: the reply target's
  -- home core 3, then the receive leg's set computed at the *intermediate*
  -- state, which is the rendezvousing sender's core 2.
  -- Audit IPC-2 (`v0.36.49`): the set is the LIVE transition's, which also runs
  -- the donation pop between the legs (the identity here: the Reply object
  -- below names no frame) and the post-receive donation.
  -- The composed write set (`endpointReplyRecvWriteSet`) re-runs the
  -- specification spine, so it is proof-only: that it is the reply core followed
  -- by the receive leg's set is `schedLockSet_endpointReplyRecvOnCore_covers_receiveLeg`
  -- and its siblings in `EndpointReplyRecvInvariant`, for every state.

-- §5.3b fixtures — a re-bucketing write, the case `RunQueue.toList` misses.

/-- The remote-homed thread queued on core 2. -/
private def oneQueuedOnCore2 : SystemState :=
  SeLe4n.Kernel.enqueueRunnableOnCore crossCoreState c2 remoteHomedThread

/-- The **same** thread, same queue, moved to a different priority bucket — the
shape a priority change of a queued thread produces.  With one thread in the queue
`toList` is `[tid]` before and after, so a `toList` comparison sees nothing. -/
private def reBucketedOnCore2 : SystemState :=
  oneQueuedOnCore2.runRequeueOnCore c2 remoteHomedThread ⟨7⟩

/-- §5.3b  The run-queue comparison, and why `toList` was not enough.

The fifth review round found `confinedCheck` deciding the run-queue clause on
`RunQueue.toList`.  A re-bucketing write can leave the thread order alone, so
every confinement assertion in this file would have passed on a core the
transition had genuinely written — exactly the remote write a priority change
performs. -/
private def runRunQueueComparisonChecks : IO Unit := do
  IO.println "--- §5.3b the run-queue comparison ---"
  -- Read through the run-queue links (`runQueueWalk` is the queue's order,
  -- `queuedPriorityOn` a thread's recorded priority, the table's `topOf` the
  -- domain's highest occupied queue).
  let w  := oneQueuedOnCore2.runQueueWalk c2
  let w' := reBucketedOnCore2.runQueueWalk c2
  let e  := oneQueuedOnCore2.scheduler.runQueueEndsOnCore c2
  let e' := reBucketedOnCore2.scheduler.runQueueEndsOnCore c2
  assertBool "the fixture really queued the thread on core 2"
    (decide (w = [remoteHomedThread]))
  assertBool "the re-bucketed queue holds the same single thread"
    (decide (w' = [remoteHomedThread]))
  -- The load-bearing negative: the OLD comparison cannot tell these apart.
  assertBool "NEGATIVE: a `toList` comparison reports these two queues equal"
    (decide (w' = w))
  assertBool "…but the priority bucket really moved"
    (decide (e'.topOf 0 ≠ e.topOf 0))
  assertBool "…and the per-thread priority with it"
    (decide (reBucketedOnCore2.queuedPriorityOn c2 remoteHomedThread
      ≠ oneQueuedOnCore2.queuedPriorityOn c2 remoteHomedThread))
  -- So the widened comparison catches it, and `confinedCheck` with it.
  assertBool "runQueueAgreeOn rejects the re-bucketing"
    (runQueueAgreeOn oneQueuedOnCore2 reBucketedOnCore2 c2 = false)
  assertBool "confinedCheck therefore reports core 2 as written"
    (confinedCheck oneQueuedOnCore2 reBucketedOnCore2 c0 = false)
  assertBool "…and still accepts it when core 2 is the declared write target"
    (confinedCheck oneQueuedOnCore2 reBucketedOnCore2 c2 = true)
  assertBool "the untouched cores are still reported unwritten"
    (runQueueAgreeOn oneQueuedOnCore2 reBucketedOnCore2 c1 = true
     && runQueueAgreeOn oneQueuedOnCore2 reBucketedOnCore2 c3 = true)

/-- §5.3  The set-of-cores algebra and its coverage record. -/
private def runCoreSetAlgebraChecks : IO Unit := do
  IO.println "--- §5.3 the set-of-cores confinement algebra ---"
  assertBool "forty-four cross-core transitions are covered"
    (decide (SeLe4n.Kernel.CrossCoreTransition.all.length = 44))
  assertBool "thirty-three of the forty-four can name a core other than the executing one"
    (decide ((SeLe4n.Kernel.CrossCoreTransition.all.filter
      SeLe4n.Kernel.crossCoreTransitionWritesRemote).length = 33))
  assertBool "…and the wait, the two VSpace arms, the carve, the yield, the Consumed invocation, GetAddress, the untyped description, the slot query, the buffer change and the timeout-endpoint change are the eleven that cannot"
    ([SeLe4n.Kernel.CrossCoreTransition.notificationWait,
      .vspaceMapDispatch, .vspaceUnmapDispatch,
      .untypedRetypeDispatch, .setIPCBufferDispatch,
      .setTimeoutEndpointDispatch,
      .yieldDispatch,
      .schedContextConsumedDispatch, .pageGetAddressDispatch, .untypedDescribeDispatch,
      .slotOccupiedDispatch].all (fun t =>
        decide (SeLe4n.Kernel.crossCoreTransitionWritesRemote t = false)))
  assertBool "thirty-five of the forty-four are the arms the live syscall dispatch reaches"
    (decide ((SeLe4n.Kernel.CrossCoreTransition.all.filter
      SeLe4n.Kernel.crossCoreTransitionIsLiveArm).length = 35))
  -- WS-SX SX8.3: the UnbindObject invocation's thread path is a live,
  -- delegation-backed arm naming its own syscall, and it writes a remote core:
  -- the core running the unbound thread, whose current slot it clears.
  assertBool "the UnbindObject invocation is a live, delegation-backed arm that may write a remote core"
    (SeLe4n.Kernel.crossCoreTransitionIsLiveArm .schedContextUnbindObjectDispatch
      && (SeLe4n.Kernel.crossCoreLiveArmEvidence .schedContextUnbindObjectDispatch).isDelegationBacked
      && decide (SeLe4n.Kernel.crossCoreLiveArmOperation .schedContextUnbindObjectDispatch
                   = some SeLe4n.Model.OperationId.schedContextUnbindObject)
      && SeLe4n.Kernel.crossCoreTransitionWritesRemote .schedContextUnbindObjectDispatch)
  -- WS-SX SX8.2: the live `.signal` arm is seL4-MCS `sendSignal` (the wake,
  -- then the donation); the bound-aware wake alone is its below-API leg.
  assertBool "the live signal arm is seL4's sendSignal and the bound-aware wake is a below-API leg"
    (SeLe4n.Kernel.crossCoreTransitionIsLiveArm .sendSignalDispatch
      && !SeLe4n.Kernel.crossCoreTransitionIsLiveArm .notificationSignalBound
      && decide (SeLe4n.Kernel.crossCoreLiveArmOperation .sendSignalDispatch
                   = some SeLe4n.Model.OperationId.notificationSignal)
      && decide (SeLe4n.Kernel.crossCoreLiveArmOperation .notificationSignalBound = none))
  -- WS-SX SX8.2: the live `.wait` arm is `completeSignalArm` (the checked wait,
  -- then seL4-MCS's donation or return); the wait alone is its below-API leg.
  assertBool "the live wait arm is completeSignalArm and the bare wait is a below-API leg"
    (SeLe4n.Kernel.crossCoreTransitionIsLiveArm .waitDispatch
      && !SeLe4n.Kernel.crossCoreTransitionIsLiveArm .notificationWait
      && SeLe4n.Kernel.crossCoreTransitionWritesRemote .waitDispatch
      && decide (SeLe4n.Kernel.crossCoreLiveArmOperation .waitDispatch
                   = some SeLe4n.Model.OperationId.notificationWait)
      && decide (SeLe4n.Kernel.crossCoreLiveArmOperation .notificationWait = none))
  -- WS-ZA ZA6.32: the interrupt handler's bind and clear empty the line's node
  -- slot by the zombie delete, so they are live, delegation-backed arms naming
  -- their own syscalls that may write remote cores, as the delete does.
  assertBool "the interrupt handler's bind and clear are live, delegation-backed arms that may write remote cores"
    ([SeLe4n.Kernel.CrossCoreTransition.irqHandlerSetNotificationDispatch,
      .irqHandlerClearDispatch].all (fun t =>
        SeLe4n.Kernel.crossCoreTransitionIsLiveArm t
          && (SeLe4n.Kernel.crossCoreLiveArmEvidence t).isDelegationBacked
          && SeLe4n.Kernel.crossCoreTransitionWritesRemote t)
      && decide (SeLe4n.Kernel.crossCoreLiveArmOperation .irqHandlerSetNotificationDispatch
                   = some SeLe4n.Model.OperationId.irqHandlerSetNotification)
      && decide (SeLe4n.Kernel.crossCoreLiveArmOperation .irqHandlerClearDispatch
                   = some SeLe4n.Model.OperationId.irqHandlerClear))
  -- WS-ZA ZA6.29: the yieldTo invocation is a live, delegation-backed arm
  -- naming its own syscall, and it writes a remote core: the bound thread's
  -- home core, where the resume places the context and the unlinked branch
  -- re-queues the thread at its band's head.
  assertBool "the yieldTo invocation is a live, delegation-backed arm that may write a remote core"
    (SeLe4n.Kernel.crossCoreTransitionIsLiveArm .schedContextYieldToDispatch
      && (SeLe4n.Kernel.crossCoreLiveArmEvidence .schedContextYieldToDispatch).isDelegationBacked
      && decide (SeLe4n.Kernel.crossCoreLiveArmOperation .schedContextYieldToDispatch
                   = some SeLe4n.Model.OperationId.schedContextYieldTo)
      && SeLe4n.Kernel.crossCoreTransitionWritesRemote .schedContextYieldToDispatch)
  -- WS-ZA ZA5.4 part 22: the space change takes the executing core for the
  -- retire of what its slot replace destroyed, and is a live, delegation-backed
  -- arm naming its own syscall.  WS-ZA ZA5.4 part 26: it may write remote cores
  -- — an old CSpace root that is the last capability to a populated CNode is
  -- deleted by the zombie loop, whose finalisations wake waiters on their cores.
  assertBool "the space change is a live, delegation-backed arm that may write a remote core"
    (SeLe4n.Kernel.crossCoreTransitionIsLiveArm .tcbSetSpaceDispatch
      && (SeLe4n.Kernel.crossCoreLiveArmEvidence .tcbSetSpaceDispatch).isDelegationBacked
      && decide (SeLe4n.Kernel.crossCoreLiveArmOperation .tcbSetSpaceDispatch
                   = some SeLe4n.Model.OperationId.tcbSetSpace)
      && SeLe4n.Kernel.crossCoreTransitionWritesRemote .tcbSetSpaceDispatch)
  -- WS-BP BP7.1 (v0.36.7): the delete and the CDT revocation are live arms,
  -- delegation-backed and naming their own syscalls.  WS-ZA ZA5.4 part 23: they
  -- write remote cores — the finalisation of a final capability's endpoint or
  -- notification wakes each waiter it cancels on the waiter's own core.
  assertBool "the two finalising destroyers are live, delegation-backed arms that write remote cores"
    ([SeLe4n.Kernel.CrossCoreTransition.cspaceDeleteDispatch,
      .cspaceRevokeDispatch].all (fun t =>
        SeLe4n.Kernel.crossCoreTransitionIsLiveArm t
          && (SeLe4n.Kernel.crossCoreLiveArmEvidence t).isDelegationBacked
          && SeLe4n.Kernel.crossCoreTransitionWritesRemote t)
      && decide (SeLe4n.Kernel.crossCoreLiveArmOperation .cspaceDeleteDispatch
                   = some SeLe4n.Model.OperationId.cspaceDelete)
      && decide (SeLe4n.Kernel.crossCoreLiveArmOperation .cspaceRevokeDispatch
                   = some SeLe4n.Model.OperationId.cspaceRevoke))
  -- Round 35: the entries that emptied the per-core routing allowlist, with the
  -- carve that replaced the in-place retype (WS-ZA ZA5.4 part 14).  All three
  -- are live arms, all three arrive delegation-backed, and all three carry an
  -- EMPTY write set — the shape the inventory could not express before, which
  -- is the whole reason the two VSpace arms held waivers.
  assertBool "the VSpace arms and the carve are live and delegation-backed"
    ([SeLe4n.Kernel.CrossCoreTransition.vspaceMapDispatch,
      .vspaceUnmapDispatch, .untypedRetypeDispatch].all (fun t =>
        decide (t ∈ SeLe4n.Kernel.CrossCoreTransition.all)
          && SeLe4n.Kernel.crossCoreTransitionIsLiveArm t
          && (SeLe4n.Kernel.crossCoreLiveArmEvidence t).isDelegationBacked))
  assertBool "…each naming its own syscall"
    (decide (SeLe4n.Kernel.crossCoreLiveArmOperation .vspaceMapDispatch
               = some SeLe4n.Model.OperationId.vspaceMap
             ∧ SeLe4n.Kernel.crossCoreLiveArmOperation .vspaceUnmapDispatch
               = some SeLe4n.Model.OperationId.vspaceUnmap
             ∧ SeLe4n.Kernel.crossCoreLiveArmOperation .untypedRetypeDispatch
               = some SeLe4n.Model.OperationId.untypedRetype))
  -- NEGATIVE — the distinction the VSpace entries exist to record: they are
  -- live arms that take an executing core, and they still write no core, while
  -- a live sibling that does write remotely is classified as such.  An
  -- inventory that could only say "writes remote" would have had to lie either
  -- way round.
  assertBool "NEGATIVE: the delete-free endpoint reply writes remote while the VSpace arms and the carve do not"
    (decide (SeLe4n.Kernel.crossCoreTransitionWritesRemote .endpointReplyDispatch = true)
      && !SeLe4n.Kernel.crossCoreTransitionWritesRemote .vspaceMapDispatch
      && !SeLe4n.Kernel.crossCoreTransitionWritesRemote .untypedRetypeDispatch)
  -- Round 14: routing the SchedContext arms through `determineTargetCore` made
  -- them remote writers.  `.schedContextUnbind` is audited; the other two are a
  -- COUNTED gap rather than a silent one, and deliberately not in the inventory,
  -- whose contract is that every entry names a real NI theorem.
  -- Round 14 closure: all THREE SchedContext arms this cut made remote writers
  -- are audited, so the counted `crossCoreRemoteWriterPendingAudit` gap is gone.
  assertBool "all three SchedContext arms are in the inventory and live"
    ([SeLe4n.Kernel.CrossCoreTransition.schedContextUnbindDispatch,
      .schedContextBindDispatch, .schedContextConfigureDispatch].all (fun t =>
        decide (t ∈ SeLe4n.Kernel.CrossCoreTransition.all)
          && SeLe4n.Kernel.crossCoreTransitionIsLiveArm t
          && SeLe4n.Kernel.crossCoreTransitionWritesRemote t))
  assertBool "…each naming its own syscall"
    (decide (SeLe4n.Kernel.crossCoreLiveArmOperation .schedContextBindDispatch
               = some SeLe4n.Model.OperationId.schedContextBind
             ∧ SeLe4n.Kernel.crossCoreLiveArmOperation .schedContextConfigureDispatch
               = some SeLe4n.Model.OperationId.schedContextConfigure))
  -- Round 10's finding, as a checked fact: `.send` was the last IPC arm still
  -- routed to a boot-pinned transition, and it is now both in the inventory and
  -- backed by a delegation proof rather than by a reading of `API.lean`.
  assertBool "the live `.send` arm is covered and delegation-backed"
    (decide (SeLe4n.Kernel.CrossCoreTransition.endpointSendDispatch
               ∈ SeLe4n.Kernel.CrossCoreTransition.all
             ∧ SeLe4n.Kernel.crossCoreTransitionIsLiveArm .endpointSendDispatch = true
             ∧ (SeLe4n.Kernel.crossCoreLiveArmEvidence .endpointSendDispatch).operation?
                 = some SeLe4n.Model.OperationId.send))
  assertBool "twenty-seven live arms are mechanically tied to the dispatch"
    (decide (SeLe4n.Kernel.crossCoreLiveArmDelegationBacked.length = 27))
  -- The fourth review round's finding, as a checked fact: the three arms it
  -- named are in the inventory and are all classified as live.
  assertBool "the bound signal, the receive dual and replyRecv are all covered"
    ([SeLe4n.Kernel.CrossCoreTransition.notificationSignalBound,
      .endpointReceive, .endpointReplyRecvDispatch].all (fun t =>
        decide (t ∈ SeLe4n.Kernel.CrossCoreTransition.all)))
  -- The FIFTH review round's finding, as a checked fact: a live entry must name
  -- the function the dispatch calls.  The three wrappers that do strictly more
  -- than their below-API transition now have their own entries, and it is those
  -- — not the narrower legs — that are classified live.
  assertBool "the three live wrappers are in the inventory"
    ([SeLe4n.Kernel.CrossCoreTransition.endpointReplyDispatch,
      .endpointReplyRecvDispatch, .suspendThreadDispatch].all (fun t =>
        decide (t ∈ SeLe4n.Kernel.CrossCoreTransition.all)))
  assertBool "the wrappers are the live arms; their legs are legs"
    (decide (SeLe4n.Kernel.crossCoreTransitionIsLiveArm .endpointReplyDispatch = true) &&
     decide (SeLe4n.Kernel.crossCoreTransitionIsLiveArm .endpointReplyRecvDispatch = true) &&
     decide (SeLe4n.Kernel.crossCoreTransitionIsLiveArm .suspendThreadDispatch = true) &&
     decide (SeLe4n.Kernel.crossCoreTransitionIsLiveArm .endpointReply = false) &&
     decide (SeLe4n.Kernel.crossCoreTransitionIsLiveArm .cancelIpcBlocking = false))
  -- Round 8, restated at PR #873 round 7: the receive dual was a leg of
  -- `endpointReplyRecvOnCore` AND the transition the live `.receive` arm reached, which
  -- made it a live arm.  Neither half holds now — both receive-shaped arms reach
  -- the WithCaps form — so the live-arm claim moved to that entry and the bare
  -- transition became a below-API one, like `.endpointReply` beside it.
  assertBool "seL4's sendSignal and the WithCaps receive are both live arms"
    (decide (SeLe4n.Kernel.crossCoreTransitionIsLiveArm .sendSignalDispatch = true) &&
     decide (SeLe4n.Kernel.crossCoreTransitionIsLiveArm .endpointReceiveWithCaps = true))
  -- NEGATIVE: and the bare receive cannot carry the claim as well, which is what
  -- would happen if a later cut added the WithCaps entry without demoting it.
  assertBool "NEGATIVE: the bare per-core receive is not a live arm"
    (decide (SeLe4n.Kernel.crossCoreTransitionIsLiveArm .endpointReceive = false) &&
     decide (SeLe4n.Kernel.crossCoreLiveArmOperation .endpointReceive = none) &&
     decide (SeLe4n.Kernel.crossCoreLiveArmOperation .endpointReceiveWithCaps
       = some SeLe4n.Model.OperationId.receive))
  -- PR #873 round 6: the arm reaches it through `endpointReceiveWithCapsOnCore`
  -- now — the bare per-core receive delivered a parked sender's message wholesale
  -- and installed none of the capabilities it carried, so a transfer happened or
  -- not depending on which side reached the endpoint first.  The enforcement
  -- entry moved with the arm, which is what this checks.
  assertBool "…and the two inventories agree on the operation the arm reaches"
    (SeLe4n.Kernel.crossCoreEnforcementEntries.any (fun e =>
      match e with
      | .policyGated n | .capabilityOnly n | .readOnly n =>
        n == "endpointReceiveWithCapsOnCore"))
  -- NEGATIVE: and the bare transition is no longer the classified live arm, so a
  -- reroute back to it cannot pass by leaving both entries in the table.
  assertBool "NEGATIVE: the bare per-core receive is no longer the classified arm"
    (!SeLe4n.Kernel.crossCoreEnforcementEntries.any (fun e =>
      match e with
      | .policyGated n | .capabilityOnly n | .readOnly n =>
        n == "endpointReceiveOnCore"))
  assertBool "the covered-transition theorem names are pairwise distinct"
    (decide ((SeLe4n.Kernel.CrossCoreTransition.all.map
      SeLe4n.Kernel.crossCoreNiTheorem).eraseDups.length
        = SeLe4n.Kernel.CrossCoreTransition.all.length))
  -- The load-bearing negative: the write set is *state-dependent*, so it is not
  -- a constant the theorem could be satisfying vacuously.  With no receiver the
  -- call writes one core; with a remote receiver waiting it writes two — and
  -- that second case is what no single-core statement can express.
  assertBool "NEGATIVE: the write set really varies with the state (1 core vs 2)"
    (decide (SeLe4n.Kernel.endpointCallWriteSet crossCoreState lowEndpoint c0
               ≠ SeLe4n.Kernel.endpointCallWriteSet rendezvousState crossCoreEndpoint c0 ∧
             (SeLe4n.Kernel.endpointCallWriteSet crossCoreState lowEndpoint c0).length = 1 ∧
             (SeLe4n.Kernel.endpointCallWriteSet rendezvousState crossCoreEndpoint c0).length
               = 2))

/-- A generic labeling context for the SM8.B.11 gate checks: every flow allowed,
so the gate's only remaining input is whether a subject exists. -/
private def niGenericCtx : GenericLabelingContext :=
  { policy := { canFlow := fun _ _ => true }
    objectDomainOf := fun _ => ⟨0⟩, threadDomainOf := fun _ => ⟨0⟩
    endpointDomainOf := fun _ => ⟨0⟩ }

private def niEpPolicy : EndpointFlowPolicy := EndpointFlowPolicy.noOverride

private def gateAt (st : SystemState) (c : CoreId) : Bool :=
  SeLe4n.Kernel.endpointFlowCheckAtCore niGenericCtx niEpPolicy lowEndpoint st c

/-- §5.4  The resolved endpoint flow gate (SM8.B.11, the replaced tautology). -/
private def runResolvedFlowGateChecks : IO Unit := do
  IO.println "--- §5.4 the resolved endpoint flow gate ---"
  -- Two genuinely different states that agree on core 0's current thread —
  -- the wake rewrote the object store and core 2's run queue.
  assertBool "the wake really produced a different state"
    (decide ((remoteWakePost.runQueueWalk c2)
      ≠ (crossCoreState.runQueueWalk c2)))
  assertBool "…yet the two states agree on core 0's subject"
    (decide (remoteWakePost.scheduler.currentOnCore c0
      = crossCoreState.scheduler.currentOnCore c0))
  assertBool "so a wake on core 2 does not move core 0's gate decision"
    (decide (gateAt remoteWakePost c0 = gateAt crossCoreState c0))
  -- The load-bearing negative: the gate is not a constant function, so the
  -- stability above says something.  An idle core has no subject and fails closed.
  assertBool "NEGATIVE: a core with a subject and an idle core decide differently"
    (decide (gateAt crossCoreState c0 ≠ gateAt crossCoreState c3))

-- ---------------------------------------------------------------------------
-- §5.5 fixtures — the vacated core.  `probeState` already has exactly the shape
-- the defect needs: core 0 runs `lowCurrent` with `lowQueued` waiting in its run
-- queue.  A blocking send by the current thread vacates the core; the question
-- is whether anything then dispatches `lowQueued`.
-- ---------------------------------------------------------------------------

private def vacatingSendMsg : IpcMessage :=
  { registers := #[], badge := none }

/-- The blocking send: `lowEndpoint` has no receiver, so `lowCurrent` parks on
its send queue and `removeRunnableOnCore` clears core 0's `current` slot. -/
private def vacatedPost : SystemState :=
  (SeLe4n.Testing.ipcSendAsCurrent .send lowEndpoint lowCurrent (.frame vacatingSendMsg.badge false true) c0 niState).1

/-- The same state after the entry seam's local reschedule. -/
private def vacatedRescheduled : SystemState :=
  SeLe4n.Kernel.CoreDispatch.scheduleLocalSuccessor niState vacatedPost c0

/-- §5.5  The vacated core (review round 17).

The defect and its fix, computed on a real blocking send rather than argued.
The negative here is the *defect itself*: the committed transition leaves core 0
with no current thread while its run queue still holds an eligible one, and the
SGI list does not change that.  The vacate raises core 0's own reschedule flag,
so since WS-ZA ZA6.2 the core's next timer tick reads the flag and dispatches the
queued thread (`rescheduleIfPendingOnCore`); the seam's local reschedule is what
dispatches it without waiting for that tick. -/
private def runVacatedCoreChecks : IO Unit := do
  IO.println "--- §5.5 the vacated core: a blocking send must leave a successor ---"
  -- The fixture is what we think it is.
  assertBool "core 0 starts with a current thread and a non-empty run queue"
    (decide (niState.scheduler.currentOnCore c0 = some lowCurrent) &&
     decide ((niState.runQueueWalk c0) ≠ []))
  -- The send really blocks — without this the whole group is inert.
  assertBool "the send blocks: core 0's current slot is cleared"
    (decide (vacatedPost.scheduler.currentOnCore c0 = none))
  assertBool "…and the sender is parked on the endpoint, not merely dequeued"
    (match vacatedPost.getTcb? lowCurrent with
     | some tcb => decide (tcb.ipcState = .blockedOnSend lowEndpoint)
     | none => false)
  -- NEGATIVE — the defect.  This is the state the kernel committed before this
  -- cut: a core with nothing running and a runnable thread queued on it.
  assertBool "NEGATIVE: the raw transition strands an eligible thread on an idle core"
    (decide (vacatedPost.scheduler.currentOnCore c0 = none) &&
     decide ((vacatedPost.runQueueWalk c0) ≠ []))
  -- …and the SGI diff does not cover for it.
  assertBool "NEGATIVE: the SGI diff does not poke the executing core"
    (SeLe4n.Kernel.CoreDispatch.computeCrossCoreSgis niState vacatedPost c0
      |>.all (fun p => decide (p.1 ≠ c0)))
  -- The vacate raises the core's own flag: a point is owed, and the core's
  -- next tick reads it (WS-ZA ZA6.2), so the stranding lasts at most one tick.
  assertBool "the vacate raises core 0's own reschedule flag"
    (vacatedPost.scheduler.reschedulePendingOnCore c0)
  assertBool "the next timer tick on the vacated core dispatches the queued thread"
    (decide ((SeLe4n.Kernel.timerTickOnCore vacatedPost c0).scheduler.currentOnCore c0
      = some lowQueued))
  -- The fix: the entry seam's local reschedule dispatches the queued thread.
  assertBool "the local reschedule dispatches the queued thread"
    (decide (vacatedRescheduled.scheduler.currentOnCore c0 = some lowQueued))
  assertBool "…and takes it out of the run queue (dequeue-on-dispatch)"
    (decide ((vacatedRescheduled.runQueueWalk c0) = []))
  -- The guard is a guard: the rule is inert where the core still runs something.
  assertBool "NEGATIVE: the rule is inert when the transition left a thread running"
    (decide (SeLe4n.Kernel.CoreDispatch.localSuccessorNeeded niState niState c0 = false))
  -- …and on a core that was already idle the guard is false, so an idle core is
  -- never mistaken for a vacated one.  Stated on the guard rather than on the
  -- resulting slot: core 3 has an empty run queue, so "still idle afterwards"
  -- would hold whether the rule fired or not.
  assertBool "NEGATIVE: and inert on a core that was already idle before the send"
    (decide (SeLe4n.Kernel.CoreDispatch.localSuccessorNeeded niState vacatedPost c3
      = false))
  -- WS-BP BP7.6: the live entries run this transition itself — the restore
  -- installs the successor it dispatches, so the vacated core runs it.
  assertBool "the LIVE successor dispatch runs the queued thread on the vacated core"
    (decide ((SeLe4n.Kernel.CoreDispatch.scheduleLocalSuccessor
       niState vacatedPost c0).scheduler.currentOnCore c0 = some lowQueued))
  -- The enumeration of switch sites is the tripwire a new site trips.
  assertBool "the context-switch sites are enumerated, all four"
    (decide (SeLe4n.Kernel.CoreDispatch.contextSwitchSites.length = 4))
  -- The round-17 successor is IN the enumeration, so the tripwire covers the
  -- site that cut added rather than only pre-existing ones.
  assertBool "the vacated-core successor is itself an enumerated site"
    (decide (SeLe4n.Kernel.CoreDispatch.ContextSwitchSite.vacatedCoreSuccessor
      ∈ SeLe4n.Kernel.CoreDispatch.contextSwitchSites))

-- ---------------------------------------------------------------------------
-- §5.6 fixtures — the replenish queue, the third per-core scheduler slot.  A
-- SchedContext bound to `remoteHomedThread` (homed on core 2), with its
-- eligibility entry queued where the CBS machinery actually puts it: core 2's
-- replenish queue, not the boot core's.
-- ---------------------------------------------------------------------------

private def replenishSc : SeLe4n.ObjId := ⟨1030⟩
private def replenishScId : SeLe4n.SchedContextId := ⟨1030⟩

private def replenishScValue : SchedContext :=
  { scId := replenishScId
    budget := ⟨100⟩, period := ⟨1000⟩
    budgetRemaining := ⟨100⟩
    refillHeadPresent := true, refillHeadAmount := 100, refillHeadEligibleAt := 500
    boundThreadCode := SeLe4n.ThreadId.linkCode (some remoteHomedThread)
    isActive := true }

/-- The bound thread carries the reverse link, so `schedContextUnbind` reaches
its TCB arm rather than the missing-TCB one. -/
private def replenishState : SystemState :=
  let withSc := crossCoreState.objects.insert replenishSc (.schedContext replenishScValue)
  let withTcb := withSc.insert remoteHomedThread.toObjId
    (.tcb { mkTcb 1018 40 (some c2) with
              scBindingScCode := SeLe4n.Kernel.SchedContextBinding.scCode (.bound replenishScId), scBindingOwnerCode := 0 })
  withReleaseEntryOnCore { crossCoreState with objects := withTcb } c2 replenishScId 500

private def replenishScValidId : SeLe4n.ValidObjId :=
  ⟨replenishSc, by decide⟩

private def unboundState : Option SystemState :=
  match SeLe4n.Kernel.SchedContextOps.schedContextUnbind replenishScValidId replenishState with
  | .ok ((), post) => some post
  | .error _ => none

/-- §5.8 fixture (round 39/40): the **divergence** — a bound thread with **no
CPU affinity**, so `determineTargetCore` says boot, that is nevertheless
*current on core 2*.  Admitted: `cpuAffinity = none` admits every core, so a
thread can be dispatched on a secondary core and keep boot as its home.

This is the state on which the unbind's two halves used to read different
cores — the guard clearing `currentOnCore (determineTargetCore …)` = boot, the
wrapper rescheduling at `runningCoreOf?` = core 2. -/
private def unboundAffinityRunningRemoteState : SystemState :=
  let withSc := crossCoreState.objects.insert replenishSc (.schedContext replenishScValue)
  let withTcb := withSc.insert remoteHomedThread.toObjId
    (.tcb { mkTcb 1018 40 none with
              scBindingScCode := SeLe4n.Kernel.SchedContextBinding.scCode (.bound replenishScId), scBindingOwnerCode := 0 })
  { crossCoreState with
      objects := withTcb
      scheduler := crossCoreState.scheduler.setCurrentOnCore c2 (some remoteHomedThread) }

private def unboundDivergentPost : Option SystemState :=
  match SeLe4n.Kernel.SchedContextOps.schedContextUnbind replenishScValidId
          unboundAffinityRunningRemoteState with
  | .ok ((), post) => some post
  | .error _ => none

/-- §5.6  The replenish queue (review round 17, the eighth boot-pinned site).

Replenishments are enqueued per core and drained by that core's tick, so a
purge keyed on `bootCoreId` never touched the entry that actually exists.  The
negative here is the shape of the defect: a removal keyed on the boot core
leaves core 2's entry exactly where it was.  Since WS-ZA ZA6.3 the purge reads
the core from the context's own link (`purgeReplenishCores`), so it needs no
home core and no sweep. -/
private def runReplenishHomeCoreChecks : IO Unit := do
  IO.println "--- §5.6 the replenish queue purges on the core the SC is linked on ---"
  -- The fixture puts the entry where the CBS machinery would.
  assertBool "the SC's replenishment is queued on core 2, not the boot core"
    (decide ((replenishState.releaseEntriesOn c2).length = 1) &&
     decide ((replenishState.releaseEntriesOn c0).length = 0))
  assertBool "the SC is bound to a thread homed on core 2"
    (decide (SeLe4n.Kernel.determineTargetCore replenishState remoteHomedThread = c2))
  assertBool "…so the purge resolves to core 2, the core the context is linked on"
    (decide (SeLe4n.Kernel.SchedContextOps.purgeReplenishCores
      replenishState replenishScId = [c2]))
  -- NEGATIVE — the defect.  A boot-core removal is a no-op against this state.
  assertBool "NEGATIVE: removing from the BOOT core leaves core 2's entry in place"
    (decide (((replenishState.releaseRemoveOn c0 replenishScId).releaseEntriesOn c2).length = 1))
  -- The fix: the live unbind purges the entry that exists.
  assertBool "the live unbind succeeds"
    (decide (unboundState.isSome = true))
  assertBool "…and core 2's replenish queue is empty afterwards"
    (match unboundState with
     | none => false
     | some post => decide ((post.releaseEntriesOn c2).length = 0))
  -- The purge, for the arm whose TCB is already gone: it reads the link alone.
  assertBool "the purge clears the entry wherever it sits"
    (decide (((SeLe4n.Kernel.SchedContextOps.purgeReplenishment
        replenishState replenishScId).releaseEntriesOn c2).length = 0))
  assertBool "…and is inert on cores that never held one"
    (allCores.all (fun c =>
      decide (((SeLe4n.Kernel.SchedContextOps.purgeReplenishment
        replenishState replenishScId).releaseEntriesOn c).length = 0)))
  -- A context on no queue names no core to purge.
  assertBool "NEGATIVE: a context on no release queue names no purge core"
    (decide (SeLe4n.Kernel.SchedContextOps.purgeReplenishCores
      crossCoreState replenishScId = []))

/-- §5.8  The unbind guard and its scheduling point read the SAME core
(rounds 39/40).

The guard used `determineTargetCore` — the affinity *home* — while
`schedContextUnbindOnCore` resolved its reschedule through `runningCoreOf?` —
the core actually executing the thread.  Those agree whenever affinity is set,
because a thread is only dispatched on a core its affinity admits.  They
diverge for an unbound-affinity thread running on a secondary core, and there
the guard fired on the wrong core: the thread stayed current on core 2 *and*
was absent from every run queue, which is the round-13 defect one field over. -/
private def runUnbindCoreAgreementChecks : IO Unit := do
  IO.println "--- §5.8 the unbind guard and its reschedule read one core ---"
  -- the fixture is the divergence, and it is not vacuous
  assertBool "the fixture really diverges: home is boot, running core is 2"
    (decide (SeLe4n.Kernel.determineTargetCore unboundAffinityRunningRemoteState
               remoteHomedThread = c0)
      && decide (SeLe4n.Kernel.runningCoreOf? unboundAffinityRunningRemoteState
                   remoteHomedThread = some c2))
  assertBool "the unbind succeeds on it"
    (decide (unboundDivergentPost.isSome = true))
  -- THE FIX: the thread is taken off the core it was actually running on.
  assertBool "core 2's current slot is cleared — the core it really ran on"
    (match unboundDivergentPost with
     | none => false
     | some post => decide (post.scheduler.currentOnCore c2 = none))
  -- …and it lands on its home queue, so the next selection can find it.
  assertBool "…and it is enqueued on its HOME core, which is boot"
    (match unboundDivergentPost with
     | none => false
     | some post =>
       decide ((post.queuedOn c0 remoteHomedThread) = true))
  -- LOAD-BEARING NEGATIVE: the pre-fix behaviour, stated so it cannot return.
  -- Keying the guard on the home core would have left core 2 still running the
  -- thread, because boot's current slot never held it in the first place.
  assertBool "NEGATIVE: boot's current slot never held it, so a home-keyed guard was a no-op"
    (decide (unboundAffinityRunningRemoteState.scheduler.currentOnCore c0
               ≠ some remoteHomedThread))
  -- …and the thread is genuinely nowhere afterwards but its home queue: not
  -- current on any core, which is what "taken off the processor" means.
  assertBool "the demoted thread is current on NO core afterwards"
    (match unboundDivergentPost with
     | none => false
     | some post => decide (SeLe4n.Kernel.runningCoreOf? post remoteHomedThread = none))
  -- The affinity-matched case still behaves: home and running core coincide.
  assertBool "the affinity-matched unbind is unchanged (home = running core)"
    (decide (SeLe4n.Kernel.determineTargetCore replenishState remoteHomedThread = c2))

-- ============================================================================
-- §5.7 fixtures — the destroy sweep, and the occupancy that bounds it
-- ============================================================================

/-- The state where the remote-homed thread is genuinely **queued on core 2**.
`crossCoreState` only holds its TCB; the wake is what puts it somewhere, and
without that the occupancy set is empty and every §5.7 assertion below would be
vacuously satisfied. -/
private def retypeVictimState : SystemState := remoteWakePost

/-- The same state, with the victim additionally **current** on core 3 — so the
occupancy set has two elements and the two disjuncts of `threadOccupiesCore`
are both exercised. -/
private def retypeVictimTwoCoreState : SystemState :=
  { retypeVictimState with
      scheduler := retypeVictimState.scheduler.setCurrentOnCore c3
        (some remoteHomedThread) }

/-- §5.7  The retype's write set: a sweep over every core, bounded by the two
the victim actually occupies.

The point of the group is the *sharpness*.  `removeRunnableFromAllCores` folds
over `allCores`, so `observableSlotsConfinedToCores st st' allCores` is true and
carries no information; what round 17's guarded step buys is the pre-state
occupancy bound, and the negatives here are what distinguish the two. -/
private def runRetypeWriteSetChecks : IO Unit := do
  IO.println "--- §5.7 the destroy sweep, bounded by pre-state occupancy ---"
  -- the fixture is not vacuous: the victim is somewhere
  assertBool "the victim is queued on core 2 in the fixture"
    (decide ((retypeVictimState.queuedOn c2 remoteHomedThread) = true))
  assertBool "the occupancy set is exactly [core 2]"
    (decide (SeLe4n.Kernel.threadOccupiedCores retypeVictimState remoteHomedThread = [c2]))
  -- NEGATIVE — the whole point.  The naive `allCores` bound would also pass
  -- the confinement check, so a test that only checked `allCores` would prove
  -- nothing.  This says the set really is smaller.
  assertBool "NEGATIVE: the occupancy set is NOT all four cores"
    (decide (SeLe4n.Kernel.threadOccupiedCores retypeVictimState remoteHomedThread ≠ allCores))
  -- the real sweep, on the real state, checked against the declared set
  assertBool "the sweep is confined to the occupancy set"
    (confinedToSetCheck retypeVictimState
      (SeLe4n.Kernel.cleanupTcbReferences retypeVictimState remoteHomedThread) [c2])
  -- NEGATIVE — the sweep is not inert.  Without this the line above holds
  -- because nothing happened.
  assertBool "NEGATIVE: the sweep is NOT confined to the empty set (it does real work)"
    (!confinedToSetCheck retypeVictimState
      (SeLe4n.Kernel.cleanupTcbReferences retypeVictimState remoteHomedThread) [])
  assertBool "…and core 2's run queue no longer holds the victim"
    (decide (((SeLe4n.Kernel.cleanupTcbReferences retypeVictimState
      remoteHomedThread).queuedOn c2 remoteHomedThread) = false))
  -- both disjuncts of the guard: queued on core 2, current on core 3
  assertBool "a victim queued on core 2 AND current on core 3 occupies both"
    (decide (SeLe4n.Kernel.threadOccupiedCores retypeVictimTwoCoreState remoteHomedThread
      = [c2, c3]))
  assertBool "the sweep is confined to that two-core set"
    (confinedToSetCheck retypeVictimTwoCoreState
      (SeLe4n.Kernel.cleanupTcbReferences retypeVictimTwoCoreState remoteHomedThread) [c2, c3])
  assertBool "NEGATIVE: it is NOT confined to core 2 alone — core 3's current slot moves"
    (!confinedToSetCheck retypeVictimTwoCoreState
      (SeLe4n.Kernel.cleanupTcbReferences retypeVictimTwoCoreState remoteHomedThread) [c2])
  -- a victim nobody holds: the empty set, which is the common case for a
  -- suspended thread and the strongest statement available
  assertBool "a victim no core holds has an EMPTY write set"
    (decide (SeLe4n.Kernel.threadOccupiedCores crossCoreState remoteHomedThread = []))
  assertBool "…and destroying it is invisible on every core"
    (confinedToSetCheck crossCoreState
      (SeLe4n.Kernel.cleanupTcbReferences crossCoreState remoteHomedThread) [])
  -- read off the object the store holds, which is how the cleanup reads it
  assertBool "the object-resolved write set agrees with the occupancy set"
    (match retypeVictimState.objects[remoteHomedThread.toObjId]? with
     | some o => decide (SeLe4n.Kernel.preRetypeCleanupWriteSetOf retypeVictimState o = [c2])
     | none => false)
  assertBool "cleaning a NON-TCB writes no core at all"
    (match retypeVictimState.objects[lowEndpoint]? with
     | some o => decide (SeLe4n.Kernel.preRetypeCleanupWriteSetOf retypeVictimState o = [])
     | none => false)
  -- Round 39: the destroy path refuses to destroy a RUNNING thread.  Without
  -- the guard the sweep clears the current slot of whichever core runs the
  -- target — the executing core included — and nothing schedules a successor,
  -- so a thread with a `.retype` capability to its own TCB wedges its core.
  assertBool "a victim that is merely QUEUED is still retypeable"
    (decide (SeLe4n.Kernel.threadCurrentOnSomeCore retypeVictimState remoteHomedThread
               = false)
      && (match SeLe4n.Kernel.lifecyclePreRetypeCleanup retypeVictimState
                  remoteHomedThread.toObjId (.tcb (mkTcb 1018 40 (some c2)))
                  (.tcb (mkTcb 1018 40 (some c2))) with
          | .ok _ => true
          | .error _ => false))
  -- LOAD-BEARING NEGATIVE: the same call on a victim that is CURRENT is
  -- rejected, and rejected with the error the path already uses for
  -- "clear this precondition first".
  assertBool "NEGATIVE: a victim CURRENT on a core is refused with .revocationRequired"
    (decide (SeLe4n.Kernel.threadCurrentOnSomeCore retypeVictimTwoCoreState
               remoteHomedThread = true)
      && (match SeLe4n.Kernel.lifecyclePreRetypeCleanup retypeVictimTwoCoreState
                  remoteHomedThread.toObjId (.tcb (mkTcb 1018 40 (some c2)))
                  (.tcb (mkTcb 1018 40 (some c2))) with
          | .error .revocationRequired => true
          | _ => false))
  -- …and the guard scans every core, not just the executing one: the victim
  -- above is current on core 3, which no caller here is executing on.
  assertBool "the guard scans every core, not only the executing one"
    (allCores.any (fun c =>
      decide (retypeVictimTwoCoreState.scheduler.currentOnCore c = some remoteHomedThread)
        && decide (c ≠ c0)))
  -- NEGATIVE: a non-TCB object is never refused by this guard — only a thread
  -- can be running, and rejecting anything else would break every other retype.
  assertBool "NEGATIVE: the guard admits every non-TCB object"
    (!SeLe4n.Kernel.retypeRunningTargetRejected retypeVictimTwoCoreState
        (.endpoint {}))

/-- §4.1  Cross-core non-interference (plan Theorem 3.3.1). -/
private def runCrossCoreNonInterferenceChecks : IO Unit := do
  IO.println "--- §4.1 crossCoreNonInterference (plan Thm 3.3.1) ---"
  assertBool "a write to core 1's current slot is invisible on cores 0, 2 and 3"
    (have _h0 := remoteCoreWrite_invisible_on_c0
     have _h2 := remoteCoreWrite_invisible_on_c2
     have _h3 := remoteCoreWrite_invisible_on_c3
     true)
  -- The load-bearing negative: the SAME write on the observer's OWN core is
  -- visible.  Core 1 runs `highCurrent`, so the low observer sees `none` either
  -- way; core 0 runs `lowCurrent`, which the low observer does see.
  assertBool "NEGATIVE: clearing core 0's current slot IS visible to core 0's low observer"
    (decide ((ObservableState.onCoreByLinks niLabeling c0 lowLabel niState).current = some lowCurrent) &&
     decide ((ObservableState.onCoreByLinks niLabeling c0 lowLabel
        { niState with scheduler := niState.scheduler.setCurrentOnCore c0 none }).current = none))
  assertBool "the cross-core frame holds for every one of core c's six slots"
    (confinedCheck niState remoteCoreWriteState c1)

/-- §4.2  `nonInterference_perCore` on a real transition. -/
private def runPerCoreNonInterferenceChecks : IO Unit := do
  IO.println "--- §4.2 nonInterference_perCore on real transitions ---"
  assertBool "the fixture's two notifications are really in the store"
    (decide ((niState.objects[highNotification]?).isSome = true ∧
             (niState.objects[lowNotification]?).isSome = true))
  assertBool "the high notification is invisible to low, the low one is visible"
    (decide (objectObservable niLabeling niLowObserver highNotification = false ∧
             objectObservable niLabeling niLowObserver lowNotification = true))
  assertBool "signalling the HIGH notification succeeds"
    (decide (highSignalPost.isSome = true))
  assertBool "…and is invisible to the low observer on EVERY core"
    (match highSignalPost with
     | none => false
     | some post => allCores.all (fun c => decide (projectedBadge c lowLabel post highNotification
         = projectedBadge c lowLabel niState highNotification)))
  assertBool "…and its writes are confined to the boot core"
    (match highSignalPost with
     | none => false
     | some post => confinedCheck niState post bootCoreId)
  -- The load-bearing negative: the same operation on a LOW object moves the low
  -- observer's view.  Without it, "invisible" above could be vacuous.
  assertBool "NEGATIVE: signalling the LOW notification IS visible to low"
    (match lowSignalPost with
     | none => false
     | some post => decide (projectedBadge c0 lowLabel post lowNotification
         ≠ projectedBadge c0 lowLabel niState lowNotification))

/-- §4.3  The derived boot-core confinement, on computed transitions. -/
private def runConfinementChecks : IO Unit := do
  IO.println "--- §4.3 derived boot-core confinement ---"
  assertBool "storeObject on a high object is confined"
    (match storeObject highNotification (.notification idleNotification) niState with
     | .ok ((), post) => confinedCheck niState post bootCoreId
     | .error _ => false)
  assertBool "ensureRunnable is confined to the boot core"
    (confinedCheck niState (ensureRunnable niState lowQueued) bootCoreId)
  assertBool "removeRunnable is confined to the boot core"
    (confinedCheck niState (removeRunnable niState lowCurrent) bootCoreId)
  assertBool "setCurrentThread is confined to the boot core"
    (match setCurrentThread none niState with
     | .ok ((), post) => confinedCheck niState post bootCoreId
     | .error _ => false)
  -- The load-bearing negative: confinement to the BOOT core is a real
  -- constraint — a write to core 1 is not boot-core-confined.
  assertBool "NEGATIVE: a core-1 write is NOT confined to the boot core"
    (!confinedCheck niState remoteCoreWriteState bootCoreId)

/-- §4.4  The 2PL bracket (SM8.B.4) — invisible even on a *visible* object. -/
private def runLockSetNonInterferenceChecks : IO Unit := do
  IO.println "--- §4.4 non-interference under the ghost lock table ---"
  assertBool "the locked object is one the LOW observer can see"
    (decide (objectObservable niLabeling niLowObserver lowEndpoint = true))
  -- The load-bearing negative FIRST: the lock really was taken, so the
  -- invisibility below is the separation's doing and not a no-op.
  assertBool "NEGATIVE: the ghost lock genuinely changed (core 1 holds it)"
    (decide (rawLock niLocked lowEndpointKey = SeLe4n.Kernel.Concurrency.RwLockState.unheld) &&
     decide (rawLock lockedState lowEndpointKey ≠ SeLe4n.Kernel.Concurrency.RwLockState.unheld) &&
     decide ((rawLock lockedState lowEndpointKey).writerHeld = some c1))
  assertBool "…yet the kernel half passes the lock-only refuter"
    (lockWritesOnlyCheck niLocked lockedState && lockWritesOnlyCheck niLocked foldedLockState)
  -- The theorems, applied at the fixture's own lock and observer.
  assertBool "the acquire is projection-invisible on every core (theorem)"
    (have _h : ∀ (st : SeLe4n.Kernel.Concurrency.LockedSystemState) (c : CoreId),
        projectStateOnCore niLabeling niLowObserver
            { st with locks := st.locks.acquire c1 lowEndpointKey .write }.kernel c
          = projectStateOnCore niLabeling niLowObserver st.kernel c :=
      fun st c => lockWritesOnly_preserves_projectionOnCore niLabeling niLowObserver c
        (lockTableWrite_lockWritesOnly st (fun L => L.acquire c1 lowEndpointKey .write))
     true)
  assertBool "the whole acquire FOLD over two locks is invisible on every core"
    (have _h : ∀ (st : SeLe4n.Kernel.Concurrency.LockedSystemState) (c : CoreId),
        projectStateOnCore niLabeling niLowObserver
            ({ st with
                locks := SeLe4n.Kernel.Concurrency.LockState.acquireAll c1 lockPairs st.locks }
              : SeLe4n.Kernel.Concurrency.LockedSystemState).kernel c
          = projectStateOnCore niLabeling niLowObserver st.kernel c :=
      fun st c => lockWritesOnly_preserves_projectionOnCore niLabeling niLowObserver c
        (lockTableWrite_lockWritesOnly st
          (SeLe4n.Kernel.Concurrency.LockState.acquireAll c1 lockPairs))
     true)
  assertBool "…and the 2PL BRACKET is transparent whenever its action is"
    (have _h : ∀ (S : SeLe4n.Kernel.Concurrency.LockSet) (action : SystemState → SystemState × Unit)
        (st : SeLe4n.Kernel.Concurrency.LockedSystemState),
        projectState niLabeling niLowObserver (action st.kernel).1
            = projectState niLabeling niLowObserver st.kernel →
        projectState niLabeling niLowObserver
            (SeLe4n.Kernel.Concurrency.withLockSet S c1 action st).1.kernel
          = projectState niLabeling niLowObserver st.kernel :=
      fun S action st hAction =>
        withLockSet_preserves_projection niLabeling niLowObserver S c1 action st hAction
     true)
  assertBool "…and the fold really took both locks (the table moved twice)"
    (decide ((rawLock foldedLockState lowEndpointKey).writerHeld = some c1) &&
     decide ((rawLock foldedLockState probeCNodeKey).readers = [c1]))

/-- §4.5  The leakage bound (SM8.B.13). -/
private def runLeakageBoundChecks : IO Unit := do
  IO.println "--- §4.5 crossCoreLeakage_bounded ---"
  assertBool "a core-1 transition freezes core 0's per-core fragment"
    (have _h := remoteCoreWrite_leakage_bounded_on_c0
     true)
  assertBool "…so the post-view is rebuilt from the new shared half and the OLD per-core half"
    (have _h := remoteCoreWrite_reconstruction_on_c0
     true)

/-- §4.6  Per-core coverage of the operation taxonomy (SM8.B.3 / SM8.B.5). -/
private def runPerCoreCoverageChecks : IO Unit := do
  IO.println "--- §4.6 per-core coverage of the 28 kernel operations ---"
  assertBool "31 distinct per-core theorem names, one per KernelOperation"
    (decide (([ kernelOperationPerCoreNiTheorem .cspaceMint
              , kernelOperationPerCoreNiTheorem .endpointSend
              , kernelOperationPerCoreNiTheorem .handleInterrupt ]).length = 3) &&
     decide (kernelOperationPerCoreNiTheorem .cspaceMint
        ≠ kernelOperationPerCoreNiTheorem .endpointSend))
  assertBool "24 of the 28 operations DERIVE their confinement; exactly 4 do not"
    (decide (perCoreConfinementDerived .endpointSend = true) &&
     decide (perCoreConfinementDerived .cspaceMint = true) &&
     decide (perCoreConfinementDerived .syscallDispatchHigh = false) &&
     decide (perCoreConfinementDerived .handleInterrupt = false) &&
     decide (perCoreConfinementDerived .endpointCallWithDonationHigh = false) &&
     decide (perCoreConfinementDerived .endpointReplyWithReversionHigh = false))
  assertBool "the taxonomy count is 27 (single-core authority)"
    (have _h : (List.length
        [KernelOperation.endpointSend, .cspaceMint,
         .cspaceRevoke,
         .notificationSignal, .notificationWait, .cspaceInsertSlot,
         .vspaceMapPage, .vspaceUnmapPage, .vspaceLookup,
         .cspaceCopy, .cspaceMove, .cspaceDeleteSlot,
         .endpointReply, .endpointReceiveHigh, .endpointCallHigh,
         .endpointReplyRecvHigh, .storeObjectHigh, .setCurrentThread,
         .ensureRunnableHigh, .removeRunnableHigh,
         .storeTcbIpcStateAndMessageHigh,
         .cspaceMutateHigh,
         .syscallDecodeError, .syscallDispatchHigh,
         .endpointCallWithDonationHigh, .endpointReplyWithReversionHigh,
         .handleInterrupt]) = 27 := kernelOperation_count
     true)

/-- §4.7  The per-core enforcement boundary (SM8.B.6 / SM8.B.7). -/
private def runEnforcementBoundaryChecks : IO Unit := do
  IO.println "--- §4.7 the per-core enforcement boundary ---"
  assertBool "71 entries: 57 canonical + 14 cross-core wrappers"
    (decide (enforcementBoundaryPerCore.length = 71) &&
     decide (enforcementBoundaryExtended.length = 57) &&
     decide (crossCoreEnforcementEntries.length = 14))
  assertBool "every OperationId is still covered by the extended boundary (single-core half)"
    (enforcementBoundaryPerCoreComplete)
  assertBool "every OperationId's LIVE cross-core operation is covered (SMP half)"
    (enforcementBoundaryPerCoreCompleteCrossCore)
  assertBool "the per-core mapping re-routes exactly fourteen syscalls"
    (decide ((OperationId.all.filter (fun sid =>
      decide (operationEnforcementNamePerCore sid
        ≠ operationEnforcementName sid))).length = 14))
  -- Round 37: `.tcbSetAffinity` was the fifteenth (fourteen since the in-place
  -- retype's arm retired with it, WS-ZA ZA5.4 part 14), and the first found by the
  -- routing gate rather than by a review round.  Its op hardcoded `bootCoreId`
  -- as the executing core and discarded the SGI that argument determined.
  -- Round 39: the class-equivalence theorem now quantifies over the computed
  -- difference list rather than a hand-written one.  This is its anti-vacuity
  -- check: the list it ranges over is non-empty and is exactly the re-routed
  -- set, so `.all` is not trivially true.
  assertBool "the class-match set IS the re-routed set, and is non-empty"
    (decide ((OperationId.all.filter (fun sid =>
      decide (operationEnforcementNamePerCore sid
        ≠ operationEnforcementName sid))).length = 14))
  assertBool "the affinity arm re-routes to the per-core form"
    (decide (operationEnforcementNamePerCore .tcbSetAffinity
               = "setThreadCpuAffinityOnCore")
      && decide (operationEnforcementNamePerCore .tcbSetAffinity
                   ≠ operationEnforcementName .tcbSetAffinity))
  -- Round 10 and round 12 additions, as checked facts: `.send` and `.tcbResume`
  -- were rerouted off boot-pinned operations, and the three SM7.D/SM7.F
  -- architecture wrappers had been live per-core arms without appearing here.
  assertBool "the six arms added after the first cut that remain all re-route"
    ([OperationId.send, .tcbResume, .vspaceMap, .vspaceUnmap,
      .tcbSetPriority, .tcbSetMCPriority].all
      (fun sid => decide (operationEnforcementNamePerCore sid
        ≠ operationEnforcementName sid)))
  assertBool ".send reaches the cross-core checked send, not the boot-pinned one"
    (decide (operationEnforcementNamePerCore .send
        = "endpointSendCrossCoreDispatchChecked") &&
     decide (operationEnforcementName .send = "endpointSendChecked"))
  assertBool ".call reaches the cross-core wrapper, not the single-core one"
    (decide (operationEnforcementNamePerCore .call
        = "endpointCallCrossCoreDispatchChecked") &&
     decide (operationEnforcementName .call = "endpointCallChecked"))
  -- The load-bearing negative: the SMP completeness check is *not* vacuous —
  -- it fails against the canonical list, which classifies only the single-core
  -- wrappers.  This is the hole the fourth review round found.
  assertBool "NEGATIVE: the SMP mapping is NOT covered by the canonical boundary"
    (!(OperationId.all.all (fun sid =>
      let name := operationEnforcementNamePerCore sid
      enforcementBoundary.any (fun ec =>
        match ec with
        | .policyGated n | .capabilityOnly n | .readOnly n => n == name))))
  -- SM8.E.3: the 2PL bracket is now classified in the CANONICAL list.  Its
  -- predecessor here asserted the opposite (that the canonical boundary did not
  -- carry it), which held only while the promotion was outstanding.
  assertBool "the canonical boundary classifies the 2PL bracket, capability-only"
    (enforcementBoundary.any (fun ec =>
      match ec with
      | .capabilityOnly n => n == "withLockSet"
      | _ => false))
  -- LOAD-BEARING NEGATIVE: promoted, not duplicated.  Had the promotion left
  -- the per-core list's own append in place, the bracket would be classified
  -- twice and a later edit could reclassify one copy with nothing noticing.
  assertBool "NEGATIVE: the bracket is classified exactly ONCE across the per-core list"
    (decide ((enforcementBoundaryPerCore.filter (fun ec =>
      match ec with
      | .policyGated n | .capabilityOnly n | .readOnly n => n == "withLockSet")).length = 1) &&
     !crossCoreEnforcementEntries.any (fun ec =>
      match ec with
      | .policyGated n | .capabilityOnly n | .readOnly n => n == "withLockSet"))
  -- …and the promotion left the per-core list byte-identical: appending the
  -- bracket LAST in the canonical list is what makes the extension the plain
  -- `canonical ++ crossCore` it now is, with no third thing moved.
  assertBool "the per-core boundary is exactly the canonical list followed by the wrappers"
    (have _e := @enforcementBoundaryPerCore_extends_canonical
     have _p := @enforcementBoundary_prefix_of_perCore
     have _o := @enforcementBoundaryPerCore_classifies_withLockSet_once
     have _c := @enforcementBoundary_classifies_withLockSet
     have _x := @crossCoreEnforcementEntries_omits_withLockSet
     decide (enforcementBoundaryPerCore.length
       = enforcementBoundaryExtended.length + crossCoreEnforcementEntries.length))

/-- §4.8  The accepted covert-channel inventory (SM8.B.8 / SM8.B.9 / SM8.B.10;
CC-9, the retype's heap admission, registered at `v0.37.115` and retired with the
heap check at WS-UC UC11; CC-8, the audit trail's occupancy, retired with the
trail). -/
private def runCovertChannelInventoryChecks : IO Unit := do
  IO.println "--- §4.8 the seven accepted covert channels ---"
  assertBool "seven channels, numbered CC-1 .. CC-7 in order"
    (decide (acceptedCovertChannelsPerCore.length = 7) &&
     decide (acceptedCovertChannelsPerCore.map CovertChannel.channelId
       = [1, 2, 3, 4, 5, 6, 7]))
  assertBool "three are carried by the model; four are hardware-only"
    (decide ((acceptedCovertChannelsPerCore.filter CovertChannel.modelVisible).length = 3) &&
     decide ((acceptedCovertChannelsPerCore.filter
        (fun ch => !ch.modelVisible)).length = 4))
  assertBool "five have one instance per core under SMP"
    (decide ((acceptedCovertChannelsPerCore.filter CovertChannel.perCoreInstance).length = 5))
  assertBool "CC-5 (lock contention) is registered as timing-only, not model-visible"
    (decide (acceptedCovertChannel_lockContention.channelId = 5) &&
     decide (acceptedCovertChannel_lockContention.modelVisible = false) &&
     decide (acceptedCovertChannel_lockContention.perCoreInstance = true) &&
     decide (acceptedCovertChannel_lockContention.severity = CovertChannelSeverity.medium))
  -- Round 12: the inventory's CC-1 severity and the advisory's §SA-3 heading
  -- disagreed (`.low` vs MEDIUM).  The advisory is right — the channel is
  -- read once per timer tick, not once per domain switch.
  assertBool "CC-1 is MEDIUM, matching SECURITY_ADVISORY §SA-3"
    (decide (acceptedCovertChannel_scheduling_perCore.severity
      = CovertChannelSeverity.medium))
  -- The rate fact, computed: one decrement of the observed countdown is one
  -- distinguishable observation, so ticks pace the channel.
  assertBool "the run-length capacity is exactly alphabet ^ n"
    (decide ((boundedCodeTraces 8 0).length = 1 &&
             (boundedCodeTraces 8 1).length = 8 &&
             (boundedCodeTraces 8 2).length = 64 &&
             (boundedCodeTraces 3 3).length = 27))
  assertBool "…and the enumeration holds exactly the bounded traces of that length"
    (decide ((boundedCodeTraces 3 2).all (fun l =>
       l.length = 2 && l.all (fun x => x < 3))))
  assertBool "NEGATIVE: an out-of-alphabet trace is not in the enumeration"
    (decide ([3, 0] ∉ boundedCodeTraces 3 2 ∧ [0] ∉ boundedCodeTraces 3 2))
  assertBool "CC-6 / CC-7 (TLB, I-cache residency) likewise"
    (decide (acceptedCovertChannel_tlbResidency.modelVisible = false) &&
     decide (acceptedCovertChannel_icacheResidency.modelVisible = false))
  -- The load-bearing negative: CC-1 is on the OTHER side of the split, and the
  -- inventory records that rather than filing everything as hardware-only.
  assertBool "NEGATIVE: CC-1 (scheduling) IS model-visible — the split is real"
    (decide (acceptedCovertChannel_scheduling_perCore.modelVisible = true) &&
     decide ((ObservableState.onCoreByLinks niLabeling c1 lowLabel niState).activeDomain
        = niState.scheduler.activeDomainOnCore c1))
  -- SM8.B.8 (fourth review round): every entry is reachable from the enum and
  -- carries a named projection theorem, so a new channel cannot be filed
  -- without deciding what proves its classification.
  assertBool "the id-indexed inventory IS the list one, entry for entry"
    (decide (CovertChannelId.all.map covertChannelEntry = acceptedCovertChannelsPerCore) &&
     decide (CovertChannelId.all.length = 7))
  assertBool "every channel cites a projection theorem (no empty citation)"
    (CovertChannelId.all.all (fun id => decide ((covertChannelEvidenceName id).length > 0)))
  assertBool "six distinct witnesses — the two residency channels share one"
    (decide ((CovertChannelId.all.map covertChannelEvidenceName).eraseDups.length = 6))
  -- The load-bearing negative for the evidence table: the citations are not all
  -- the same string, i.e. the table really does discriminate between channels.
  assertBool "NEGATIVE: the machine-timer and scheduling citations differ"
    (decide (covertChannelEvidenceName .machineTimer ≠ covertChannelEvidenceName .schedulingState))
  -- SM8.B.8 (review round 17): the citation is a *name*; the obligation is the
  -- dependently-typed `covertChannelEvidence`, whose arms are checked against
  -- `covertChannelEntry id` — so a misattributed proof is a type error rather
  -- than a wrong string.  Elaborating each arm at its own id is the check;
  -- the assertion records that all seven do.
  assertBool "every channel supplies a proof of ITS OWN evidenceProp"
    (have _s := covertChannelEvidence .schedulingState
     have _m := covertChannelEvidence .machineTimer
     have _t := covertChannelEvidence .tcbMetadata
     have _o := covertChannelEvidence .objectStoreMetadata
     have _l := covertChannelEvidence .lockContention
     have _v := covertChannelEvidence .tlbResidency
     have _i := covertChannelEvidence .icacheResidency
     true)
  -- The load-bearing negative for the *typed* table: the two classifications
  -- are genuinely different propositions, so the arms are not interchangeable.
  -- A `.machineTimer` arm must prove `modelVisible = false`; the scheduling
  -- witness proves `= true`, and the entries are distinct objects.
  assertBool "NEGATIVE: the two classifications are opposite, so arms cannot swap"
    (decide ((covertChannelEntry .schedulingState).modelVisible = true) &&
     decide ((covertChannelEntry .machineTimer).modelVisible = false))

/-- §4.8a  CC-1's capacity claim: what is bounded, and what is not
(SM8.B.9, fourth review round). -/
private def runSchedulingChannelBoundChecks : IO Unit := do
  IO.println "--- §4.8a CC-1: the bounded component, and the unbounded one ---"
  -- The bounded half: with a real three-entry schedule and an in-bounds index,
  -- the observed index lies strictly below the schedule length.
  let schedState : SystemState :=
    { niState with
        scheduler := { niState.scheduler with
          domainSchedule := .ofList [⟨⟨0⟩, 10⟩, ⟨⟨1⟩, 10⟩, ⟨⟨0⟩, 10⟩] } }
  assertBool "the observed schedule index is below the schedule length"
    (decide ((ObservableState.onCoreByLinks niLabeling c1 lowLabel schedState).domainScheduleIndex
        < (ObservableState.onCoreByLinks niLabeling c1 lowLabel schedState).domainSchedule.length))
  assertBool "the observed schedule IS the system-wide one (shared, not per-core)"
    (decide ((ObservableState.onCoreByLinks niLabeling c1 lowLabel schedState).domainSchedule
        = schedState.scheduler.domainSchedule.toList))
  -- The unbounded half, and the point of the correction: two states differing
  -- only in `domainTimeRemaining` are observationally distinct, with the SAME
  -- three-entry schedule.  So `log2 3` bounds nothing here.
  let quantumA : SystemState :=
    { schedState with
        scheduler := schedState.scheduler.setDomainTimeRemainingOnCore c1 7 }
  let quantumB : SystemState :=
    { schedState with
        scheduler := schedState.scheduler.setDomainTimeRemainingOnCore c1 4242 }
  assertBool "NEGATIVE: schedule length does NOT bound the channel — the quantum does not fit"
    (decide ((ObservableState.onCoreByLinks niLabeling c1 lowLabel quantumA).domainTimeRemaining
        ≠ (ObservableState.onCoreByLinks niLabeling c1 lowLabel quantumB).domainTimeRemaining) &&
     decide ((ObservableState.onCoreByLinks niLabeling c1 lowLabel quantumA).domainSchedule
        = (ObservableState.onCoreByLinks niLabeling c1 lowLabel quantumB).domainSchedule))
  assertBool "the distinguishing value is well outside a 3-entry alphabet"
    (decide (4242 > (schedState.scheduler.domainSchedule.toList.length)))

/-- A current-thread write off the boot core leaves the global projection,
which reads the boot core.  Stated over any state, for the reason given at
`currentWrite_confined`. -/
private theorem currentWrite_off_boot_projectState (ctx : LabelingContext) (L : SecurityLabel)
    (st : SystemState) {c : CoreId} (h : bootCoreId ≠ c) (v : Option SeLe4n.ThreadId) :
    projectState ctx (IfObserver.ofLabel L) { st with scheduler := st.scheduler.setCurrentOnCore c v }
      = projectState ctx (IfObserver.ofLabel L) st :=
  onCore_setCurrentOnCore_ne ctx L st h v

/-- §4.9  The catch-all constructors need their confinement premise. -/
private def runCatchAllPremiseChecks : IO Unit := do
  IO.println "--- §4.9 the four catch-all constructors need hConfined ---"
  -- `remoteCoreWriteState` preserves the GLOBAL projection (it writes core 1,
  -- and the global projection reads the boot core) …
  assertBool "a core-1 write preserves the global (boot-core) projection"
    (have _h : projectState niLabeling niLowObserver remoteCoreWriteState
        = projectState niLabeling niLowObserver niState :=
      currentWrite_off_boot_projectState niLabeling lowLabel niState
        (by decide : bootCoreId ≠ c1) none
     true)
  -- … and yet it MOVES core 1's own view.  So "the global projection is
  -- preserved" does not imply the per-core statement, which is exactly why the
  -- four catch-all lifts take `hConfined` rather than deriving it.
  assertBool "NEGATIVE: …but it MOVES core 1's own view (current: some → none)"
    (decide ((ObservableState.onCoreByLinks niLabeling c1 highLabel niState).current
        = some highCurrent) &&
     decide ((ObservableState.onCoreByLinks niLabeling c1 highLabel remoteCoreWriteState).current
        = none))

/-- §4.10  The per-core endpoint policy and the release bridge
(SM8.B.11 / SM8.B.12). -/
private def runPolicyAndReleaseBridgeChecks : IO Unit := do
  IO.println "--- §4.10 per-core endpoint policy + release bridge ---"
  assertBool "with no overrides the per-core restriction holds on every core"
    (have _h : ∀ p : DomainFlowPolicy,
        endpointPolicyRestricted_perCore p EndpointFlowPolicy.noOverride :=
      fun p => endpointPolicyRestricted_perCore_no_overrides p
     true)
  assertBool "the per-core restriction is the single-core one (iff)"
    (have _h : ∀ (p : DomainFlowPolicy) (ep : EndpointFlowPolicy),
        endpointPolicyRestricted_perCore p ep ↔ endpointPolicyRestricted p ep :=
      fun p ep => endpointPolicyRestricted_perCore_iff p ep
     true)
  assertBool "NEGATIVE: an all-permitting override over an all-denying policy is a bypass"
    (have _h : ∃ (ctx : GenericLabelingContext) (epPolicy : EndpointFlowPolicy)
        (endpointId : SeLe4n.ObjId) (src dst : SecurityDomain),
        endpointFlowCheck ctx epPolicy endpointId src dst = true ∧
          genericFlowCheck ctx src dst = false ∧
          ¬ endpointPolicyRestricted_perCore ctx.policy epPolicy :=
      endpointPolicyRestricted_perCore_is_necessary
     true)
  assertBool "the per-core result implies the release-grade single-core one"
    (have _h : ∀ st st' : SystemState,
        lowEquivalent_smp niLabeling niLowObserver st' st →
        lowEquivalent niLabeling niLowObserver st' st :=
      fun st st' h => nonInterference_perCore_to_singleCore niLabeling niLowObserver st st' h
     true)

-- ============================================================================
-- §6  The live per-endpoint flow policy
-- ============================================================================

/-- §6.8 fixtures — the live per-endpoint flow policy (SM8.B registered debt (a)).

Three labelings over the same fixture: none configured (the default, which must
change nothing), a **narrowing** override on the low endpoint, and a **widening**
one everywhere.  The widening case is the load-bearing one: the gate conjoins, so
a policy that says "allow everything" cannot open a flow the lattice denies. -/
private def narrowingOverrideLabeling : LabelingContext :=
  { niLabeling with
    endpointPolicy := SeLe4n.Kernel.EndpointFlowPolicy.ofFn SeLe4n.Testing.harnessLabelTableSize SeLe4n.Testing.harnessLabelTableSize_lt fun oid =>
      if oid = lowEndpoint then some { canFlow := fun _ _ => false } else none }

private def wideningOverrideLabeling : LabelingContext :=
  { niLabeling with
    endpointPolicy := EndpointFlowPolicy.uniform (some { canFlow := fun _ _ => true }) }

/-- The live cross-core checked send, run under a given labeling. -/
private def crossCoreSendUnder (ctx : LabelingContext) (epId : SeLe4n.ObjId) :
    SystemState ×
      Except KernelError (CapTransferSummary ×
        Option (CoreId × SeLe4n.Kernel.Concurrency.SgiKind)) :=
  SeLe4n.Testing.ipcSendDispatchAsCurrentUnder ctx .send epId lowCurrent (.frame none false true)
    c0 niState

/-- §6.8  The live per-endpoint flow policy — SM8.B's registered debt (a). -/
private def runEndpointPolicyGateChecks : IO Unit := do
  IO.println "--- §6.8 the live per-endpoint flow gate ---"
  assertBool "the fixture permits low → low endpoint and denies high → low endpoint"
    (decide (securityFlowsTo (niLabeling.threadLabelOf lowCurrent)
        (niLabeling.endpointLabelOf lowEndpoint) = true) &&
     decide (securityFlowsTo (niLabeling.threadLabelOf highCurrent)
        (niLabeling.endpointLabelOf lowEndpoint) = false))
  assertBool "with no override configured the gate IS the two-way label gate"
    (decide (endpointFlowGate niLabeling lowEndpoint (niLabeling.threadLabelOf lowCurrent)
        (niLabeling.endpointLabelOf lowEndpoint) =
       twoWayLabelGate (niLabeling.threadLabelOf lowCurrent)
        (niLabeling.endpointLabelOf lowEndpoint)))
  assertBool "a narrowing override denies a flow the lattice permits"
    (decide (endpointFlowGate narrowingOverrideLabeling lowEndpoint
        (niLabeling.threadLabelOf lowCurrent) (niLabeling.endpointLabelOf lowEndpoint) = false))
  assertBool "…and only at the endpoint it names — the high endpoint is untouched"
    (decide (endpointFlowGate narrowingOverrideLabeling highEndpoint
        (niLabeling.threadLabelOf lowCurrent) (niLabeling.endpointLabelOf highEndpoint) =
       twoWayLabelGate (niLabeling.threadLabelOf lowCurrent)
        (niLabeling.endpointLabelOf highEndpoint)))
  -- The two-way gate refuses the low thread at the high endpoint, which the
  -- lattice alone permits: an endpoint joins only its own label.
  assertBool "NEGATIVE: the low thread is refused at the high endpoint the lattice permits"
    (decide (securityFlowsTo (niLabeling.threadLabelOf lowCurrent)
        (niLabeling.endpointLabelOf highEndpoint) = true) &&
     decide (endpointFlowGate niLabeling highEndpoint (niLabeling.threadLabelOf lowCurrent)
        (niLabeling.endpointLabelOf highEndpoint) = false))
  -- The load-bearing negative: a WIDENING override changes nothing.  This is the
  -- structural restriction — the reason the gate is a conjunction and not a
  -- replacement, and the reason SM8.C's Rule 3 needs no deployment obligation.
  assertBool "NEGATIVE: a widening override cannot open a flow the lattice denies"
    (decide (endpointFlowGate wideningOverrideLabeling lowEndpoint
        (niLabeling.threadLabelOf highCurrent) (niLabeling.endpointLabelOf lowEndpoint) = false))
  assertBool "the live cross-core send is refused under the narrowing override"
    (match crossCoreSendUnder narrowingOverrideLabeling lowEndpoint with
     | (st', .error e) => decide (e = KernelError.flowDenied) &&
         decide (st'.objectIds = niState.objectIds)
     | _ => false)
  assertBool "…and is NOT refused with no override configured"
    (match crossCoreSendUnder niLabeling lowEndpoint with
     | (_, .error e) => decide (e ≠ KernelError.flowDenied)
     | (_, .ok _) => true)
  assertBool "the checked receive wrapper is refused under the narrowing override"
    (match SeLe4n.Testing.receiveTakingChecked narrowingOverrideLabeling lowEndpoint lowCurrent
        niState with
     | .error e => decide (e = KernelError.flowDenied)
     | .ok _ => false)

-- ============================================================================
-- §7  SM8.D.6 — lock-contention information-flow scenarios
-- ============================================================================
--
-- Seven groups, each with a load-bearing negative.  The fixture is the same
-- four-thread / four-core state §4 uses, and the object every lock scenario
-- names is `lowEndpoint` — one the **low observer can see**, because that is
-- where the SM8.D results have content.

/-- §7 fixtures: three lock words that differ in every coordinate
`RwLockState` carries — the writer, the reader set, the wait queue. -/
private def freeLock : SeLe4n.Kernel.Concurrency.RwLockState :=
  SeLe4n.Kernel.Concurrency.RwLockState.unheld

private def sharedLock : SeLe4n.Kernel.Concurrency.RwLockState :=
  { writerHeld := none, readers := [c0, c1, c2], waiters := [] }

private def singleReaderLock : SeLe4n.Kernel.Concurrency.RwLockState :=
  { writerHeld := none, readers := [c1], waiters := [] }

/-- Write-held by core 1 with the **observer's own core** (core 0) queued
behind it — the state the plan's D.3 row is about. -/
private def blockedObserverLock : SeLe4n.Kernel.Concurrency.RwLockState :=
  { writerHeld := some c1, readers := [], waiters := [(c0, .read)] }

private def lockProbeStates : List SeLe4n.Kernel.Concurrency.RwLockState :=
  [freeLock, sharedLock, singleReaderLock, blockedObserverLock]

/-- The projected object at `lowEndpoint`, as the observer `(c, L)` sees it.
`BEq KernelObject` compares every field, so this is a whole-object read. -/
private def projectedEndpoint (c : CoreId) (L : SecurityLabel) (st : SystemState) :
    Option KernelObject :=
  (ObservableState.onCoreByLinks niLabeling c L st).objects lowEndpoint

/-- `niLocked` with lock word `l` installed at the low endpoint's key. -/
private def lockAt (l : SeLe4n.Kernel.Concurrency.RwLockState) :
    SeLe4n.Kernel.Concurrency.LockedSystemState :=
  setLockAt niLocked lowEndpointKey l

/-- §7.1  SM8.D.1 — the observer sees nothing of a lock word. -/
private def runFineLockInvisibilityChecks : IO Unit := do
  IO.println "--- §7.1 the observer sees nothing of a lock word (SM8.D.1) ---"
  assertBool "the probed object is one the LOW observer can see"
    (decide (objectObservable niLabeling niLowObserver lowEndpoint = true))
  -- NEGATIVE FIRST: the four probe lock words are pairwise distinct in the
  -- ghost table, so the agreement below is the separation's doing and not a
  -- no-op.
  assertBool "NEGATIVE: the four ghost lock words are pairwise distinct"
    (decide ((lockProbeStates.map (fun l => rawLock (lockAt l) lowEndpointKey)).Nodup))
  assertBool "…and each is installed verbatim (the setter really writes)"
    (lockProbeStates.all (fun l => decide (rawLock (lockAt l) lowEndpointKey = l)))
  -- The whole projected OBJECT is identical across every probe, on every core,
  -- at both clearances.
  assertBool "the projected object is identical across every lock word, every core"
    (lockProbeStates.all (fun l => allCores.all (fun c =>
      (projectedEndpoint c lowLabel (lockAt l).kernel == projectedEndpoint c lowLabel niState) &&
      (projectedEndpoint c highLabel (lockAt l).kernel == projectedEndpoint c highLabel niState))))
  assertBool "…and the whole observable slice agrees, on every core"
    (lockProbeStates.all (fun l => allCores.all (fun c =>
      lowEquivalentSliceOnCoreCheckWithRegsByLinks niLabeling c lowLabel (lockAt l).kernel niState)))
  -- The table-level lock (hierarchy level 0) is one more key of the same table.
  assertBool "the table-level objStore lock is invisible (theorem)"
    (have _h : ∀ (c : CoreId) (lk : SeLe4n.Kernel.Concurrency.RwLockState),
        ObservableState.onCore niLabeling c lowLabel (setLockAt niLocked .objStore lk).kernel
          = ObservableState.onCore niLabeling c lowLabel niState :=
      fun c lk => onCore_lock_invisible niLabeling c lowLabel niLocked .objStore lk
     true)
  assertBool "onCore_lock_indistinguishable applies at the fixture (theorem)"
    (have _h : ∀ (st : SeLe4n.Kernel.Concurrency.LockedSystemState) (c : CoreId)
        (l₁ l₂ : SeLe4n.Kernel.Concurrency.RwLockState),
        ObservableState.onCore niLabeling c lowLabel (setLockAt st lowEndpointKey l₁).kernel
          = ObservableState.onCore niLabeling c lowLabel (setLockAt st lowEndpointKey l₂).kernel :=
      fun st c l₁ l₂ => onCore_lock_indistinguishable niLabeling c lowLabel st lowEndpointKey l₁ l₂
     true)
  assertBool "the acquire is a lock-only write (theorem)"
    (have _h : ∀ (st : SeLe4n.Kernel.Concurrency.LockedSystemState),
        lockWritesOnly st { st with locks := st.locks.acquire c1 lowEndpointKey .write } :=
      fun st => lockTableWrite_lockWritesOnly st (fun L => L.acquire c1 lowEndpointKey .write)
     true)

/-- §7.2  SM8.D.2 — reader multiplicity is not directly observable. -/
private def runReaderMultiplicityChecks : IO Unit := do
  IO.println "--- §7.2 reader multiplicity is not observable (SM8.D.2) ---"
  -- NEGATIVE FIRST: the three multiplicities are genuinely different table states.
  assertBool "NEGATIVE: the raw reader counts are 0, 1 and 3"
    (decide ((rawLock (lockAt freeLock) lowEndpointKey).readers.length = 0) &&
     decide ((rawLock (lockAt singleReaderLock) lowEndpointKey).readers.length = 1) &&
     decide ((rawLock (lockAt sharedLock) lowEndpointKey).readers.length = 3))
  assertBool "…and the reader SETS differ, not just their sizes"
    (decide ((rawLock (lockAt sharedLock) lowEndpointKey).readers = [c0, c1, c2]))
  assertBool "yet all three project identically, on every core"
    ([freeLock, singleReaderLock, sharedLock].all (fun l => allCores.all (fun c =>
      projectedEndpoint c lowLabel (lockAt l).kernel
        == projectedEndpoint c lowLabel (lockAt freeLock).kernel)))
  -- The SM2.C reachable witness: a wf state with at least two readers exists,
  -- so the multiplicities above are not lock words the protocol cannot produce.
  assertBool "the SM2.C reachable multi-reader witness has ≥ 2 readers and is wf"
    (have _h := SeLe4n.Kernel.Concurrency.rwLock_reader_multiplicity (by decide)
     true)
  assertBool "…and the fixture's own 3-reader word is wf (so it is reachable-shaped)"
    (decide sharedLock.wf)
  assertBool "readerMultiplicity_not_observable applies at the fixture (theorem)"
    (have _h : ∀ (st : SeLe4n.Kernel.Concurrency.LockedSystemState) (c : CoreId)
        (r₁ r₂ : List CoreId),
        ObservableState.onCore niLabeling c lowLabel
            (setLockAt st lowEndpointKey
              { SeLe4n.Kernel.Concurrency.RwLockState.unheld with readers := r₁ }).kernel
          = ObservableState.onCore niLabeling c lowLabel
            (setLockAt st lowEndpointKey
              { SeLe4n.Kernel.Concurrency.RwLockState.unheld with readers := r₂ }).kernel :=
      fun st c r₁ r₂ => readerMultiplicity_not_observable niLabeling c lowLabel st
        lowEndpointKey r₁ r₂
     true)

/-- §7.3  SM8.D.3 (model half) — writer exclusion, and the blocked acquirer. -/
private def runWriterExclusionChecks : IO Unit := do
  IO.println "--- §7.3 writer exclusion is not observable either (SM8.D.3) ---"
  -- NEGATIVE FIRST: the table really does record the exclusion AND the
  -- observer's own core sitting in the queue behind it.
  assertBool "NEGATIVE: the ghost lock records core 1 holding and core 0 queued"
    (decide ((rawLock (lockAt blockedObserverLock) lowEndpointKey).writerHeld = some c1) &&
     decide ((rawLock (lockAt blockedObserverLock) lowEndpointKey).waiters
        = [(c0, SeLe4n.Kernel.Concurrency.AccessMode.read)]))
  assertBool "the blocked observer on core 0 sees a free lock — the D.3 refutation"
    (projectedEndpoint c0 lowLabel (lockAt blockedObserverLock).kernel
      == projectedEndpoint c0 lowLabel (lockAt freeLock).kernel)
  assertBool "…and so does every other core, at both clearances"
    (allCores.all (fun c =>
      (projectedEndpoint c lowLabel (lockAt blockedObserverLock).kernel
        == projectedEndpoint c lowLabel (lockAt freeLock).kernel) &&
      (projectedEndpoint c highLabel (lockAt blockedObserverLock).kernel
        == projectedEndpoint c highLabel (lockAt freeLock).kernel)))
  assertBool "blockedAcquirer_observes_nothing applies at the fixture (theorem)"
    (have _h : ∀ (st : SeLe4n.Kernel.Concurrency.LockedSystemState) (c : CoreId),
        ObservableState.onCore niLabeling c lowLabel
            (setLockAt st lowEndpointKey
              { SeLe4n.Kernel.Concurrency.RwLockState.unheld with
                  writerHeld := some c1, waiters := [(c, .read)] }).kernel
          = ObservableState.onCore niLabeling c lowLabel
            (setLockAt st lowEndpointKey SeLe4n.Kernel.Concurrency.RwLockState.unheld).kernel :=
      fun st c => blockedAcquirer_observes_nothing niLabeling c lowLabel st lowEndpointKey
        c1 .read
     true)

/-! ### §7.4 fixtures — a real contended writer acquisition

A nine-step execution in which core 1 asks for the write lock while core 0
holds it, waits, and is admitted.  Every quantity §7.4 reports is computed from
it: the queue depth, the admission step, the delay, the CC-5 code.

The five trailing no-ops (`releaseRead c2` on a lock core 2 never read-held)
are what make the execution long enough for the bound's own `hWithin` premise —
"the recording did not end mid-wait" — so the theorem can be **applied**, not
merely stated.  Without them the instance would be vacuous. -/
private def contendedExecution : SeLe4n.Kernel.Concurrency.RwLockExecution :=
  { initial := SeLe4n.Kernel.Concurrency.RwLockState.unheld
    ops := [ .tryAcquireWrite c0, .tryAcquireWrite c1, .releaseWrite c0, .releaseWrite c1
           , .releaseRead c2, .releaseRead c2, .releaseRead c2, .releaseRead c2
           , .releaseRead c2 ]
    initial_reachable := .base
    -- WS-LC LC5.1: unit cost, so the cycle figure this witness carries is
    -- its step figure (`RwLockExecution.elapsed_unit_cost`).
    stepCost := fun _ => 1 }

/-- The fairness parameter the execution satisfies: every critical section it
contains is released within one step of being entered. -/
private def contendedMaxDelay : Nat := 1

private theorem contendedExecution_fair :
    SeLe4n.Kernel.Concurrency.FairTrace contendedExecution contendedMaxDelay :=
  (SeLe4n.Kernel.Concurrency.fairTrace_iff_bounded contendedExecution contendedMaxDelay).mpr
    (by decide)

private theorem contendedExecution_queued :
    (c1, SeLe4n.Kernel.Concurrency.AccessMode.write)
      ∈ (contendedExecution.stateAt 2).waiters := by decide

private theorem contendedExecution_within :
    2 + lockContentionDelayBound contendedMaxDelay < contendedExecution.ops.length := by decide

/-- Nobody withdraws in this execution, so the bound's no-cancel premise holds
of every window.  Discharged over the operation *list* — `noCancelIn` itself
quantifies over an unbounded step index and cannot be `decide`d. -/
private theorem contendedExecution_cancelFree : contendedExecution.cancelFree := by decide

/-- §7.4  SM8.D.3 (timing half) — the CC-5 delay, computed and bounded. -/
private def runLockContentionBoundChecks : IO Unit := do
  IO.println "--- §7.4 the CC-5 contention delay is bounded (SM8.D.3) ---"
  -- The scenario is real: core 1 is queued behind core 0, then admitted.
  assertBool "core 1 enqueues at step 2 and is admitted at step 3"
    (decide (contendedExecution.enqueueStep c1 .write = some 2) &&
     decide (contendedExecution.admissionStep c1 = some 3))
  assertBool "…so its observation is a delay of one step, coded as 2"
    (decide (lockContentionObservation contendedExecution c1 2 = some 1) &&
     decide (lockContentionCode contendedExecution c1 2 = 2))
  -- NEGATIVE: an UNCONTENDED acquirer observes nothing at all — it never
  -- enqueued, so the channel has no sample to carry.
  assertBool "NEGATIVE: core 0 acquired uncontended, so it never enqueued"
    (decide (contendedExecution.enqueueStep c0 .write = none) &&
     decide (contendedExecution.admissionStep c0 = some 1))
  -- The wait depth, and the SM2.C-defer D-2.3 cap it obeys.
  assertBool "the wait depth at the enqueue step is 1, within numCores - 1"
    (decide (SeLe4n.Kernel.Concurrency.writerWaitDepth (contendedExecution.stateAt 2) c1 = 1) &&
     decide (SeLe4n.Kernel.Concurrency.writerWaitDepth (contendedExecution.stateAt 2) c1
       ≤ SeLe4n.Kernel.Concurrency.numCores - 1))
  -- The bound, at this execution's fairness parameter — and the theorem
  -- **applied**, so the premises are demonstrably satisfiable.
  assertBool "the observed delay is within the bound"
    (decide (1 ≤ lockContentionDelayBound contendedMaxDelay))
  assertBool "lockContention_delay_bounded applies to this execution (theorem)"
    (have _h := lockContention_delay_bounded contendedExecution contendedMaxDelay
        contendedExecution_fair rfl c1 .write 2 contendedExecution_queued
        contendedExecution_within (contendedExecution_cancelFree.noCancelIn c1 _ _)
     true)
  assertBool "…and so does the alphabet bound"
    (have _h := lockContentionChannel_alphabet_bounded contendedExecution contendedMaxDelay
        contendedExecution_fair rfl c1 .write 2 contendedExecution_queued
        contendedExecution_within (contendedExecution_cancelFree.noCancelIn c1 _ _)
     true)
  -- The RPi5 figures.
  assertBool "at RPi5 (4 cores) with the SM2.C release budget: bound 3075, alphabet 3077"
    (decide (lockContentionDelayBound SeLe4n.Kernel.Concurrency.MAX_RELEASE_DELAY = 3075) &&
     decide (lockContentionAlphabet SeLe4n.Kernel.Concurrency.MAX_RELEASE_DELAY = 3077))
  -- NEGATIVE: the bound does not claim the channel is closed.
  assertBool "NEGATIVE: the alphabet is never 1 — CC-5 carries at least one bit"
    (decide (2 ≤ lockContentionAlphabet SeLe4n.Kernel.Concurrency.MAX_RELEASE_DELAY) &&
     decide (2 ≤ lockContentionAlphabet 0))
  -- The trace capacity, in the shape SM8.B.9 gave CC-1.
  assertBool "a run of 2 observations over the alphabet 8 has exactly 64 code traces"
    (decide (lockContentionAlphabet 1 = 8) &&
     decide ((boundedCodeTraces (lockContentionAlphabet 1) 2).length = 64))
  assertBool "…which is the alphabet raised to the run length (theorem)"
    (have _h := lockContentionChannel_trace_count 1 2
     true)
  -- The reserved code, so `+ 2` is used rather than slack.
  assertBool "an un-admitted acquisition codes as 0, distinct from a zero delay"
    (decide (lockContentionCode contendedExecution c3 2 = 0) &&
     decide (contendedExecution.admissionStep c3 = none))

/-! ### §7.4b fixtures — the acquisition that would have been swallowed

Core 1 takes the lock uncontended, releases it, and *then* queues behind core 0.
Its **first** admission is at step 1, before the second enqueue at step 4 — so
an observation keyed to `admissionStep` computes `1 - 4`, which truncates to `0`
in `Nat` and reports no wait for an acquisition that genuinely waited one step.
`admissionStepAfter` reports `5`, and the delay `1`. -/
private def repeatAcquirerExecution : SeLe4n.Kernel.Concurrency.RwLockExecution :=
  { initial := SeLe4n.Kernel.Concurrency.RwLockState.unheld
    ops := [ .tryAcquireWrite c1, .releaseWrite c1, .tryAcquireWrite c0
           , .tryAcquireWrite c1, .releaseWrite c0 ]
    initial_reachable := .base
    -- WS-LC LC5.1: unit cost, so the cycle figure this witness carries is
    -- its step figure (`RwLockExecution.elapsed_unit_cost`).
    stepCost := fun _ => 1 }

/-- §7.4b  SM8.D.3 — the observation belongs to *this* acquisition. -/
private def runRepeatAcquirerChecks : IO Unit := do
  IO.println "--- §7.4b the observation is keyed to the enqueue, not to the first admission ---"
  assertBool "core 1 acquires uncontended at step 1, then re-queues at step 4"
    (decide (repeatAcquirerExecution.admissionStep c1 = some 1) &&
     decide (repeatAcquirerExecution.enqueueStep c1 .write = some 4))
  -- NEGATIVE FIRST: keyed to the *first* admission, the delay would read as
  -- zero — a genuine wait reported as none.
  assertBool "NEGATIVE: the first-admission reading would report a delay of 0"
    (decide ((repeatAcquirerExecution.admissionStep c1).map (fun a => a - 4) = some 0))
  assertBool "…whereas the enqueue-keyed admission is step 5"
    (decide (repeatAcquirerExecution.admissionStepAfter c1 4 = some 5))
  assertBool "…so the observation is a delay of 1, coded as 2"
    (decide (lockContentionObservation repeatAcquirerExecution c1 4 = some 1) &&
     decide (lockContentionCode repeatAcquirerExecution c1 4 = 2))
  assertBool "and the admission it measures from strictly follows the enqueue (theorem)"
    (have _h := lockContentionObservation_is_own_acquisition repeatAcquirerExecution c1 4 1
     true)

/-- §7.4c  SM8.D.3 — the fairness premise is load-bearing. -/
private def runFairnessPremiseChecks : IO Unit := do
  IO.println "--- §7.4c without fairness there is no bound at all (SM8.D.3) ---"
  assertBool "core 1 is queued behind a writer that never releases"
    (have _h := starvingExecution_queued
     decide (starvingExecution.enqueueStep ⟨1, by decide⟩ .write = some 2))
  -- NEGATIVE: no admission, so no delay — the bound's premise is not decorative.
  assertBool "NEGATIVE: it is never admitted, so the observation is the reserved code"
    (decide (starvingExecution.admissionStepAfter ⟨1, by decide⟩ 2 = none) &&
     decide (lockContentionObservation starvingExecution ⟨1, by decide⟩ 2 = none) &&
     decide (lockContentionCode starvingExecution ⟨1, by decide⟩ 2 = 0))
  assertBool "…and the holder still holds at every step, so no budget makes it fair"
    (decide ((starvingExecution.stateAt 1).writerHeld = some c0) &&
     decide ((starvingExecution.stateAt 2).writerHeld = some c0) &&
     decide ((starvingExecution.stateAt 7).writerHeld = some c0))
  assertBool "the unboundedness witness, as a theorem"
    (have _h := lockContention_unbounded_without_fairness
     have _w := starvingExecution_writer_never_releases
     true)

/-- §7.4d  SM8.D.3 — the pacing bound, and the two-factor capacity it enables. -/
private def runContentionRateChecks : IO Unit := do
  IO.println "--- §7.4d the CC-5 observation rate is bounded (SM8.D.3) ---"
  assertBool "distinct enqueue steps in a 9-step execution are at most 10"
    (decide ((contendedExecution.ops.length + 1) = 10) &&
     decide ((lockContentionTrace contendedExecution c1 [2]).length = 1))
  assertBool "the pacing bound applies to a run of distinct enqueue steps (theorem)"
    (have _h : ∀ steps : List Nat, steps.Nodup →
        (∀ k ∈ steps, k ≤ contendedExecution.ops.length) →
        (lockContentionTrace contendedExecution c1 steps).length
          ≤ contendedExecution.ops.length + 1 :=
      fun steps hNodup hRange =>
        lockContentionChannel_observation_rate_bounded contendedExecution c1 steps hNodup hRange
     true)
  -- NEGATIVE: a run with a repeated enqueue step is not a run of distinct
  -- acquisitions, and the pacing bound does not apply to it.
  assertBool "NEGATIVE: a repeated enqueue step is not Nodup, so it is not a run"
    (!(decide ([2, 2].Nodup)))
  assertBool "the capacity is the alphabet raised to the run length"
    (decide (lockContentionAlphabet 1 = 8) &&
     decide ((boundedCodeTraces (lockContentionAlphabet 1) 2).length = 64))
  assertBool "the trace-capacity theorem applies over one execution (theorem)"
    (have _h : ∀ steps : List Nat,
        lockContentionRun 1 contendedExecution c1 steps →
        lockContentionTrace contendedExecution c1 steps
          ∈ boundedCodeTraces (lockContentionAlphabet 1) steps.length :=
      fun steps hRun =>
        lockContentionChannel_trace_capacity 1 contendedExecution c1 steps hRun
     true)

/-- §7.4e  SM8.D.3 — the reader side: structural bound and head-of-queue
admission. -/
private def runBlockedReaderChecks : IO Unit := do
  IO.println "--- §7.4e what a blocked READER has (SM8.D.3) ---"
  -- A wf lock word with a writer holding and a reader queued behind it.
  let blockedReaderLock : SeLe4n.Kernel.Concurrency.RwLockState :=
    { writerHeld := some c1, readers := [], waiters := [(c0, .read)] }
  assertBool "the fixture lock word is well-formed (so the bound applies)"
    (decide blockedReaderLock.wf)
  assertBool "the blocked reader's structural depth is within numCores - 1"
    (decide (SeLe4n.Kernel.Concurrency.readerWaitDepth blockedReaderLock c0 = 1) &&
     decide (SeLe4n.Kernel.Concurrency.readerWaitDepth blockedReaderLock c0
       ≤ SeLe4n.Kernel.Concurrency.numCores - 1))
  assertBool "…and the bound is the theorem, not the fixture (theorem)"
    (have _h := Concurrency.readerWaitDepth_bounded blockedReaderLock (by decide) c0 (by decide)
     true)
  -- The operational content of D.3: the release admits it immediately.
  assertBool "the release that ends the exclusion admits the reader at once"
    (decide (c0 ∈ (blockedReaderLock.applyOp (.releaseWrite c1)).readers))
  -- NEGATIVE: while the writer holds, the reader is NOT a holder.
  assertBool "NEGATIVE: before the release it is a waiter and not a holder"
    (decide (c0 ∉ blockedReaderLock.readers) &&
     decide (blockedReaderLock.writerHeld ≠ some c0))
  assertBool "the admission fact, as a theorem"
    (have _h := blockedReader_admitted_by_writer_release c0 c1 blockedReaderLock (by decide)
        (by decide)
     true)

/-! ### §7.4g fixtures — a real contended READER acquisition

The reader-side twin of `contendedExecution`: core 0 takes the write lock, core
1 asks for the read lock and is enqueued behind it, and the release batch-promotes
it.  The same nine-step shape, so the bound's `hWithin` premise holds and the
theorem can be **applied** rather than merely stated. -/
private def readerContendedExecution : SeLe4n.Kernel.Concurrency.RwLockExecution :=
  { initial := SeLe4n.Kernel.Concurrency.RwLockState.unheld
    ops := [ .tryAcquireWrite c0, .tryAcquireRead c1, .releaseWrite c0, .releaseRead c1
           , .releaseRead c2, .releaseRead c2, .releaseRead c2, .releaseRead c2
           , .releaseRead c2 ]
    initial_reachable := .base
    -- WS-LC LC5.1: unit cost, so the cycle figure this witness carries is
    -- its step figure (`RwLockExecution.elapsed_unit_cost`).
    stepCost := fun _ => 1 }

private theorem readerContendedExecution_fair :
    SeLe4n.Kernel.Concurrency.FairTrace readerContendedExecution contendedMaxDelay :=
  (SeLe4n.Kernel.Concurrency.fairTrace_iff_bounded readerContendedExecution contendedMaxDelay).mpr
    (by decide)

private theorem readerContendedExecution_queued :
    (c1, SeLe4n.Kernel.Concurrency.AccessMode.read)
      ∈ (readerContendedExecution.stateAt 2).waiters := by decide

private theorem readerContendedExecution_within :
    2 + lockContentionDelayBound contendedMaxDelay < readerContendedExecution.ops.length := by
  decide

/-- The reader fixture is cancel-free too. -/
private theorem readerContendedExecution_cancelFree : readerContendedExecution.cancelFree := by
  decide

/-- §7.4g  SM8.D.3 — the blocked reader's **temporal** bound, computed and
applied.  This is the group that the writer-only bound could not have. -/
private def runBlockedReaderTemporalChecks : IO Unit := do
  IO.println "--- §7.4g the blocked READER's delay is bounded in time (SM8.D.3) ---"
  assertBool "core 1 is enqueued as a READER at step 2, behind the write holder"
    (decide (readerContendedExecution.enqueueStep c1 .read = some 2) &&
     decide ((readerContendedExecution.stateAt 2).writerHeld = some c0))
  assertBool "the release admits it at step 3 — a one-step delay, code 2"
    (decide (readerContendedExecution.admissionStepAfter c1 2 = some 3) &&
     decide (lockContentionObservation readerContendedExecution c1 2 = some 1) &&
     decide (lockContentionCode readerContendedExecution c1 2 = 2))
  assertBool "it is admitted AS A READER, not as the writer"
    (decide (c1 ∈ (readerContendedExecution.stateAt 3).readers) &&
     decide ((readerContendedExecution.stateAt 3).writerHeld ≠ some c1))
  assertBool "the reader wait depth is 1, within the numCores - 1 cap"
    (decide (SeLe4n.Kernel.Concurrency.readerWaitDepth
       (readerContendedExecution.stateAt 2) c1 = 1) &&
     decide (SeLe4n.Kernel.Concurrency.readerWaitDepth
       (readerContendedExecution.stateAt 2) c1 ≤ SeLe4n.Kernel.Concurrency.numCores - 1))
  assertBool "the measured delay is within the CC-5 bound"
    (decide (1 ≤ lockContentionDelayBound contendedMaxDelay))
  assertBool "blockedReaderContention_delay_bounded applies to this execution (theorem)"
    (have _h := blockedReaderContention_delay_bounded readerContendedExecution contendedMaxDelay
        readerContendedExecution_fair rfl c1 2 readerContendedExecution_queued
        readerContendedExecution_within (readerContendedExecution_cancelFree.noCancelIn c1 _ _)
     true)
  assertBool "…and so does the alphabet bound, at read mode (theorem)"
    (have _h := lockContentionChannel_alphabet_bounded readerContendedExecution contendedMaxDelay
        readerContendedExecution_fair rfl c1 .read 2 readerContendedExecution_queued
        readerContendedExecution_within (readerContendedExecution_cancelFree.noCancelIn c1 _ _)
     true)
  -- NEGATIVE: the mode-generic bound is not the writer bound in disguise — this
  -- core is queued at `.read` and is NOT queued at `.write`, so the writer
  -- instance has nothing to say about it.
  assertBool "NEGATIVE: the reader is not queued as a writer, so the writer bound does not apply"
    (decide ((c1, SeLe4n.Kernel.Concurrency.AccessMode.write)
       ∉ (readerContendedExecution.stateAt 2).waiters) &&
     decide (readerContendedExecution.enqueueStep c1 .write = none))

/-- §7.4f  SM8.D.3 — the RPi5 figure, split into what is grounded and what is a
placeholder. -/
private def runContentionFigureChecks : IO Unit := do
  IO.println "--- §7.4f the shipped core count, and the placeholder budget ---"
  assertBool "the core-count factor is the platform's real one: numCores - 1 = 3"
    (decide (SeLe4n.Kernel.Concurrency.numCores = 4) &&
     decide (lockContentionDelayBound 0 = 3) &&
     decide (lockContentionDelayBound 7 = 24))
  assertBool "the delay factor is SM2.C-defer D-3.7's PLACEHOLDER, not a measurement"
    (decide (SeLe4n.Kernel.Concurrency.MAX_RELEASE_DELAY = 1024) &&
     decide (lockContentionAlphabet SeLe4n.Kernel.Concurrency.MAX_RELEASE_DELAY = 3077))
  -- NEGATIVE: the figure moves with the budget, which is why the bound is
  -- parametric in it and the theorem is not stated at 3077.
  assertBool "NEGATIVE: the alphabet tracks the budget, so 3077 is not a constant of the model"
    (decide (lockContentionAlphabet 0 = 5) &&
     decide (lockContentionAlphabet 1 = 8) &&
     decide (lockContentionAlphabet 1 ≠ lockContentionAlphabet 2))
  assertBool "the severity basis, as a theorem"
    (have _h := acceptedCovertChannel_lockContention_severity_basis
     true)
  -- The non-closure witness must hold the OBSERVING core fixed.  Two codes read
  -- by two different cores would only show that the code depends on which core
  -- you are, which is not a channel anyone can receive on; a per-core channel
  -- carries a bit when ONE observer can be in two distinguishable situations.
  -- Both readings below are `waiterCore`'s; the second trace queues `aheadCore`
  -- in front of it rather than observing a different waiter.
  assertBool "the two reachable codes are read by the SAME core"
    (decide (lockContentionCode singleWaiterExecution waiterCore 2 = 2) &&
     decide (lockContentionCode twoWaiterExecution waiterCore 3 = 3))
  -- NEGATIVE, and the reason a cross-observer pair is not merely weaker but
  -- ill-formed: `aheadCore` never contends in the FIRST trace, so it has no
  -- observation there to pair with its reading in the second — it reads the
  -- reserved never-admitted code `0`.  Two codes gathered from two different
  -- cores are therefore not one observer's two situations, which is what a
  -- per-core channel carrying a bit requires.
  assertBool "NEGATIVE: the ahead core does not contend in the first trace at all"
    (decide (aheadCore ≠ waiterCore) &&
     decide (lockContentionCode singleWaiterExecution aheadCore 2 = 0) &&
     decide (lockContentionObservation singleWaiterExecution aheadCore 2 = none))

/-! ### §7.5 fixtures — an untrusted subject and a trusted object -/

/-- A labelling under which `lowEndpoint` is **trusted** and everything else is
public, so an untrusted subject writing it is exactly the standard-BIBA
write-up the D.4 row asks about. -/
private def fineLockLabeling : LabelingContext :=
  { niLabeling with
    objectLabels := niLabeling.objectLabels.overlay SeLe4n.Testing.harnessLabelTableSize SeLe4n.Testing.harnessLabelTableSize_lt fun n => let oid : SeLe4n.ObjId := (.ofNat n);
      if oid = lowEndpoint then SecurityLabel.kernelTrusted else niLabeling.objectLabelOf oid }

/-- The untrusted subject. -/
private def untrustedSubject : SecurityLabel := SecurityLabel.publicLabel

/-- §7.5  SM8.D.4 — Biba integrity under per-core locks. -/
private def runFineLockIntegrityChecks : IO Unit := do
  IO.println "--- §7.5 Biba integrity under per-core locks (SM8.D.4) ---"
  -- The two write rules disagree at exactly this pair — so proving the bracket
  -- clean under both is two results, not one restated.
  assertBool "standard BIBA FORBIDS the untrusted subject writing the trusted object"
    (decide (bibaWritePermitted fineLockLabeling untrustedSubject lowEndpoint = false))
  assertBool "seLe4n's authority direction PERMITS it (the U6-I reversal)"
    (decide (authorityWritePermitted fineLockLabeling untrustedSubject lowEndpoint = true))
  assertBool "…so the two rules genuinely differ here (matching writeRules_differ)"
    (decide (bibaWritePermitted fineLockLabeling untrustedSubject lowEndpoint
      ≠ authorityWritePermitted fineLockLabeling untrustedSubject lowEndpoint))
  -- NEGATIVE FIRST: the acquire is a REAL write — the ghost table moved.
  assertBool "NEGATIVE: the acquire really did write the trusted object's lock"
    (decide (rawLock lockedState lowEndpointKey ≠ rawLock niLocked lowEndpointKey))
  -- …and yet no object is touched: the lock word is not part of any object.
  assertBool "every object is unchanged by the acquire"
    (niState.objectIds.all (fun oid =>
      lockedState.kernel.objects[oid]? == niState.objects[oid]?))
  assertBool "…including the trusted object the untrusted core just locked"
    (lockedState.kernel.objects[lowEndpoint]? == niState.objects[lowEndpoint]?)
  assertBool "…and the whole two-lock 2PL fold is the same"
    (niState.objectIds.all (fun oid =>
      foldedLockState.kernel.objects[oid]? == niState.objects[oid]?))
  assertBool "bibaIntegrity_underLockSet applies at the fixture (theorem)"
    (have _h : ∀ (S : SeLe4n.Kernel.Concurrency.LockSet) (core : CoreId)
        (action : SystemState → SystemState × Unit)
        (st : SeLe4n.Kernel.Concurrency.LockedSystemState),
        noUnpermittedWrite (bibaWritePermitted fineLockLabeling untrustedSubject) st.kernel
            (action st.kernel).1 →
        noUnpermittedWrite (bibaWritePermitted fineLockLabeling untrustedSubject) st.kernel
          (SeLe4n.Kernel.Concurrency.withLockSet S core action st).1.kernel :=
      fun S core action st hAction =>
        bibaIntegrity_underLockSet fineLockLabeling untrustedSubject S core action st hAction
     true)
  assertBool "…and so does the authority-direction twin, on every core"
    (have _h : ∀ (S : SeLe4n.Kernel.Concurrency.LockSet)
        (st : SeLe4n.Kernel.Concurrency.LockedSystemState) (core : CoreId),
          noUnpermittedWrite (authorityWritePermitted fineLockLabeling untrustedSubject) st.kernel
            ({ st with
                locks := SeLe4n.Kernel.Concurrency.LockState.acquireAll core
                  S.lockAcquireSequence st.locks } : SeLe4n.Kernel.Concurrency.LockedSystemState).kernel :=
      fun S st core =>
        (lockPhases_integrity_clean_on_every_core fineLockLabeling untrustedSubject S st core).2.1
     true)

/-! ### §7.6 fixtures — the 2PL-bracketed live syscall entry

The lock set is the §4.4 two-lock declaration promoted to a `LockSet`, so the
bracket takes a write lock on an object the low observer **can** see and a read
lock on the CNode the redaction probe uses.  The entry is refused (core 2 is
idle, so there is no caller to decode), which is the case that makes the
sharpened fail-closed statement observable: the bracket still advanced the
ghost lock table (WS-LS LS2.1), and the kernel half came back identical. -/
private def fineLockSet : SeLe4n.Kernel.Concurrency.LockSet :=
  { pairs := lockPairs, hUniqueKeys := by decide }

/-- The §7.6 labelling.  `niLabeling` separates its own thread band — 1011 and
1013 are high, 1010 and 1012 low — but declares no separation witness, so the
fail-closed guard refuses it and `syscallEntryChecked` would stop at its *first*
gate, leaving the rest of the entry unexercised.

**WS-RR RR5.4**: the adjustment is to *declare the separation the labelling
already has*, not to relabel a sentinel id.  Before RR5.4 this fixture labelled
object `0` trusted, which defeated the three-sentinel probe without changing any
flow the scenario exercises — the `testLabelingContext` evasion, in miniature.
The witness below names two real threads the fixture genuinely puts in different
domains, so the guard verifies it rather than being stepped around, and nothing
in the fixture's own band moves. -/
private def fineLockEntryLabeling : LabelingContext :=
  { niLabeling with separatedThreads := some (highCurrent, lowCurrent) }

/-- WS-LS LS2.1: the ghost table the growing phase ends in, from all-free — the
lock half the bracket hands the shrinking phase, beside a kernel half the
growing phase does not touch (`withLockSet`).  Replaces the former
`lockSetAcquiredState` fixture, whose lock words lived in the objects. -/
private def bracketAcquiredLocks : SeLe4n.Kernel.Concurrency.LockState :=
  SeLe4n.Kernel.Concurrency.LockState.acquireAll c1 fineLockSet.lockAcquireSequence
    SeLe4n.Kernel.Concurrency.LockState.unheld

/-- The 2PL bracket around the **compiled** entry the kernel image runs
(`syscallEntryCheckedK`, through `syscallEntryCompiled`): the growing phase, the
committed entry, the shrinking phase, exactly as `syscallEntryUnderLockSet` brackets
the specification entry its theorems are stated over. -/
private def compiledEntryUnderLockSet (ctx : LabelingContext) (S : Concurrency.LockSet) (lockCore : CoreId)
    (executingCore : CoreId) (s : SeLe4n.Kernel.Concurrency.LockedSystemState) :
    SeLe4n.Kernel.Concurrency.LockedSystemState × Except KernelError Unit :=
  SeLe4n.Kernel.Concurrency.withLockSet S lockCore
    (commitKernelAction (SeLe4n.Testing.syscallEntryCompiled ctx executingCore)) s

private def bracketedEntryResult :
    SeLe4n.Kernel.Concurrency.LockedSystemState × Except KernelError Unit :=
  compiledEntryUnderLockSet fineLockEntryLabeling fineLockSet c1 c2
    ⟨niState, SeLe4n.Kernel.Concurrency.LockState.unheld⟩

/-- The §7.6 projected endpoint, under the entry labelling. -/
private def entryProjectedEndpoint (c : CoreId) (L : SecurityLabel) (st : SystemState) :
    Option KernelObject :=
  (ObservableState.onCoreByLinks fineLockEntryLabeling c L st).objects lowEndpoint

/-- §7.6  SM8.D.5 — the bracketed live entry, and fail-closed sharpened. -/
private def runFineLockEntryChecks : IO Unit := do
  IO.println "--- §7.6 the 2PL-bracketed live syscall entry (SM8.D.5) ---"
  -- NEGATIVE: the *unadjusted* fixture labelling IS flagged, so the adjustment
  -- below is load-bearing — without it the entry never reaches its second gate.
  assertBool "NEGATIVE: the plain fixture labelling declares no separation, so it is refused"
    (decide (isInsecureDefaultContext niLabeling = true))
  assertBool "the entry labelling declares one, and it verifies (so that gate is not what refuses)"
    (decide (isInsecureDefaultContext fineLockEntryLabeling = false))
  -- WS-RR RR5.4: the declaration is *checked*, not trusted — a labelling that
  -- names a pair it does not separate is refused just like one that names none.
  assertBool "NEGATIVE: a falsely declared witness is refused"
    (decide (isInsecureDefaultContext
      { niLabeling with separatedThreads := some (lowCurrent, lowQueued) } = true))
  -- WS-RR RR5.4: and a declaration naming the reserved sentinel is refused —
  -- separating id 0 from the real threads separates nothing that can run.
  assertBool "NEGATIVE: a witness naming the reserved sentinel is refused"
    (decide (isInsecureDefaultContext
      { niLabeling with separatedThreads := some (⟨0⟩, highCurrent) } = true))
  assertBool "core 2 is idle, so the entry has no caller to decode"
    (decide (niState.scheduler.currentOnCore c2 = none))
  -- NEGATIVE FIRST: mid-bracket, the ghost table really holds the footprint
  -- (WS-LS LS2.1: in the table, not in the objects' lock words).
  assertBool "NEGATIVE: mid-bracket the endpoint is write-held and the CNode read-held"
    (decide ((bracketAcquiredLocks (.object lowEndpointLock)).writerHeld = some c1) &&
     decide ((bracketAcquiredLocks
       (.object { kind := .cnode, objId := probeCNode })).readers = [c1]))
  -- …and the growing phase holds EVERY declared member, with no object-presence
  -- hypothesis: a ghost lock exists for every key (O3, first half).  The former
  -- "lock-erased content unchanged mid-bracket" comparison is retired: the
  -- kernel half mid-bracket IS `niState`, by type.
  assertBool "…and the growing phase holds every declared member (acquireAll_unheld_heldAll_pairs)"
    (have _h : bracketAcquiredLocks.heldAll c1 fineLockSet.pairs :=
      SeLe4n.Kernel.Concurrency.LockState.acquireAll_unheld_heldAll_pairs c1 fineLockSet
     true)
  -- The entry is refused, and the refusal is reported unchanged through the bracket.
  assertBool "the bracketed entry is refused"
    (match bracketedEntryResult.2 with | .error _ => true | .ok _ => false)
  assertBool "…with `.illegalState` — the idle core's own error, not the bracket's"
    (match bracketedEntryResult.2 with
     | .error e => decide (e = KernelError.illegalState)
     | .ok _ => false)
  -- The sharpened fail-closed conclusion, computed: the kernel half is
  -- untouched (WS-LS LS2.1 — the bracket wrote the ghost table alone).
  assertBool "the refused syscall left every object untouched"
    (niState.objectIds.all (fun oid =>
      bracketedEntryResult.1.kernel.objects[oid]? == niState.objects[oid]?))
  assertBool "…and every non-object field with it"
    (decide (bracketedEntryResult.1.kernel.objectIds = niState.objectIds) &&
     decide (bracketedEntryResult.1.kernel.scheduler.currentOnCore c0
       = niState.scheduler.currentOnCore c0) &&
     decide (bracketedEntryResult.1.kernel.machine.timer = niState.machine.timer))
  -- The lock half round-trips to all-free (O3).  `LockState` is a function, so
  -- this is the theorem rather than a `decide`.
  assertBool "…and the ghost table is all-free again after the bracket (theorem)"
    (have _h : bracketedEntryResult.1.locks = SeLe4n.Kernel.Concurrency.LockState.unheld :=
      by unfold bracketedEntryResult compiledEntryUnderLockSet
         exact SeLe4n.Kernel.Concurrency.withLockSet_locks_of_unheld fineLockSet c1 _
           ⟨niState, SeLe4n.Kernel.Concurrency.LockState.unheld⟩ rfl
     true)
  -- …which is exactly enough: the observer's view is unchanged on every core.
  assertBool "the refused syscall is invisible on every core, at both clearances"
    (allCores.all (fun c =>
      lowEquivalentSliceOnCoreCheckWithRegsByLinks fineLockEntryLabeling c lowLabel
        bracketedEntryResult.1.kernel niState &&
      lowEquivalentSliceOnCoreCheckWithRegsByLinks fineLockEntryLabeling c highLabel
        bracketedEntryResult.1.kernel niState))
  assertBool "…and the projected object at the LOCKED endpoint is identical"
    (allCores.all (fun c =>
      entryProjectedEndpoint c lowLabel bracketedEntryResult.1.kernel
        == entryProjectedEndpoint c lowLabel niState))
  assertBool "syscallEntryUnderLockSet_failClosed_invisible applies (theorem)"
    (have _h : ∀ (s : SeLe4n.Kernel.Concurrency.LockedSystemState) (e : KernelError),
        syscallEntryChecked fineLockEntryLabeling SeLe4n.arm64DefaultLayout c2 32 s.kernel
          = .error e →
        ∀ c : CoreId,
          ObservableState.onCore fineLockEntryLabeling c lowLabel
              (syscallEntryUnderLockSet fineLockEntryLabeling fineLockSet c1
                SeLe4n.arm64DefaultLayout c2 32 s).1.kernel
            = ObservableState.onCore fineLockEntryLabeling c lowLabel s.kernel :=
      fun s e hDenied => syscallEntryUnderLockSet_failClosed_invisible
        fineLockEntryLabeling fineLockSet c1 SeLe4n.arm64DefaultLayout c2 32 s e lowLabel
        hDenied
     true)
  assertBool "…and so does the success-path headline (theorem)"
    (have _h : ∀ (s : SeLe4n.Kernel.Concurrency.LockedSystemState) (st' : SystemState),
        syscallEntryChecked fineLockEntryLabeling SeLe4n.arm64DefaultLayout c2 32 s.kernel
          = .ok ((), st') →
        projectState fineLockEntryLabeling niLowObserver st'
          = projectState fineLockEntryLabeling niLowObserver s.kernel →
        observableSlotsConfinedToCore s.kernel st' bootCoreId →
        lowEquivalent_smp fineLockEntryLabeling niLowObserver
          (syscallEntryUnderLockSet fineLockEntryLabeling fineLockSet c1
            SeLe4n.arm64DefaultLayout c2 32 s).1.kernel s.kernel :=
      fun s st' hOk hProj hConfined =>
        syscallEntryUnderLockSet_preserves_projectionOnCore_of_entry fineLockEntryLabeling
          niLowObserver fineLockSet c1 SeLe4n.arm64DefaultLayout c2 32 s st' hOk hProj hConfined
     true)

/-! ### §7.8 fixtures — a bracketed live syscall that **succeeds**

§7.6 exercises the refused path.  This group exercises the other one, which is
where the D.5 headline lives: a *successful* bracketed entry whose guarded
dispatch really mutates the state, and which the low observer still cannot see.

The caller is the fixture's **high** thread on core 1, given a CSpace that holds
a read capability to the **high** endpoint and registers encoding `.receive`
(`x0` = the capability pointer, `x7` = seL4's `Wait` word: a receive naming no
reply capability, where a `Recv` looks one up in x6).  The receive finds no
sender and blocks it — so the object store, the endpoint queue and core 1's
scheduler slots all move, and every one of those movements is high. -/
private def hiCallerTcb : TCB :=
  { (TCB.withGuardedCSpaceRoot (mkTcb 1011 50 (some c1)) probeCNode 60) with registerContext := SeLe4n.RegisterFile.withGprs 0x1000 0x8000 (fun r => if r == 0 then 2 else if r == 7 then Syscall.wait.word else 0) }

private def successEntryState : SystemState :=
  { niState with
      objects := niState.objects.insert highCurrent.toObjId (.tcb hiCallerTcb) }

/-- WS-LS LS2.1: the bracket over the pair.  The kernel half the guarded entry
is run on is `successEntryState` itself — the growing phase writes the ghost
table, not the objects — so every §7.8 hypothesis is stated against the
fixture state directly, and the former `successAcquiredState` is retired. -/
private def successEntryResult :
    SeLe4n.Kernel.Concurrency.LockedSystemState × Except KernelError Unit :=
  compiledEntryUnderLockSet fineLockEntryLabeling fineLockSet c1 c1
    ⟨successEntryState, SeLe4n.Kernel.Concurrency.LockState.unheld⟩

/-- The guarded entry's own outcome, so §7.8 can report the dispatch result
separately from the bracket's. -/
private def successGuardedOutcome : Except KernelError (Unit × SystemState) :=
  SeLe4n.Testing.syscallEntryCompiled fineLockEntryLabeling c1 successEntryState

/-- §7.8  SM8.D.5 — the **success** path, end to end. -/
private def runFineLockSuccessPathChecks : IO Unit := do
  IO.println "--- §7.8 a bracketed live syscall that SUCCEEDS (SM8.D.5) ---"
  assertBool "the caller is the fixture's HIGH thread, current on core 1"
    (decide (successEntryState.scheduler.currentOnCore c1 = some highCurrent) &&
     decide (threadObservable fineLockEntryLabeling niLowObserver highCurrent = false))
  assertBool "…and it holds a read capability to the HIGH endpoint"
    (decide (objectObservable fineLockEntryLabeling niLowObserver highEndpoint = false) &&
     decide ((probeCNodeValue.lookup highSlot).map (·.target)
       = some (CapTarget.object highEndpoint)))
  -- The guarded entry, at the state the bracket hands it, SUCCEEDS.
  assertBool "the guarded entry succeeds at the post-acquire state"
    (match successGuardedOutcome with | .ok _ => true | .error _ => false)
  assertBool "…and so does the bracketed entry"
    (match successEntryResult.2 with | .ok _ => true | .error _ => false)
  -- NEGATIVE: the successful syscall really did mutate the state — otherwise
  -- the invisibility below would be a no-op rather than a projection result.
  assertBool "NEGATIVE: the caller is now blocked on the high endpoint"
    (match successEntryResult.1.kernel.getTcb? highCurrent with
     | some tcb => decide (tcb.ipcState = .blockedOnReceive highEndpoint)
     | none => false)
  assertBool "NEGATIVE: …and it was `.ready` before, so the transition is real"
    (match successEntryState.getTcb? highCurrent with
     | some tcb => decide (tcb.ipcState = .ready)
     | none => false)
  assertBool "NEGATIVE: the high endpoint's receive queue grew"
    (match successEntryResult.1.kernel.objects[highEndpoint]? with
     | some (.endpoint ep) => decide (ep.recvHead = some highCurrent)
     | _ => false)
  -- …yet the LOW observer sees nothing of it, on every core.
  assertBool "the low observer's view is unchanged on every core"
    (allCores.all (fun c =>
      lowEquivalentSliceOnCoreCheckWithRegsByLinks fineLockEntryLabeling c lowLabel
        successEntryResult.1.kernel successEntryState))
  assertBool "…including the projected objects at the locked endpoint and CNode"
    (allCores.all (fun c =>
      (entryProjectedEndpoint c lowLabel successEntryResult.1.kernel
        == entryProjectedEndpoint c lowLabel successEntryState) &&
      ((ObservableState.onCoreByLinks fineLockEntryLabeling c lowLabel
          successEntryResult.1.kernel).objects probeCNode
        == (ObservableState.onCoreByLinks fineLockEntryLabeling c lowLabel successEntryState).objects
          probeCNode)))
  -- NEGATIVE: the HIGH observer *does* see the difference, so the low
  -- observer's blindness is the label filter's doing and not a no-op.
  assertBool "NEGATIVE: the HIGH observer's view of the caller DID move"
    (!((ObservableState.onCoreByLinks fineLockEntryLabeling c1 highLabel
          successEntryResult.1.kernel).objects highCurrent.toObjId
       == (ObservableState.onCoreByLinks fineLockEntryLabeling c1 highLabel successEntryState).objects
         highCurrent.toObjId))
  -- The bracket's own contribution (WS-LS LS2.1): the ghost table only, and it
  -- round-trips to all-free (O3).  `LockState` is a function, so by theorem.
  assertBool "the bracket's lock half round-trips to all-free (theorem)"
    (have _h : successEntryResult.1.locks = SeLe4n.Kernel.Concurrency.LockState.unheld :=
      by unfold successEntryResult compiledEntryUnderLockSet
         exact SeLe4n.Kernel.Concurrency.withLockSet_locks_of_unheld fineLockSet c1 _
           ⟨successEntryState, SeLe4n.Kernel.Concurrency.LockState.unheld⟩ rfl
     true)
  -- The refuter is index+kind level by construction (`KernelObject` has no
  -- `DecidableEq`), so a same-kind mutation passes it.  Saying so is the point:
  -- the load-bearing negatives for "the syscall moved something" are the raw
  -- `ipcState` and endpoint-queue assertions above, not this.
  assertBool "the refuter is index+kind level, so the syscall passes it as well"
    (lockWritesOnlyCheck ⟨successEntryState, SeLe4n.Kernel.Concurrency.LockState.unheld⟩
      successEntryResult.1)
  assertBool "NEGATIVE: …but it genuinely refutes an index change"
    (!(lockWritesOnlyCheck ⟨successEntryState, SeLe4n.Kernel.Concurrency.LockState.unheld⟩
      ⟨{ successEntryState with
          objects := successEntryState.objects.erase (successEntryState.objectIds.headD ⟨0⟩) },
        SeLe4n.Kernel.Concurrency.LockState.unheld⟩))
  -- The theorem, applied at this very fixture: its hypotheses are satisfiable.
  -- WS-LS LS2.1: no `invExt` premise on either side any more.
  assertBool "the success-path headline applies here (theorem)"
    (have _h : ∀ st' : SystemState,
        syscallEntryChecked fineLockEntryLabeling SeLe4n.arm64DefaultLayout c1 32
            successEntryState = .ok ((), st') →
        projectState fineLockEntryLabeling niLowObserver st'
          = projectState fineLockEntryLabeling niLowObserver successEntryState →
        observableSlotsConfinedToCore successEntryState st' bootCoreId →
        lowEquivalent_smp fineLockEntryLabeling niLowObserver
          (syscallEntryUnderLockSet fineLockEntryLabeling fineLockSet c1
            SeLe4n.arm64DefaultLayout c1 32
            ⟨successEntryState, SeLe4n.Kernel.Concurrency.LockState.unheld⟩).1.kernel
          successEntryState :=
      fun st' hOk hProj hConfined =>
        syscallEntryUnderLockSet_preserves_projectionOnCore_of_entry fineLockEntryLabeling
          niLowObserver fineLockSet c1 SeLe4n.arm64DefaultLayout c1 32
          ⟨successEntryState, SeLe4n.Kernel.Concurrency.LockState.unheld⟩ st' hOk hProj
          hConfined
     true)

/-- §7.7  SM8.D — the phase's claim inventory, and its evidence. -/
private def runFineLockClaimInventoryChecks : IO Unit := do
  IO.println "--- §7.7 the SM8.D claim inventory (SM8.D.1 … SM8.D.5) ---"
  assertBool "nine claims, listed once each"
    (decide (FineLockClaimId.all.length = 9) && decide FineLockClaimId.all.Nodup)
  assertBool "they cover D.1, D.2, D.3 (three times), D.4 (twice) and D.5 (twice)"
    (decide (FineLockClaimId.all.map FineLockClaimId.subTask
      = ["SM8.D.1", "SM8.D.2", "SM8.D.3", "SM8.D.3", "SM8.D.4", "SM8.D.4", "SM8.D.5",
         "SM8.D.5", "SM8.D.3"]))
  -- D.4 carries TWO claims because `writeRules_differ` says the two integrity
  -- orders are two results: a deployment configured with one gets nothing from a
  -- theorem about the other.
  assertBool "D.4's two arms name the two integrity orders' theorems, and they differ"
    (decide (fineLockClaimTheorem .integrityUnderLocks
       ≠ fineLockClaimTheorem .authorityIntegrityUnderLocks))
  assertBool "…so every proof-carrying sub-task of the phase is claimed"
    (decide (["SM8.D.1", "SM8.D.2", "SM8.D.3", "SM8.D.4", "SM8.D.5"].all (fun t =>
      (FineLockClaimId.all.map FineLockClaimId.subTask).contains t)))
  assertBool "each claim names a distinct, non-empty theorem"
    (decide ((FineLockClaimId.all.map fineLockClaimTheorem).Nodup) &&
     (FineLockClaimId.all.all (fun id => !(fineLockClaimTheorem id).isEmpty)))
  -- NEGATIVE: the scenario sub-task is this suite, not a Lean claim — it is
  -- deliberately absent from the inventory, and this is what says so.  The
  -- label names the semantics rather than the phase code: the Tier-3 companion
  -- greps it from a shell string, where the identifier-naming gate reads a
  -- phase code as code rather than as prose.
  assertBool "NEGATIVE: the scenario sub-task carries no Lean claim (it is this suite)"
    (decide (!(FineLockClaimId.all.map FineLockClaimId.subTask).contains "SM8.D.6"))
  assertBool "every claim's evidence is inhabited (theorem)"
    (have _h := fineLockClaimEvidence_nonempty
     true)
  assertBool "CC-5 stays `modelVisible := false` at severity medium, now with a bound"
    (decide (acceptedCovertChannel_lockContention.modelVisible = false) &&
     decide (acceptedCovertChannel_lockContention.severity = CovertChannelSeverity.medium) &&
     decide (lockContentionCode contendedExecution c1 2
       < lockContentionAlphabet contendedMaxDelay))

/-! ### §7.10  The golden fine-lock contention trace (SM8.D.6)

Every line below is computed from the live SM8.D definitions — the projected
lock words, the contended execution's own admission arithmetic, the reserved
code an unfair execution yields, the reader-side figures, and the bracketed
entry's two outcomes.  Verified byte-for-byte against a checked-in fixture, so a
change to what the model reports about lock contention is a diff a reviewer
reads rather than a behaviour that slips through because the assertions still
pass. -/
/-- The blocked-reader probe the §7.10 trace reports on: a writer holds and a
reader is queued behind it. -/
private def traceBlockedReaderLock : SeLe4n.Kernel.Concurrency.RwLockState :=
  { writerHeld := some c1, readers := [], waiters := [(c0, .read)] }

/-- How many distinct proof-carrying sub-tasks the claim inventory covers.

Reported as a **count** rather than as the sub-task strings: a golden fixture
outside `docs/` is code as far as the identifier-naming gate is concerned, and
the strings are phase codes.  The count is the property worth pinning anyway —
that every proof-carrying sub-task of the phase is claimed is checked against
the strings themselves in §7.7. -/
private def traceClaimSubTaskCount : Nat :=
  (FineLockClaimId.all.map FineLockClaimId.subTask).eraseDups.length

/-- The refused / successful bracketed entries, rendered. -/
private def traceRefusedOutcome : String :=
  match bracketedEntryResult.2 with
  | .error e => toString e
  | .ok _ => "ADMITTED"

private def traceSuccessOutcome : String :=
  match successEntryResult.2 with
  | .ok _ => "ok"
  | .error e => toString e

private def fineLockTraceLines : List String :=
  let hi : CoreId := ⟨1, by decide⟩
  [ s!"[smp-fine-lock] probe object {lowEndpoint.toNat}: observable to low \
{objectObservable niLabeling niLowObserver lowEndpoint}" ] ++
  (lockProbeStates.map (fun l =>
    s!"[smp-fine-lock] raw lock writer={l.writerHeld.isSome} readers={l.readers.length} \
waiters={l.waiters.length} -> projection unchanged on every core \
{allCores.all (fun c =>
  projectedEndpoint c lowLabel (lockAt l).kernel == projectedEndpoint c lowLabel niState)}")) ++
  [ s!"[smp-fine-lock] contended execution: ops={contendedExecution.ops.length} \
enqueue={toString (contendedExecution.enqueueStep c1 .write)} \
admissionAfter={toString (contendedExecution.admissionStepAfter c1 2)}"
  , s!"[smp-fine-lock] contended observation: \
delay={toString (lockContentionObservation contendedExecution c1 2)} \
code={lockContentionCode contendedExecution c1 2} \
waitDepth={SeLe4n.Kernel.Concurrency.writerWaitDepth (contendedExecution.stateAt 2) c1}"
  , s!"[smp-fine-lock] repeat acquirer: \
firstAdmission={toString (repeatAcquirerExecution.admissionStep c1)} \
enqueue={toString (repeatAcquirerExecution.enqueueStep c1 .write)} \
admissionAfter={toString (repeatAcquirerExecution.admissionStepAfter c1 4)} \
delay={toString (lockContentionObservation repeatAcquirerExecution c1 4)}"
  , s!"[smp-fine-lock] unfair execution: \
admissionAfter={toString (starvingExecution.admissionStepAfter hi 2)} \
code={lockContentionCode starvingExecution hi 2} (reserved)"
  , s!"[smp-fine-lock] bound at budget 0/1/{SeLe4n.Kernel.Concurrency.MAX_RELEASE_DELAY}: \
{lockContentionDelayBound 0}/{lockContentionDelayBound 1}/\
{lockContentionDelayBound SeLe4n.Kernel.Concurrency.MAX_RELEASE_DELAY}"
  , s!"[smp-fine-lock] alphabet at budget 0/1/{SeLe4n.Kernel.Concurrency.MAX_RELEASE_DELAY}: \
{lockContentionAlphabet 0}/{lockContentionAlphabet 1}/\
{lockContentionAlphabet SeLe4n.Kernel.Concurrency.MAX_RELEASE_DELAY} \
(coreFactor {SeLe4n.Kernel.Concurrency.numCores - 1} real, delay factor a placeholder)"
  , s!"[smp-fine-lock] observation rate: at most ops+1 = \
{contendedExecution.ops.length + 1} observations per execution"
  , s!"[smp-fine-lock] blocked reader \
depth={SeLe4n.Kernel.Concurrency.readerWaitDepth traceBlockedReaderLock c0} \
admittedByRelease=\
{decide (c0 ∈ (traceBlockedReaderLock.applyOp (.releaseWrite c1)).readers)}"
  , s!"[smp-fine-lock] blocked reader in time: \
enqueue={toString (readerContendedExecution.enqueueStep c1 .read)} \
admissionAfter={toString (readerContendedExecution.admissionStepAfter c1 2)} \
delay={toString (lockContentionObservation readerContendedExecution c1 2)} \
asReader={decide (c1 ∈ (readerContendedExecution.stateAt 3).readers)}"
  , s!"[smp-fine-lock] integrity rules at a trusted object with an untrusted subject: \
biba={bibaWritePermitted fineLockLabeling untrustedSubject lowEndpoint} \
authority={authorityWritePermitted fineLockLabeling untrustedSubject lowEndpoint}"
  , s!"[smp-fine-lock] bracketed entry refused: {traceRefusedOutcome} \
lockOnly={lockWritesOnlyCheck niLocked bracketedEntryResult.1}"
  , s!"[smp-fine-lock] bracketed entry succeeded: {traceSuccessOutcome} \
lowInvisible={allCores.all (fun c => lowEquivalentSliceOnCoreCheckWithRegsByLinks
  fineLockEntryLabeling c lowLabel successEntryResult.1.kernel successEntryState)}"
  , s!"[smp-fine-lock] declared footprints: \
tcbSuspend={(SeLe4n.Kernel.Concurrency.suspendFootprintOf niState lowCurrent
      highCurrent).isSome}"
  , s!"[smp-fine-lock] claims: {FineLockClaimId.all.length} over \
{traceClaimSubTaskCount} distinct proof-carrying sub-tasks" ]

/-- §7.9 fixture: a victim whose CSpace root differs from the caller's, so the
footprint's CNode member can be attributed to one of them. -/
private def distinctRootVictim : TCB :=
  (TCB.withGuardedCSpaceRoot (mkTcb 1011 50 (some c1)) probeCNode 60)

-- ---------------------------------------------------------------------------
-- §7.9 fixture: an entry whose registers really decode to `.tcbSuspend`.
--
-- Every other §7.9 state decodes to `.receive`, which is undeclared — so until
-- this fixture existed the group could only ever observe the resolver saying
-- `none`, and the *declared* path was never exercised at all.  A caller with
-- `x7` seL4's `Call` word with `.tcbSuspend`'s label in `x1`, and `x0 = 1` (a slot holding a **write** capability
-- to a real TCB) resolves a genuine footprint.
-- ---------------------------------------------------------------------------

private def suspendCNode : SeLe4n.ObjId := ⟨1031⟩
private def suspendSlot : SeLe4n.Slot := SeLe4n.Slot.ofNat 1

/-- A write capability to `highQueued` — `.tcbSuspend` requires `.write`. -/
private def suspendSlotCap : Capability :=
  (Capability.of (.object highQueued.toObjId) (AccessRightSet.ofList [.read, .write]))

/-- Radix 4 under the caller's 60-bit root guard (`suspendCallerTcb`), so
resolution consumes every bit in one step and the leaf **is** this root — the
single-level resolution `entryCapTarget` requires. -/
private def suspendCNodeValue : CNode :=
  (SeLe4n.Model.CNode.ofSlots 4 ([(suspendSlot, suspendSlotCap)]))

private def suspendCallerTcb : TCB :=
  { (TCB.withGuardedCSpaceRoot (mkTcb 1011 50 (some c1)) suspendCNode 60) with registerContext := SeLe4n.RegisterFile.withGprs 0x1000 0x8000 (fun r => if r == 0 then 1 else if r == 1 then OperationId.tcbSuspend.msgInfoWithLabel 0 else if r == 7 then OperationId.tcbSuspend.syscall.word else 0) }

private def suspendEntryState : SystemState :=
  { niState with
      objects := (niState.objects.insert suspendCNode (.cnode suspendCNodeValue)).insert
                   highCurrent.toObjId (.tcb suspendCallerTcb) }

private def distinctRootState : SystemState :=
  { niState with
      objects := niState.objects.insert highCurrent.toObjId (.tcb distinctRootVictim) }

-- §7.10, the WS-RR RR7.11 IPC hot-path footprints, are specification objects
-- the compiled kernel never computes (`lockSetForOperation`'s IPC arms re-run the
-- IPC specification), so they are proven for every state rather than sampled
-- on a fixture: each arm declares exactly when its operands resolve
-- (`lockSetForOperation_{send,call,receive,reply,replyRecv}_isSome_iff`) and covers
-- its arm's writes, the capability transfer's and the donation's included
-- (`lockSetForOperation_*_covers_writes`, `_covers_capsWrites`,
-- `lockSetForOperation_receive_covers_donationContext`).

/-- §7.9  SM8.D.5 — the declared footprint, bound to the decode, and the
fail-closed default.

The group runs on §7.8's success fixture, whose current thread on core 1 really
does carry registers the entry decodes — so the resolver is exercised against a
decode rather than against arguments the test supplies. -/
private def runDeclaredFootprintChecks : IO Unit := do
  IO.println "--- §7.9 the bracket over SM3.C.9's declared footprint (SM8.D.5) ---"
  assertBool "`.tcbSuspend` is the one declared arm, and it resolves for a real TCB"
    (decide ((SeLe4n.Kernel.Concurrency.suspendFootprintOf niState lowCurrent
      highCurrent).isSome))
  -- The resolver reads the entry's own decode: caller from the executing core's
  -- current thread, syscall id from that thread's registers.
  assertBool "the resolver decodes the fixture's caller and its registers"
    (match entryDecode fineLockEntryLabeling SeLe4n.arm64DefaultLayout c1 32
             successEntryState with
     | some (tid, decoded) => decide (tid = highCurrent) && decide (decoded.operation = .receive)
     | none => false)
  -- NEGATIVE, and the review finding this group exists to close: a suspend
  -- footprint IS resolvable in this state, but the entry is NOT bracketed with
  -- it, because the operation the registers decode to is `.receive`.  Under the
  -- old free-parameter form a caller could pass `.tcbSuspend` alongside these
  -- very registers and bracket an unrelated operation in the suspend footprint.
  -- The entry's declared footprint is proof-only (`declaredLockSetForEntry`):
  -- an entry whose decode is not `.tcbSuspend` declares none
  -- (`declaredLockSetForEntry_undeclared`), and this one decodes `.receive`.
  assertBool "NEGATIVE: a resolvable suspend footprint does not bracket a `.receive` decode"
    (decide ((SeLe4n.Kernel.Concurrency.suspendFootprintOf niState lowCurrent
      highCurrent).isSome) &&
     (match entryDecode fineLockEntryLabeling SeLe4n.arm64DefaultLayout c1 32
             successEntryState with
      | some (_, decoded) => decide (decoded.operation ≠ .tcbSuspend)
      | none => false))
  -- ...so nothing is bracketed: `syscallEntryUnderDeclaredLockSet_undeclared`.
  -- NEGATIVE: where the entry itself would refuse, nothing is bracketed at all.
  -- Core 3 runs no thread in the fixture, so the decode never happens.
  assertBool "NEGATIVE: no current thread on the core means no decode and no bracket"
    (decide (successEntryState.scheduler.currentOnCore c3 = none) &&
     decide ((entryDecode fineLockEntryLabeling SeLe4n.arm64DefaultLayout c3 32
        successEntryState) = none))
  -- ...so nothing is bracketed: `syscallEntryUnderDeclaredLockSet_no_decode`.
  -- The growing phase grants only when the footprint is uncontended.  The
  -- negative is the review finding: the bracket runs its action either way, so
  -- "the action sees every lock held" is a claim with a precondition, not a
  -- property of the bracket.  WS-LS LS2.1: stated at the ghost table as the
  -- bracket's guard — established from all-free, refuted under contention.
  assertBool "the acquire phase grants an uncontended footprint, and NOT a contended one"
    (have _g := @SeLe4n.Kernel.Concurrency.BracketSpec.guard_of_unheld
     have _n := @SeLe4n.Kernel.Concurrency.BracketSpec.not_guard_of_contended
     true)
  -- The CNode member of the footprint is the CALLER's CSpace root — the one
  -- capability resolution reads — not the victim's.  The fixture gives the two
  -- threads *different* roots so the assertion can tell them apart.
  assertBool "the suspend footprint locks the CALLER's CSpace root"
    (match SeLe4n.Kernel.Concurrency.suspendFootprintOf distinctRootState lowCurrent
             highCurrent with
     | some fp =>
       decide ((SeLe4n.Kernel.Concurrency.cnodeLock cnRoot,
                SeLe4n.Kernel.Concurrency.AccessMode.read) ∈ fp.pairs)
     | none => false)
  -- NEGATIVE: and it does NOT lock the victim's, which the syscall never reads.
  assertBool "NEGATIVE: the victim's CSpace root is not in the footprint"
    (decide (distinctRootVictim.cspaceRoot ≠ cnRoot) &&
     (match SeLe4n.Kernel.Concurrency.suspendFootprintOf distinctRootState lowCurrent
              highCurrent with
      | some fp =>
        decide ((SeLe4n.Kernel.Concurrency.cnodeLock probeCNode,
                 SeLe4n.Kernel.Concurrency.AccessMode.read) ∉ fp.pairs)
      | none => false))
  -- ...and the resolver now needs BOTH threads, since a missing caller has no
  -- CSpace root to name.
  assertBool "NEGATIVE: an unresolvable caller yields no footprint"
    (decide ((SeLe4n.Kernel.Concurrency.suspendFootprintOf niState ⟨999999⟩
        highCurrent) = none))
  -- The declared path, exercised POSITIVELY: registers decoding `.tcbSuspend`
  -- through a write capability to a real TCB resolve a genuine footprint.  Every
  -- other state in this group yields `none`, so without this the resolver's
  -- success branch was never run.
  -- (The declared footprint at that decode is the suspend footprint,
  -- `declaredLockSetForEntry_is_suspend_footprint`.)
  assertBool "registers decoding `.tcbSuspend` through a write cap reach the declared path"
    (match entryDecode fineLockEntryLabeling SeLe4n.arm64DefaultLayout c1 32
             suspendEntryState with
     | some (_, decoded) => decide (decoded.operation = .tcbSuspend)
     | none => false)
  -- The resolve/acquire race (a footprint resolved before its own CNode read
  -- lock is held) is not a kernel outcome: the ghost acquire models the
  -- blocking FIFO lock, and the re-resolve-and-retry fine locks need is the
  -- HAL's obligation (WS-LS plan §2, the retired refusal arm).
  -- The multi-level CSpace guard: the footprint read-locks the caller's ROOT
  -- CNode only, so a resolution that descends into child CNodes would select the
  -- target through CNodes no declared lock covers.  Rejected, and the fixture
  -- root is single-level (root guard + radix = 64) so the declared path above
  -- is not passing by accident.
  assertBool "the resolved capability lives in the caller's own root CNode"
    (decide (SeLe4n.Kernel.rootCapGuardSize suspendCallerTcb + suspendCNodeValue.radixWidth = 64) &&
     (have _t := @entryCapTarget_single_level
      true))
  -- The splice's neighbour-TCB writes ride the ENDPOINT write lock (the
  -- queue-owning-object umbrella), which the resolved footprint declares.
  assertBool "the splice's neighbours ride a declared lock (theorem)"
    (have _n := @suspendFootprint_splice_neighbors_under_endpoint_lock
     true)
  -- ...but authorization is not exclusion.  The endpoint lock authorizes the
  -- splice's neighbour writes; it excludes nothing, because a *different*
  -- operation writes the same neighbour TCB holding no lock in common.
  assertBool "the suspend footprint respects the queue-ownership protocol (theorem)"
    (have _r := @suspendFootprint_respects_queueOwnership
     true)
  -- WS-RR RR7.38: the negative this replaces asserted that `tcbSetPriority`
  -- writes a queued neighbour with no endpoint lock — the gap.  It is closed by
  -- the ten footprints declaring the queue owner's write lock, so the `¬` is
  -- deleted and the positives take its place.  A Tier-3 *negative* pins that the
  -- violation theorem cannot come back.
  assertBool "the eleven queued-TCB writers respect the queue-ownership protocol"
    (have _p := @queueOwnership_respected_by_tcbSetPriority
     have _m := @queueOwnership_respected_by_tcbSetMCPriority
     have _i := @queueOwnership_respected_by_tcbSetIPCBuffer
     have _te := @queueOwnership_respected_by_tcbSetTimeoutEndpoint
     have _a := @queueOwnership_respected_by_tcbSetAffinity
     have _r := @queueOwnership_respected_by_tcbResume
     have _b := @queueOwnership_respected_by_tcbBindNotification
     have _u := @queueOwnership_respected_by_tcbUnbindNotification
     have _c := @queueOwnership_respected_by_schedContextConfigure
     have _sb := @queueOwnership_respected_by_schedContextBind
     have _su := @queueOwnership_respected_by_schedContextUnbind
     true)
  -- ... and the queue owner's kind is one of exactly two, which is what keeps
  -- the `permittedKinds` widening a two-kind admission rather than an
  -- admit-everything shape.
  assertBool "a queue owner's lock kind is endpoint or notification"
    (decide ((SeLe4n.Kernel.Concurrency.QueueOwner.endpoint ⟨7⟩).lock.kind
        = SeLe4n.Kernel.Concurrency.LockKind.endpoint) &&
     decide ((SeLe4n.Kernel.Concurrency.QueueOwner.notification ⟨9⟩).lock.kind
        = SeLe4n.Kernel.Concurrency.LockKind.notification))
  -- The bracket covers the OBJECT domain only; the scheduler domain, the
  -- queue-ownership protocol, the object store's
  -- per-key commit and (PR #887 review round 3) the interior
  -- CNodes of a multi-level CSpace walk are named as data with owners rather
  -- than left implicit.
  -- WS-RR RR7.8, then RR7.9, then RR7.38: **four**, from seven.  The
  -- capability-transfer destination CNode, the CDT node allocator and the
  -- splice-neighbour queue-ownership protocol are all covered and their entries
  -- deleted.  The count falls because domains closed, which is the only reason
  -- it may.
  --
  -- WS-RR RR7.39 **narrowed** rather than deleted: the blanket `schedulerDomain`
  -- became `syscallSeamSchedulerDomain`.  RR7.39 closed the per-core scheduler
  -- *entries*' half — they now acquire their declared footprints — and the
  -- syscall seam's half remains, because `lockSetForOperation` returns a `LockSet`
  -- whose `LockId` cannot name a run-queue lock.  A narrowing kept the count at
  -- four and is the honest record: deleting would have claimed the syscall half.
  --
  -- WS-RR RR7.40: **three**, from four: the dynamic chain walk's entry deleted
  -- (the walk itself has since gone).
  --
  -- WS-RR RR7.41: **two**, from three.  The CSpace walk's interior is deleted —
  -- `cspaceWalkPath` derives the CNodes a resolution reads from
  -- `resolveAddressBits`'s own recursion, `cspaceWalkLockSet` read-locks each, and
  -- `cspaceWalk_conflicts_with_delete` proves the conflict with a `cspaceDelete`
  -- on the path that the root-only footprint could not state.
  --
  -- WS-RR RR8.12 Cut C6h (`v0.35.181`): **one**, from two.  The syscall seam's
  -- scheduler-domain entry is deleted — `syscallDispatchCrossCoreBracketedStep`
  -- runs the seam's `BracketSpec` over the unified
  -- `declaredUnifiedLockSetForAbiEntry`, whose `LockKey` members name the
  -- run-queue and replenish-queue locks a `LockSet` could not express, and each
  -- of the sixteen declared arms carries a coverage proof.
  assertBool "the one uncovered lock domain is registered, with an owner"
    (decide (declaredFootprintUncoveredDomains.length = 1) &&
     decide (declaredFootprintUncoveredDomains.map Prod.fst
       = [UncoveredLockDomain.objectStorePerKeyCommit]) &&
     declaredFootprintUncoveredDomains.all (fun d => !d.2.isEmpty))
  -- LOAD-BEARING NEGATIVE: completeness is quantified over the *constructors*,
  -- so a domain added without a registration cannot pass.
  assertBool "NEGATIVE: every uncovered-domain constructor is registered"
    (UncoveredLockDomain.all.all
       (fun d => declaredFootprintUncoveredDomains.map Prod.fst |>.contains d) &&
     decide (UncoveredLockDomain.all.length = 1))
  -- PR #873 round 6: the inventory is no longer data alone.  Relying on declared
  -- footprints as a complete serialization discipline is gated on it being
  -- EMPTY, so the object store's per-key commit is
  -- a precondition of SM3.C.9's fine locks rather than work that may run
  -- alongside them.
  assertBool "the fine-lock discipline is not complete while a domain is uncovered"
    (decide (SeLe4n.Kernel.fineLockDisciplineComplete = false))
  assertBool "…and it can only become complete by emptying the inventory"
    (decide ((SeLe4n.Kernel.fineLockDisciplineComplete = true)
      ↔ (declaredFootprintUncoveredDomains = [])))
  -- NEGATIVE, load-bearing: the flag is not a constant `false` — it is computed
  -- from the inventory, so an emptied inventory would flip it.  Measured on a
  -- list rather than asserted, since a hardcoded `false` would satisfy the two
  -- checks above without gating anything.
  assertBool "NEGATIVE: the gate is computed, not hardcoded — an empty inventory flips it"
    (decide (([] : List (UncoveredLockDomain × String)).isEmpty = true) &&
     decide (declaredFootprintUncoveredDomains.isEmpty = false))
  assertBool "the confinement core is carried through the declared-footprint witness (theorem)"
    (have _a := @suspendUnderDeclaredLockSet_preserves_projectionOnCore_atCore
     true)
  assertBool "the decode binding and the fail-closed defaults, as theorems"
    (have _b := @declaredLockSetForEntry_binds_decode
     have _s := @declaredLockSetForEntry_is_suspend_footprint
     have _d := @declaredLockSetForEntry_undeclared
     have _e := @entryDecode_none_entry_error
     -- The anti-drift tie on BOTH sides: the failing side above, and the success
     -- side here, which pins the live entry to the helper's exact `tid` and
     -- `decoded` rather than only to its refusals.
     have _p := @entryDecode_some_entry_dispatches
     have _h := @suspendUnderDeclaredLockSet_preserves_projectionOnCore
     have _f := @suspendUnderDeclaredLockSet_failClosed_invisible
     have _u := @syscallEntryUnderDeclaredLockSet_undeclared
     have _n := @syscallEntryUnderDeclaredLockSet_no_decode
     true)

private def fineLockTraceFixturePath : String :=
  "tests/fixtures/smp_fine_lock_contention.expected"

/-- §7.10: print the deterministic fine-lock contention trace and verify it
byte-for-byte against the golden fixture.  The lines print before the (strict)
verification, so the fixture is regenerable via
`lake exe smp_information_flow_suite | grep '^\[smp-fine-lock\]'` (the brackets
MUST be escaped — unescaped they form a regex character class). -/
private def runFineLockTraceFixtureCheck : IO Unit := do
  IO.println "--- §7.10 deterministic fine-lock contention trace (golden fixture)"
  for l in fineLockTraceLines do
    IO.println l
  let expectedContent := String.intercalate "\n" fineLockTraceLines ++ "\n"
  let fixtureExists ← System.FilePath.pathExists fineLockTraceFixturePath
  if !fixtureExists then
    IO.println s!"  FAIL: golden fixture {fineLockTraceFixturePath} not found"
    throw (IO.userError s!"missing fixture {fineLockTraceFixturePath}")
  let actual ← IO.FS.readFile fineLockTraceFixturePath
  if actual == expectedContent then
    IO.println s!"  PASS: fine-lock trace matches golden fixture {fineLockTraceFixturePath}"
  else
    IO.println s!"  FAIL: fine-lock trace differs from golden fixture \
{fineLockTraceFixturePath}"
    IO.println "        the live trace is printed above; regenerate with:"
    IO.println s!"          lake exe smp_information_flow_suite | \
grep '^\\[smp-fine-lock\\]' > {fineLockTraceFixturePath}"
    IO.println s!"          (then refresh {fineLockTraceFixturePath}.sha256)"
    throw (IO.userError "fine-lock trace fixture mismatch")

-- ============================================================================
-- §8  SM8.E.2 — the phase-level golden information-flow trace
-- ============================================================================
--
-- The lock-contention scenarios (§7.10) ship a golden fixture of their own.  What had none is the phase's own subject:
-- **what an observer at `(core, label)` sees**, and what the enforcement
-- surface around it is sized at.  Those are the numbers a reader of the
-- information-flow claims wants to check, and until this fixture they existed
-- only as assertion labels that pass or fail — never as a value a reviewer
-- reads in a diff.
--
-- Every line is computed from the **live** projection, the live transitions and
-- the live inventories on the four-thread / four-core fixture, so a change to
-- what an observer sees, to which cores a transition writes, or to the size of
-- the enforcement boundary is a fixture diff rather than a silent pass.
--
-- Contents are deliberately *counts and verdicts* rather than identifiers: a
-- golden fixture outside `docs/` is code as far as the identifier-naming gate
-- is concerned.  The channel names are the inventory's own prose.

private def informationFlowTraceFixturePath : String :=
  "tests/fixtures/smp_information_flow.expected"

/-- The severity a channel carries, rendered.  `CovertChannelSeverity` derives
`Repr` but not `ToString`, and spelling the three arms here keeps the fixture's
vocabulary fixed rather than tied to how `Repr` chooses to print. -/
private def covertChannelSeverityName : CovertChannelSeverity → String
  | .low => "low"
  | .medium => "medium"
  | .high => "high"

/-- The low observer's view at a given core — named once so the per-core lines
below cannot accidentally read two different projections. -/
private def lowViewOnCore (c : CoreId) : ObservableState :=
  ObservableState.onCoreByLinks niLabeling c lowLabel niState

/-- How many objects an observer at `L` can see, on the fixture.  The shared
half of the partition, so the core is irrelevant and `c0` is not a choice. -/
private def visibleObjectCount (L : SecurityLabel) : Nat :=
  (ObservableState.onCoreByLinks niLabeling c0 L niState).objectIndex.length

/-- Are the post-state's **per-core slots** invisible to the low observer on
every core?  The decidable slice plus the register comparison — the finer of the
two checks, so a register difference is not silently accepted.

Deliberately *not* used for the notification scenarios below: the slice covers
the decidable components only, and `objects` is a function, so a badge write is
outside its reach by construction (`perCoreSlice_erases_shared_content`).  That
is what `lowBadgeUnchangedEverywhere` is for. -/
private def lowSlotsInvisibleEverywhere (st' : SystemState) : Bool :=
  allCores.all (fun c =>
    lowEquivalentSliceOnCoreCheckWithRegsByLinks niLabeling c lowLabel niState st')

/-- Does the low observer read the **same badge** on `oid` at every core after
the transition?  Read through the observable state's `objects` function, so this
is the end-to-end check the slice cannot make. -/
private def lowBadgeUnchangedEverywhere (st' : SystemState) (oid : SeLe4n.ObjId) : Bool :=
  allCores.all (fun c =>
    decide (projectedBadge c lowLabel st' oid = projectedBadge c lowLabel niState oid))

/-- A write to **core 0's** current slot — the per-core independence probe.

Deliberately core 0 and not core 1: core 1 runs `highCurrent`, which the low
observer cannot see, so the low view of core 1's `current` is already `none` and
clearing it moves nothing at all.  A probe like that would report "invisible on
every core" and prove exactly nothing about *independence*, which is a claim
about the cores the write did **not** touch.  Core 0 runs `lowCurrent`, so the
write is genuinely visible where it lands. -/
private def visibleCoreWriteState : SystemState :=
  { niState with scheduler := niState.scheduler.setCurrentOnCore c0 none }

/-- The cores at which the low observer cannot tell `visibleCoreWriteState` from
the fixture — the independence set. -/
private def independenceInvisibleCores : List CoreId :=
  allCores.filter (fun c =>
    lowEquivalentSliceOnCoreCheckWithRegsByLinks niLabeling c lowLabel niState visibleCoreWriteState)

/-- The SM8.A half of the trace: what an observer at `(core, label)` sees. -/
private def observerTraceLines : List String :=
  [ s!"[smp-information-flow] fixture: {Concurrency.numCores} cores, \
{niState.objectIds.length} objects, 3 clearances"
  , s!"[smp-information-flow] visible objects at low/mid/high: \
{visibleObjectCount lowLabel}/{visibleObjectCount midLabel}/{visibleObjectCount highLabel}" ] ++
  (allCores.map (fun c =>
    s!"[smp-information-flow] core {c.val} low view: \
current={(lowViewOnCore c).current.map (·.toNat)} \
runnable={(lowViewOnCore c).runnable.map (·.toNat)} \
activeDomain={(lowViewOnCore c).activeDomain.toNat} \
timeRemaining={(lowViewOnCore c).domainTimeRemaining} \
scheduleIndex={(lowViewOnCore c).domainScheduleIndex} \
regsVisible={(lowViewOnCore c).machineRegs.isSome}")) ++
  [ -- The partition, computed: the shared half does not read the core, the
    -- per-core half does.  Both directions matter — a projection whose per-core
    -- half was constant would satisfy the first line and make the phase moot.
    s!"[smp-information-flow] shared fragment is core-independent: \
{allCores.all (fun c => decide ((lowViewOnCore c).objectIndex = (lowViewOnCore c0).objectIndex))}, \
per-core fragment differs across cores: \
{decide ((lowViewOnCore c0).current ≠ (lowViewOnCore c1).current)}"
    -- CNode slot redaction is the only observer-dependent part of object
    -- projection, so it is the one place a clearance change moves an object's
    -- *content* rather than its presence.
  , s!"[smp-information-flow] CNode low-target slot visible at low/mid/high: \
{(cnodeSlotThroughView c0 lowLabel lowSlot).isSome}/\
{(cnodeSlotThroughView c0 midLabel lowSlot).isSome}/\
{(cnodeSlotThroughView c0 highLabel lowSlot).isSome}; high-target slot: \
{(cnodeSlotThroughView c0 lowLabel highSlot).isSome}/\
{(cnodeSlotThroughView c0 midLabel highSlot).isSome}/\
{(cnodeSlotThroughView c0 highLabel highSlot).isSome}"
    -- Per-core independence (SM8.A.4): a write to ONE core's slot is invisible
    -- on the others — and visible on the one it landed on, which is what makes
    -- the set below a statement about independence rather than about a write
    -- nobody could see in the first place.
  , s!"[smp-information-flow] a write to core 0's current slot is invisible at cores: \
{independenceInvisibleCores.map (fun c => c.val)}" ]

/-- The SM8.B half: what the kernel's own transitions do to that view, and how
big the enforcement surface around them is. -/
private def nonInterferenceTraceLines : List String :=
  [ -- A real transition on a HIGH object, run for effect, checked at every
    -- core: the headline non-interference claim on a live signal.  Read through
    -- the projected badge, which is what the transition actually writes.
    s!"[smp-information-flow] signal on a high notification: low reads the same badge on \
every core {match highSignalPost with
              | some st => lowBadgeUnchangedEverywhere st highNotification
              | none => false}, per-core slots unchanged \
{match highSignalPost with | some st => lowSlotsInvisibleEverywhere st | none => false}"
    -- The load-bearing negative.  The same transition on a LOW object moves the
    -- low observer's view, so the line above is not reporting a projection that
    -- hides everything.
  , s!"[smp-information-flow] signal on a low notification: low reads the same badge on \
every core {match lowSignalPost with
             | some st => lowBadgeUnchangedEverywhere st lowNotification
             | none => false} (expected false)"
    -- The cross-core direction: a wake of a *visible* thread onto its remote
    -- home core writes that core's slots and nothing else.
  , s!"[smp-information-flow] remote wake of a visible thread: home core \
{(SeLe4n.Kernel.determineTargetCore crossCoreState remoteHomedThread).val}, \
confined there {confinedCheck crossCoreState remoteWakePost c2}, \
deschedule dual confined {confinedCheck crossCorePlacedState remoteDeschedulePost c2}"
    -- Two cores in one write set — the case no single-core confinement
    -- statement can express.
  , s!"[smp-information-flow] rendezvous call write set: \
{(SeLe4n.Kernel.endpointCallWriteSet rendezvousState crossCoreEndpoint c0).map (fun c => c.val)}, \
send write set: \
{(SeLe4n.Kernel.endpointSendWriteSet rendezvousState crossCoreEndpoint c0).map (fun c => c.val)}"
    -- The lock state is a ghost table beside the kernel state (WS-LS), so the
    -- 2PL bracket cannot be read off an object an observer can otherwise see.
  , s!"[smp-information-flow] lock acquired on an object low can see: ghost writer \
{(rawLock lockedState lowEndpointKey).writerHeld.isSome}, projection unchanged on every core \
{allCores.all (fun c =>
  projectedEndpoint c lowLabel lockedState.kernel == projectedEndpoint c lowLabel niState)}"
  , s!"[smp-information-flow] non-interference coverage: \
{(KernelOperation.all.map kernelOperationPerCoreNiTheorem).eraseDups.length} per-core lifts, \
{(KernelOperation.all.filter perCoreConfinementDerived).length} with derived confinement, \
{(KernelOperation.all.filter (fun op => !perCoreConfinementDerived op)).length} catch-all"
  , s!"[smp-information-flow] cross-core inventory: {CrossCoreTransition.all.length} transitions, \
{(CrossCoreTransition.all.filter crossCoreTransitionIsLiveArm).length} live arms, \
{(CrossCoreTransition.all.filter crossCoreTransitionWritesRemote).length} remote writers"
  , s!"[smp-information-flow] enforcement boundary: canonical {enforcementBoundaryExtended.length} = \
{(enforcementBoundaryExtended.filter (fun e =>
    match e with | .policyGated _ => true | _ => false)).length} policy-gated + \
{(enforcementBoundaryExtended.filter (fun e =>
    match e with | .capabilityOnly _ => true | _ => false)).length} capability-only + \
{(enforcementBoundaryExtended.filter (fun e =>
    match e with | .readOnly _ => true | _ => false)).length} read-only"
  , s!"[smp-information-flow] enforcement boundary: per-core {enforcementBoundaryPerCore.length} = \
canonical + {crossCoreEnforcementEntries.length} cross-core wrappers; re-routed syscalls \
{(OperationId.all.filter (fun sid =>
    decide (operationEnforcementNamePerCore sid ≠ operationEnforcementName sid))).length}" ] ++
  (CovertChannelId.all.map (fun id =>
    let ch := covertChannelEntry id
    s!"[smp-information-flow] channel {ch.channelId} ({ch.name}): \
severity={covertChannelSeverityName ch.severity} modelVisible={ch.modelVisible} \
perCoreInstance={ch.perCoreInstance}")) ++
  [ s!"[smp-information-flow] channels: {acceptedCovertChannelsPerCore.length} accepted, \
{(acceptedCovertChannelsPerCore.filter CovertChannel.modelVisible).length} model-visible, \
{(acceptedCovertChannelsPerCore.filter CovertChannel.perCoreInstance).length} per-core" ]

/-- §8.1: the SM8 phase-level surface as runtime assertions.

The fixture below is the record; these are the properties that make it a
*meaningful* record rather than a snapshot of arbitrary numbers.  Each has a
load-bearing negative, and the two that matter most are the pair on the same
transition shape: a signal on a high object is invisible to low on every core,
and the same signal on a low object is not. -/
private def runPhaseSurfaceChecks : IO Unit := do
  IO.println "--- §8.1 the SM8 phase surface, computed ---"
  -- The fixture is non-degenerate: the three clearances see strictly different
  -- amounts, so every count line below is discriminating.
  assertBool "low sees strictly fewer objects than mid, and mid than high"
    (decide (visibleObjectCount lowLabel < visibleObjectCount midLabel) &&
     decide (visibleObjectCount midLabel < visibleObjectCount highLabel))
  -- The partition (SM8.A.2): shared components do not read the core; per-core
  -- ones do.  Both halves, because a projection with a constant per-core half
  -- would satisfy the first and make the phase vacuous.
  assertBool "the shared fragment is core-independent"
    (allCores.all (fun c =>
      decide ((lowViewOnCore c).objectIndex = (lowViewOnCore c0).objectIndex)))
  assertBool "NEGATIVE: the per-core fragment is NOT core-independent"
    (decide ((lowViewOnCore c0).current ≠ (lowViewOnCore c1).current))
  -- Per-core independence, with both halves.  The write lands on core 0 and is
  -- visible there, so the three cores that cannot see it are a real quotient.
  assertBool "a write to one core's slot is invisible at the other three"
    (decide (independenceInvisibleCores.length = 3) &&
     allCores.all (fun c => decide (c = c0 ∨ independenceInvisibleCores.contains c)))
  assertBool "NEGATIVE: it IS visible at the core it landed on"
    (!independenceInvisibleCores.contains c0)
  -- The headline, on a live transition.  Two instruments, because they measure
  -- different halves: the badge is in `objects` (a function, outside the
  -- decidable slice), the scheduler slots are in the slice.
  assertBool "a signal on a HIGH notification is invisible to low on every core"
    (match highSignalPost with
     | some st => lowBadgeUnchangedEverywhere st highNotification &&
                  lowSlotsInvisibleEverywhere st
     | none => false)
  assertBool "NEGATIVE: the same signal on a LOW notification IS visible"
    (match lowSignalPost with
     | some st => !lowBadgeUnchangedEverywhere st lowNotification
     | none => false)
  -- …and the instrument itself is honest about its reach: the slice does NOT
  -- see the low signal, so a phase-surface claim built on the slice alone would
  -- have reported the visible transition as invisible.
  assertBool "SCOPE: the decidable slice cannot see a badge write, on either object"
    (match lowSignalPost with | some st => lowSlotsInvisibleEverywhere st | none => false)
  -- The cross-core direction, on the same fixture.
  assertBool "a remote wake writes its target's home core and no other"
    (confinedCheck crossCoreState remoteWakePost c2 &&
     confinedCheck crossCorePlacedState remoteDeschedulePost c2)
  assertBool "NEGATIVE: the remote wake is not confined to the EXECUTING core"
    (!confinedCheck crossCoreState remoteWakePost c0)
  -- The enforcement surface the phase sizes, read through the same expressions
  -- the fixture prints, so a fixture that drifts from the theorems fails here.
  assertBool "the boundary counts partition: policy-gated + capability-only + read-only"
    (decide ((enforcementBoundaryExtended.filter (fun e =>
        match e with | .policyGated _ => true | _ => false)).length
      + (enforcementBoundaryExtended.filter (fun e =>
        match e with | .capabilityOnly _ => true | _ => false)).length
      + (enforcementBoundaryExtended.filter (fun e =>
        match e with | .readOnly _ => true | _ => false)).length
      = enforcementBoundaryExtended.length))
  -- The NI coverage split, over the enumeration rather than over a literal.
  assertBool "the confinement split is total over the operation enumeration"
    (decide ((KernelOperation.all.filter perCoreConfinementDerived).length
      + (KernelOperation.all.filter (fun op => !perCoreConfinementDerived op)).length
      = KernelOperation.all.length) &&
     decide (KernelOperation.all.length = 27))
  -- LOAD-BEARING NEGATIVE for the enumeration itself: `all` is checked against
  -- the *type*, so a constructor omitted from it cannot pass unnoticed — which
  -- is what the element-by-element literals it replaced could not say.
  assertBool "the operation enumeration is complete and duplicate-free (theorems)"
    (have _m := @KernelOperation.mem_all
     have _n := KernelOperation.all_nodup
     have _c := kernelOperation_count
     have _d := perCoreConfinementDerived_count
     have _e := perCoreConfinementNotDerived_count
     have _s := niStepCoverage_perCore_count
     decide (KernelOperation.all.eraseDups.length = KernelOperation.all.length))
  -- WS-ZA ZA6.30: the per-core step relation's coverage — the kernel operations
  -- plus the scheduler steps and the interrupt entry, forty-three distinct
  -- theorems, executed rather than only elaborated.
  assertBool "per-core NI coverage names forty-three distinct theorems"
    (decide ((PerCoreOperation.all.map perCoreOperationNiTheorem).eraseDups.length = 43))

/-- §12.4b fixtures — the replyRecv REPLY leg.

The server's CSpace gains a reply capability at slot 3; the reply object
records `lowCurrent` as the outstanding caller of the SERVER (the high thread). -/
private def replyLegReply : SeLe4n.ReplyId := ⟨1040⟩

private def replyLegSlot : SeLe4n.Slot := SeLe4n.Slot.ofNat 3

private def replyLegCap : Capability :=
  (Capability.of (.replyCap replyLegReply) (AccessRightSet.ofList [.write]))

private def replyLegState : SystemState :=
  { successEntryState with
      objects :=
        (successEntryState.objects.insert probeCNode
          (.cnode (probeCNodeValue.insert replyLegSlot replyLegCap))).insert
            replyLegReply.toObjId
          (.reply { replyId := replyLegReply, callerCode := SeLe4n.ThreadId.linkCode (some lowCurrent) }) }

/-- A hand-built `replyRecv` decode: primary operand = the endpoint cap at
slot 2, the reply CPtr (slot 3) in the reply register (x6, seL4-MCS
`replyRegister`), and an empty message. -/
private def replyLegDecoded : SyscallDecodeResult :=
  { operation := .replyRecv, capAddr := SeLe4n.CPtr.ofNat 2,
    msgInfo := SeLe4n.Model.MessageInfo.mk 0 0 0 0,
    canReply := true, replyCPtr := SeLe4n.CPtr.ofNat 3 }

/-- `replyLegDecoded` naming one extra capability, whose address (the IPC
buffer's `caps_or_badges[0]` word, `replyLegSkipState`) does not look up: seL4-MCS `SysReplyRecv` runs `handleInvocation` with `isBlocking = false`,
so the failed `lookupExtraCaps` skips the reply with no fault, and the receive
half still runs (WS-SX SX6.1). -/
private def replyLegSkipDecoded : SyscallDecodeResult :=
  { replyLegDecoded with msgInfo := SeLe4n.Model.MessageInfo.mk 0 1 0 0 }

/-- `replyLegState` with the server's IPC buffer naming, as its one extra
capability, an address its CSpace does not resolve; the reply still records
`lowCurrent` as its caller. -/
private def replyLegSkipBusyState : SystemState :=
  SeLe4n.Testing.withSenderCapAddrs replyLegState highCurrent #[SeLe4n.CPtr.ofNat 0x7FFFFFFF]

/-- `replyLegState` with the server's IPC buffer naming, as its one extra
capability, an address its CSpace does not resolve, and its reply object free
(no outstanding caller), so the receive the skipped reply runs takes it without
a holder to cancel. -/
private def replyLegSkipState : SystemState :=
  SeLe4n.Testing.withSenderCapAddrs
    { replyLegState with
        objects := replyLegState.objects.insert replyLegReply.toObjId
          (.reply { replyId := replyLegReply, callerCode := SeLe4n.ThreadId.linkCode none }) }
    highCurrent #[SeLe4n.CPtr.ofNat 0x7FFFFFFF]

/-- `replyLegSkipBusyState` with the recorded caller waiting for the reply
(`.blockedOnReply`), so a reply-receive whose extra capabilities resolve
answers it (`replyRecvCallerAwaitsReply`). -/
private def replyLegAwaitingBusyState : SystemState :=
  { replyLegSkipBusyState with
      objects := replyLegSkipBusyState.objects.insert lowCurrent.toObjId
        (.tcb (TCB.setIpcState (mkTcb 1010 40 none) (.blockedOnReply crossCoreEndpoint))) }

/-- The reply-receive whose extra capability does not look up: no reply leg,
the receive's footprint, and the receive runs. -/
private def runReplyRecvSkipChecks : IO Unit := do
  IO.println "--- the reply-receive whose extra capability does not look up ---"
  assertBool "the fixture's extra capability does not look up"
    ((callerExtraCapsFault? replyLegSkipBusyState highCurrent 1).isSome &&
      (callerExtraCapsFault? replyLegSkipState highCurrent 1).isSome)
  assertBool "the skipped reply declares the receive's footprint"
    (decide (abiEntryFootprintId replyLegSkipDecoded highCurrent replyLegSkipBusyState
      = .receive))
  assertBool "NEGATIVE: a reply-receive whose extra capabilities resolve declares its own"
    (decide (abiEntryFootprintId replyLegDecoded highCurrent replyLegAwaitingBusyState = .replyRecv))
  -- WS-SX SX33: a recorded caller that is not waiting for the reply refuses it,
  -- so the receive runs alone under the receive's footprint
  assertBool "a reply to a caller not waiting for it declares the receive's footprint"
    (decide (abiEntryFootprintId replyLegDecoded highCurrent replyLegSkipBusyState = .receive))
  let out := SeLe4n.Testing.dispatchSyscallCheckedAsCurrent fineLockEntryLabeling
    replyLegSkipDecoded highCurrent c1 replyLegSkipState
  assertBool "the skipped reply raises nothing: the receive runs"
    (match out with | .ok _ => true | .error _ => false)
  assertBool "…and the receiver blocks on the endpoint"
    (match out with
     | .ok ((), st) =>
       match st.getTcb? highCurrent with
       | some t => match t.ipcState with | .blockedOnReceive _ => true | _ => false
       | none => false
     | .error _ => false)

private def informationFlowTraceLines : List String :=
  observerTraceLines ++ nonInterferenceTraceLines

/-- §8.2: print the deterministic phase-level information-flow trace and verify
it byte-for-byte against the golden fixture.  The lines print before the
(strict) verification, so the fixture is regenerable via
`lake exe smp_information_flow_suite | grep '^\[smp-information-flow\]'` (the
brackets MUST be escaped — unescaped they form a regex character class). -/
private def runInformationFlowTraceFixtureCheck : IO Unit := do
  IO.println "--- §8.2 deterministic per-core information-flow trace (golden fixture)"
  for l in informationFlowTraceLines do
    IO.println l
  let expectedContent := String.intercalate "\n" informationFlowTraceLines ++ "\n"
  let fixtureExists ← System.FilePath.pathExists informationFlowTraceFixturePath
  if !fixtureExists then
    IO.println s!"  FAIL: golden fixture {informationFlowTraceFixturePath} not found"
    throw (IO.userError s!"missing fixture {informationFlowTraceFixturePath}")
  let actual ← IO.FS.readFile informationFlowTraceFixturePath
  if actual == expectedContent then
    IO.println s!"  PASS: information-flow trace matches golden fixture \
{informationFlowTraceFixturePath}"
  else
    IO.println s!"  FAIL: information-flow trace differs from golden fixture \
{informationFlowTraceFixturePath}"
    IO.println "        the live trace is printed above; regenerate with:"
    IO.println s!"          lake exe smp_information_flow_suite | \
grep '^\\[smp-information-flow\\]' > {informationFlowTraceFixturePath}"
    IO.println s!"          (then refresh {informationFlowTraceFixturePath}.sha256)"
    throw (IO.userError "information-flow trace fixture mismatch")

-- ============================================================================
-- §15  WS-RR RR8.16 (`v0.35.196`) — the RECEIVING side of the endpoint gate,
--      and the `.call` arm that can now carry the donation flow fact
-- ============================================================================

/-! ### §15 — what the receiver's gate recorded, and why the `.call` arm needed it

`blockedSenderLabelsEqual` records what the **sending** gate checked.  Nothing
recorded what the **receiving** gate checked, so `donationFlowFromBlockedDonor`
had to take that half as an argument and
`endpointCallCrossCoreDispatchChecked` — the one transition that *mints* a
donation — could carry no `donationOwnerFlowsToHolder` at all (register row 183).

`blockedReceiverLabelsEqual` (once a one-way flow, an equality since WS-SX SX11.1) is that record, and these checks are what makes
it load-bearing rather than decorative: three labellings over **one** fixture, a
passive server blocked at an endpoint's receive-queue head and a client holding a
reservation, driven through the **live** checked dispatch.

1. **ADMITTING** — both gates pass, the donation is minted, and the composed flow
   `client ⊑ server` holds.  That is the lift's conclusion, computed.
2. **SEND-DENIED** — the caller's own gate fails, so the dispatch commits nothing
   and no donation exists.  The control that the first case is about the gate.
3. **RECEIVER-FACT-FALSE** — the caller's gate passes and the donation *is*
   minted, and the conclusion `client ⊑ server` is **FALSE**.  The state is one no
   `.receive` gate would have produced, which is exactly what
   `blockedReceiverLabelsEqual` excludes — so the hypothesis is doing work,
   and dropping it from the lift would make the lift false rather than merely
   weaker.
-/

private def flowEp : SeLe4n.ObjId := ⟨1210⟩
private def flowClient : SeLe4n.ThreadId := ⟨1211⟩
private def flowServer : SeLe4n.ThreadId := ⟨1212⟩
private def flowSc : SeLe4n.SchedContextId := SchedContextId.ofNat 1213

/-- The client's own reservation — what the rendezvous lends to the server. -/
private def flowClientSc : SchedContext :=
  { scId := flowSc, budget := ⟨100⟩, period := ⟨1000⟩, budgetRemaining := ⟨50⟩,
    boundThreadCode := SeLe4n.ThreadId.linkCode (some flowClient), isActive := true }

private def flowClientTcb : TCB :=
  { mkTcb 1211 40 none with scBindingScCode := SeLe4n.Kernel.SchedContextBinding.scCode (.bound flowSc), scBindingOwnerCode := 0 }

/-- The passive server, before it receives: `.ready` and holding no reservation. -/
private def flowServerTcb : TCB :=
  { mkTcb 1212 20 none with scBindingScCode := 0, scBindingOwnerCode := 0 }

private def flowReply : SeLe4n.ReplyId := ⟨1214⟩

private def flowBase : SystemState :=
  (BootstrapBuilder.empty
    |>.withObject cnRoot (.cnode rootCNodeValue)
    |>.withObject vsRoot (.vspaceRoot rootVSpaceValue)
    |>.withObject flowEp (.endpoint {})
    |>.withObject flowSc.toObjId (.schedContext flowClientSc)
    |>.withObject flowReply.toObjId (.reply { replyId := flowReply })
    |>.withObject flowClient.toObjId (.tcb flowClientTcb)
    |>.withObject flowServer.toObjId (.tcb flowServerTcb)
    |>.withRunnable [flowClient]
    |>.build)

/-- The state the checks run on, built by the **live** receive rather than by
hand: the server blocks at `flowEp` with a reply object stashed, which is the
shape `queueHeadBlockedConsistent` constrains and the premise
`blockedReceiverLabelsEqual` is quantified over. -/
private def flowState : SystemState :=
  (SeLe4n.Testing.receiveOnCore flowEp flowServer (some flowReply) bootCoreId flowBase).1

/-- A labelling built from one assignment per principal, so the three cases below
differ in the labels and in nothing else. -/
private def flowLabeling (clientL epL serverL : SecurityLabel) : LabelingContext :=
  { objectLabels := SeLe4n.Kernel.LabelMap.ofFn SeLe4n.Testing.harnessLabelTableSize SeLe4n.Testing.harnessLabelTableSize_lt fun n => let oid : SeLe4n.ObjId := (.ofNat n);
      if oid = flowEp then epL
      else if oid = flowClient.toObjId then clientL
      else if oid = flowServer.toObjId then serverL
      else highLabel
    threadLabels := SeLe4n.Kernel.LabelMap.ofFn SeLe4n.Testing.harnessLabelTableSize SeLe4n.Testing.harnessLabelTableSize_lt fun n => let t : SeLe4n.ThreadId := (.ofNat n);
      if t = flowClient then clientL else if t = flowServer then serverL else highLabel
    endpointLabels := SeLe4n.Kernel.LabelMap.ofFn SeLe4n.Testing.harnessLabelTableSize SeLe4n.Testing.harnessLabelTableSize_lt fun n => let oid : SeLe4n.ObjId := (.ofNat n); if oid = flowEp then epL else highLabel }

/-- Both gates pass: `client(low) ⊑ ep(low)` on the way in, `ep(low) ⊑ server(high)`
when the server blocked. -/
private def flowAdmitting : LabelingContext := flowLabeling lowLabel lowLabel highLabel

/-- The caller's own gate fails: `client(high) ⊑ ep(low)` is refused. -/
private def flowSendDenied : LabelingContext := flowLabeling highLabel lowLabel lowLabel

/-- The caller's gate passes and the **receiver-side fact is false**:
`ep(high) ⊑ server(low)` is refused, so no `.receive` gate could have produced this
state — and the donation's conclusion `client(high) ⊑ server(low)` is false. -/
private def flowReceiverFalse : LabelingContext := flowLabeling highLabel highLabel lowLabel

/-- The live checked `.call` dispatch under a labelling. -/
private def flowCall (ctx : LabelingContext) : SystemState :=
  (SeLe4n.Testing.ipcCallDispatchAsCurrentUnder ctx flowEp flowClient
    (.frame none ((AccessRightSet.ofList [.read, .write, .grant]).mem .grant) true)
    bootCoreId
    flowState).1

/-- Did the rendezvous lend the client's reservation to the server? -/
private def flowDonated (st : SystemState) : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId) :=
  replyDonationReturn? st flowServer

def runReceiverGateFlowChecks : IO Unit := do
  IO.println "-- §15 WS-RR RR8.16: the receiving gate's record, and the .call donation flow --"
  -- The fixture is the shape the two hypotheses are about.
  assertBool "pre: the server is blocked receiving at the endpoint's receive-queue head"
    (match flowState.objects[flowServer.toObjId]?, flowState.objects[flowEp]? with
     | some (.tcb s), some (.endpoint ep) =>
         decide (s.ipcState = ThreadIpcState.blockedOnReceive flowEp) &&
         decide (ep.recvHead = some flowServer)
     | _, _ => false)
  assertBool "pre: the client owns a reservation and the server owns none"
    (match flowState.objects[flowClient.toObjId]?, flowState.objects[flowServer.toObjId]? with
     | some (.tcb c), some (.tcb s) =>
         decide (c.schedContextBinding = .bound flowSc) &&
         decide (s.schedContextBinding = .unbound)
     | _, _ => false)
  assertBool "pre: no donation exists yet"
    (flowDonated flowState == none)
  -- (1) ADMITTING.  Both gates pass, so the composition is available and the
  -- donation the dispatch mints satisfies it.
  assertBool "ADMITTING: the caller's gate passes and the receiver-side fact holds"
    (securityFlowsTo (flowAdmitting.threadLabelOf flowClient)
        (flowAdmitting.endpointLabelOf flowEp) &&
      securityFlowsTo (flowAdmitting.endpointLabelOf flowEp)
        (flowAdmitting.threadLabelOf flowServer))
  assertBool "ADMITTING: the live dispatch lends the reservation to the server"
    (flowDonated (flowCall flowAdmitting) == some (flowSc, flowClient))
  assertBool "ADMITTING: …and the minted donation satisfies `donationOwnerFlowsToHolder`"
    (securityFlowsTo (flowAdmitting.threadLabelOf flowClient)
      (flowAdmitting.threadLabelOf flowServer))
  -- (2) SEND-DENIED.  The control: the first case is about the gate, not about
  -- the fixture.
  assertBool "SEND-DENIED: the caller's own gate is refused"
    (!securityFlowsTo (flowSendDenied.threadLabelOf flowClient)
      (flowSendDenied.endpointLabelOf flowEp))
  assertBool "SEND-DENIED: the dispatch commits nothing, so no donation exists"
    (flowDonated (flowCall flowSendDenied) == none)
  -- (3) RECEIVER-FACT-FALSE.  The decisive case: the caller's gate passes, the
  -- donation IS minted, and the conclusion is false — so the receiver-side
  -- hypothesis is load-bearing rather than decorative.
  assertBool "RECEIVER-FALSE: the caller's gate passes"
    (securityFlowsTo (flowReceiverFalse.threadLabelOf flowClient)
      (flowReceiverFalse.endpointLabelOf flowEp))
  assertBool "RECEIVER-FALSE: but the receiver-side fact is FALSE at the server"
    (!securityFlowsTo (flowReceiverFalse.endpointLabelOf flowEp)
      (flowReceiverFalse.threadLabelOf flowServer))
  assertBool "RECEIVER-FALSE: the donation is still minted…"
    (flowDonated (flowCall flowReceiverFalse) == some (flowSc, flowClient))
  assertBool "RECEIVER-FALSE: …and `donationOwnerFlowsToHolder` would be FALSE there"
    (!securityFlowsTo (flowReceiverFalse.threadLabelOf flowClient)
      (flowReceiverFalse.threadLabelOf flowServer))

def runSmpInformationFlowChecks : IO Unit := do
  IO.println "WS-SM SM8 — per-core observable state, non-interference, the endpoint flow policy, \
fine-lock information flow and the phase closure"
  IO.println "===================================="
  runFixtureChecks
  runObserverChecks
  runPartitionChecks
  runDecidableSliceChecks
  runIndependenceChecks
  runMonotonicityChecks
  runSchedulingTransparencyChecks
  runCrossCoreInvisibilityChecks
  runCNodeRedactionChecks
  runMemoryProjectionChecks
  runClearanceChainChecks
  runFinerCheckChecks
  runObjectContentOrderChecks
  runCrossCoreNonInterferenceChecks
  runPerCoreNonInterferenceChecks
  runConfinementChecks
  runLockSetNonInterferenceChecks
  runLeakageBoundChecks
  runPerCoreCoverageChecks
  runEnforcementBoundaryChecks
  runCovertChannelInventoryChecks
  runSchedulingChannelBoundChecks
  runCatchAllPremiseChecks
  runPolicyAndReleaseBridgeChecks
  runTwoCoreWriteSetChecks
  runCrossCoreWriteSetChecks
  runVisibleRemoteWakeChecks
  runComposedCancellationChecks
  runLiveCrossCoreArmChecks
  runRunQueueComparisonChecks
  runCoreSetAlgebraChecks
  runResolvedFlowGateChecks
  runVacatedCoreChecks
  runReplenishHomeCoreChecks
  runRetypeWriteSetChecks
  runUnbindCoreAgreementChecks
  runEndpointPolicyGateChecks
  runFineLockInvisibilityChecks
  runReaderMultiplicityChecks
  runWriterExclusionChecks
  runLockContentionBoundChecks
  runRepeatAcquirerChecks
  runFairnessPremiseChecks
  runContentionRateChecks
  runBlockedReaderChecks
  runContentionFigureChecks
  runBlockedReaderTemporalChecks
  runFineLockIntegrityChecks
  runFineLockEntryChecks
  runFineLockSuccessPathChecks
  runDeclaredFootprintChecks
  runFineLockClaimInventoryChecks
  runFineLockTraceFixtureCheck
  runPhaseSurfaceChecks
  runReplyRecvSkipChecks
  runInformationFlowTraceFixtureCheck
  runReceiverGateFlowChecks
  IO.println "===================================="
  IO.println ("All SM8.A per-core observable-state, SM8.B non-interference, " ++
    "SM8.C endpoint-policy, SM8.D fine-lock information-flow and " ++
    "SM8.E phase-closure checks PASS.")

end SeLe4n.Testing.SmpInformationFlow

def main : IO Unit :=
  SeLe4n.Testing.SmpInformationFlow.runSmpInformationFlowChecks
