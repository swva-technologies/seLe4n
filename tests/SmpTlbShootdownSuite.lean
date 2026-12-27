-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.TlbShootdown
import SeLe4n.Kernel.Architecture.TlbShootdownProtocol
import SeLe4n.Kernel.Architecture.TlbShootdownWait
import SeLe4n.Kernel.Architecture.TlbShootdownLockSet
-- SM7.C: the per-core TLB model (§5 scenario groups + §1 anchors below).
import SeLe4n.Kernel.Architecture.PerCoreTlbModel
-- SM7.E.4: the sharing-domain dispatcher (`SharingDomain.toTag`) the
-- cross-cluster mock (§7) pins as the ONLY thing a multi-cluster port changes.
import SeLe4n.Kernel.Architecture.TlbiForSharing
import SeLe4n.Kernel.Lifecycle.Operations.RetypeWrappers
import SeLe4n.Kernel.SyscallDispatchEntry
import SeLe4n.Kernel.Concurrency.Runtime
-- SM7.B completion cut: §4.10 drives the live `.vspaceUnmap` syscall
-- through the full public dispatch (CSpace resolution + authority gate
-- + shootdown posting).
import SeLe4n.Kernel.API
import SeLe4n.Model.State
import SeLe4n.Platform.RPi5.Contract
import SeLe4n.Testing.StateBuilder
import SeLe4n.Testing.HardwareCaches
import SeLe4n.Testing.SpecCopies

/-!
# WS-SM SM7.A + SM7.B — TLB shootdown descriptor, state + protocol suite

Tier-2 (runtime) + Tier-3 (surface anchor) coverage for the WS-SM Phase
SM7.A "Shootdown descriptor + state", SM7.B "Shootdown protocol", and
SM7.C "Per-core TLB model" deliverables
(WS-SM SM7 §5, sub-tasks SM7.A.1–A.6,
SM7.B.1–B.12, and SM7.C.1–C.8).  The SM7.C per-core-TLB-model scenario
groups are §5.1–§5.2 (SM7.E.1): the accessors / local ops
(`tlbInsertOnCore` / `tlbInvalidateOnCore`) exposing the SMP staleness
hazard, and the cross-core `tlbInvalidateOnAllCores` broadcast realising
Theorem 3.3.1 (`tlbShootdown_invalidates_perCore`) + the
`tlbConsistency_cross_subsystem` capstone on the mounted `perCoreTlb`.

* **§1 Surface anchors** — every public SM7.A symbol resolves at
  elaboration time (rename/removal fails the build).
* **§2 Elaboration-time examples** — decidable examples + theorem
  application witnesses for the headline SM7.A facts (quiescent boot
  state, capacity bound, FIFO append, fold-to-`allAcked`).
* **§3 Runtime assertions** — `lake exe smp_tlb_shootdown_suite`
  exercises the actual `enqueueShootdown` / `drainShootdowns` /
  `acknowledgeShootdown` / `beginShootdownRound` computations on the
  SM7.A scenarios: descriptor operand round-trips, the quiescent boot
  state, FIFO enqueue + cross-core framing, the fail-closed capacity
  bound, exhaustive drains, the ack-round lifecycle, and a full
  4-core state-level shootdown round trip.
-/

namespace SeLe4n.Testing.SmpTlbShootdown

open SeLe4n.Model
open SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency

-- ============================================================================
-- §1  Surface anchors (Tier-3): every SM7.A public symbol resolves
-- ============================================================================

-- SM7.A.1 descriptor:
#check @TlbShootdownDescriptor
#check @TlbShootdownDescriptor.op
#check @TlbShootdownDescriptor.initiator

-- SM7.A.2 + SM7.A.3 state, boot state, path-a accessors:
#check @TlbShootdownState
#check @TlbShootdownState.pendingShootdowns
#check @TlbShootdownState.shootdownAck
#check @TlbShootdownState.initial
#check @TlbShootdownState.pendingOnCore
#check @TlbShootdownState.ackOnCore
#check @TlbShootdownState.setPendingOnCore
#check @TlbShootdownState.setAckedGenOnCore

-- SM7.A.2 store/load reduction algebra + extensionality:
#check @TlbShootdownState.setPendingOnCore_pendingOnCore_self
#check @TlbShootdownState.setPendingOnCore_pendingOnCore_ne
#check @TlbShootdownState.setPendingOnCore_ackOnCore
#check @TlbShootdownState.setAckedGenOnCore_ackedGenOnCore_self
#check @TlbShootdownState.setAckedGenOnCore_ackedGenOnCore_ne
#check @TlbShootdownState.setAckedGenOnCore_pendingOnCore
#check @TlbShootdownState.ext_perCore
#check @TlbShootdownState.initial_pendingOnCore
#check @TlbShootdownState.initial_ackOnCore

-- SM7.A.6 capacity bound + invariants:
#check @maxPendingPerCore
#check @maxPendingPerCore_pos
#check @pendingBounded
#check @allAcked
#check @shootdownQuiescent
#check @initial_pendingBounded
#check @initial_allAcked
#check @initial_shootdownQuiescent

-- SM7.A.4 enqueueShootdown + theorems:
#check @enqueueShootdown
#check @enqueueShootdown_isSome_iff
#check @enqueueShootdown_eq_none_iff
#check @enqueueShootdown_eq_none_of_full
#check @enqueueShootdown_pending_target
#check @enqueueShootdown_mem
#check @enqueueShootdown_length
#check @enqueueShootdown_frame_pending
#check @enqueueShootdown_frame_ack
#check @enqueueShootdown_preserves_pendingBounded

-- SM7.A.5 drainShootdowns + theorems:
#check @drainShootdowns
#check @drainShootdowns_fst
#check @mem_drainShootdowns_fst_iff
#check @drainShootdowns_pending_self
#check @drainShootdowns_frame_pending
#check @drainShootdowns_frame_ack
#check @drainShootdowns_preserves_pendingBounded
#check @drainShootdowns_drain_twice
#check @enqueueShootdown_isSome_after_drain
#check @drainShootdowns_after_enqueue

-- SM7.A.3 acknowledgment ops + round initialization:
#check @acknowledgeShootdown
#check @acknowledgeShootdown_ackOnCore_self
#check @acknowledgeShootdown_ackOnCore_ne
#check @acknowledgeShootdown_frame_pending
#check @acknowledgeShootdown_preserves_pendingBounded
#check @acknowledgeShootdown_monotone
#check @foldl_acknowledgeShootdown_monotone
#check @foldl_acknowledgeShootdown_sets
#check @allCores_foldl_acknowledgeShootdown_allAcked
#check @beginShootdownRound
#check @beginShootdownRound_ackOnCore_initiator
#check @beginShootdownRound_ackOnCore_target
#check @beginShootdownRound_ackOnCore_iff
#check @beginShootdownRound_frame_pending
#check @beginShootdownRound_preserves_pendingBounded

-- SM7.A completion cut — pure operand module (extracted from
-- TlbiForSharing; fully-qualified names unchanged):
#check @TlbInvalidation
#check @TlbInvalidation.toOpTag
#check @TlbInvalidation.toAsid
#check @TlbInvalidation.toVaddr
#check @TlbInvalidation.toOpTag_in_range
#check @TlbInvalidation.toOpTag_distinct_constructors

-- SM7.A completion cut — capacity sufficiency for a serialised round:
#check @enqueueShootdown_isSome_of_empty
#check @foldlM_enqueueShootdown_isSome
#check @foldlM_enqueueShootdown_frame_ack
#check @foldlM_enqueueShootdown_frame_pending

-- SM7.A completion cut — overflow-coalescing enqueue:
#check @enqueueShootdownOrCoalesce
#check @enqueueShootdownOrCoalesce_eq_enqueue
#check @enqueueShootdownOrCoalesce_of_full
#check @enqueueShootdownOrCoalesce_request_covered
#check @enqueueShootdownOrCoalesce_pending_covered
#check @enqueueShootdownOrCoalesce_preserves_pendingBounded
#check @enqueueShootdownOrCoalesce_frame_pending
#check @enqueueShootdownOrCoalesce_frame_ack

-- SM7.A audit cut — the global round-lock seam (the round-serialisation
-- contract's serialiser):
#check @ShootdownRoundLockId
#check @ShootdownRoundLockId.singleton

-- SM7.A PR #838 review P1 — target-masked round open (offline cores
-- born-acknowledged) + masked capstone:
#check @beginShootdownRoundFor
#check @beginShootdownRoundFor_ackOnCore_iff
#check @beginShootdownRoundFor_frame_pending
#check @beginShootdownRoundFor_preserves_pendingBounded
#check @beginShootdownRoundFor_allCores_eq
#check @foldl_setAckedGen_ackedGenOnCore
#check @foldl_setAckedGen_pendingOnCore
#check @beginRoundFor_foldlM_enqueueShootdown_isSome
#check @shootdownRoundFor_restores_quiescent

-- SM7.A completion cut — round-level composition + the quiescence
-- capstone:
#check @completeShootdownOnCore
#check @completeShootdownOnCore_eq
#check @completeShootdownOnCore_pendingOnCore_self
#check @completeShootdownOnCore_ackOnCore_self
#check @completeShootdownOnCore_frame_pending
#check @completeShootdownOnCore_frame_ack
#check @foldl_completeShootdownOnCore_pendingOnCore
#check @foldl_completeShootdownOnCore_ackOnCore
#check @beginRound_foldlM_enqueueShootdown_isSome
#check @shootdownRound_restores_quiescent

-- SM7.A completion cut — per-core pending-queue lock identifier (the
-- SM7.B.7 seam):
#check @ShootdownQueueLockId
#check @ShootdownQueueLockId.core
#check @ShootdownQueueLockId.le_refl
#check @ShootdownQueueLockId.le_trans
#check @ShootdownQueueLockId.le_antisymm
#check @ShootdownQueueLockId.le_total
#check @ShootdownQueueLockId.lt_or_gt_of_ne

-- SM7.A completion cut — SystemState mount (the plan §4.1
-- "ConcurrencyState" placement) + default-state theorems:
#check @SeLe4n.Model.SystemState.tlbShootdown
#check @SeLe4n.Model.default_tlbShootdown_initial
#check @SeLe4n.Model.default_tlbShootdown_quiescent
#check @SeLe4n.Model.default_tlbShootdown_pendingBounded

-- SM7.A completion cut — FFI seam (Rust SHOOTDOWN_ACK realisation):
#check @SeLe4n.Platform.FFI.ffiShootdownAckRound
#check @SeLe4n.Platform.FFI.ffiShootdownSelfServiceRound
#check @SeLe4n.Kernel.Concurrency.shootdownAckRound
#check @SeLe4n.Kernel.Concurrency.shootdownSelfServiceRound
#check @SeLe4n.Kernel.Concurrency.shootdownAckRound_eq_ffi
#check @SeLe4n.Kernel.Concurrency.shootdownSelfServiceRound_eq_ffi
#check @SeLe4n.Kernel.Concurrency.shootdownAck_ffi_core_in_range

-- SM7.B — invalidation-effect semantics + encoders:
#check @tlbEntryMatches
#check @applyTlbInvalidation
#check @mem_applyTlbInvalidation_iff
#check @applyTlbInvalidation_removes
#check @applyTlbInvalidation_preserves_other
#check @applyTlbInvalidation_idempotent
#check @applyTlbInvalidation_vmalle1
#check @applyTlbInvalidations
#check @applyTlbInvalidations_removes
#check @encodePageInvalidation
#check @encodeAsidInvalidation
#check @encodePageInvalidation_matches
#check @encodeAsidInvalidation_matches

-- SM7.B.1 + B.2 — local invalidation, target set, broadcast:
#check @tlbShootdownLocal
#check @tlbShootdownLocal_frame
#check @tlbShootdownLocal_removes
#check @shootdownTargets
#check @mem_shootdownTargets_iff
#check @initiator_not_mem_shootdownTargets
#check @shootdownTargets_cover
#check @shootdownTargets_nodup
#check @tlbShootdownBroadcast
#check @tlbShootdownBroadcast_isSome_of_quiescent
#check @tlbShootdownBroadcast_sgis
#check @tlbShootdownBroadcast_sgis_kind
#check @tlbShootdownBroadcast_frame
#check @tlbShootdownBroadcast_posts_singleton
#check @tlbShootdownBroadcast_ack_iff
#check @tlbShootdownBroadcast_preserves_pendingBounded

-- SM7.B.3 — the .tlbShootdownReq handler transitions:
#check @tlbShootdownDrainOnCore
#check @tlbShootdownAckOnCore
#check @handleTlbShootdownReqOnCore
#check @handleTlbShootdownReqOnCore_tlbShootdown_eq
#check @handleTlbShootdownReqOnCore_tlb_eq
#check @handleTlbShootdownReqOnCore_frame
#check @handleTlbShootdownReqOnCore_applies_posted_op
#check @handleTlbShootdownReqOnCore_idempotent

-- SM7.B.8 — round composition + Theorem 3.3.1:
#check @shootdownRound
#check @shootdownRound_isSome_of_quiescent
#check @shootdownRound_quiescent
#check @shootdownRound_allAcked
#check @shootdownRound_tlb_no_matching_entry
#check @setTlbViewOnCore
#check @shootdownRoundViews
#check @shootdownRoundViews_get
#check @tlbShootdownBroadcast_invalidatesAllCores
#check @tlbShootdownBroadcast_invalidates_unmap_target

-- SM7.B.12 — cross-cluster domain invariance:
#check @tlbShootdownBroadcastIn
#check @tlbShootdown_outer_correct

-- SM7.B.9 / B.10 — coalescing posting + shootdown-aware operations:
#check @postShootdownRoundCoalescing
#check @tlbShootdownBroadcastCoalescing
#check @tlbShootdownBroadcastCoalescing_eq_strict
#check @tlbShootdownBroadcastCoalescing_frame
#check @postShootdownRoundCoalescing_preserves_pendingBounded
#check @postShootdownRoundCoalescing_ack_iff
#check @postShootdownRoundCoalescing_covered
#check @withShootdownRound
#check @vspaceUnmapPageWithShootdown
#check @vspaceUnmapPageWithShootdown_error_iff
#check @vspaceUnmapPageWithShootdown_ok
#check @vspaceUnmapPageWithShootdown_posts
#check @vspaceMapPageCheckedWithShootdownFromState
#check @tlbFlushByPageWithShootdown

-- SM7.B.4 — release-acquire synchronization (vs the SM2.A model):
#check @AtomicLocation.shootdownAckOf
#check @AtomicLocation.shootdownAckOf_injective
#check @shootdownAck_release_acquire
#check @shootdownAckReleaseStore
#check @shootdownAckAcquireLoad
#check @shootdownAck_release_acquire_witness

-- SM7.B.5 + B.6 — wait-loop termination + timeout:
#check @ackMonotone
#check @ackMonotone_stable
#check @shootdown_wait_loop_terminates
#check @waitAllAckedFrom
#check @waitAllAckedBounded
#check @waitAllAckedFrom_some_spec
#check @waitAllAckedFrom_none_spec
#check @shootdown_timeout_handling
#check @waitAllAckedBounded_isSome
#check @shootdownWaitTimeoutTicks
#check @shootdownWaitTimeoutTicks_value

-- SM7.B.7 — the round's cross-domain lock-set:
#check @TlbShootdownLockId
#check @TlbShootdownLockId.object_lt_round
#check @TlbShootdownLockId.round_lt_queue
#check @TlbShootdownLockId.object_lt_queue
#check @TlbShootdownLockId.queue_lt_queue_iff
#check @lockSet_tlbShootdown
#check @allCores_pairwise_lt
#check @shootdownTargets_pairwise_lt
#check @lockSet_tlbShootdown_correct
#check @lockSet_tlbShootdown_nodup
#check @lockSet_tlbShootdown_round_mem
#check @lockSet_tlbShootdown_object_mem
#check @lockSet_tlbShootdown_queue_mem
#check @lockSet_tlbShootdown_covers_commit
#check @lockSet_tlbShootdown_length

-- SM7.B — runtime-seam diff recovery + live entry:
#check @shootdownPostedTargets
#check @mem_shootdownPostedTargets_iff
#check @shootdownPostedTargets_nil_of_none
#check @shootdownPostedBy
#check @shootdownPostedBy_iff
#check @shootdownPostedOps
#check @mem_shootdownPostedOps_iff_lanes
#check @SeLe4n.Kernel.shootdownSharingDomain
#check @SeLe4n.Kernel.acquireShootdownRoundLockServicingSelf
#check @SeLe4n.Kernel.completeShootdownRounds
#check @SeLe4n.Kernel.Concurrency.shootdownRoundLockTryAcquire
#check @SeLe4n.Kernel.Concurrency.shootdownRoundLockRelease
#check @SeLe4n.Kernel.Concurrency.shootdownWaitAllAcked
-- PR #854 review: the fail-closed barriers' actual stop.  `fatalHaltAll`
-- broadcasts the SM0.H `haltAll` SGI before parking, so the halt is
-- system-wide rather than a park of the core that detected the fault.
#check @SeLe4n.Kernel.Concurrency.fatalHaltAll
#check @SeLe4n.Kernel.haltFailClosed
#check @SeLe4n.Kernel.Concurrency.shootdownCoreOnline
#check @SeLe4n.Platform.FFI.ffiShootdownRoundLockTryAcquire
#check @SeLe4n.Platform.FFI.ffiShootdownRoundLockRelease
#check @SeLe4n.Platform.FFI.ffiShootdownWaitAllAcked
#check @SeLe4n.Platform.FFI.ffiShootdownOnlineMask

-- SM7.B completion cut — invariant-bundle carriage (`pendingBounded`,
-- the 12th `proofLayerInvariantBundle` conjunct) across every live
-- shootdown-aware transition:
#check @proofLayerInvariantBundle
#check @SeLe4n.Platform.Boot.emptyBoot_proofLayerInvariantBundle
#check @completeShootdownOnCore_preserves_pendingBounded
#check @tlbShootdownLocal_preserves_pendingBounded
#check @handleTlbShootdownReqOnCore_preserves_pendingBounded
#check @withShootdownRound_preserves_pendingBounded
#check @vspaceUnmapPageWithShootdown_preserves_pendingBounded
#check @vspaceMapPageCheckedWithShootdownFromState_preserves_pendingBounded
#check @tlbFlushByPageWithShootdown_preserves_pendingBounded
#check @SeLe4n.Model.storeObject_tlbShootdown_eq
#check @SeLe4n.Model.default_tlbShootdown_pendingBounded
#check @vspaceUnmapPageWithFlush_tlbShootdown_eq
#check @SeLe4n.Kernel.lifecyclePreRetypeCleanup_tlbShootdown_eq

-- SM7.B completion cut — handler commutativity + coalesced coverage +
-- diff characterization + coalescing-round capstones:
#check @applyTlbInvalidation_comm
#check @applyTlbInvalidations_comm
#check @completeShootdownOnCore_comm
#check @handleTlbShootdownReqOnCore_comm
#check @foldl_handleTlbShootdownReqOnCore_swap
#check @tlbEntryMatches_vmalle1
#check @applyTlbInvalidations_of_mem_vmalle1
#check @coveredQueueRetire_removes
#check @vspaceUnmapPageWithShootdown_remote_retire_removes
#check @shootdownPostedTargets_coalescing_of_quiescent
#check @coalescingRound_restores_quiescent
#check @coalescingRound_allAcked
#check @mem_adapterFlushTlbByVAddr_of_mem_applyTlbInvalidation_encodePage
#check @mem_adapterFlushTlbByAsid_of_mem_applyTlbInvalidation_encodeAsid

-- SM7.B completion cut — least-index wait + round-lock CAS model +
-- publication witnesses:
#check @waitAllAckedFrom_first
#check @waitAllAckedBounded_least
#check @shootdown_wait_loop_terminates_least
#check @AtomicLocation.shootdownRoundLockAt
#check @AtomicLocation.shootdownRoundLockAt_ne_shootdownAckOf
#check @roundLockTryAcquire
#check @roundLockRelease
#check @roundLockTryAcquire_success_iff
#check @roundLockTryAcquire_post_held
#check @roundLockTryAcquire_mutex
#check @roundLockTryAcquire_after_release
#check @shootdownRoundLockReleaseStore
#check @shootdownRoundLockAcquireCas
#check @shootdownAck_release_acquire
#check @shootdownRoundLock_release_acquire_witness
#check @shootdownAck_release_acquire_multi_pair_witness

-- SM7.B completion cut — remap-only map rounds + operand collapse +
-- entry-surface constants:
#check @vspaceHasTranslation
#check @vspaceMapPageCheckedWithShootdownFromState_fresh_inert
#check @vspaceMapPageCheckedWithFlushFromState_ok_fresh
#check @vspaceMapPageCheckedWithShootdownFromState_never_posts
#check @vspaceMapPageCheckedWithShootdownFromState_remap_posts
#check @collapseShootdownOps
#check @collapseShootdownOps_effect_eq
#check @collapseShootdownOps_no_vmalle1
#check @SeLe4n.Kernel.completeShootdownRounds_nil
#check @SeLe4n.Kernel.shootdownRoundLockAcquireFuel
#check @SeLe4n.Kernel.shootdownRoundLockAcquireFuel_value
#check @SeLe4n.Kernel.shootdownSharingDomain_rpi5
#check @SeLe4n.Kernel.Concurrency.shootdownOnlineMask
#check @SeLe4n.Kernel.Concurrency.coreOnlineInMask
#check @SeLe4n.Kernel.Concurrency.shootdownCoreOnline_eq_mask_test

-- SM7.B debt-closure cut — per-descriptor handler operand mailbox (debt (1))
-- + the withLockSet pendingBounded carriage slice (debt (5)); the bracket's
-- kernel state is its action's by `rfl` (`withLockSet_fst_kernel`):
#check @SeLe4n.Kernel.Concurrency.withLockSet_fst_kernel
#check @SeLe4n.Kernel.publishShootdownLanes
#check @SeLe4n.Kernel.tlbiShootdownLanes
#check @SeLe4n.Kernel.laneSlotOpTag
#check @SeLe4n.Kernel.laneSlotOpTag_eq
#check @SeLe4n.Kernel.Concurrency.shootdownPublishBegin
#check @SeLe4n.Kernel.Concurrency.shootdownPublishSlot
#check @SeLe4n.Kernel.Concurrency.shootdownPublishCommit
#check @SeLe4n.Platform.FFI.ffiShootdownPublishBegin
#check @SeLe4n.Platform.FFI.ffiShootdownPublishSlot
#check @SeLe4n.Platform.FFI.ffiShootdownPublishCommit

-- SM7.C.1 per-core TLB mount + accessors (SM4.B path-a discipline):
#check @SeLe4n.Model.SystemState.perCoreTlb
#check @SeLe4n.Model.default_perCoreTlb
#check @tlbOnCore
#check @setTlbOnCore
#check @setTlbOnCore_tlbOnCore_self
#check @setTlbOnCore_tlbOnCore_ne
#check @default_tlbOnCore
-- SM7.C.2 tlbInsertOnCore (hardware translation walker):
#check @tlbInsertOnCore
#check @tlbInsertOnCore_mem
#check @tlbInsertOnCore_tlbOnCore_ne
#check @tlbInsertOnCore_of_mem
#check @tlbInsertOnCore_idem
#check @mem_tlbInsertOnCore_self
-- SM7.C.3 tlbInvalidateOnCore (local, this-core invalidation):
#check @tlbInvalidateOnCore
#check @tlbInvalidateOnCore_removes
#check @tlbInvalidateOnCore_tlbOnCore_ne
#check @tlbInvalidateOnCore_subset
-- SM7.C.4 tlbInvalidateOnAllCores (cross-core broadcast via the protocol):
#check @tlbInvalidateOnAllCores
#check @tlbInvalidateOnAllCores_spec
#check @tlbInvalidateOnAllCores_perCoreTlb
#check @tlbInvalidateOnAllCores_sgis
#check @tlbInvalidateOnAllCores_objects
#check @tlbInvalidateOnAllCores_asidPools
#check @tlbInvalidateOnAllCores_isSome_of_quiescent
-- SM7.C.5 tlbInvalidationConsistent_perCore (the per-core TLB invariant,
-- the 13th proofLayerInvariantBundle conjunct):
#check @tlbInvalidationConsistent_perCore
#check @default_tlbInvalidationConsistent_perCore
#check @tlbInvalidationConsistent_perCore_bootCore
#check @tlbConsistent_of_subset_of_state_frame
#check @tlbInvalidateOnCore_preserves_tlbInvalidationConsistent_perCore
-- SM7.C.6 tlbShootdown_invalidates_perCore (Theorem 3.3.1, mounted):
#check @tlbShootdown_invalidates_perCore
-- SM7.C.7 tlbConsistency_cross_subsystem (the memory-subsystem capstone):
#check @tlbConsistency_cross_subsystem
-- SM7.C: the 13th proofLayerInvariantBundle conjunct is live:
#check @SeLe4n.Platform.Boot.emptyBoot_proofLayerInvariantBundle
-- SM7.C completeness: insert-preservation (the walker half of the safety
-- story), the total coalescing form, and the runtime-decidable checker:
#check @tlbInsertOnCore_preserves_tlbInvalidationConsistent_perCore
#check @tlbInvalidateOnAllCoresCoalescing
#check @tlbInvalidateOnAllCoresCoalescing_eq_strict
-- SM7.F (PR #844 review-3): the faithful coalescing view (full flush on overflow):
#check @shootdownRoundViewsCoalescing
#check @shootdownRoundViewsCoalescing_eq_shootdownRoundViews
#check @foldlM_enqueueShootdown_pre_lt
-- SM7.C operational layer (the per-core drain the live seam runs):
#check @handleTlbShootdownReqOnCorePerCore
#check @handleTlbShootdownReqOnCorePerCore_tlb_eq
#check @handleTlbShootdownReqOnCorePerCore_tlbShootdown_eq
#check @handleTlbShootdownReqOnCorePerCore_applies_posted_op
#check @tlbShootdownLocalPerCore
#check @foldl_handleTlbShootdownReqOnCorePerCore_perCoreTlb
#check @foldl_handleTlbShootdownReqOnCorePerCore_agrees
#check @shootdownRoundPerCore
#check @shootdownRoundPerCore_perCoreTlb
#check @shootdownRoundPerCore_tlb_eq
#check @shootdownRoundPerCore_invalidates_perCore
#check @shootdownRoundPerCore_preserves_tlbInvalidationConsistent_perCore
-- SM7.C live catch-up incl. the initiator's own drain (PR #844 P1) + the
-- operative cross-subsystem capstone (PR #844 P2):
#check @drainInitiatorPerCoreView
#check @drainInitiatorPerCoreView_tlbOnCore_self
#check @drainInitiatorPerCoreView_tlbOnCore_ne
#check @drainInitiatorPerCoreView_preserves_tlbInvalidationConsistent_perCore
#check @foldl_handleTlbShootdownReqOnCorePerCore_tlbOnCore_notMem
#check @foldl_handleTlbShootdownReqOnCorePerCore_preserves_consistent
#check @shootdownCatchUpPerCore
#check @shootdownCatchUpPerCore_agrees_singleView
#check @shootdownCatchUpPerCore_initiator_view
#check @shootdownCatchUpPerCore_preserves_tlbInvalidationConsistent_perCore
#check @shootdownRoundPerCore_cross_subsystem
-- SM7.F.3: round-generation-tagged descriptors — a commit's catch-up drains
-- ONLY the rounds its own commit opened, so a concurrently-posted round's
-- work survives for its own catch-up (the SM7.B v0.32.79 fidelity debt):
#check @SeLe4n.Kernel.Architecture.roundDescriptor
#check @SeLe4n.Kernel.Architecture.roundDescriptor_generation
#check @SeLe4n.Kernel.Architecture.roundDescriptor_generation_eq_opened
#check @ShootdownLanes
#check @ShootdownLanes.view
#check @ShootdownLanes.enqueue
#check @ShootdownLanes.clear
#check @ShootdownLanes.clearFrom
#check @TlbShootdownState.openedThroughOnCore
#check @SeLe4n.Kernel.Architecture.drainShootdownsFrom
#check @SeLe4n.Kernel.Architecture.drainShootdownsFrom_fst
#check @SeLe4n.Kernel.Architecture.mem_drainShootdownsFrom_fst_iff
#check @SeLe4n.Kernel.Architecture.drainShootdownsFrom_preserves_foreign
#check @SeLe4n.Kernel.Architecture.drainShootdownsFrom_drains_own
#check @SeLe4n.Kernel.Architecture.drainShootdownsFrom_preserves_pendingBounded
#check @SeLe4n.Kernel.Architecture.drainShootdownsFrom_eq_drainShootdowns
#check @SeLe4n.Kernel.Architecture.completeShootdownOnCoreFrom
#check @SeLe4n.Kernel.Architecture.completeShootdownOnCoreFrom_preserves_foreign
#check @SeLe4n.Kernel.Architecture.completeShootdownOnCoreFrom_not_acks_foreign
#check @SeLe4n.Kernel.Architecture.completeShootdownOnCoreFrom_eq_complete
#check @SeLe4n.Kernel.Architecture.beginShootdownRoundFor_roundGeneration
#check @SeLe4n.Kernel.Architecture.beginShootdownRoundFor_roundGeneration_gt
#check @handleTlbShootdownReqOnCoreFrom
#check @handleTlbShootdownReqOnCoreFrom_tlbShootdown_eq
#check @handleTlbShootdownReqOnCoreFrom_tlb_eq
#check @handleTlbShootdownReqOnCoreFrom_eq_handle
#check @handleTlbShootdownReqOnCoreFrom_preserves_foreign
#check @handleTlbShootdownReqOnCoreFrom_nothing_posted_tlb
#check @handleTlbShootdownReqOnCorePerCoreFrom
#check @handleTlbShootdownReqOnCorePerCoreFrom_eq_handle
#check @handleTlbShootdownReqOnCorePerCoreFrom_preserves_foreign
#check @handleTlbShootdownReqOnCorePerCoreFrom_preserves_tlbInvalidationConsistent_perCore
#check @foldl_handleTlbShootdownReqOnCorePerCoreFrom_preserves_foreign
#check @shootdownCatchUpPerCoreFrom
#check @shootdownCatchUpPerCoreFrom_eq_once
#check @shootdownCatchUpPerCoreFrom_eq_catchUp
#check @shootdownCatchUpPerCoreFrom_initiator_view
#check @shootdownCatchUpPerCoreFrom_preserves_foreign
#check @shootdownCatchUpPerCoreFrom_preserves_tlbInvalidationConsistent_perCore
-- The 12th `proofLayerInvariantBundle` conjunct (`pendingBounded`) carried
-- across the transition the live catch-up seam actually runs:
#check @handleTlbShootdownReqOnCoreFrom_preserves_pendingBounded
#check @handleTlbShootdownReqOnCorePerCore_preserves_pendingBounded
#check @handleTlbShootdownReqOnCorePerCoreFrom_preserves_pendingBounded
#check @foldl_handleTlbShootdownReqOnCorePerCoreFrom_preserves_pendingBounded
#check @shootdownCatchUpPerCore_preserves_pendingBounded
#check @shootdownCatchUpPerCoreFrom_preserves_pendingBounded
#check @shootdownCatchUpPerCoreFrom_preserves_ackBounded
#check @mem_shootdownPostedOps_iff
#check @SeLe4n.Kernel.Architecture.mem_eraseDups_of_mem
#check @SeLe4n.Kernel.Architecture.mem_of_mem_eraseDups
-- SM7.F.1: the translation-walk fill seam (perCoreTlb made fillable):
#check @tlbWalkEntry
#check @tlbWalkEntry_matches
#check @tlbFillOnCore
#check @tlbFillOnCore_frame
#check @tlbFillOnCore_tlbOnCore_ne
#check @tlbFillOnCore_preserves_tlbInvalidationConsistent_perCore
-- SM7.F.2: the pending-aware (honest) invariant — every cached entry consistent
-- OR covered by a pending shootdown descriptor for its core:
#check @tlbEntryConsistent
#check @tlbEntryOk
#check @tlbEntryOk_of_frame
#check @tlbEntryOk_of_frame_eq
#check @tlbEntryConsistent_of_frame
#check @tlbEntryConsistent_of_ok_of_quiescent
#check @applyTlbInvalidations_survivor_not_matched
-- SM7.F.2a: the initiator-atomic unmap seam + its preservation (PR #844 P2):
#check @vspaceUnmapPageWithShootdownPerCore
#check @vspaceUnmapPageWithShootdownPerCore_preserves_tlbInvalidationConsistent_perCore
#check @vspaceUnmapPageWithFlush_tlbEntryConsistent_frame
#check @SeLe4n.Kernel.Architecture.vspaceUnmapPageWithFlush_perCoreTlb_eq
#check @SeLe4n.Model.storeObject_perCoreTlb_eq
-- SM7.F (PR #844 review-3): the unmap never unbinds an ASID (resolution half
-- of the conjunction-form `tlbEntryConsistent`):
#check @SeLe4n.Kernel.Architecture.vspaceUnmapPage_resolveAsidRoot_isSome
-- SM7.C NI: a per-core TLB write is projection-invisible (no covert channel):
#check @SeLe4n.Kernel.perCoreTlb_write_preserves_projection
-- SM7.F.4(a)+(b)(ii): the initiator-atomic map seam + live fill + its
-- preservation, plus the map-side frames (perCoreTlb frame, ASID-resolution
-- preservation, conjunction-form entry-consistency frame):
#check @SeLe4n.Kernel.Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore
#check @SeLe4n.Kernel.Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore_preserves_tlbInvalidationConsistent_perCore
#check @SeLe4n.Kernel.Architecture.vspaceMapPageCheckedWithFlushFromState_tlbEntryConsistent_frame
#check @SeLe4n.Kernel.Architecture.vspaceMapPageCheckedWithFlushFromState_perCoreTlb_eq
#check @SeLe4n.Kernel.Architecture.vspaceMapPage_resolveAsidRoot_isSome
-- SM7.F.4(b)(i)/(a): the live dispatch routes both VSpace arms through the
-- per-core wrappers (the delegation theorems pin the exact call targets):
#check @SeLe4n.Kernel.dispatchWithCapChecked_vspaceUnmap_delegates
#check @SeLe4n.Kernel.dispatchWithCapChecked_vspaceMap_delegates
-- SM7.F.4(b)(iii)'s retype seam is RETIRED with the in-place retype
-- (WS-ZA ZA5.4 part 14): an object is made only by the carve, which writes no
-- translation in place, and the live `.untypedRetype` dispatch stands there:
#check @SeLe4n.Kernel.dispatchWithCapChecked_untypedRetype_delegates
-- The live catch-up fold's ORDER-INDEPENDENCE (the §6 stress group's
-- concurrency claim): SM7.B proved commutativity for the single-view handler,
-- but the live `completeShootdownRounds` seam folds the PER-CORE handler, so
-- the claim must hold for that one — otherwise the model's one deterministic
-- visit order would not represent every hardware interleaving.
#check @SeLe4n.Kernel.Architecture.setTlbOnCore_comm
#check @SeLe4n.Kernel.Architecture.handleTlbShootdownReqOnCore_setTlbOnCore_comm
#check @SeLe4n.Kernel.Architecture.handleTlbShootdownReqOnCorePerCore_comm
#check @SeLe4n.Kernel.Architecture.foldl_handleTlbShootdownReqOnCorePerCore_swap
-- The cross-cluster portability seam the §7 mock exercises: the domain-tagged
-- round, its state-identity, the FFI domain tag, and the barrier selector.
#check @SeLe4n.Kernel.Architecture.tlbShootdownBroadcastIn
#check @SeLe4n.Kernel.Architecture.tlbShootdown_outer_correct
#check @SeLe4n.Kernel.Concurrency.SharingDomain.toTag
#check @SeLe4n.Kernel.Concurrency.SharingDomain.toTag_injective
#check @SeLe4n.Kernel.Concurrency.dsbForSharing
#check @SeLe4n.Kernel.shootdownSharingDomain

-- ============================================================================
-- §2  Elaboration-time examples
-- ============================================================================

-- SM7.A.6: the capacity bound is the plan §4.1 literal.
example : maxPendingPerCore = 16 := rfl

-- SM7.A.2/A.3: the boot state is quiescent, fully acknowledged, and its
-- queues are what its lanes hold (theorem-application witnesses: the queues
-- and acknowledgments are proof-only, so no instance evaluates them).
example : shootdownQuiescent TlbShootdownState.initial :=
  initial_shootdownQuiescent
example : allAcked TlbShootdownState.initial := initial_allAcked
example : pendingBounded TlbShootdownState.initial := initial_pendingBounded

-- SM7.A.3: acknowledging every core reaches `allAcked` from ANY state —
-- the SM7.B.5 wait-loop-termination anchor applied to a worst-case
-- start (a fresh round opened by core 0, so three flags are down).
example :
    allAcked (allCores.foldl
      (fun s x => acknowledgeShootdown s x
        (beginShootdownRound TlbShootdownState.initial bootCoreId).roundGeneration)
      (beginShootdownRound TlbShootdownState.initial bootCoreId)) :=
  allCores_foldl_acknowledgeShootdown_allAcked _ (Nat.le_refl _)

-- SM7.A.4: enqueue-success is exactly the strict test on the initiator's lane.
example (st : TlbShootdownState) (c : CoreId) (d : TlbShootdownDescriptor) :
    (enqueueShootdown st c d).isSome ↔
      ((st.pendingOnCore c).filter (·.initiator = d.initiator)).length < laneSlots :=
  enqueueShootdown_isSome_iff st c d

-- SM7.A.5: draining a just-enqueued descriptor returns it FIFO-appended.
example {st st' : TlbShootdownState} {c : CoreId} {d : TlbShootdownDescriptor}
    (h : enqueueShootdown st c d = some st') :
    (drainShootdowns st' c).1 = st.pendingOnCore c ++ [d] :=
  drainShootdowns_after_enqueue h

-- SM7.A completion cut: a round's posting fold from a quiescent state
-- always succeeds (the formal plan-§4.1 capacity argument) …
example {st : TlbShootdownState} (hq : shootdownQuiescent st)
    (initiator : CoreId) {targets : List CoreId} (hnd : targets.Nodup)
    (d : TlbShootdownDescriptor) :
    (targets.foldlM (fun s c => enqueueShootdown s c d)
      (beginShootdownRound st initiator)).isSome :=
  beginRound_foldlM_enqueueShootdown_isSome hq initiator hnd d

-- … and a complete round restores quiescence (the SM7.A capstone), so
-- the *next* round's posting fold succeeds too — the induction that
-- keeps maxPendingPerCore sufficient forever.
example {st : TlbShootdownState} (hq : shootdownQuiescent st)
    (initiator : CoreId) {targets : List CoreId}
    (hcov : ∀ c : CoreId, c ≠ initiator → c ∈ targets)
    {d : TlbShootdownDescriptor} {posted : TlbShootdownState}
    (hpost : targets.foldlM (fun s c => enqueueShootdown s c d)
      (beginShootdownRound st initiator) = some posted) :
    shootdownQuiescent (targets.foldl completeShootdownOnCore posted) :=
  shootdownRound_restores_quiescent hq initiator hcov hpost

-- SM7.A completion cut: the coalescing enqueue keeps the capacity
-- invariant with no success hypothesis.
example {st : TlbShootdownState} (hB : pendingBounded st) (target : CoreId)
    (d : TlbShootdownDescriptor) :
    pendingBounded (enqueueShootdownOrCoalesce st target d) :=
  enqueueShootdownOrCoalesce_preserves_pendingBounded hB target d

-- SM7.A audit cut: the coalescing enqueue loses neither the new
-- request nor any previously queued descriptor.
example (st : TlbShootdownState) (target : CoreId)
    (d : TlbShootdownDescriptor) :
    ∀ dOld ∈ st.pendingOnCore target,
      dOld ∈ (enqueueShootdownOrCoalesce st target d).pendingOnCore target ∨
        ∃ d' ∈ (enqueueShootdownOrCoalesce st target d).pendingOnCore target,
          d'.op = TlbInvalidation.vmalle1 :=
  enqueueShootdownOrCoalesce_pending_covered st target d

-- SM7.A audit cut: the global shootdown-round lock is provably unique —
-- "at most one round in flight" is structural.
example (a b : ShootdownRoundLockId) : a = b :=
  ShootdownRoundLockId.singleton a b

-- SM7.A PR #838 review P1: a masked round (targets = the online
-- non-initiator cores) restores quiescence with NO coverage
-- hypothesis — offline cores are born-acknowledged, never waited on.
example {st : TlbShootdownState} (hq : shootdownQuiescent st)
    (initiator : CoreId) {targets : List CoreId}
    {d : TlbShootdownDescriptor} {posted : TlbShootdownState}
    (hpost : targets.foldlM (fun s c => enqueueShootdown s c d)
      (beginShootdownRoundFor st initiator targets) = some posted) :
    shootdownQuiescent (targets.foldl completeShootdownOnCore posted) :=
  shootdownRoundFor_restores_quiescent hq initiator hpost

-- SM7.A completion cut: the default SystemState mounts the quiescent
-- shootdown state (decidable + theorem forms).
example : SeLe4n.Model.SystemState.tlbShootdown default =
    TlbShootdownState.initial := SeLe4n.Model.default_tlbShootdown_initial
example : shootdownQuiescent (SeLe4n.Model.SystemState.tlbShootdown default) :=
  SeLe4n.Model.default_tlbShootdown_quiescent

-- SM7.A completion cut: the FFI seam's typed wrappers hand the Rust
-- side only in-range core ids (the fail-closed panic arm is
-- structurally unreachable).
example : ∀ c : CoreId, (UInt64.ofNat c.val).toNat < numCores :=
  SeLe4n.Kernel.Concurrency.shootdownAck_ffi_core_in_range

-- SM7.B.8: Theorem 3.3.1 applied — with full coverage no core's view
-- retains a covered entry (the plan §3.3 headline, as an application
-- witness).
example (views : SeLe4n.GhostVector SeLe4n.Model.TlbState numCores) (initiator : CoreId)
    (op : TlbInvalidation) (c : CoreId) {e : SeLe4n.Model.TlbEntry}
    (he : tlbEntryMatches op e = true) :
    e ∉ ((shootdownRoundViews views initiator (shootdownTargets initiator)
      op).get c).entries :=
  tlbShootdownBroadcast_invalidatesAllCores views initiator
    (shootdownTargets_cover initiator) op c he

-- SM7.B.8: the unmap instantiation — the caller's typed (asid, vaddr)
-- is gone from every core, unconditionally.
example (views : SeLe4n.GhostVector SeLe4n.Model.TlbState numCores) (initiator : CoreId)
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (c : CoreId)
    {e : SeLe4n.Model.TlbEntry} (hA : e.asid = asid) (hV : e.vaddr = vaddr) :
    e ∉ ((shootdownRoundViews views initiator (shootdownTargets initiator)
      (encodePageInvalidation asid vaddr)).get c).entries :=
  tlbShootdownBroadcast_invalidates_unmap_target views initiator asid vaddr
    c hA hV

-- SM7.B: a completed protocol round restores quiescence and reaches
-- the wait loop's exit condition.
example {st final : SeLe4n.Model.SystemState} {initiator : CoreId}
    {targets : List CoreId} {op : TlbInvalidation}
    (hq : shootdownQuiescent st.tlbShootdown)
    (h : shootdownRound st initiator targets op = some final) :
    allAcked final.tlbShootdown :=
  shootdownRound_allAcked hq h

-- SM7.B.4: the publication chain — the target's TLBI retirement
-- happens-before everything the initiator does after observing the ack.
example (t : MemoryTrace) {e_tlbi e_rel e_acq e_obs : MemoryEvent}
    (h₁ : sequencedBefore t e_tlbi e_rel)
    (h₂ : synchronizesWith t e_rel e_acq)
    (h₃ : sequencedBefore t e_acq e_obs) :
    happensBefore t e_tlbi e_obs :=
  shootdownAck_release_acquire t h₁ h₂ h₃

-- SM7.B.6: the bounded wait's verdict is exact in both directions.
example (fuel : Nat) (states : Nat → TlbShootdownState) :
    (∀ n : Nat, waitAllAckedBounded fuel states = some n →
      allAcked (states n) ∧ n < fuel) ∧
    (waitAllAckedBounded fuel states = none →
      ∀ j : Nat, j < fuel → ¬ allAcked (states j)) :=
  shootdown_timeout_handling fuel states

-- SM7.B.12: the cross-cluster round is state-identical to the
-- single-cluster round — every round theorem carries over verbatim.
example (st : SeLe4n.Model.SystemState) (initiator : CoreId)
    (targets : List CoreId) (op : TlbInvalidation) :
    tlbShootdownBroadcastIn .outer st initiator targets op =
      tlbShootdownBroadcastIn .inner st initiator targets op :=
  tlbShootdown_outer_correct st initiator targets op

-- SM7.B.12 (runtime pin): the live entry issues its TLBIs in the
-- platform's sharing domain — `.inner` on the single-cluster RPi5.
example : SeLe4n.Kernel.shootdownSharingDomain =
    SeLe4n.Platform.PlatformBinding.sharingDomain
      (platform := SeLe4n.Platform.RPi5.RPi5Platform) := rfl

-- SM7.B.7: the round's acquisition sequence is strictly ascending
-- (deadlock-freedom shape) and duplicate-free (2PL growing phase).
example (l : SeLe4n.Kernel.Concurrency.LockId) (initiator : CoreId) :
    List.Pairwise (· < ·) (lockSet_tlbShootdown l initiator) :=
  lockSet_tlbShootdown_correct l initiator

-- SM7.B.6: the Lean wait budget mirrors the HAL constant (10 ms at
-- the 54 MHz generic timer; Rust side pinned by
-- `wait_timeout_matches_wfe_default`).
example : shootdownWaitTimeoutTicks = 540000 :=
  shootdownWaitTimeoutTicks_value

-- SM7.C.5: at boot every core's TLB view is empty, so the per-core TLB
-- consistency invariant holds — the 13th proofLayerInvariantBundle
-- conjunct's boot witness.
example : tlbInvalidationConsistent_perCore (default : SeLe4n.Model.SystemState) :=
  default_tlbInvalidationConsistent_perCore

-- SM7.C.7 (theorem-application witness): the cross-subsystem capstone —
-- a covering cross-core invalidation of a per-core-consistent state both
-- removes every stale entry on every core AND preserves per-core
-- consistency (VSpace × TLB-model × shootdown coherence).
example (st : SeLe4n.Model.SystemState) (initiator : CoreId)
    (targets : List CoreId) (hq : shootdownQuiescent st.tlbShootdown)
    (hcov : ∀ c : CoreId, c ≠ initiator → c ∈ targets)
    (op : TlbInvalidation) (hC : tlbInvalidationConsistent_perCore st)
    (st' : SeLe4n.Model.SystemState) (sgis : List (CoreId × SgiKind))
    (h : tlbInvalidateOnAllCores st initiator targets op = some (st', sgis)) :
    tlbInvalidationConsistent_perCore st' :=
  (tlbConsistency_cross_subsystem st initiator hq hcov op hC h).2

-- SM7.C.6 (theorem-application witness): after a covering broadcast no
-- core retains any entry the operand covers (Theorem 3.3.1, mounted).
example (st : SeLe4n.Model.SystemState) (initiator : CoreId)
    (targets : List CoreId) (hcov : ∀ c : CoreId, c ≠ initiator → c ∈ targets)
    (op : TlbInvalidation) (st' : SeLe4n.Model.SystemState)
    (sgis : List (CoreId × SgiKind))
    (h : tlbInvalidateOnAllCores st initiator targets op = some (st', sgis))
    (c : CoreId) (e : SeLe4n.Model.TlbEntry) (he : tlbEntryMatches op e = true) :
    e ∉ (tlbOnCore st' c).entries :=
  tlbShootdown_invalidates_perCore st initiator hcov op h c he

-- §6 (theorem-application witness): the live catch-up fold's visit order is a
-- convention — distinct cores' per-core handler steps commute, so the model's
-- single fold order represents every concurrent hardware interleaving.
example (st : SeLe4n.Model.SystemState) {c₁ c₂ : CoreId} (h : c₁ ≠ c₂) :
    handleTlbShootdownReqOnCorePerCore (handleTlbShootdownReqOnCorePerCore st c₁) c₂ =
      handleTlbShootdownReqOnCorePerCore (handleTlbShootdownReqOnCorePerCore st c₂) c₁ :=
  handleTlbShootdownReqOnCorePerCore_comm h st

-- §7 (theorem-application witness): the outer-shareable (cross-cluster) round
-- is state-identical to the inner one, so every SM7.B round theorem — posting
-- exactness, quiescence restoration, Theorem 3.3.1 — transports verbatim to a
-- multi-cluster port; only the emitted instruction variant changes.
example (st : SeLe4n.Model.SystemState) (initiator : CoreId)
    (targets : List CoreId) (op : TlbInvalidation) :
    tlbShootdownBroadcastIn .outer st initiator targets op =
      tlbShootdownBroadcastIn .inner st initiator targets op :=
  tlbShootdown_outer_correct st initiator targets op

-- ============================================================================
-- §3  Runtime assertions
-- ============================================================================

private def assertBool (name : String) (b : Bool) : IO Unit := do
  if b then IO.println s!"  PASS: {name}"
  else
    IO.println s!"  FAIL: {name}"
    throw (IO.userError s!"Assertion failed: {name}")

-- Concrete cores of the 4-core RPi5 topology.
private def core0 : CoreId := ⟨0, by decide⟩
private def core1 : CoreId := ⟨1, by decide⟩
private def core2 : CoreId := ⟨2, by decide⟩
private def core3 : CoreId := ⟨3, by decide⟩

-- Concrete descriptors covering every `TlbInvalidation` flavour the
-- SM7.B callers will post: page unmap, last-level unmap, ASID
-- retirement, full flush.
-- The page `vaddrPage` names: `fixtureUserVAddr 0x1000`, the user window base 2^39 plus 0x1000.
private def descUnmapPage : TlbShootdownDescriptor :=
  { op := .vae1 5 0x80_0000_1000, initiator := core0, generation := 1 }
private def descLastLevel : TlbShootdownDescriptor :=
  { op := .vale1 5 0x2000, initiator := core0, generation := 1 }
private def descAsidRetire : TlbShootdownDescriptor :=
  { op := .aside1 7, initiator := core2, generation := 1 }
private def descFullFlush : TlbShootdownDescriptor :=
  { op := .vmalle1, initiator := core1, generation := 1 }

-- Descriptor equality is structural and decidable (the kernel compares no
-- descriptors, so it is decided here, not run).
example : descUnmapPage = descUnmapPage := by decide
example : descUnmapPage ≠ descLastLevel := by decide

-- ----------------------------------------------------------------------------
-- §3.1  Descriptor construction + operand round-trips (SM7.A.1)
-- ----------------------------------------------------------------------------

private def runDescriptorChecks : IO Unit := do
  IO.println "-- §3.1 descriptor construction + operand round-trips"
  assertBool "page-unmap descriptor carries its ASID operand"
    (descUnmapPage.op.toAsid == 5)
  assertBool "page-unmap descriptor carries its VAddr operand"
    (descUnmapPage.op.toVaddr == 0x80_0000_1000)
  assertBool "page-unmap descriptor encodes op tag 1 (vae1)"
    (descUnmapPage.op.toOpTag == 1)
  assertBool "ASID-retire descriptor carries its ASID, zero VAddr"
    (descAsidRetire.op.toAsid == 7 && descAsidRetire.op.toVaddr == 0)
  assertBool "full-flush descriptor has zero operands (vmalle1)"
    (descFullFlush.op.toAsid == 0 && descFullFlush.op.toVaddr == 0)
  assertBool "last-level descriptor encodes op tag 3 (vale1)"
    (descLastLevel.op.toOpTag == 3)
  assertBool "descriptor records its initiating core"
    (descAsidRetire.initiator == core2 && descUnmapPage.initiator == core0)

-- ----------------------------------------------------------------------------
-- §3.2  The lanes: what the kernel keeps of the pending queues
-- ----------------------------------------------------------------------------

/-- Post `op` from initiator `c` to target `t` on the compiled lanes. -/
private def post (L : ShootdownLanes) (t c : CoreId) (op : TlbInvalidation) : ShootdownLanes :=
  L.enqueue t c op

private def runLaneChecks : IO Unit := do
  IO.println "-- §3.2 shootdown lanes (posting, coalescing, emptying)"
  let L0 := ShootdownLanes.empty
  assertBool "every lane boots empty"
    (allCores.all fun t => allCores.all fun c => L0.count t c == 0)
  -- A slot's two words name the invalidation they were written from, every flavour.
  let flavours : List TlbInvalidation :=
    [descUnmapPage.op, descLastLevel.op, descAsidRetire.op, descFullFlush.op]
  assertBool "a slot's words decode to the invalidation written into them"
    (flavours.all fun op => laneOps (post L0 core1 core0 op) core1 core0 == [op])
  let L1 := post L0 core1 core0 descUnmapPage.op
  let L2 := post L1 core1 core0 descAsidRetire.op
  assertBool "a second posting appends at the tail (posting order)"
    (laneOps L2 core1 core0 == [descUnmapPage.op, descAsidRetire.op])
  assertBool "another initiator's lane on the same target is untouched"
    ([core2, core3].all fun c => laneOps L2 core1 c == [])
  assertBool "the initiator's lanes on other targets are untouched"
    ([core0, core2, core3].all fun t => laneOps L2 t core0 == [])
  let L3 := post L2 core1 core2 descFullFlush.op
  assertBool "two initiators owe one target independently"
    (laneOps L3 core1 core0 == [descUnmapPage.op, descAsidRetire.op] &&
      laneOps L3 core1 core2 == [descFullFlush.op])
  -- Capacity: four slots, then the lane collapses to one full flush.
  let full := [descUnmapPage.op, descLastLevel.op, descAsidRetire.op, descUnmapPage.op].foldl
    (fun L op => post L core3 core1 op) L0
  assertBool "a lane holds four invalidations in posting order"
    (laneOps full core3 core1 ==
      [descUnmapPage.op, descLastLevel.op, descAsidRetire.op, descUnmapPage.op])
  let over := post full core3 core1 descLastLevel.op
  assertBool "the fifth posting collapses the lane to one vmalle1"
    (laneOps over core3 core1 == [.vmalle1])
  assertBool "and a posting after the collapse appends behind it"
    (laneOps (post over core3 core1 descAsidRetire.op) core3 core1 ==
      [.vmalle1, descAsidRetire.op])
  -- Emptying: the initiator's catch-up empties its own lanes, and only those.
  let cleared := L3.clear core1 core0
  assertBool "emptying a lane leaves the other initiator's lane on that target"
    (laneOps cleared core1 core0 == [] && laneOps cleared core1 core2 == [descFullFlush.op])
  let spread := [core1, core2, core3].foldl (fun L t => post L t core0 descUnmapPage.op) L0
  let swept := (post spread core1 core2 descAsidRetire.op).clearFrom (shootdownTargets core0) core0
  assertBool "emptying an initiator's lanes over its targets empties every one of them"
    ((shootdownTargets core0).all fun t => laneOps swept t core0 == [])
  assertBool "and leaves another initiator's posting"
    (laneOps swept core1 core2 == [descAsidRetire.op])

-- ----------------------------------------------------------------------------
-- §3.3  Posting a round on the state (the compiled broadcast)
-- ----------------------------------------------------------------------------

private def runPostingChecks : IO Unit := do
  IO.println "-- §3.3 posting a round on the state"
  let st : SeLe4n.Model.SystemState := default
  assertBool "the default SystemState mounts empty lanes"
    (lanesEmpty st)
  assertBool "record updates elsewhere frame the lanes"
    (({ st with tlb := SeLe4n.Model.TlbState.empty }).tlbShootdown.lanes ==
      st.tlbShootdown.lanes)
  let posted := tlbShootdownBroadcastCoalescing st core0 (shootdownTargets core0)
    descUnmapPage.op
  assertBool "a round posts its operand to every target's lane of the initiator"
    ((shootdownTargets core0).all fun t => laneOps posted.tlbShootdown.lanes t core0 ==
      [descUnmapPage.op])
  assertBool "and to no lane of another initiator, nor to the initiator itself"
    (owedOn posted core0 == [] &&
      allCores.all fun t => [core1, core2, core3].all fun c =>
        laneOps posted.tlbShootdown.lanes t c == [])
  assertBool "the seam's test sees the round (shootdownPostedBy)"
    (shootdownPostedBy posted core0 && !(shootdownPostedBy posted core1))
  let both := tlbShootdownBroadcastCoalescing posted core2 (shootdownTargets core2)
    descAsidRetire.op
  let caught := shootdownCatchUpPerCoreFrom both core0
  assertBool "core0's catch-up empties core0's lanes"
    (!(shootdownPostedBy caught core0))
  assertBool "and keeps core2's round for core2's own catch-up"
    ((shootdownTargets core2).all fun t => laneOps caught.tlbShootdown.lanes t core2 ==
      [descAsidRetire.op])
  assertBool "both catch-ups return the lanes to boot"
    (lanesEmpty (shootdownCatchUpPerCoreFrom caught core2))
  -- smp_max_cores=2 shape: a round over the online targets alone.
  let masked := tlbShootdownBroadcastCoalescing st core0 [core1] descUnmapPage.op
  assertBool "a masked round posts to its online target alone"
    (laneOps masked.tlbShootdown.lanes core1 core0 == [descUnmapPage.op] &&
      [core2, core3].all fun t => laneOps masked.tlbShootdown.lanes t core0 == [])
  assertBool "smp_enabled=false shape: a no-target round posts nothing"
    (lanesEmpty (tlbShootdownBroadcastCoalescing st core0 [] descUnmapPage.op))

-- ----------------------------------------------------------------------------
-- §3.4  Pending-queue lock identifiers (the SM7.B.7 seam)
-- ----------------------------------------------------------------------------

private def runLockOrderChecks : IO Unit := do
  IO.println "-- §3.4 pending-queue lock identifiers"
  let l0 : ShootdownQueueLockId := ⟨core0⟩
  let l1 : ShootdownQueueLockId := ⟨core1⟩
  let l3 : ShootdownQueueLockId := ⟨core3⟩
  assertBool "queue locks order by core (0 ≤ 1, 1 ≤ 3)"
    (decide (l0 ≤ l1) && decide (l1 ≤ l3))
  assertBool "the order is strict across distinct cores"
    (decide (l0 < l1) && !(decide (l1 < l0)) && !(decide (l1 ≤ l0)))
  assertBool "every pair of queue locks is comparable (total order)"
    (allCores.all fun a => allCores.all fun b =>
      decide ((⟨a⟩ : ShootdownQueueLockId) ≤ ⟨b⟩) ||
      decide ((⟨b⟩ : ShootdownQueueLockId) ≤ ⟨a⟩))
  assertBool "distinct queue locks are strictly ordered one way"
    (allCores.all fun a => allCores.all fun b =>
      a == b ||
      (decide ((⟨a⟩ : ShootdownQueueLockId) < ⟨b⟩) ^^
        decide ((⟨b⟩ : ShootdownQueueLockId) < ⟨a⟩)))
  assertBool "the global round lock has exactly one value"
    ((⟨⟩ : ShootdownRoundLockId) == default &&
      default == (⟨⟩ : ShootdownRoundLockId))

-- ============================================================================
-- §4  SM7.B runtime assertions (protocol layer)
-- ============================================================================

-- The concrete page operand of the SM7.B scenarios: unmapping
-- (asid 5, vaddr 0x1000) — matching entry `entryTarget`, non-matching
-- neighbours `entryOtherVaddr` / `entryOtherAsid`.
private def asid5 : SeLe4n.ASID := ⟨5⟩
private def vaddrPage : SeLe4n.VAddr := fixtureUserVAddr 0x1000
private def opUnmapTarget : TlbInvalidation :=
  encodePageInvalidation asid5 vaddrPage

-- The vmalle1-dominance collapse (the Rust mailbox's; the kernel runs none
-- of it): a vmalle1-free operand list is returned unchanged, a vmalle1-carrying
-- one collapses to the single full flush (`collapseShootdownOps_effect_eq` is
-- its effect).
example : collapseShootdownOps [opUnmapTarget] = [opUnmapTarget] := by decide
example : collapseShootdownOps [opUnmapTarget, .vmalle1] = [.vmalle1] := by decide

private def entryTarget : SeLe4n.Model.TlbEntry :=
  { asid := asid5, vaddr := vaddrPage,
    paddr := SeLe4n.PAddr.ofNat 0x2000,
    perms := SeLe4n.Model.PagePermissions.readOnly }
private def entryOtherVaddr : SeLe4n.Model.TlbEntry :=
  { asid := asid5, vaddr := SeLe4n.VAddr.ofNat 0x3000,
    paddr := SeLe4n.PAddr.ofNat 0x4000,
    perms := SeLe4n.Model.PagePermissions.readOnly }
private def entryOtherAsid : SeLe4n.Model.TlbEntry :=
  { asid := ⟨7⟩, vaddr := vaddrPage,
    paddr := SeLe4n.PAddr.ofNat 0x5000,
    perms := SeLe4n.Model.PagePermissions.readOnly }

private def seededTlb : List SeLe4n.Model.TlbEntry :=
  [entryTarget, entryOtherVaddr, entryOtherAsid]

private def tlbHasEntry (cached : List SeLe4n.Model.TlbEntry)
    (e : SeLe4n.Model.TlbEntry) : Bool :=
  cached.any fun x =>
    x.asid == e.asid && x.vaddr == e.vaddr && x.paddr == e.paddr

-- ----------------------------------------------------------------------------
-- §4.1  Invalidation-effect semantics (SM7.B)
-- ----------------------------------------------------------------------------

private def runInvalidationSemanticsChecks : IO Unit := do
  IO.println "-- §4.1 invalidation-effect semantics"
  assertBool "the encoded page operand covers the caller's entry"
    (tlbEntryMatches opUnmapTarget entryTarget)
  assertBool "a different vaddr of the same ASID is not covered"
    (!(tlbEntryMatches opUnmapTarget entryOtherVaddr))
  assertBool "the same vaddr of a different ASID is not covered"
    (!(tlbEntryMatches opUnmapTarget entryOtherAsid))
  assertBool "an ASID operand covers every entry of that ASID only"
    (tlbEntryMatches (encodeAsidInvalidation asid5) entryTarget &&
     tlbEntryMatches (encodeAsidInvalidation asid5) entryOtherVaddr &&
     !(tlbEntryMatches (encodeAsidInvalidation asid5) entryOtherAsid))
  assertBool "a full flush covers everything"
    ([entryTarget, entryOtherVaddr, entryOtherAsid].all
      (tlbEntryMatches .vmalle1 ·))
  let applied := Board.retire opUnmapTarget seededTlb
  assertBool "applying the page operand removes exactly the covered entry"
    (!(tlbHasEntry applied entryTarget) &&
     tlbHasEntry applied entryOtherVaddr &&
     tlbHasEntry applied entryOtherAsid)
  assertBool "invalidation is idempotent"
    ((Board.retire opUnmapTarget applied).length == applied.length)
  assertBool "a full flush empties the view"
    ((Board.retire .vmalle1 seededTlb).isEmpty)
  assertBool "a drained-queue fold removes every operand's coverage"
    (let folded := Board.retire (encodeAsidInvalidation ⟨7⟩)
      (Board.retire opUnmapTarget seededTlb)
     !(tlbHasEntry folded entryTarget) &&
     tlbHasEntry folded entryOtherVaddr &&
     !(tlbHasEntry folded entryOtherAsid))

-- ----------------------------------------------------------------------------
-- §4.2  Broadcast round: open + post + SGI emission (SM7.B.2)
-- ----------------------------------------------------------------------------

private def runBroadcastChecks : IO Unit := do
  IO.println "-- §4.2 broadcast round (post onto the lanes)"
  let st : SeLe4n.Model.SystemState := default
  let posted := tlbShootdownBroadcastCoalescing st core0 (shootdownTargets core0) opUnmapTarget
  assertBool "the round's targets are the other cores, in order (one SGI each)"
    (shootdownTargets core0 == [core1, core2, core3])
  assertBool "each target's lane from the initiator holds exactly the round's operand"
    ([core1, core2, core3].all fun c => laneOps posted.tlbShootdown.lanes c core0 == [opUnmapTarget])
  assertBool "the initiator is owed nothing"
    (owedOn posted core0 == [])
  assertBool "the broadcast frames the object store"
    (posted.objectIds.length == st.objectIds.length)

-- ----------------------------------------------------------------------------
-- §4.3  The .tlbShootdownReq handler (SM7.B.3)
-- ----------------------------------------------------------------------------

private def runHandlerChecks : IO Unit := do
  IO.println "-- §4.3 .tlbShootdownReq handler"
  let st0 : SeLe4n.Model.SystemState := default
  let posted := tlbShootdownBroadcastCoalescing st0 core0 (shootdownTargets core0) opUnmapTarget
  let board : Board := { st := posted, cached := .replicate numCores seededTlb }
  assertBool "the operands a target is owed retire the target on its core alone"
    (!(tlbHasEntry ((board.handle core2).on core2) entryTarget) &&
      tlbHasEntry ((board.handle core2).on core2) entryOtherVaddr &&
      tlbHasEntry ((board.handle core2).on core1) entryTarget)
  assertBool "a duplicate SGI is harmless (the handler retires nothing more)"
    (((board.handle core2).handle core2).on core2 == (board.handle core2).on core2)
  assertBool "the handler commits nothing: the lanes empty at the initiator's catch-up"
    ((board.handle core2).st.tlbShootdown.lanes == posted.tlbShootdown.lanes)

-- ----------------------------------------------------------------------------
-- §4.4  The full protocol round + Theorem 3.3.1, computed (SM7.B.8)
-- ----------------------------------------------------------------------------

private def runProtocolRoundChecks : IO Unit := do
  IO.println "-- §4.4 full protocol round + Theorem 3.3.1 (computed)"
  let st0 : SeLe4n.Model.SystemState := default
  let posted := tlbShootdownBroadcastCoalescing st0 core1 (shootdownTargets core1) opUnmapTarget
  assertBool "the round's catch-up returns the lanes to boot"
    (lanesEmpty (shootdownCatchUpPerCoreFrom posted core1))
  -- Theorem 3.3.1, run: every core has cached the covered entry; the round's
  -- initiator retires its own operand and each target what it is owed.
  let board : Board := { st := st0, cached := .replicate numCores seededTlb }
  let post := (shootdownTargets core1).foldl Board.handle (board.committedBy core1 posted)
  assertBool "3.3.1: no core retains the covered entry"
    (allCores.all fun c => !(tlbHasEntry (post.on c) entryTarget))
  assertBool "3.3.1 selectivity: every core keeps uncovered entries"
    (allCores.all fun c =>
      tlbHasEntry (post.on c) entryOtherVaddr &&
      tlbHasEntry (post.on c) entryOtherAsid)
  let maskedPost := tlbShootdownBroadcastCoalescing st0 core0 [core1] opUnmapTarget
  let post := (shootdownTargets core0).foldl Board.handle (board.committedBy core0 maskedPost)
  assertBool "a core outside a masked round keeps its entry"
    (tlbHasEntry (post.on core2) entryTarget &&
      !(tlbHasEntry (post.on core0) entryTarget) &&
      !(tlbHasEntry (post.on core1) entryTarget))

-- ----------------------------------------------------------------------------
-- §4.5  Coalescing posting + shootdown-aware kernel operations (SM7.B.9/B.10)
-- ----------------------------------------------------------------------------

private def vspaceScenarioState : SeLe4n.Model.SystemState :=
  (BootstrapBuilder.empty.withMappableRoot ⟨20⟩ asid5).build

private def runCallerWrapperChecks : IO Unit := do
  IO.println "-- §4.5 coalescing posting + shootdown-aware operations"
  -- the real unmap pipeline: map, then unmap-with-shootdown
  match vspaceMapPageWithFlush asid5 vaddrPage
      (SeLe4n.PAddr.ofNat 0x2000) .readOnly vspaceScenarioState with
  | .error _ => assertBool "scenario map succeeds" false
  | .ok ((), stMapped) =>
    match vspaceUnmapPageWithShootdown core0 asid5 vaddrPage
        stMapped with
    | .error _ => assertBool "unmap-with-shootdown succeeds" false
    | .ok ((), stUnmapped) => do
      assertBool "the unmap posts the page operand to every other core"
        ([core1, core2, core3].all fun c =>
          laneOps stUnmapped.tlbShootdown.lanes c core0 == [opUnmapTarget])
      assertBool "the unmap leaves a round for the seam to run"
        (shootdownPostedBy stUnmapped core0)
      assertBool "the page-table mapping is gone"
        (match vspaceLookup asid5 vaddrPage stUnmapped with
          | .error _ => true
          | .ok _ => false)
  -- error transparency: no shootdown state is touched on failure
  assertBool "unmap of an unbound ASID fails exactly like the flush op"
    (match vspaceUnmapPageWithShootdown core0 ⟨9⟩ vaddrPage
        vspaceScenarioState with
      | .error e => e == SeLe4n.Model.KernelError.asidNotBound
      | .ok _ => false)
  -- capacity overflow: 17 rounds without a runtime catch-up stay within the
  -- lane: every fifth posting collapses it to one full flush.
  let overflow := (List.range 17).foldl
    (fun s i => tlbShootdownBroadcastCoalescing s core0
      (shootdownTargets core0)
      (encodePageInvalidation ⟨5⟩ (SeLe4n.VAddr.ofNat (4096 * (i + 1)))))
    vspaceScenarioState
  assertBool "17 uncaught rounds coalesce to a bounded full flush"
    ([core1, core2, core3].all fun c =>
      laneOps overflow.tlbShootdown.lanes c core0 == [TlbInvalidation.vmalle1])

-- ----------------------------------------------------------------------------
-- §4.7  The round's cross-domain lock-set (SM7.B.7)
-- ----------------------------------------------------------------------------

private def runProtocolLockSetChecks : IO Unit := do
  IO.println "-- §4.7 protocol lock-set"
  let rootLock : SeLe4n.Kernel.Concurrency.LockId :=
    { kind := .vspaceRoot, objId := ⟨20⟩ }
  let seq := lockSet_tlbShootdown rootLock core1
  assertBool "the acquisition sequence is strictly ascending"
    (decide (List.Pairwise (· < ·) seq))
  assertBool "the acquisition sequence is duplicate-free"
    (decide seq.Nodup)
  assertBool "object lock first, round lock second, queues after"
    (seq.head? == some (.object rootLock) &&
      seq[1]? == some (.round ⟨⟩))
  assertBool "one queue lock per non-initiator core"
    (seq.length == 2 + (numCores - 1))
  assertBool "every changed queue of a live commit is in the footprint"
    ([core0, core2, core3].all fun c =>
      seq.contains (.queue ⟨c⟩))
  assertBool "cross-domain edges: object < round < queue (decidable)"
    (decide ((TlbShootdownLockId.object rootLock) <
        (TlbShootdownLockId.round ⟨⟩)) &&
      decide ((TlbShootdownLockId.round ⟨⟩) <
        (TlbShootdownLockId.queue ⟨core0⟩)))

-- ----------------------------------------------------------------------------
-- §4.8  Runtime-seam diff recovery + live-entry constants (SM7.B)
-- ----------------------------------------------------------------------------

private def runDiffRecoveryChecks : IO Unit := do
  IO.println "-- §4.8 runtime-seam diff recovery + live-entry constants"
  let pre : SeLe4n.Model.SystemState := default
  assertBool "an untouched commit runs no round"
    (!(shootdownPostedBy pre core0))
  let post := tlbShootdownBroadcastCoalescing pre core0
    (shootdownTargets core0) opUnmapTarget
  assertBool "a posting commit's lanes hold work on every round target"
    ([core1, core2, core3].all fun t => post.tlbShootdown.lanes.count t core0 != 0)
  assertBool "the posted operands dedup to the round's operand"
    (owedBy post core0 == [opUnmapTarget])
  assertBool "the live entry issues TLBIs in the platform sharing domain"
    (SeLe4n.Kernel.shootdownSharingDomain == .inner)
  assertBool "the wait budget matches the pinned HAL constant"
    (shootdownWaitTimeoutTicks == 540000)

-- ----------------------------------------------------------------------------
-- §4.9  Completion cut: bundle carriage, commutativity, capstones,
--        remap detection, operand collapse, round-lock model (SM7.B)
-- ----------------------------------------------------------------------------

/-- The live `.vspaceRoot` a retype destroys — carrying `asid5`. -/
private def rtVsp : SeLe4n.ObjId := ⟨891⟩

/-- The non-VSpace retype target (the negative control: posts nothing). -/
private def rtEp : SeLe4n.ObjId := ⟨892⟩

/-- The CNode holding the two retype capabilities. -/
private def rtCn : SeLe4n.ObjId := ⟨890⟩

/-- The state §4.9's destroy-cleanup checks drive: a live VSpace root, an
endpoint, and a CNode holding a `.retype` capability to each. -/
private def rtMultiState : SeLe4n.Model.SystemState :=
  let capVsp : Capability :=
    (Capability.of (.object rtVsp) (AccessRightSet.ofList [.retype]))
  let capEp : Capability :=
    (Capability.of (.object rtEp) (AccessRightSet.ofList [.retype]))
  (BootstrapBuilder.empty
    |>.withObject rtVsp (.vspaceRoot { asid := asid5 })
    |>.withObject rtEp (.endpoint {})
    |>.withObject rtCn (.cnode
        (SeLe4n.Model.CNode.ofSlots 4 ([(SeLe4n.Slot.ofNat 0, capVsp), (SeLe4n.Slot.ofNat 1, capEp)])))
    |>.withLifecycleObjectType rtVsp .vspaceRoot
    |>.withLifecycleObjectType rtEp .endpoint
    |>.withLifecycleObjectType rtCn .cnode
    |>.buildChecked)

private def runCompletionCutChecks : IO Unit := do
  IO.println "-- §4.9 completion cut: bundle carriage + commutativity + capstones"
  let quiescent : SeLe4n.Model.SystemState := default
  -- (a) the lanes at boot: nothing owed anywhere
  assertBool "the boot state's lanes owe nothing"
    (lanesEmpty (default : SeLe4n.Model.SystemState))
  -- (b) the coalescing round and its catch-up, computed
  let posted := tlbShootdownBroadcastCoalescing quiescent core0
    (shootdownTargets core0) opUnmapTarget
  assertBool "the coalescing round's lanes with work are exactly its target set"
    (allCores.filter (fun t => posted.tlbShootdown.lanes.count t core0 != 0) ==
      shootdownTargets core0)
  let final := shootdownCatchUpPerCoreFrom (tlbShootdownLocal posted opUnmapTarget) core0
  -- A commit that only empties lanes opened no round and owes no request.
  assertBool "a catch-up leaves no round to run"
    (!(shootdownPostedBy final core0))
  assertBool "the live coalescing round returns the lanes to boot"
    (lanesEmpty final)
  -- (d) the vmalle1-dominance operand collapse is the Rust mailbox's, and
  -- the kernel runs none of it: its samples are the examples beside the
  -- `collapseShootdownOps` anchors above.
  -- (e) round-lock CAS model walks
  assertBool "the CAS acquires a free round lock" (roundLockTryAcquire false).1
  assertBool "a held round lock rejects the CAS" (!(roundLockTryAcquire true).1)
  assertBool "two consecutive CAS attempts never both succeed"
    (!((roundLockTryAcquire false).1 &&
       (roundLockTryAcquire (roundLockTryAcquire false).2).1))
  assertBool "a release re-enables acquisition"
    (roundLockTryAcquire (roundLockRelease true)).1
  -- (g) remap-only map rounds: a fresh map is inert, a remap posts
  assertBool "a fresh map posts no round (no prior translation)"
    (!(vspaceHasTranslation vspaceScenarioState asid5 vaddrPage) &&
     (match vspaceMapPageCheckedWithShootdownFromState core0 asid5 vaddrPage
        (SeLe4n.PAddr.ofNat 0x2000) .readOnly vspaceScenarioState with
      | .ok ((), st') => lanesEmpty st'
      | .error _ => false))
  -- The model's remap discipline: a one-step replace is a
  -- .targetSlotOccupied, seL4's DeleteFirst (`vspaceMapPageCheckedWithFlushFromState_ok_fresh`),
  -- so the round rides the unmap of the unmap-then-map sequence and the
  -- re-map is fresh again (`…_never_posts`).
  assertBool "a one-step replace of a live translation fails with targetSlotOccupied (seL4 DeleteFirst)"
    (match vspaceMapPageWithFlush asid5 vaddrPage (SeLe4n.PAddr.ofNat 0x2000)
        .readOnly vspaceScenarioState with
     | .error _ => false
     | .ok ((), stMapped) =>
        vspaceHasTranslation stMapped asid5 vaddrPage &&
        (match vspaceMapPageCheckedWithShootdownFromState core1 asid5 vaddrPage
            (SeLe4n.PAddr.ofNat 0x6000) .readOnly stMapped with
         | .error .targetSlotOccupied => true | _ => false))
  assertBool "unmap-then-map: the round rides the unmap; the re-map posts nothing new"
    (match vspaceMapPageWithFlush asid5 vaddrPage (SeLe4n.PAddr.ofNat 0x2000)
        .readOnly vspaceScenarioState with
     | .error _ => false
     | .ok ((), stMapped) =>
        match vspaceUnmapPageWithShootdown core0 asid5 vaddrPage stMapped with
        | .error _ => false
        | .ok ((), stUnmapped) =>
            ([core1, core2, core3].all fun c =>
              (laneOps stUnmapped.tlbShootdown.lanes c core0).contains opUnmapTarget) &&
            (match vspaceMapPageCheckedWithShootdownFromState core0 asid5
                vaddrPage (SeLe4n.PAddr.ofNat 0x6000) .readOnly stUnmapped with
             | .ok ((), stRemapped) =>
                 stRemapped.tlbShootdown.lanes == stUnmapped.tlbShootdown.lanes
             | .error _ => false))
  -- (i) the destroy cleanup the in-place retype ran (kept for the finalising
  -- delete; the retype itself is retired, WS-ZA ZA5.4 part 14).
  let rtSt := rtMultiState
  -- `v0.36.35`: a VSpace root is never destroyed in place, so the cleanup
  -- refuses a live root (`revocationRequired`); a root's ASID is released by
  -- resetting the untyped it was carved from.
  assertBool "the destroy cleanup of a live vspaceRoot is refused (revocationRequired)"
    (match SeLe4n.Kernel.lifecyclePreRetypeCleanup rtSt rtVsp
        (.vspaceRoot { asid := asid5 }) (.endpoint {}) with
     | .error .revocationRequired => true
     | _ => false)
  assertBool "the destroy cleanup of a non-vspaceRoot posts nothing"
    (match SeLe4n.Kernel.lifecyclePreRetypeCleanup rtSt rtEp (.endpoint {}) (.endpoint {}) with
     | .ok st' => lanesEmpty st'
     | .error _ => false)

-- ----------------------------------------------------------------------------
-- §4.10  Live dispatch: `.vspaceUnmap` through the full public entry
--         (CSpace resolution + authority gate + shootdown posting)
-- ----------------------------------------------------------------------------

/-- The scenario's address, in the fixture root's mapped window. -/
private def udVaddr : SeLe4n.VAddr := fixtureUserVAddr 0x1000
private def udVsp : SeLe4n.ObjId := ⟨881⟩
private def udCn : SeLe4n.ObjId := ⟨880⟩
private def udCaller : SeLe4n.ThreadId := ⟨882⟩
private def udFrame : SeLe4n.ObjId := ⟨883⟩
private def udFrameCap (rs : List AccessRight) : Capability :=
  (Capability.of (.object udFrame) (AccessRightSet.ofList rs))
private def udRootCap : Capability :=
  (Capability.of (.object udVsp) (AccessRightSet.ofList [.read, .write]))

/-- `Page_Unmap` (`.vspaceUnmap`) on the capability at CPtr 0, with no message
word: seL4's `performPageInvocationUnmap` unmaps the mapping the frame
capability records. -/
private def udDecoded : SyscallDecodeResult :=
  { capAddr := SeLe4n.CPtr.ofNat 0,
    msgInfo := { length := 0, extraCaps := 0, label := 0 },
    syscallId := .vspaceUnmap,
    msgRegs := #[] }

private def udState (slots : List (SeLe4n.Slot × Capability)) :
    SeLe4n.Model.SystemState :=
  (BootstrapBuilder.empty
    |>.withMappableRoot udVsp asid5
    |>.withObject udFrame (.frame { base := SeLe4n.PAddr.ofNat 0x2000 })
    |>.withObject udCn (.cnode
        (CNode.ofList 4 slots))
    |>.withObject udCaller.toObjId (.tcb
        { tid := udCaller, priority := ⟨40⟩, domain := ⟨0⟩,
          spaceCaps := .ofVector (SeLe4n.Model.TCB.spaceCellsOf udCn udVsp),
          ipcBuffer := SeLe4n.VAddr.ofNat 4096 })
    |>.withRunnable [udCaller]
    |>.build)

/-- The frame's page mapped at the scenario address, its leaf entry holding
mapping epoch 1, and every capability to the frame in `slots` recording that mapping
(the state `Page_Map` through that capability leaves). -/
private def udMapped (slots : List (SeLe4n.Slot × Capability)) :
    Except KernelError SeLe4n.Model.SystemState :=
  match vspaceMapPageWithFlush asid5 udVaddr (SeLe4n.PAddr.ofNat 0x2000)
      .readOnly (udState slots) with
  | .error e => .error e
  | .ok ((), stMapped) =>
    -- The tag's leaf entry: the page's descriptor and the record's epoch.
    let st1 := withLeafEntry stMapped udVsp udVaddr
      (SeLe4n.Kernel.Architecture.userPageDescriptorValueDirect (SeLe4n.PAddr.ofNat 0x2000)
        .readOnly) 1
    let recorded := slots.map fun (sl, c) =>
      (sl, if c.target == .object udFrame then
             c.withMapping (some { asid := asid5, vaddr := udVaddr, epoch := 1 })
           else c)
    match storeObject udCn (.cnode (CNode.ofList 4 recorded)) st1 with
    | .error e => .error e
    | .ok ((), st2) => .ok st2

/-- Map and record the scenario page, then dispatch the caller's
`Page_Unmap` through the full public entry. -/
private def udDispatch (slots : List (SeLe4n.Slot × Capability)) :
    Except KernelError (Unit × SeLe4n.Model.SystemState) :=
  match udMapped slots with
  | .error e => .error e
  | .ok st => dispatchSyscallAsCurrent udDecoded udCaller bootCoreId st

/-- The mapping record on the capability at slot 0. -/
private def udRecord (st : SeLe4n.Model.SystemState) : Option FrameMapping :=
  (SystemState.lookupSlotCap st { cnode := udCn, slot := SeLe4n.Slot.ofNat 0 }).bind
    (·.mapping)

private def runLiveDispatchChecks : IO Unit := do
  IO.println "-- §4.10 live dispatch (.vspaceUnmap: CSpace lookup + authority + round)"
  -- AUTHORIZED: the frame capability that made the mapping, at slot 0.
  match udDispatch [(SeLe4n.Slot.ofNat 0, udFrameCap [.read])] with
  | .error e => assertBool s!"live Page_Unmap on the mapping's frame capability succeeds (got {repr e})" false
  | .ok ((), st') => do
    assertBool "the live unmap removes the translation"
      (match vspaceLookup asid5 udVaddr st' with
        | .error _ => true
        | .ok _ => false)
    assertBool "the live unmap clears the frame capability's mapping record"
      (udRecord st' == none)
    assertBool "the live unmap posts the page operand to every other core"
      ([core1, core2, core3].all fun c =>
        (laneOps st'.tlbShootdown.lanes c core0).contains
          (encodePageInvalidation asid5 udVaddr))
    assertBool "the live unmap owes the initiator nothing"
      (owedOn st' core0 == [])
  -- A frame capability that records no mapping: nothing to unmap, no round.
  match udMapped [(SeLe4n.Slot.ofNat 1, udFrameCap [.read])] with
  | .error e => assertBool s!"the unrecorded scenario builds (got {repr e})" false
  | .ok st =>
    match dispatchSyscallAsCurrent udDecoded udCaller bootCoreId
        (match storeObject udCn (.cnode (CNode.ofList 4
            [(SeLe4n.Slot.ofNat 0, udFrameCap [.read]),
             (SeLe4n.Slot.ofNat 1, (udFrameCap [.read]).withMapping
               (some { asid := asid5, vaddr := udVaddr, epoch := 1 }))])) st with
         | .ok ((), s) => s | .error _ => st) with
    | .error e => assertBool s!"Page_Unmap on a capability with no record succeeds (got {repr e})" false
    | .ok ((), st') =>
      assertBool "a capability with no record unmaps nothing and posts no round"
        ((match vspaceLookup asid5 udVaddr st' with | .ok _ => true | .error _ => false) &&
         lanesEmpty st')
  -- NO CAP: empty slot 0 → the CSpace lookup fails closed.
  assertBool "a live .vspaceUnmap with no cap fails with invalidCapability"
    (match udDispatch [] with
      | .error (.invalidCapability _) => true | _ => false)
  -- A VSpace-root capability is not a frame: Page_Unmap is a frame invocation,
  -- so its label selects no operation on a VSpace root (`Syscall.selectOperation`).
  assertBool "a live .vspaceUnmap on a VSpace-root capability selects no operation"
    (match udDispatch [(SeLe4n.Slot.ofNat 0, udRootCap)] with
      | .error .invalidSyscallNumber => true | _ => false)
  -- A frame capability without `.read` (WS-SX SX44): seL4's
  -- `decodeARMFrameInvocation` asks no right for Page_Unmap, so the unmap is
  -- admitted.
  assertBool "a live .vspaceUnmap with a write-only frame cap is admitted"
    (match udDispatch [(SeLe4n.Slot.ofNat 0, udFrameCap [.write])] with
      | .ok _ => true | .error _ => false)

-- ----------------------------------------------------------------------------
-- §4.11  Debt-closure cut: per-descriptor mailbox operand encoding
--        conformance + withLockSet pendingBounded carriage
-- ----------------------------------------------------------------------------

private def runDebtClosureChecks : IO Unit := do
  IO.println "-- §4.11 debt closure: operand-encoding conformance + withLockSet carriage"
  -- The Lean half of the SM7.B debt-(1) op-tag pairing: each operand
  -- transmits the (op_tag, asid, vaddr) triple the Rust
  -- `decode_tlb_invalidation` round-trips.  Pins the encoding the live
  -- `publishShootdownLanes` sends per slot: a slot's head word carries the
  -- tag and ASID, and `laneSlotOpTag` reads the tag back as the encoder wrote it.
  assertBool "vmalle1 encodes to (op_tag 0, asid 0, vaddr 0)"
    (TlbInvalidation.vmalle1.toOpTag == 0 &&
     TlbInvalidation.vmalle1.toAsid == 0 &&
     TlbInvalidation.vmalle1.toVaddr == 0)
  assertBool "the page unmap operand encodes to (op_tag 1, asid 5, vaddr = the page's address)"
    (opUnmapTarget.toOpTag == 1 &&
     opUnmapTarget.toAsid == UInt16.ofNat 5 &&
     opUnmapTarget.toVaddr == UInt64.ofNat vaddrPage.toNat)
  assertBool "the ASID-retire operand encodes to (op_tag 2, asid 5, vaddr 0)"
    ((encodeAsidInvalidation asid5).toOpTag == 2 &&
     (encodeAsidInvalidation asid5).toAsid == UInt16.ofNat 5 &&
     (encodeAsidInvalidation asid5).toVaddr == 0)
  assertBool "every operand's op_tag is in the Rust decode's [0,4) range"
    ([TlbInvalidation.vmalle1, opUnmapTarget, encodeAsidInvalidation asid5,
      TlbInvalidation.vale1 (UInt16.ofNat 5) (UInt64.ofNat 0x1000)].all
      fun op => op.toOpTag.toNat < 4)
  assertBool "a slot's head word hands the HAL the operand's own tag and ASID"
    ([TlbInvalidation.vmalle1, opUnmapTarget, encodeAsidInvalidation asid5,
      TlbInvalidation.vale1 (UInt16.ofNat 5) (UInt64.ofNat 0x1000)].all fun op =>
      SeLe4n.Kernel.laneSlotOpTag op.headWord == op.toOpTag &&
        (op.headWord % 65536).toUInt16 == op.toAsid)
  -- withLockSet carriage (debt (5) slice): a 2PL bracket whose guarded action
  -- frames the shootdown state leaves the lanes as they were.  Witness on a
  -- built state with the identity action.
  let lockSt : SeLe4n.Model.SystemState :=
    default
  assertBool "withLockSet over a shootdown-framing action leaves the lanes"
    (((SeLe4n.Kernel.Concurrency.withLockSet SeLe4n.Kernel.Concurrency.LockSet.empty
        core0 (fun s => (s, ()))
        ⟨lockSt, SeLe4n.Kernel.Concurrency.LockState.unheld⟩).1.kernel).tlbShootdown.lanes ==
      lockSt.tlbShootdown.lanes)

-- ----------------------------------------------------------------------------
-- §5.1  Per-core TLB model: accessors + local ops (SM7.C.1-C.3)
-- ----------------------------------------------------------------------------

/-- A 4-core board whose every core has cached the seeded translations: the
pre-state for the cross-core scenarios. -/
private def perCoreSeeded : Board :=
  { st := default, cached := .replicate numCores seededTlb }

/-- A complete live round on `b`: `initiator`'s commit posts `op` to `targets`,
retires it on itself, and each target's handler retires what it is owed. -/
private def boardRound? (b : Board) (initiator : CoreId) (targets : List CoreId)
    (op : TlbInvalidation) : Option Board :=
  some (targets.foldl Board.handle
    (b.committedBy initiator (tlbShootdownBroadcastCoalescing b.st initiator targets op)))

/-- `st` with initiator `c` owing target `t` the invalidation `op` on its lanes. -/
private def owe (st : SeLe4n.Model.SystemState) (t c : CoreId) (op : TlbInvalidation) :
    SeLe4n.Model.SystemState :=
  { st with tlbShootdown := { st.tlbShootdown with
      lanes := st.tlbShootdown.lanes.enqueue t c op } }

private def runPerCoreTlbLocalChecks : IO Unit := do
  IO.println "-- §5.1 per-core TLB model: accessors + local ops"
  -- SM7.C.3: a local invalidation reaches EXACTLY this core — the precise
  -- SMP hazard the cross-core broadcast (§5.2) closes.
  let stInv := perCoreSeeded.invalidate core0 [opUnmapTarget]
  assertBool "a local invalidation removes the target from THIS core"
    (!(tlbHasEntry (stInv.on core0) entryTarget))
  assertBool "a local invalidation leaves the STALE entry on OTHER cores (the SMP hazard)"
    ([core1, core2, core3].all fun c => tlbHasEntry (stInv.on c) entryTarget)
  assertBool "a local invalidation keeps the non-matching entries on this core"
    (tlbHasEntry (stInv.on core0) entryOtherVaddr &&
     tlbHasEntry (stInv.on core0) entryOtherAsid)

-- ----------------------------------------------------------------------------
-- §5.2  Per-core TLB model: cross-core broadcast + Theorem 3.3.1 (SM7.C.4-C.7)
-- ----------------------------------------------------------------------------

private def runPerCoreTlbBroadcastChecks : IO Unit := do
  IO.println "-- §5.2 per-core TLB model: cross-core invalidation + Theorem 3.3.1"
  let st' := tlbShootdownBroadcastCoalescing perCoreSeeded.st core0 (shootdownTargets core0)
    opUnmapTarget
  -- SM7.C.4: one .tlbShootdownReq SGI per target, in order.
  assertBool "the round's targets are every other core, in order"
    (shootdownTargets core0 == [core1, core2, core3])
  -- SM7.C.4: the round posts to the shootdown lanes (the wiring that makes
  -- perCoreTlb a genuine consumer of tlbShootdown).
  assertBool "the broadcast posts the operand to every target's lane"
    ([core1, core2, core3].all fun c =>
      (laneOps st'.tlbShootdown.lanes c core0).contains opUnmapTarget)
  assertBool "the broadcast owes the initiator nothing"
    (owedOn st' core0 == [])
  -- SM7.C.4/C.7: the broadcast frames the page-table subsystem
  -- (objects unchanged ⇒ resolveAsidRoot preserved).
  assertBool "the broadcast frames the object store"
    (st'.objectIds.length == perCoreSeeded.st.objectIds.length)

-- ----------------------------------------------------------------------------
-- §5.3  Per-core TLB: the operational round (the live drain), the total
--        coalescing form, and the runtime-decidable consistency checker
-- ----------------------------------------------------------------------------

private def runPerCoreTlbOperationalChecks : IO Unit := do
  IO.println "-- §5.3 per-core TLB: operational round + coalescing + decidable checker"
  -- SM7.C operational Theorem 3.3.1: the REAL per-core drain — the round the
  -- live `completeShootdownRounds` seam runs (`handleTlbShootdownReqOnCorePerCore`
  -- per target + the initiator local step) — removes the covered entry from
  -- every core's view, and the non-matching entries survive.
  match boardRound? perCoreSeeded core0 (shootdownTargets core0) opUnmapTarget with
  | none => assertBool "the operational per-core round succeeds from quiescence" false
  | some final => do
    assertBool "the operational per-core drain removes the covered entry from EVERY core"
      (allCores.all fun c => !(tlbHasEntry (final.on c) entryTarget))
    assertBool "the operational drain preserves the non-matching entries on every core"
      (allCores.all fun c =>
        tlbHasEntry (final.on c) entryOtherVaddr &&
        tlbHasEntry (final.on c) entryOtherAsid)
  assertBool "a board that has cached nothing is sound"
    (Board.sound (Board.cold default))
  assertBool "a cached entry whose ASID resolves to nothing is not sound"
    (!(Board.sound ((Board.cold default).insert core1 entryTarget)))
  -- PR #844 P1: the live catch-up (`shootdownCatchUpPerCore`, what
  -- `completeShootdownRounds` runs) drains the INITIATOR's own view too — the
  -- `tlbiForSharing` broadcast reaches the issuing PE, and `shootdownTargets`
  -- excludes it.  Seed a posted round, then run the catch-up.
  let posted := tlbShootdownBroadcastCoalescing perCoreSeeded.st core0 (shootdownTargets core0)
    opUnmapTarget
  let board : Board := { perCoreSeeded with st := posted }
  let caught := board.catchUp core0
  assertBool "the live catch-up drains every core's covered entry"
    (allCores.all fun c => !(tlbHasEntry (caught.on c) entryTarget))
  assertBool "and empties the initiator's lanes"
    (lanesEmpty caught.st)

-- ----------------------------------------------------------------------------
-- §5.4  SM7.F.1 — the translation-walk fill seam (perCoreTlb made fillable)
-- ----------------------------------------------------------------------------

private def runPerCoreTlbFillChecks : IO Unit := do
  IO.println "-- §5.4 per-core TLB: translation-walk fill (SM7.F.1)"
  -- Map (asid5, vaddrPage) into a real page-table-backed state, then walk-fill it.
  match vspaceMapPageWithFlush asid5 vaddrPage (SeLe4n.PAddr.ofNat 0x2000)
      .readOnly (udState []) with
  | .error _ => assertBool "the fill scenario maps the page" false
  | .ok ((), mapped) => do
    let stMapped := Board.cold mapped
    -- Before the walk, core0's view is empty (the live model only drained until SM7.F.1).
    assertBool "core0's view is empty before the translation-walk fill"
      ((stMapped.on core0).isEmpty)
    let stSpilled := stMapped.fill core0 asid5 vaddrPage
    -- The walk resolved the live mapping and cached it — perCoreTlb is now genuinely
    -- NON-empty on a real page-table-backed state (the SM7.F Comment-2 ask).
    assertBool "the translation-walk fill caches the mapped translation on core0 (SM7.F.1)"
      ((stSpilled.on core0).any (fun e => e.asid == asid5 && e.vaddr == vaddrPage))
    -- Locality: a walk is a this-core event (the SMP asymmetry).
    assertBool "the fill is local — other cores' views stay empty"
      ([core1, core2, core3].all fun c => (stSpilled.on c).isEmpty)
    -- Consistency-safety: the cached entry matches the page tables by construction.
    assertBool "the fill keeps the per-core consistency checker green (consistent by construction)"
      (Board.sound stSpilled)
    -- An unmapped address caches nothing (the walk misses → no-op): core0's
    -- view stays empty, whereas the mapped walk above populated it.
    assertBool "a walk of an unmapped address caches nothing (no-op)"
      (((stMapped.fill core0 asid5 (SeLe4n.VAddr.ofNat 0xDEAD000)).on core0).isEmpty)

-- ----------------------------------------------------------------------------
-- §5.5  SM7.F.2 — the pending-aware (honest) invariant: a stale cached entry
--        is admissible iff a shootdown is already pending to retire it.
-- ----------------------------------------------------------------------------

private def runPerCoreTlbPendingAwareChecks : IO Unit := do
  IO.println "-- §5.5 per-core TLB: pending-aware invariant (SM7.F.2)"
  match vspaceMapPageWithFlush asid5 vaddrPage (SeLe4n.PAddr.ofNat 0x2000)
      .readOnly (udState []) with
  | .error _ => assertBool "the scenario maps the page" false
  | .ok ((), mapped) => do
    let stMapped := Board.cold mapped
    -- Fill core0 with the (consistent) translation, then UNMAP the page from
    -- the page tables — core0's cached entry is now genuinely STALE.
    let stSpilled := stMapped.fill core0 asid5 vaddrPage
    match vspaceUnmapPageWithFlush asid5 vaddrPage stSpilled.st with
    | .error _ => assertBool "the scenario unmaps the page" false
    | .ok ((), unmapped) => do
      let stStale := { stSpilled with st := unmapped }
      -- No shootdown pending ⇒ the stale entry is INADMISSIBLE (the honest
      -- invariant rejects it; the old unconditional form would have too, but
      -- only because it never allowed a real stale entry at all).
      assertBool "a stale cached entry with NO pending shootdown FAILS the check (F.2)"
        (!(Board.sound stStale))
      -- Owe core0 an invalidation covering the page ⇒ the SAME stale entry
      -- becomes ADMISSIBLE (the pending disjunct) — the exact behaviour the
      -- honest invariant adds over the unconditional one.
      let stPending := { stStale with st := owe unmapped core0 core1 descUnmapPage.op }
      assertBool "the same stale entry becomes admissible once a covering shootdown is pending (F.2)"
        (Board.sound stPending)

-- ----------------------------------------------------------------------------
-- §5.6  SM7.F.2a — the initiator-atomic unmap: the initiator's own view is
--        retired atomically with the round posting (PR #844 review-2 P2).
-- ----------------------------------------------------------------------------

private def runPerCoreTlbInitiatorAtomicChecks : IO Unit := do
  IO.println "-- §5.6 per-core TLB: initiator-atomic unmap (SM7.F.2a, PR #844 P2)"
  match vspaceMapPageWithFlush asid5 vaddrPage (SeLe4n.PAddr.ofNat 0x2000)
      .readOnly (udState []) with
  | .error _ => assertBool "the scenario maps the page" false
  | .ok ((), mapped) => do
    let stMapped := Board.cold mapped
    -- Fill the initiator (core0) AND a remote (core1) with the translation.
    let stSpilled := (stMapped.fill core0 asid5 vaddrPage).fill core1 asid5 vaddrPage
    assertBool "both the initiator and a remote core cache the translation pre-unmap"
      ((stSpilled.on core0).any (fun e => e.asid == asid5 && e.vaddr == vaddrPage) &&
       (stSpilled.on core1).any (fun e => e.asid == asid5 && e.vaddr == vaddrPage))
    -- The initiator-atomic unmap: erase the page, post to remote targets, AND
    -- retire the initiator's own view — all in one committed transition.
    match stSpilled.unmapPage core0 asid5 vaddrPage with
    | .error _ => assertBool "the initiator-atomic unmap succeeds" false
    | .ok stAtomic => do
      -- The initiator's own stale entry is GONE (retired atomically).
      assertBool "the initiator's own view no longer holds the unmapped translation (retired atomically)"
        (!((stAtomic.on core0).any (fun e => e.asid == asid5 && e.vaddr == vaddrPage)))
      -- A remote keeps the (now-stale) entry, but the round posted a covering descriptor to it.
      assertBool "a remote core keeps its cached entry but is covered by the posted descriptor"
        ((stAtomic.on core1).any (fun e => e.asid == asid5 && e.vaddr == vaddrPage) &&
         (laneOps stAtomic.st.tlbShootdown.lanes core1 core0).contains descUnmapPage.op)
      -- The whole committed state satisfies the pending-aware per-core invariant:
      -- initiator consistent (retired), remotes stale-but-covered.
      assertBool "the committed initiator-atomic state keeps the per-core checker GREEN (F.2a)"
        (Board.sound stAtomic)
    -- Contrast: the plain unmap-with-shootdown leaves the initiator stale-and-uncovered
    -- (shootdownTargets EXCLUDES the initiator), so the checker is RED — the exact
    -- gap the PerCore wrapper closes.
    match vspaceUnmapPageWithShootdown core0 asid5 vaddrPage stSpilled.st with
    | .error _ => assertBool "the plain unmap-with-shootdown succeeds" false
    | .ok ((), plain) => do
      let stPlain := { stSpilled with st := plain }
      assertBool "the plain unmap leaves the initiator's own view stale (no local retirement)"
        ((stPlain.on core0).any (fun e => e.asid == asid5 && e.vaddr == vaddrPage))
      assertBool "the plain unmap owes the initiator's own core nothing"
        ((owedOn stPlain.st core0).isEmpty)
      assertBool "so the plain unmap leaves the per-core checker RED — the gap the PerCore wrapper closes"
        (!(Board.sound stPlain))

-- ----------------------------------------------------------------------------
-- §5.7  SM7.F (PR #844 review-3) — a cached entry whose ASID no longer resolves
--        (use-after-retype) is STALE, not vacuously consistent.
-- ----------------------------------------------------------------------------

private def runPerCoreTlbUseAfterRetypeChecks : IO Unit := do
  IO.println "-- §5.7 per-core TLB: use-after-retype (unresolvable ASID) rejected (SM7.F)"
  match vspaceMapPageWithFlush asid5 vaddrPage (SeLe4n.PAddr.ofNat 0x2000)
      .readOnly (udState []) with
  | .error _ => assertBool "the scenario maps the page" false
  | .ok ((), mapped) => do
    let stMapped := Board.cold mapped
    let stSpilled := stMapped.fill core0 asid5 vaddrPage
    -- While asid5 resolves, the cached entry is genuinely consistent (checker GREEN).
    assertBool "a walk-filled entry with a resolvable ASID passes the checker"
      (Board.sound stSpilled)
    -- Model a retype: asid5 no longer resolves (the VSpaceRoot is gone / rebound),
    -- but the old translation is still cached on core0.  Carry the filled view onto
    -- the VSpaceRoot-free base state.
    let stRetyped : Board := { stSpilled with st := udState [] }
    -- The OLD implication form accepted this VACUOUSLY (unresolvable ASID ⇒ premise
    -- unsatisfiable ⇒ trivially consistent).  The conjunction form (SM7.F) flags it
    -- as the stale use-after-retype entry it is — checker RED, no pending cover.
    assertBool "a cached entry whose ASID no longer resolves FAILS the checker (use-after-retype)"
      (!(Board.sound stRetyped))
    -- ...unless a covering shootdown is already pending for its core (the pending
    -- disjunct): then the stale entry is admissible (scheduled for retirement).
    let stRetypedPending := { stRetyped with st := owe stRetyped.st core0 core1 descUnmapPage.op }
    assertBool "the same use-after-retype entry becomes admissible once a covering shootdown is pending"
      (Board.sound stRetypedPending)

-- ----------------------------------------------------------------------------
-- §5.8  SM7.F (PR #844 review-3) — the coalescing eager view FULL-FLUSHES an
--        overflowed target, matching the coalesced `.vmalle1` it posts.
-- ----------------------------------------------------------------------------

private def runPerCoreTlbCoalescingOverflowChecks : IO Unit := do
  IO.println "-- §5.8 per-core TLB: coalescing view full-flushes an overflowed target (SM7.F)"
  -- Fill core0's lane on core1 to capacity, so THIS round's post coalesces to `.vmalle1`.
  let fill := fun (n : Nat) =>
    (List.replicate n descUnmapPage.op).foldl (fun st op => owe st core1 core0 op)
      (default : SeLe4n.Model.SystemState)
  let b : Board := (Board.cold (fill laneSlots)).insert core1 entryOtherVaddr
  assertBool "core0's lane on core1 is at capacity (so the round coalesces to a full flush)"
    ((laneOps b.st.tlbShootdown.lanes core1 core0).length == laneSlots)
  assertBool "the round's op does NOT cover the seeded entry (a different vaddr)"
    (!(tlbEntryMatches opUnmapTarget entryOtherVaddr))
  let posted := tlbShootdownBroadcastCoalescing b.st core0
    (shootdownTargets core0) opUnmapTarget
  let caught := { b with st := posted }.handle core1
  assertBool "the overflowed target is full-flushed (even op-unrelated entries go)"
    ((caught.on core1).isEmpty)
  assertBool "a round that did not overflow keeps the op-unrelated entry"
    (let one := tlbShootdownBroadcastCoalescing (default : SeLe4n.Model.SystemState) core0
       (shootdownTargets core0) opUnmapTarget
     tlbHasEntry (({ b with st := one }.handle core1).on core1) entryOtherVaddr)
  -- PR #844 review-3 Finding 4: a DUPLICATE target that only reaches capacity on
  -- its SECOND visit must still be full-flushed: the posting fold consults the
  -- EVOLVING lane, not the fixed pre-round state.  The lane starts one below
  -- capacity, and the round posts to [core1, core1].
  let b : Board := (Board.cold (fill (laneSlots - 1))).insert core1 entryOtherVaddr
  let after := fun targets =>
    ({ b with st := tlbShootdownBroadcastCoalescing b.st core0 targets opUnmapTarget }.handle
      core1).on core1
  assertBool "a duplicate target that overflows on its second visit is full-flushed (Finding 4)"
    ((after [core1, core1]).isEmpty)
  assertBool "a single (non-overflowing) visit keeps the op-unrelated entry"
    (tlbHasEntry (after [core1]) entryOtherVaddr)

-- ----------------------------------------------------------------------------
-- §5.10  SM7.F.4 — the operative live lifecycle: a live map FILLS a real
--         per-core entry, a live cross-core unmap POSTS a covering round, and
--         the deferred catch-up REMOVES the (now-stale) remote entry — under
--         the pending-aware invariant, with a single serialized round.  The
--         two wrappers exercised here are exactly what the live `.vspaceMap` /
--         `.vspaceUnmap` dispatch routes through (per the `dispatchWithCapChecked_*
--         _delegates` theorems), so this is the end-to-end acceptance scenario.
-- ----------------------------------------------------------------------------

private def runPerCoreTlbLiveLifecycleChecks : IO Unit := do
  IO.println "-- §5.10 per-core TLB: live map→fill→cross-core unmap→catch-up (SM7.F.4)"
  -- core1 performs the LIVE map wrapper: it maps (asid5, vaddrPage) into the
  -- page tables AND caches the freshly-established, consistent-by-construction
  -- translation on its OWN perCoreTlb view (the live fill — SM7.F.4(a)).
  match (Board.cold (udState [])).mapPage core1 asid5 vaddrPage
      (SeLe4n.PAddr.ofNat 0x2000) .readOnly with
  | .error _ => assertBool "the live per-core map succeeds" false
  | .ok stMapB => do
    -- (1) the fill is OPERATIVE: perCoreTlb now holds a REAL entry on the live
    -- syscall path (the whole point of F.4 — the model is no longer vacuous),
    -- and the fill is a this-core event.
    assertBool "the live map caches the translation on the mapping core's own view (F.4(a) fill)"
      ((stMapB.on core1).any (fun e => e.asid == asid5 && e.vaddr == vaddrPage))
    assertBool "the fill is core-local — no other core cached it"
      ([core0, core2, core3].all fun c => (stMapB.on c).isEmpty)
    assertBool "the map+fill keeps the per-core checker green + shootdown quiescent"
      (Board.sound stMapB && lanesEmpty stMapB.st)
    -- core0 performs the LIVE cross-core unmap wrapper: erases the mapping,
    -- posts a covering `.vae1` descriptor to every remote core (incl. core1),
    -- and retires its OWN view atomically (SM7.F.4(b)(i)).
    match stMapB.unmapPage core0 asid5 vaddrPage with
    | .error _ => assertBool "the live cross-core unmap succeeds" false
    | .ok stUnmapA => do
      -- (2) core1's cached entry is now STALE (its page-table mapping is gone),
      -- still present — but COVERED by the descriptor the round posted, so the
      -- pending-aware checker stays GREEN (the honest invariant's whole point).
      assertBool "the remote mapping core still holds the (now-stale) entry before catch-up"
        ((stUnmapA.on core1).any (fun e => e.asid == asid5 && e.vaddr == vaddrPage))
      assertBool "the unmap posts a covering invalidation to the remote mapping core"
        ((laneOps stUnmapA.st.tlbShootdown.lanes core1 core0).contains opUnmapTarget)
      assertBool "the initiator's own view was retired atomically with the unmap (F.4(b)(i))"
        (!((stUnmapA.on core0).any (fun e => e.asid == asid5 && e.vaddr == vaddrPage)))
      assertBool "the committed post-unmap state keeps the per-core checker GREEN (pending disjunct)"
        (Board.sound stUnmapA)
      -- (3) the deferred catch-up (exactly what `completeShootdownRounds` runs)
      -- drains every remote target's queue onto its own view — core1's stale
      -- entry is now PROVABLY REMOVED (the SMP-C4 use-after-unmap closure made
      -- operative on a real cached entry).  A single serialized round: no
      -- cross-round draining.
      let stFinal := stUnmapA.catchUp core0
      assertBool "the catch-up removes the stale entry from the remote mapping core (F.4 acceptance)"
        (!((stFinal.on core1).any (fun e => e.asid == asid5 && e.vaddr == vaddrPage)))
      assertBool "the catch-up empties the remote target's lanes"
        ((owedOn stFinal.st core1).isEmpty)
      assertBool "after the catch-up the per-core checker is GREEN"
        (Board.sound stFinal)

-- ----------------------------------------------------------------------------
-- §5.11  SM7.F.5 — the ACCESS-time fill: the plan's acceptance criterion
--         ("map → access (fill) → cross-core unmap") with a genuine *access*.
--
--         §5.10 above walks map → fill → unmap, but its fill is the *mapping*
--         core caching what it just installed.  Until SM7.F.5 that was the
--         only fill in the model, so a core that merely ACCESSED a page some
--         other core had mapped cached nothing, and both Theorem 3.3.1 and the
--         13th bundle conjunct were vacuous for it — the common case on real
--         hardware, and exactly the case a shootdown exists to handle.
--
--         Here core1 maps, **core0 accesses** (a user access on core0, whose
--         page-table walk fills core0's TLB, `Board.fill`), and core1 then
--         unmaps cross-core.  The kernel's own reads of a thread's IPC buffer
--         are made at physical addresses through the kernel's mapping of RAM,
--         as seL4's are (`lookupIPCBuffer`), and cache no user translation.
-- ----------------------------------------------------------------------------

private def runPerCoreTlbAccessFillChecks : IO Unit := do
  IO.println "-- §5.11 per-core TLB: access-time fill on a non-mapping core (SM7.F.5)"
  -- `udState`'s caller has its IPC buffer at `vaddrPage`, in the `asid5` root.
  -- core1 maps that page; only core1 caches it (the F.4 mapping-seam fill).
  match (Board.cold (udState [])).mapPage core1 asid5 vaddrPage
      (SeLe4n.PAddr.ofNat 0x2000) .readOnly with
  | .error _ => assertBool "the live per-core map succeeds" false
  | .ok stMapB => do
    assertBool "before any access, the non-mapping core has cached nothing"
      ((stMapB.on core0).isEmpty)
    -- a thread running on core0 touches that page: the walk fills core0's
    -- TLB -- a core caching a translation it did NOT establish.
    let stAccessed := stMapB.fill core0 asid5 vaddrPage
    assertBool "the access-time walk caches the page on the ACCESSING core"
      ((stAccessed.on core0).any
        (fun e => e.asid == asid5 && e.vaddr == vaddrPage))
    -- The load-bearing negative: a walk of a page the root does not map
    -- resolves nothing, so it caches nothing.
    assertBool "a walk of an unmapped page caches nothing"
      (((stMapB.fill core0 asid5 (SeLe4n.VAddr.ofNat 0x7000)).on core0).isEmpty)
    assertBool "the access-time fill is core-local — no other core cached it"
      ([core2, core3].all fun c => (stAccessed.on c).isEmpty)
    assertBool "the access-time fill keeps the per-core checker green (consistent by construction)"
      (Board.sound stAccessed)
    assertBool "the access-time fill posts no shootdown — it is a pure TLB-model event"
      (lanesEmpty stAccessed.st)
    assertBool "the cached entry's physical page is the one the mapping installed"
      ((stAccessed.on core0).any
        (fun e => e.vaddr == vaddrPage && e.paddr == SeLe4n.PAddr.ofNat 0x2000))
    -- Now the cross-core unmap: core1 tears the mapping down.  core0's cached
    -- entry — acquired purely by ACCESS — is exactly what the shootdown must
    -- reach.  Before SM7.F.5 there was no such entry to reach.
    match stAccessed.unmapPage core1 asid5 vaddrPage with
    | .error _ => assertBool "the live cross-core unmap succeeds" false
    | .ok stUnmapB => do
      assertBool "the accessing core still holds its (now-stale) entry before catch-up"
        ((stUnmapB.on core0).any
          (fun e => e.asid == asid5 && e.vaddr == vaddrPage))
      assertBool "the unmap posts a covering invalidation to the ACCESSING core"
        ((laneOps stUnmapB.st.tlbShootdown.lanes core0 core1).contains opUnmapTarget)
      assertBool "the committed post-unmap state stays GREEN (stale but covered)"
        (Board.sound stUnmapB)
      -- The closure: the catch-up removes the access-acquired stale entry.
      let stFinal := stUnmapB.catchUp core1
      assertBool "the catch-up removes the ACCESS-acquired stale entry (SM7.F.5 acceptance)"
        (!((stFinal.on core0).any
          (fun e => e.asid == asid5 && e.vaddr == vaddrPage)))
      assertBool "the catch-up empties the accessing core's lanes"
        ((owedOn stFinal.st core0).isEmpty)
      assertBool "after the catch-up the per-core checker is GREEN"
        (Board.sound stFinal)

-- ----------------------------------------------------------------------------
-- §6  Concurrent-unmap stress: four cores, four rounds in flight
--
--     The model is deterministic and sequential, so genuine concurrency shows
--     up in exactly two places: (a) rounds *posted* before any catch-up drains
--     — the state the runtime reaches when four cores issue unmaps inside one
--     another's round window — and (b) the *order* the targets' handlers run
--     in.  This group drives both on a REAL page-table-backed state with REAL
--     cached translations (the SM7.F walk fills), and pins that neither the
--     pending-aware invariant nor the drained end state depends on either.
-- ----------------------------------------------------------------------------

/-- The storm's four pages — core `i` unmaps page `i`, all in `asid5`, with VA
and PA page-aligned (the v0.32.102 mapping-boundary guard). -/
private def stressAssignments : List (CoreId × SeLe4n.VAddr × SeLe4n.PAddr) :=
  [(core0, fixtureUserVAddr 0x1000, SeLe4n.PAddr.ofNat 0x10000),
   (core1, fixtureUserVAddr 0x2000, SeLe4n.PAddr.ofNat 0x11000),
   (core2, fixtureUserVAddr 0x3000, SeLe4n.PAddr.ofNat 0x12000),
   (core3, fixtureUserVAddr 0x4000, SeLe4n.PAddr.ofNat 0x13000)]

/-- The page operand core `c` posts in the storm (its assigned page).  Every
core of the 4-core topology is assigned, so the fallback is unreachable — and
it is deliberately an operand that covers **nothing** in this scenario (ASID 0,
address 0) rather than the full flush: a `.vmalle1` fallback would retire every
entry and so let a lost assignment pass the drain assertions instead of failing
them. -/
private def stressOpOf (c : CoreId) : TlbInvalidation :=
  match stressAssignments.find? (fun a => a.1 == c) with
  | some (_, va, _) => encodePageInvalidation asid5 va
  | none => encodePageInvalidation ⟨0⟩ (SeLe4n.VAddr.ofNat 0)

/-- All four storm pages mapped into a real VSpace — `none` if any map is
rejected, which keeps the scenario honest rather than silently vacuous. -/
private def stressMapped? : Option SeLe4n.Model.SystemState :=
  stressAssignments.foldlM
    (fun st a =>
      match vspaceMapPageWithFlush asid5 a.2.1 a.2.2 .readOnly st with
      | .error _ => none
      | .ok ((), st') => some st')
    (udState [])

/-- Every core walk-fills every storm page — the pre-state of a real storm, in
which each PE has translated through all four mappings. -/
private def stressFilled? : Option Board :=
  stressMapped?.map fun st =>
    allCores.foldl
      (fun s c =>
        stressAssignments.foldl (fun s' a => s'.fill c asid5 a.2.1) s)
      (Board.cold st)

/-- The storm itself: each core runs the LIVE initiator-atomic unmap wrapper
(what `.vspaceUnmap` dispatches to) for its own page, with **no** catch-up in
between — four rounds in flight at once. -/
private def stressStormed? : Option Board :=
  match stressFilled? with
  | none => none
  | some st =>
    stressAssignments.foldlM
      (fun s a =>
        match s.unmapPage a.1 asid5 a.2.1 with
        | .error _ => none
        | .ok s' => some s')
      st

/-- Does core `c`'s view still cache a translation for `vaddr` in `asid5`? -/
private def viewCaches (st : Board) (c : CoreId)
    (vaddr : SeLe4n.VAddr) : Bool :=
  (st.on c).any fun e => e.asid == asid5 && e.vaddr == vaddr

/-- Two boards agree on what every core has cached — mutual containment plus length,
the set comparison the §5.3 bridge check uses (entry order is an artefact of
the fill order, not an observable). -/
private def sameViews (a b : Board) : Bool :=
  allCores.all fun c =>
    (a.on c).length == (b.on c).length &&
    (a.on c).all (fun e => (b.on c).contains e) &&
    (b.on c).all (fun e => (a.on c).contains e)

/-- §6, part 3 of 3: rounds posted faster than the catch-up drains them
(backpressure to the capacity bound and past it), and a storm mixing operand
kinds — the drain must retire exactly what each core queued, neither less
(under-invalidation, unsafe) nor more (a blanket flush would mask a defect).

The three parts are defined in reverse call order (part 3, then 2, then the
`runConcurrentUnmapStressChecks` entry point) because Lean requires a
definition before its use; they are split at all per the thin-dispatcher
convention, since one deep `do`-chain blows clang's bracket-nesting limit. -/
private def runShootdownBackpressureChecks
    (stSpilled : Board) : IO Unit := do
  -- (5) BACKPRESSURE.  The caller-facing (total, coalescing) posting the live
  -- wrappers use never fails and never breaches the bound: at capacity a
  -- target's queue collapses to one full flush that supersedes every dropped
  -- descriptor (over-invalidation is safe; under-invalidation never is).
  let stormN := fun (n : Nat) =>
    (List.range n).foldl
      (fun s _ =>
        tlbShootdownBroadcastCoalescing s core0 (shootdownTargets core0)
          (stressOpOf core0))
      stSpilled.st
  let atCap := stormN laneSlots
  assertBool "four un-drained rounds fill each remote lane exactly to capacity"
    ([core1, core2, core3].all fun c =>
      (laneOps atCap.tlbShootdown.lanes c core0).length == laneSlots)
  let over :=
    tlbShootdownBroadcastCoalescing atCap core0 (shootdownTargets core0)
      (stressOpOf core0)
  assertBool "the fifth round collapses each full lane to one full flush"
    ([core1, core2, core3].all fun c =>
      laneOps over.tlbShootdown.lanes c core0 == [TlbInvalidation.vmalle1])
  assertBool "draining the collapsed lane empties every remote view"
    (let drained :=
      (shootdownTargets core0).foldl Board.handle { stSpilled with st := over }
     [core1, core2, core3].all fun c => (drained.on c).isEmpty)
  -- (6) MIXED operands in flight: core 0 posts a page unmap, core 1 an ASID
  -- retirement.  Each core's drain retires exactly ITS queue — core 1 never
  -- saw the `.aside1` (it initiated it), so its three remaining translations
  -- survive.  A blanket-flush regression in the handler fails right here.
  let mixed :=
    tlbShootdownBroadcastCoalescing
      (tlbShootdownBroadcastCoalescing stSpilled.st core0 (shootdownTargets core0)
        (stressOpOf core0))
      core1 (shootdownTargets core1) (encodeAsidInvalidation asid5)
  assertBool "a mixed storm owes the page operand and the ASID operand, each on its initiator's lane"
    (owedOn mixed core2 == [stressOpOf core0, encodeAsidInvalidation asid5])
  let mixedDrained := allCores.foldl Board.handle { stSpilled with st := mixed }
  assertBool "the ASID operand empties every core that queued it"
    ([core0, core2, core3].all fun c =>
      (mixedDrained.on c).isEmpty)
  assertBool "the ASID initiator's own view retires only the page it queued"
    ((mixedDrained.on core1).length == 3 &&
      !(viewCaches mixedDrained core1 (fixtureUserVAddr 0x1000)))
  assertBool "both initiators' catch-ups return the mixed storm's lanes to boot"
    (lanesEmpty (shootdownCatchUpPerCoreFrom (shootdownCatchUpPerCoreFrom mixed core0) core1))

/-- §6, part 2 of 3: the deferred catch-ups, and the visit-order independence
that makes one deterministic model fold stand for every hardware interleaving;
chains on to part 3 (`runShootdownBackpressureChecks`). -/
private def runConcurrentUnmapDrainChecks
    (stSpilled stStorm : Board) : IO Unit := do
  -- (3) the deferred catch-ups — exactly what `completeShootdownRounds` runs,
  -- one per round.  Round 0's catch-up retires page 0 on every other core and
  -- empties core 0's lanes; the other initiators' lanes wait for their own.
  let stAfter0 := stStorm.catchUp core0
  assertBool "round 0's catch-up retires page 0 on every remote core"
    ([core1, core2, core3].all fun c => !(viewCaches stAfter0 c (fixtureUserVAddr 0x1000)))
  assertBool "and leaves the other rounds owed (covered)"
    ((owedOn stAfter0.st core0).length == 3 && Board.sound stAfter0)
  let stAfterAll :=
    (((stAfter0.catchUp core1).catchUp core2).catchUp core3)
  assertBool "every round's catch-up, run in turn, leaves every view clean"
    (allCores.all fun c => (stAfterAll.on c).isEmpty)
  assertBool "after the storm drains the lanes are back at boot"
    (lanesEmpty stAfterAll.st)
  assertBool "the drained state is consistent with no pending cover left"
    (Board.sound stAfterAll)
  assertBool "a second catch-up of a drained initiator is inert"
    (sameViews stAfterAll (stAfterAll.catchUp core0) &&
      (stAfterAll.catchUp core0).st.tlbShootdown.lanes == stAfterAll.st.tlbShootdown.lanes)
  -- (4) ORDER INDEPENDENCE — the concurrency claim.  On hardware the four
  -- targets take their `.tlbShootdownReq` SGIs and retire in whatever order the
  -- GIC delivers them; the model commits ONE fold order.  Folding the live
  -- per-core handler over three different visit orders computes the identical
  -- state (`handleTlbShootdownReqOnCorePerCore_comm`), so the model's order is
  -- a faithful representative of every hardware interleaving.
  let drainIn := fun (order : List CoreId) =>
    order.foldl Board.handle stStorm
  let ascending := drainIn [core0, core1, core2, core3]
  let descending := drainIn [core3, core2, core1, core0]
  let interleaved := drainIn [core2, core0, core3, core1]
  assertBool "every visit order drains every core's view identically"
    (sameViews ascending descending && sameViews ascending interleaved)
  assertBool "a full 4-core drain leaves every view clean"
    (allCores.all fun c => (ascending.on c).isEmpty)
  runShootdownBackpressureChecks stSpilled

private def runConcurrentUnmapStressChecks : IO Unit := do
  IO.println "-- §6 concurrent-unmap stress: 4 cores, 4 rounds in flight"
  match stressFilled? with
  | none =>
    assertBool "the storm scenario builds (4 maps + 16 walk fills)" false
  | some stSpilled => do
    -- (0) the pre-state is real: four page-table-backed mappings, cached on
    -- every core, quiescent and per-core consistent.
    assertBool "every core caches all four translations before the storm"
      (allCores.all fun c =>
        stressAssignments.all fun a => viewCaches stSpilled c a.2.1)
    assertBool "the pre-state owes nothing and is per-core consistent"
      (lanesEmpty stSpilled.st && Board.sound stSpilled)
    match stressStormed? with
    | none =>
      assertBool "all four concurrent unmaps commit" false
    | some stStorm => do
      -- (1) posting exactness: each core's queue holds exactly the three
      -- descriptors the OTHER three initiators posted, in initiation order.
      assertBool "each core is owed exactly the three remote initiators' pages, one per lane"
        (allCores.all fun c =>
          stressAssignments.all fun a =>
            laneOps stStorm.st.tlbShootdown.lanes c a.1 ==
              (if a.1 == c then [] else [encodePageInvalidation asid5 a.2.1]))
      -- (2) initiator-atomicity: each core retired its OWN operand with its own
      -- unmap; the other three pages are stale on it — but covered by pending
      -- descriptors, so the honest invariant stays GREEN mid-storm.
      assertBool "each initiator retired its own page atomically with its unmap"
        (stressAssignments.all fun a => !(viewCaches stStorm a.1 a.2.1))
      assertBool "each core still holds the other three (now stale) translations"
        (stressAssignments.all fun a =>
          (stressAssignments.filter (fun b => b.1 != a.1)).all fun b =>
            viewCaches stStorm a.1 b.2.1)
      assertBool "the page tables no longer resolve any of the four pages"
        (stressAssignments.all fun a =>
          match vspaceLookup asid5 a.2.1 stStorm.st with
          | .error _ => true
          | .ok _ => false)
      assertBool "mid-storm the pending-aware per-core invariant is GREEN"
        (Board.sound stStorm)
      runConcurrentUnmapDrainChecks stSpilled stStorm

-- ----------------------------------------------------------------------------
-- §8  SM7.F.3 — initiator-keyed lanes: a commit's catch-up drains ONLY its
--     own rounds
--
--     The model posting and the model catch-up are two separate atomic
--     commits, and only the *hardware* round runs under `SHOOTDOWN_ROUND_LOCK`.
--     So another core can post between them.  A whole-queue catch-up would
--     swallow that round's freshly-posted work and declare the model clean
--     before its SGIs had fired.  Keying the lanes on the initiator closes it:
--     a catch-up empties its own initiator's lanes and no other.  This group
--     exercises the closure on the SAME real page-table-backed storm §6 builds.
-- ----------------------------------------------------------------------------

private def runInitiatorKeyedChecks : IO Unit := do
  match stressFilled?, stressStormed? with
  | none, _ => assertBool "the storm scenario builds" false
  | _, none => assertBool "all four concurrent unmaps commit" false
  | some stSpilled, some stStorm => do
    let caught0 := stStorm.catchUp core0
    assertBool "core 0's catch-up empties core 0's lanes on every target"
      ([core1, core2, core3].all fun c => laneOps caught0.st.tlbShootdown.lanes c core0 == [])
    assertBool "core 0's catch-up leaves every CONCURRENT round's lanes"
      ([core1, core2, core3].all fun i =>
        (shootdownTargets i).all fun c =>
          laneOps caught0.st.tlbShootdown.lanes c i == [stressOpOf i])
    assertBool "core 0's round is retired on every remote view by its own catch-up"
      ([core1, core2, core3].all fun c =>
        !(viewCaches caught0 c (fixtureUserVAddr 0x1000)))
    assertBool "the other rounds' pages survive on the cores that did not initiate them"
      (viewCaches caught0 core1 (fixtureUserVAddr 0x3000))
    assertBool "after core 0's catch-up the pending-aware checker is GREEN"
      (Board.sound caught0)
    -- Every round's own catch-up, in either order, ends at boot: nothing is
    -- lost by refusing to drain a foreign round.
    let forward := [core0, core1, core2, core3].foldl Board.catchUp stStorm
    let backward := [core3, core2, core1, core0].foldl Board.catchUp stStorm
    assertBool "running every commit's own catch-up empties every lane"
      (lanesEmpty forward.st && lanesEmpty backward.st)
    assertBool "and leaves no core caching any of the four unmapped pages, in either order"
      (sameViews forward backward &&
        allCores.all fun c => stressAssignments.all fun a => !(viewCaches forward c a.2.1))
    assertBool "the fully-caught-up state is per-core consistent"
      (Board.sound forward)
    -- Inertness: an initiator that posted nothing has nothing to catch up.
    let inert := stSpilled.catchUp core0
    assertBool "a catch-up with nothing posted empties nothing and retires nothing"
      (inert.st.tlbShootdown.lanes == stSpilled.st.tlbShootdown.lanes &&
        sameViews inert stSpilled)

/-- A second page under `asid5`, so one teardown removes two live mappings. -/
private def vaddrPage2 : SeLe4n.VAddr := fixtureUserVAddr 0x3000

/-- `vspaceScenarioState` with `vaddrPage` and `vaddrPage2` mapped, through the
live map, so the teardown below runs against mappings the kernel made. -/
private def twoPageState : Option SeLe4n.Model.SystemState :=
  match vspaceMapPageWithFlush asid5 vaddrPage (SeLe4n.PAddr.ofNat 0x2000) .readOnly
      vspaceScenarioState with
  | .error _ => none
  | .ok ((), st1) =>
    match vspaceMapPageWithFlush asid5 vaddrPage2 (SeLe4n.PAddr.ofNat 0x4000) .readOnly st1 with
    | .error _ => none
    | .ok ((), st2) => some st2

/-- §8, part 2: one commit that opens TWO rounds — two page teardowns, as two
frame deletes run them (`unmapPageState`).  Both rounds sit on the
initiator's lanes, and its one catch-up drains both. -/
private def runTwoRoundCommitChecks : IO Unit := do
  match twoPageState with
  | none => assertBool "the two-page setup maps both pages" false
  | some stPre =>
  let op1 := encodePageInvalidation asid5 vaddrPage
  let op2 := encodePageInvalidation asid5 vaddrPage2
  let stPost := SeLe4n.Kernel.unmapPageState core0 asid5 vaddrPage2
    (SeLe4n.Kernel.unmapPageState core0 asid5 vaddrPage stPre)
  do
    assertBool "both rounds' invalidations are on every remote core's lane, in order"
      ([core1, core2, core3].all fun c =>
        laneOps stPost.tlbShootdown.lanes c core0 == [op1, op2])
    assertBool "the operands the round publishes are both rounds', deduplicated"
      (owedBy stPost core0 == [op1, op2])
    let caught := shootdownCatchUpPerCoreFrom stPost core0
    assertBool "the commit's own catch-up drains both of its rounds"
      (lanesEmpty caught)

/-- §8 dispatcher (the CLAUDE.md thin-dispatcher pattern): C-scope nesting
depth resets at each function boundary in the Lean codegen, so each part
stays well inside clang's `-fbracket-depth` limit. -/
private def runRoundGenerationChecks : IO Unit := do
  IO.println "-- §8 SM7.F.3 initiator-keyed catch-up"
  runInitiatorKeyedChecks
  runTwoRoundCommitChecks

-- ----------------------------------------------------------------------------
-- §7  Cross-cluster mock: the `.outer` portability seam, exercised
--
--     BCM2712 is a single Cortex-A76 cluster, so `TLBI VAE1IS` alone already
--     reaches every PE and the explicit-ack protocol is (on this target)
--     redundant.  It exists so a MULTI-cluster port stays correct: there the
--     Inner Shareable domain stops covering every core (plan §3.4).  This group
--     mocks that topology over the same four PEs — cluster A = {0,1}, cluster
--     B = {2,3} — and pins three things: the domain tag is the ONLY thing a
--     port changes (`tlbShootdown_outer_correct`); a bare IS broadcast leaves
--     the other cluster stale (the hazard); and the SGI + per-core-ack round
--     retires the entry on every PE regardless of the cluster boundary.
-- ----------------------------------------------------------------------------

/-- Mock cluster A of the two-cluster topology — the initiator's cluster. -/
private def mockClusterA : List CoreId := [core0, core1]

/-- Mock cluster B — the cores a single Inner Shareable broadcast would miss on
a multi-cluster SoC. -/
private def mockClusterB : List CoreId := [core2, core3]

/-- §7, part 2 of 2 (defined first — Lean requires a definition before its
use): the hazard a bare Inner Shareable broadcast leaves on a multi-cluster
SoC, the explicit-ack round that closes it across the boundary, and the hybrid
(IS-locally + SGI-remotely) protocol such a port would run — which the masked
round-open already supports without a protocol change. -/
private def runCrossClusterHazardChecks : IO Unit := do
  -- (3) THE HAZARD.  Model a bare IS broadcast on a two-cluster SoC as the
  -- per-core invalidation applied to the initiator's cluster alone: the remote
  -- cluster keeps the stale translation — the SMP-C4 use-after-unmap window
  -- that would reopen if the port dropped the explicit-ack round.
  let isOnly :=
    mockClusterA.foldl (fun s c => s.invalidate c [opUnmapTarget])
      perCoreSeeded
  assertBool "a cluster-local IS broadcast cleans the initiator's own cluster"
    (mockClusterA.all fun c => !(tlbHasEntry (isOnly.on c) entryTarget))
  assertBool "a cluster-local IS broadcast leaves the REMOTE cluster stale"
    (mockClusterB.all fun c => tlbHasEntry (isOnly.on c) entryTarget)
  -- (4) the explicit-ack round closes it: SGI + per-core handler + ack retires
  -- the entry on every PE, cluster boundary notwithstanding.
  match boardRound? perCoreSeeded core0 (shootdownTargets core0) opUnmapTarget with
  | none => assertBool "the cross-cluster round opens from quiescence" false
  | some final => do
    assertBool "the explicit-ack round retires the entry in BOTH mock clusters"
      (allCores.all fun c => !(tlbHasEntry (final.on c) entryTarget))
    assertBool "the cross-cluster round's catch-up returns the lanes to boot"
      (lanesEmpty (shootdownCatchUpPerCoreFrom final.st core0))
  -- (5) THE HYBRID a real multi-cluster port would run: keep the IS broadcast
  -- for the initiator's own cluster and use the SGI round for the remote
  -- cluster only.  The masked round-open already supports the narrowed target
  -- set, so the port is a target-set + domain-tag change, not a protocol one.
  let narrowed := tlbShootdownBroadcastCoalescing perCoreSeeded.st core0 mockClusterB opUnmapTarget
  assertBool "the narrowed round owes only the remote cluster"
    (owedOn narrowed core0 == [] && owedOn narrowed core1 == [] &&
      mockClusterB.all fun c => owedOn narrowed c == [opUnmapTarget])
  match boardRound? perCoreSeeded core0 mockClusterB opUnmapTarget with
  | none => assertBool "the narrowed round completes" false
  | some remoteOnly => do
    assertBool "the narrowed round retires the entry across the boundary"
      (mockClusterB.all fun c => !(tlbHasEntry (remoteOnly.on c) entryTarget))
    assertBool "the narrowed round leaves the cluster-mate to the IS broadcast"
      (tlbHasEntry (remoteOnly.on core1) entryTarget)
    assertBool "IS-locally + SGI-remotely cleans every PE of both clusters"
      (let hybrid := remoteOnly.invalidate core1 [opUnmapTarget]
       allCores.all fun c => !(tlbHasEntry (hybrid.on c) entryTarget))
  -- (6) symmetry: a round initiated inside the remote cluster reaches back.
  match boardRound? perCoreSeeded core2 (shootdownTargets core2) opUnmapTarget with
  | none => assertBool "a round initiated in cluster B opens" false
  | some fromB =>
    assertBool "a cluster-B round retires the entry in cluster A too"
      (allCores.all fun c => !(tlbHasEntry (fromB.on c) entryTarget))

private def runCrossClusterMockChecks : IO Unit := do
  IO.println "-- §7 cross-cluster mock: the .outer portability seam"
  -- (0) the mock is a MOCK: today's binding is single-cluster and the real
  -- target set already spans both mock clusters.
  assertBool "the live platform binding issues inner-shareable maintenance"
    (decide (SeLe4n.Kernel.shootdownSharingDomain = .inner))
  assertBool "the real target set crosses the mock cluster boundary"
    (shootdownTargets core0 == [core1, core2, core3])
  -- (1) the sharing domain changes the emitted instruction variant and the
  -- barrier — and nothing else.
  assertBool "the domain tags are distinct and inside the Rust decoder's range"
    (SeLe4n.Kernel.Concurrency.SharingDomain.inner.toTag == 0 &&
      SeLe4n.Kernel.Concurrency.SharingDomain.outer.toTag == 1)
  assertBool "the domain selects ISH vs OSH for the completing barrier"
    (decide (SeLe4n.Kernel.Concurrency.dsbForSharing .inner = .dsbIsh) &&
      decide (SeLe4n.Kernel.Concurrency.dsbForSharing .outer = .dsbOsh))
  -- (2) `tlbShootdown_outer_correct`, computed: the outer-shareable round is
  -- state-identical to the inner one — every SM7.B round theorem transports.
  runCrossClusterHazardChecks

-- ----------------------------------------------------------------------------
-- §8  Deterministic 4-core shootdown trace + golden fixture
--
--     Every line is COMPUTED from the live `vspaceMapPageCheckedWithShootdown
--     FromStatePerCore` / `vspaceUnmapPageWithShootdownPerCore` /
--     `shootdownCatchUpPerCore` decisions on a real page-table-backed state, so
--     a shootdown-logic regression diverges the fixture byte-for-byte.  The
--     `[smp-tlb-shootdown]` prefix is the fixture extraction key.
-- ----------------------------------------------------------------------------

/-- The trace's live pipeline: core 1 maps + caches the page, core 0 unmaps it
across cores, and the deferred catch-up drains every target.  `none` if any
live transition rejects — which the trace surfaces rather than hides. -/
private def tracePipeline? :
    Option (Board × Board × Board) :=
  match (Board.cold (udState [])).mapPage core1 asid5 vaddrPage
      (SeLe4n.PAddr.ofNat 0x2000) .readOnly with
  | .error _ => none
  | .ok stMap =>
    match stMap.unmapPage core0 asid5 vaddrPage with
    | .error _ => none
    | .ok stUnmap =>
      some (stMap, stUnmap, stUnmap.catchUp core0)

/-- Per-core view size + what the lanes owe it — the observable pair the trace
reports for each core at each stage. -/
private def coreLine (tag : String) (st : Board)
    (c : CoreId) : String :=
  s!"[smp-tlb-shootdown] {tag} core {c.val}: {(st.on c).length} \
entries, {(owedOn st.st c).length} pending"

/-- The green/red verdict of the pending-aware per-core invariant. -/
private def checkerVerdict (st : Board) : String :=
  if Board.sound st then "GREEN" else "RED"

private def shootdownTraceLines : List String :=
  match tracePipeline?, stressStormed? with
  | some (stMap, stUnmap, stFinal), some stStorm =>
    let storm := allCores.foldl Board.handle stStorm
    [ s!"[smp-tlb-shootdown] live map on core 1 caches \
{(stMap.on core1).length} entry; the map posts no round \
(quiescent {lanesEmpty stMap.st})" ]
    ++ allCores.map (coreLine "after map" stMap)
    ++ [ s!"[smp-tlb-shootdown] core 0 unmap: page tables resolve (asid 5, va \
0x1000) = {match vspaceLookup asid5 vaddrPage stUnmap.st with
  | .error _ => "unmapped" | .ok _ => "STILL MAPPED"}"
       , s!"[smp-tlb-shootdown] posted operand (raw FFI encoding): op_tag \
{opUnmapTarget.toOpTag} asid {opUnmapTarget.toAsid} vaddr {opUnmapTarget.toVaddr}"
       , s!"[smp-tlb-shootdown] round SGIs: {(shootdownTargets core0).length} × \
tlbShootdownReq" ]
    ++ allCores.map (coreLine "after unmap" stUnmap)
    ++ [ s!"[smp-tlb-shootdown] pending-aware invariant after unmap: \
{checkerVerdict stUnmap}" ]
    ++ allCores.map (coreLine "after catch-up" stFinal)
    ++ [ s!"[smp-tlb-shootdown] round complete: quiescent \
{lanesEmpty stFinal.st}, invariant {checkerVerdict stFinal}"
       , s!"[smp-tlb-shootdown] storm: 4 concurrent rounds leave pending \
{allCores.map (fun c => (owedOn stStorm.st c).length)} and \
cached {allCores.map (fun c => (stStorm.on c).length)}, invariant \
{checkerVerdict stStorm}"
       , s!"[smp-tlb-shootdown] storm drained: quiescent \
{lanesEmpty ([core0, core1, core2, core3].foldl Board.catchUp stStorm).st}, cached entries left \
{(allCores.map (fun c => (storm.on c).length)).sum}"
       , s!"[smp-tlb-shootdown] cross-cluster: outer tag \
{SeLe4n.Kernel.Concurrency.SharingDomain.outer.toTag} vs inner tag \
{SeLe4n.Kernel.Concurrency.SharingDomain.inner.toTag}" ]
  | _, _ => ["[smp-tlb-shootdown] PIPELINE ERROR: a live shootdown transition failed"]

private def traceFixturePath : String := "tests/fixtures/smp_tlb_shootdown.expected"

/-- §8: print the deterministic 4-core shootdown trace and verify it
byte-for-byte against the golden fixture.  The lines print before the (strict)
verification, so the fixture is regenerable via
`lake exe smp_tlb_shootdown_suite | grep '^\[smp-tlb-shootdown\]'` (the
brackets MUST be escaped — unescaped they form a regex character class that
also matches the suite's `--` section headers, corrupting the fixture). -/
private def runTraceFixtureCheck : IO Unit := do
  IO.println "-- §8 deterministic 4-core shootdown trace (golden fixture)"
  for l in shootdownTraceLines do
    IO.println l
  let expectedContent := String.intercalate "\n" shootdownTraceLines ++ "\n"
  let fixtureExists ← System.FilePath.pathExists traceFixturePath
  if !fixtureExists then
    IO.println s!"  FAIL: golden fixture {traceFixturePath} not found"
    IO.println s!"        regenerate: lake exe smp_tlb_shootdown_suite | \
grep '^\\[smp-tlb-shootdown\\]' > {traceFixturePath}"
    throw (IO.userError s!"missing fixture {traceFixturePath}")
  let actual ← IO.FS.readFile traceFixturePath
  if actual == expectedContent then
    IO.println s!"  PASS: shootdown trace matches golden fixture {traceFixturePath}"
  else
    IO.println s!"  FAIL: shootdown trace differs from golden fixture {traceFixturePath}"
    IO.println "        the live trace is printed above; regenerate with:"
    IO.println s!"          lake exe smp_tlb_shootdown_suite | \
grep '^\\[smp-tlb-shootdown\\]' > {traceFixturePath}"
    IO.println s!"          (then refresh {traceFixturePath}.sha256 — see tests/fixtures/README.md)"
    throw (IO.userError "shootdown trace fixture mismatch")

-- ----------------------------------------------------------------------------
-- Runner
-- ----------------------------------------------------------------------------

def runSmpTlbShootdownChecks : IO Unit := do
  IO.println "WS-SM SM7.A + SM7.B + SM7.C — TLB shootdown state + protocol + per-core model suite"
  IO.println "===================================================="
  runDescriptorChecks
  runLaneChecks
  runPostingChecks
  runLockOrderChecks
  runInvalidationSemanticsChecks
  runBroadcastChecks
  runHandlerChecks
  runProtocolRoundChecks
  runCallerWrapperChecks
  runProtocolLockSetChecks
  runDiffRecoveryChecks
  runCompletionCutChecks
  runDebtClosureChecks
  runLiveDispatchChecks
  runPerCoreTlbLocalChecks
  runPerCoreTlbBroadcastChecks
  runPerCoreTlbOperationalChecks
  runPerCoreTlbFillChecks
  runPerCoreTlbPendingAwareChecks
  runPerCoreTlbInitiatorAtomicChecks
  runPerCoreTlbUseAfterRetypeChecks
  runPerCoreTlbCoalescingOverflowChecks
  runPerCoreTlbLiveLifecycleChecks
  runPerCoreTlbAccessFillChecks
  runConcurrentUnmapStressChecks
  runRoundGenerationChecks
  runCrossClusterMockChecks
  runTraceFixtureCheck
  IO.println "===================================================="
  IO.println "All SM7.A + SM7.B + SM7.C TLB shootdown + per-core model checks PASS."

end SeLe4n.Testing.SmpTlbShootdown

def main : IO Unit :=
  SeLe4n.Testing.SmpTlbShootdown.runSmpTlbShootdownChecks
