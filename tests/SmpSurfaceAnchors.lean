-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Testing.ObjectRepr
import SeLe4n.Kernel.Concurrency.LockPrimitives
import SeLe4n.Kernel.Concurrency.MemoryModel
import SeLe4n.Kernel.Concurrency.Locks.TicketLock
import SeLe4n.Kernel.Concurrency.Locks.TicketLockRefinement
import SeLe4n.Kernel.Concurrency.Locks.RwLock
import SeLe4n.Kernel.Concurrency.Locks.QueuedRwLockRefinement
import SeLe4n.Kernel.Concurrency.Locks.Refinement
import SeLe4n.Kernel.Concurrency.LockSet
import SeLe4n.Platform.FFI
import SeLe4n.Kernel.InformationFlow.ObservableStatePerCore
import SeLe4n.Kernel.InformationFlow.CovertChannelPerCore
import SeLe4n.Kernel.InformationFlow.Enforcement.Soundness
import SeLe4n.Kernel.Architecture.Invariant
import SeLe4n.Kernel.InformationFlow.Projection
import SeLe4n.Kernel.Architecture.SyscallReturn
import SeLe4n.Kernel.InformationFlow.FineLockFlow
import SeLe4n.Kernel.IPC.CrossCore.NotificationBindDispatch
import SeLe4n.Kernel.IPC.CrossCore.NotificationInvariant
import SeLe4n.Kernel.InformationFlow.Invariant
import SeLe4n.Kernel.Capability.Operations
import SeLe4n.Kernel.Architecture.SyscallArgDecode
import SeLe4n.Testing.RecordDecisions
import SeLe4n.Testing.SpecCopies

/-!
# WS-SM SM2.D.6 / SM8.E.1 — Verified-lock-primitive and information-flow anchors

Tier-3 surface anchors covering the SM2.D.7 lock-primitive theorem
aggregator, plus (§8) the
headline theorem surface of WS-SM SM8 — the plan's §6.1 "what SM8
proves" enumeration, across SM8.A per-core observable state, SM8.B
per-core non-interference, SM8.C the endpoint flow gate, SM8.D
information flow under fine locks, and SM8.E's promotion of the
two-phase-locking bracket into the canonical enforcement boundary.

Each `#check` is an elaboration-time gate: if the underlying symbol
is renamed, removed, or has its signature changed, the surface anchor
fails to elaborate and the suite no longer compiles.

The suite is a runnable executable (`lake exe smp_surface_anchors`).
Lean test executables link no HAL, so the runtime portion calls no
`Platform.FFI` symbol: it checks the lock inventory's size and
categories and reaches the headline theorems.
-/

namespace SeLe4n.Testing.SmpSurfaceAnchors

-- ============================================================================
-- §6 — SM2.D.7 — Lock-primitive theorem aggregator
-- ============================================================================

#check @SeLe4n.Kernel.Concurrency.LockPrimitiveCategory
#check @SeLe4n.Kernel.Concurrency.LockPrimitiveCategory.memoryModel
#check @SeLe4n.Kernel.Concurrency.LockPrimitiveCategory.ticketLock
#check @SeLe4n.Kernel.Concurrency.LockPrimitiveCategory.rwLock
#check @SeLe4n.Kernel.Concurrency.LockPrimitiveCategory.refinement

#check @SeLe4n.Kernel.Concurrency.LockPrimitiveTheorem
#check @SeLe4n.Kernel.Concurrency.LockPrimitiveTheorem.description
#check @SeLe4n.Kernel.Concurrency.LockPrimitiveTheorem.identifier
#check @SeLe4n.Kernel.Concurrency.LockPrimitiveTheorem.category

#check @SeLe4n.Kernel.Concurrency.lockPrimitives
#check @SeLe4n.Kernel.Concurrency.lockPrimitives_count
#check @SeLe4n.Kernel.Concurrency.lockPrimitives_memoryModel_count
#check @SeLe4n.Kernel.Concurrency.lockPrimitives_ticketLock_count
#check @SeLe4n.Kernel.Concurrency.lockPrimitives_rwLock_count
#check @SeLe4n.Kernel.Concurrency.lockPrimitives_refinement_count
#check @SeLe4n.Kernel.Concurrency.lockPrimitives_partition_sum
#check @SeLe4n.Kernel.Concurrency.lockPrimitives_identifiers_nodup
#check @SeLe4n.Kernel.Concurrency.lockPrimitives_descriptions_nodup

-- SM2.D TicketLockRefinement (F-01)
#check @SeLe4n.Kernel.Concurrency.TicketLockConcrete
#check @SeLe4n.Kernel.Concurrency.TicketLockConcrete.nextTicket
#check @SeLe4n.Kernel.Concurrency.TicketLockConcrete.serving
#check @SeLe4n.Kernel.Concurrency.TicketLockConcrete.unheld
#check @SeLe4n.Kernel.Concurrency.ticketLockSim
#check @SeLe4n.Kernel.Concurrency.ticketLockSim_unheld
#check @SeLe4n.Kernel.Concurrency.ticketLockSim_preserved_by_tryAcquire
#check @SeLe4n.Kernel.Concurrency.ticketLockSim_preserved_by_release
#check @SeLe4n.Kernel.Concurrency.ticketLockSim_preserved_by_observeServing
#check @SeLe4n.Kernel.Concurrency.TicketLockState.refined_by_rust_ticketLock

-- WS-RR RR6.12-RR6.14 — the TicketLock refinement raised to the RwLock
-- standard: an operational concrete step, a state-indexed block relation with
-- a stutter prefix for the unbounded `now_serving` spin, trace composition
-- that does not assume its own per-block conclusion, and a falsifiability
-- witness in place of the tautological conjunct the audit found.
#check @SeLe4n.Kernel.Concurrency.ConcreteTicketLockOp
#check @SeLe4n.Kernel.Concurrency.TicketLockConcrete.applyOp
#check @SeLe4n.Kernel.Concurrency.ticketFoldBlock
#check @SeLe4n.Kernel.Concurrency.TicketStutter
#check @SeLe4n.Kernel.Concurrency.ticketBlock
#check @SeLe4n.Kernel.Concurrency.ticketBlock_preserves_ticketLockSim
#check @SeLe4n.Kernel.Concurrency.ListTicketBlocks
#check @SeLe4n.Kernel.Concurrency.ticketTrace_preserves_ticketLockSim
-- PR #890 review round 4: the ticket bridge covers exactly the calls the
-- implementation defines.  A re-acquisition by a queued or holding core and
-- a release by a non-holder are spec no-ops with NO block shape; the contract
-- is a predicate every shape satisfies, and every admitted trace respects it.
#check @SeLe4n.Kernel.Concurrency.TicketLockState.callerContract
#check @SeLe4n.Kernel.Concurrency.ticketBlock_respects_contract
#check @SeLe4n.Kernel.Concurrency.TicketLockState.contractTrace
#check @SeLe4n.Kernel.Concurrency.ListTicketBlocks_contractTrace
example (abs : SeLe4n.Kernel.Concurrency.TicketLockState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (blk : List SeLe4n.Kernel.Concurrency.ConcreteTicketLockOp)
    (h : SeLe4n.Kernel.Concurrency.ticketBlock abs (.release c) blk) :
    abs.held.map Prod.fst = some c :=
  SeLe4n.Kernel.Concurrency.ticketBlock_respects_contract h
example (abs : SeLe4n.Kernel.Concurrency.TicketLockState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (blk : List SeLe4n.Kernel.Concurrency.ConcreteTicketLockOp)
    (h : SeLe4n.Kernel.Concurrency.ticketBlock abs (.tryAcquire c) blk) :
    c ∉ abs.pending.map Prod.fst :=
  (SeLe4n.Kernel.Concurrency.ticketBlock_respects_contract h).1
#check @SeLe4n.Kernel.Concurrency.ticketBlock_release_moves_serving
-- The relation is falsifiable: this exhibits a pair it does NOT relate, so
-- `ticketLockSim` cannot be discharged by a tautology.
#check @SeLe4n.Kernel.Concurrency.ticketLockSim_not_universal

-- ============================================================================
-- §6a-i — WS-RR RR6.4-RR6.9 — the queued lock design model's refinement
-- ============================================================================
--
-- A design model with no implementation (the kernel's one lock is the ticket
-- lock).  `queuedSim` relates the modelled holder
-- words and what the FIFO spec is *about* — the abstract `waiters` list against
-- the half-open ticket interval `[now_serving, next_ticket)`, in order.

#check @SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockOp
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockOp.isObservation
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete.applyOp
#check @SeLe4n.Kernel.Concurrency.queuedFoldBlock
#check @SeLe4n.Kernel.Concurrency.QueuedStutter

-- The ticket protocol's own well-formedness, stated over the concrete model
-- alone: it is the mutual-exclusion argument, and it is what makes the two
-- unbounded spins terminate.
#check @SeLe4n.Kernel.Concurrency.QueuedTicketWf
#check @SeLe4n.Kernel.Concurrency.queued_entry_is_exclusive
#check @SeLe4n.Kernel.Concurrency.queued_no_reader_entry_while_served
#check @SeLe4n.Kernel.Concurrency.queued_release_read_strictly_decreases
#check @SeLe4n.Kernel.Concurrency.queued_await_turn_terminates

-- The simulation relation and its block decomposition.
#check @SeLe4n.Kernel.Concurrency.queuedSim
#check @SeLe4n.Kernel.Concurrency.queuedBlock
#check @SeLe4n.Kernel.Concurrency.queuedBlock_preserves_queuedSim
#check @SeLe4n.Kernel.Concurrency.ListQueuedBlocks
#check @SeLe4n.Kernel.Concurrency.queuedTrace_preserves_queuedSim

-- The payoff: the modelled lock refines the Lean FIFO spec end to end, and
-- admits in the spec's order.
-- The queued bridge carries the withdrawal: the tombstoned ledger, the live
-- projection, the skip loop, and the withdrawal blocks.
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete.liveLedger
#check @SeLe4n.Kernel.Concurrency.queuedHeadLive
#check @SeLe4n.Kernel.Concurrency.skipDeadOps
#check @SeLe4n.Kernel.Concurrency.skipDeadOps_spec
#check @SeLe4n.Kernel.Concurrency.readerAdmitFrom
#check @SeLe4n.Kernel.Concurrency.readerAdmitFrom_spec
#check @SeLe4n.Kernel.Concurrency.promoteFrom
#check @SeLe4n.Kernel.Concurrency.promoteFrom_preserves_queuedSim
#check @SeLe4n.Kernel.Concurrency.queuedBlock_step_cancel_noop
#check @SeLe4n.Kernel.Concurrency.queuedBlock_step_cancel_queued
-- The withdrawal slot as a precondition of the issue (WS-LC closure audit):
-- one outstanding ticket per core, so at most one withdrawal to publish per
-- core, so the unconditional store in cancel never overwrites, and the
-- enqueue blocks require the slot empty, as enqueue waits for it.
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete.holdsTicket
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete.withdrawalPending
#check @SeLe4n.Kernel.Concurrency.QueuedTicketWf.holder_ticket_unique
#check @SeLe4n.Kernel.Concurrency.QueuedTicketWf.publish_slot_empty
#check @SeLe4n.Kernel.Concurrency.queuedSim_not_holdsTicket
-- Relation anchors, not presence: the precondition of the issue HAS the
-- no-outstanding-ticket conjunct, the invariant HAS the one-ticket-per-core
-- conjunct, and the enqueue blocks REQUIRE the slot empty.  Deleting any of
-- the three keeps every name above and fails here.
example (s : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (h : s.opEnabled (.nextTicketFetchAdd c)) : ¬ s.holdsTicket c := h.2
example (s : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete)
    (h : SeLe4n.Kernel.Concurrency.QueuedTicketWf s) : (s.ledger.map Prod.snd).Nodup :=
  h.ledgerCoresNodup
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (spin : List SeLe4n.Kernel.Concurrency.QueuedRwLockOp)
    (h₁ : c ∉ conc.heldRead) (h₂ : c ∉ conc.heldWrite) (h₃ : ∀ t, (c, t) ∉ conc.requests)
    (h₄ : abs.writerHeld.isSome ∨ abs.waiters ≠ [])
    (h₅ : SeLe4n.Kernel.Concurrency.QueuedStutter spin)
    (h₆ : conc.nextTicket.toNat + 1 < UInt64.size) (h₇ : ¬ conc.withdrawalPending c) :
    SeLe4n.Kernel.Concurrency.queuedBlock abs conc (.tryAcquireRead c)
      (.heldLoad c :: .requestLoad c
        :: (SeLe4n.Kernel.Concurrency.takeTicketOps c conc.nextTicket.toNat .read ++ spin)) :=
  .acquireRead_enqueue abs conc c spin h₁ h₂ h₃ h₄ h₅ h₆ h₇
-- PR #890 review round 2: the held words.  The relation has a fifth conjunct
-- that represents the holders, every acquire and release block opens with the
-- held-word load, and the no-op blocks are that load, derived from the
-- relation rather than assumed of a stutter no code path performed.
#check @SeLe4n.Kernel.Concurrency.queuedHeldSim
#check @SeLe4n.Kernel.Concurrency.queuedHeldSim.copy
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockOp.heldLoad
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockOp.heldStore
#check @SeLe4n.Kernel.Concurrency.releaseReadOps
#check @SeLe4n.Kernel.Concurrency.heldLoad_stutter
#check @SeLe4n.Kernel.Concurrency.queuedFoldBlock_heldLoad_cons
-- The class closure behind rounds 2 and 3: the request words.  The relation
-- has a sixth conjunct that represents the one live request of each core; the
-- issue records it; the entry of a reader, the release of the writer and the
-- withdrawal clear it; and the queued no-op blocks are the two loads.
#check @SeLe4n.Kernel.Concurrency.queuedRequestsSim
#check @SeLe4n.Kernel.Concurrency.queuedRequestsSim.copy
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockOp.requestLoad
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockOp.requestStore
#check @SeLe4n.Kernel.Concurrency.queuedSim_involved_of_request
#check @SeLe4n.Kernel.Concurrency.queuedSim_involved_of_held
#check @SeLe4n.Kernel.Concurrency.queuedSim_not_involved
#check @SeLe4n.Kernel.Concurrency.queuedRequestsSim_issue
#check @SeLe4n.Kernel.Concurrency.heldRequestLoads_stutter
-- Relation anchors: the fifth conjunct IS the held relation and the sixth IS
-- the request relation; every no-op block is decided by the words the
-- implementation reads, never by an abstract fact; the effective release
-- clears the word BEFORE the count moves; the issue records the request; and
-- the writer release clears it between the held clear and the bit clear.
-- Each keeps every name above and fails if its relation is broken.
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete)
    (h : SeLe4n.Kernel.Concurrency.queuedSim abs conc) :
    SeLe4n.Kernel.Concurrency.queuedHeldSim abs conc := h.2.2.2.2.1
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete)
    (h : SeLe4n.Kernel.Concurrency.queuedSim abs conc) :
    SeLe4n.Kernel.Concurrency.queuedRequestsSim conc := h.2.2.2.2.2.1
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (h : c ∉ conc.heldRead) :
    SeLe4n.Kernel.Concurrency.queuedBlock abs conc (.releaseRead c) [.heldLoad c] :=
  .releaseRead_noop abs conc c h
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (h : c ∈ conc.heldRead ∨ c ∈ conc.heldWrite) :
    SeLe4n.Kernel.Concurrency.queuedBlock abs conc (.tryAcquireRead c) [.heldLoad c] :=
  .acquireRead_holder abs conc c h
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (t : Nat) (h₁ : c ∉ conc.heldRead) (h₂ : c ∉ conc.heldWrite) (h₃ : (c, t) ∈ conc.requests) :
    SeLe4n.Kernel.Concurrency.queuedBlock abs conc (.tryAcquireRead c)
      [.heldLoad c, .requestLoad c] :=
  .acquireRead_queued abs conc c t h₁ h₂ h₃
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (t : Nat) (h₁ : c ∉ conc.heldRead) (h₂ : c ∉ conc.heldWrite) (h₃ : (c, t) ∈ conc.requests) :
    SeLe4n.Kernel.Concurrency.queuedBlock abs conc (.tryAcquireWrite c)
      [.heldLoad c, .requestLoad c] :=
  .acquireWrite_queued abs conc c t h₁ h₂ h₃
example (c : SeLe4n.Kernel.Concurrency.CoreId) :
    SeLe4n.Kernel.Concurrency.releaseReadOps c
      = [.heldLoad c, .heldStore c none, .stateFetchSubReader c, .sev c] := rfl
example (c : SeLe4n.Kernel.Concurrency.CoreId) (t : Nat) :
    SeLe4n.Kernel.Concurrency.releaseWriteOps c t
      = [.heldLoad c, .heldStore c none, .requestStore c none,
         .stateFetchAndReaderMask c, .nowServingFetchAdd c t, .sev c] := rfl
example (c : SeLe4n.Kernel.Concurrency.CoreId) (t : Nat)
    (m : SeLe4n.Kernel.Concurrency.AccessMode) :
    SeLe4n.Kernel.Concurrency.takeTicketOps c t m
      = [.nextTicketFetchAdd c, .requestModeStore c m, .requestStore c (some t),
         .lastEnqueuedStore c] := rfl
example (c : SeLe4n.Kernel.Concurrency.CoreId) (t : Nat) :
    SeLe4n.Kernel.Concurrency.readerEnterOps c t
      = [.nowServingLoad c, .stateLoad c, .stateFetchAddReader c t, .heldStore c (some .read),
         .requestStore c none, .nowServingFetchAdd c t, .sev c] := rfl
-- PR #890 review round 3: the publish of a withdrawal REQUIRES a core holding
-- nothing (a holder withdraws nothing, decided by the same word), and the
-- withdrawal block OPENS with that load, then the request load, and clears
-- the request BEFORE it publishes; a holder and a core with no request each
-- take a no-op shape decided by its own word.
example (s : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (t : Nat) (h : s.opEnabled (.cancelPublish c t)) :
    c ∉ s.heldRead ∧ c ∉ s.heldWrite := ⟨h.2.2.1, h.2.2.2⟩
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (t : Nat) (spin : List SeLe4n.Kernel.Concurrency.QueuedRwLockOp)
    (h₁ : c ∉ conc.heldRead) (h₂ : c ∉ conc.heldWrite) (h₃ : (c, t) ∈ conc.requests)
    (h₄ : SeLe4n.Kernel.Concurrency.QueuedStutter spin) :
    SeLe4n.Kernel.Concurrency.queuedBlock abs conc (.cancel c)
      (SeLe4n.Kernel.Concurrency.withdrawOps c t spin conc
        ++ SeLe4n.Kernel.Concurrency.cancelPromoteFrom
            (SeLe4n.Kernel.Concurrency.queuedFoldBlock conc
              (SeLe4n.Kernel.Concurrency.withdrawOps c t spin conc)) abs c) :=
  .cancel_queued abs conc c t spin h₁ h₂ h₃ h₄
-- PR #890 review round 5: the withdrawal ops are the three loads, the request
-- clear, the publish, the stutter and the skip loop, in that order; the
-- promotion the withdrawal hands on is the reader-run admission exactly when
-- the spec promotes, and nothing otherwise; the queued bridge folds it.
example (c : SeLe4n.Kernel.Concurrency.CoreId) (t : Nat)
    (spin : List SeLe4n.Kernel.Concurrency.QueuedRwLockOp)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) :
    SeLe4n.Kernel.Concurrency.withdrawOps c t spin conc
      = .heldLoad c :: .requestLoad c :: .nowServingLoad c :: .requestStore c none
        :: .cancelPublish c t
        :: spin ++ SeLe4n.Kernel.Concurrency.skipDeadOps (conc.cancelled ++ [t]) conc.ledger := rfl
example (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete)
    (abs : SeLe4n.Kernel.Concurrency.RwLockState) (c : SeLe4n.Kernel.Concurrency.CoreId) :
    SeLe4n.Kernel.Concurrency.cancelPromoteFrom conc abs c
      = (if abs.cancelPromotes c then
          SeLe4n.Kernel.Concurrency.readerAdmitFrom conc
            ((abs.withdraw c).waiters.takeWhile
              (fun w => w.2 = SeLe4n.Kernel.Concurrency.AccessMode.read)).length
         else []) := rfl
#check @SeLe4n.Kernel.Concurrency.withdrawOps
#check @SeLe4n.Kernel.Concurrency.cancelPromoteFrom
#check @SeLe4n.Kernel.Concurrency.queuedBlock_step_withdraw
#check @SeLe4n.Kernel.Concurrency.readerRun_preserves_queuedSim
#check @SeLe4n.Kernel.Concurrency.queuedBlock_step_cancel_queued
-- PR #890 review round 5: the mode words.  The relation has a seventh conjunct
-- that pins each live request to the mode the spec queued it in (write for the
-- held writer), the issue stores the mode BEFORE the request word, and the
-- promotion lemma takes the relation and the distinctness of the queued cores
-- that make the promoted writer a write request.
#check @SeLe4n.Kernel.Concurrency.queuedRequestModesSim
#check @SeLe4n.Kernel.Concurrency.specModeOf
#check @SeLe4n.Kernel.Concurrency.queuedRequestModesSim.transfer
#check @SeLe4n.Kernel.Concurrency.queuedRequestModesSim.issue
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockOp.requestModeStore
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete.requestModes_only_moves_by_mode_store
#check @SeLe4n.Kernel.Concurrency.queuedFoldBlock_requestModes_of_no_mode_store
#check @SeLe4n.Kernel.Concurrency.readerAdmitFrom_no_mode_store
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete)
    (h : SeLe4n.Kernel.Concurrency.queuedSim abs conc) :
    SeLe4n.Kernel.Concurrency.queuedRequestModesSim abs conc := h.2.2.2.2.2.2
example (abs : SeLe4n.Kernel.Concurrency.RwLockState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (m : SeLe4n.Kernel.Concurrency.AccessMode) :
    SeLe4n.Kernel.Concurrency.specModeOf abs c m
      = ((m = .write ∧ abs.writerHeld = some c) ∨ (c, m) ∈ abs.waiters) := rfl
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (h : c ∈ conc.heldRead ∨ c ∈ conc.heldWrite) :
    SeLe4n.Kernel.Concurrency.queuedBlock abs conc (.cancel c) [.heldLoad c] :=
  .cancel_holder abs conc c h
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (h₁ : c ∉ conc.heldRead) (h₂ : c ∉ conc.heldWrite) (h₃ : ∀ t, (c, t) ∉ conc.requests) :
    SeLe4n.Kernel.Concurrency.queuedBlock abs conc (.cancel c) [.heldLoad c, .requestLoad c] :=
  .cancel_noRequest abs conc c h₁ h₂ h₃
#check @SeLe4n.Kernel.Concurrency.RwLockState.refined_by_queuedRwLock
-- The ghost lock state is refined key by key through the same chain (Locks/Refinement.lean §4).
#check @SeLe4n.Kernel.Concurrency.LockState.applySeq_unheld_key_refines
#check @SeLe4n.Kernel.Concurrency.RwLockState.waiters_hold_queuedRwLock_tickets_in_order

-- ============================================================================
-- §6a-iii — WS-RR RR6.23 — the D-2.5 writer bounded-wait statement
-- ============================================================================
--
-- The gate named a theorem over distinct admission steps; only a single-state
-- `_weak` corollary had landed.  Both now exist, and the budget form states
-- the bound a deployment can act on.

#check @SeLe4n.Kernel.Concurrency.RwLockExecution.countEffectiveReleases
#check @SeLe4n.Kernel.Concurrency.writerWaitDepth_release_count_bound_offset
#check @SeLe4n.Kernel.Concurrency.rwLock_bounded_wait_write_distinct
#check @SeLe4n.Kernel.Concurrency.rwLock_writer_admitted_within_release_budget

-- The withdrawal operation: the fifth RwLockOp constructor, its frame
-- facts, its invariant preservation, and the window predicate the
-- becomes-the-holder liveness family is conditional on.
#check @SeLe4n.Kernel.Concurrency.RwLockOp.cancel
#check @SeLe4n.Kernel.Concurrency.RwLockOp.isCancel
#check @SeLe4n.Kernel.Concurrency.RwLockOp.isCancel_cancel
#check @SeLe4n.Kernel.Concurrency.RwLockKernelStep.cancel
#check @SeLe4n.Kernel.Concurrency.RwLockState.withdraw
#check @SeLe4n.Kernel.Concurrency.RwLockState.headIsReader
#check @SeLe4n.Kernel.Concurrency.RwLockState.cancelPromotes
#check @SeLe4n.Kernel.Concurrency.RwLockState.cancelPromotes_iff
#check @SeLe4n.Kernel.Concurrency.RwLockState.cancelRun
#check @SeLe4n.Kernel.Concurrency.RwLockState.cancelRun_ne_nil_of_promotes
#check @SeLe4n.Kernel.Concurrency.RwLockState.mem_cancelRun
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp_cancel_of_promotes
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp_cancel_of_not_promotes
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp_cancel_readers
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp_cancel_writerHeld
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp_cancel_waiters
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp_cancel_waiters_sublist_filter
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp_cancel_waiters_sublist
#check @SeLe4n.Kernel.Concurrency.RwLockState.mem_applyOp_cancel_waiters
#check @SeLe4n.Kernel.Concurrency.RwLockState.not_mem_applyOp_cancel_waiters
#check @SeLe4n.Kernel.Concurrency.RwLockState.mem_readers_applyOp_cancel_of_mem
#check @SeLe4n.Kernel.Concurrency.rwLock_withdraw_preserves_wf
#check @SeLe4n.Kernel.Concurrency.rwLock_promoteReaderRun_preserves_wf
#check @SeLe4n.Kernel.Concurrency.rwLock_cancel_preserves_wf
-- The window predicate, and the two lemmas that say what an admission at a
-- withdrawal is: no hold ends there, and the admitted core was a queued reader
-- other than the withdrawer (PR #890 review round 5).
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.noCancelIn
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.noCancelIn.not_cancel_at
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.noCancelIn.mono
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.noCancelIn_self
-- The decidable whole-trace form a fixture discharges: `noCancelIn` quantifies
-- over an unbounded step index and cannot be `decide`d, so the two coexist.
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.cancelFree
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.cancelFree.noCancelIn
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.holderAt_succ_of_cancel
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.admitted_by_cancel
-- What a withdrawal buys, in the form a two-phase-locking unwind cites.
#check @SeLe4n.Kernel.Concurrency.RwLockState.not_mem_applyOp_cancel_waiters
#check @SeLe4n.Kernel.Concurrency.RwLockState.mem_applyOp_cancel_waiters
#check @SeLe4n.Kernel.Concurrency.rwLock_cancel_preserves_waiter_order
#check @SeLe4n.Kernel.Concurrency.rwLock_cancel_admits_only_the_head_reader_run
#check @SeLe4n.Kernel.Concurrency.rwLock_cancel_nonhead_admits_no_one
#check @SeLe4n.Kernel.Concurrency.rwLock_cancel_does_not_increase_wait_depth
#check @SeLe4n.Kernel.Concurrency.rwLock_cancel_not_effective_release

-- ============================================================================
-- §6b — WS-SM SM3.E.8 — Serializability major-theorem surface anchors
-- ============================================================================
--
-- The 8 major SM3.E theorems (one per plan §5.5 sub-task plus the acyclic
-- conflict graph the proof reduces to).  Each `#check` is an elaboration-time
-- gate: a rename or signature drift fails the suite.

-- SM3.E.1 — conflict order.
#check @SeLe4n.Kernel.Concurrency.conflictOrder
-- SM3.E.2 — serial equivalence.
#check @SeLe4n.Kernel.Concurrency.serialEquivalent
-- SM3.E.3 — main serializability theorem (Theorem 2.1.10) + acyclic conflict graph.
#check @SeLe4n.Kernel.Concurrency.KernelTransitionInstance.serializability_under_2pl
#check @SeLe4n.Kernel.Concurrency.conflictPrecedes_acyclic
-- SM3.E.4 — strict-2PL preservation.
/-! ## WS-LC LC4 — the shrinking phase withdraws before it releases.

`releaseAll` is the identity for a core that is not a holder, so a
release-only shrinking phase gave back the members the growing phase had
granted and left the *contended* ones queued.  `LockState.unwindAll` is the
phase, and `LockState.unwindAll_not_queued` is what the old "what 'released'
does and does not mean" caveat used to disclaim.

**WS-LS LS2.1**: the shrinking phase is applied to the ghost table alone, so
what used to need an unwind-insensitive observer is the lock half of the
bracket's result by type, and the table round-trips from all-free. -/
#check @SeLe4n.Kernel.Concurrency.LockState.unwindAll
#check @SeLe4n.Kernel.Concurrency.LockState.queued
#check @SeLe4n.Kernel.Concurrency.LockState.unwindAll_not_queued
#check @SeLe4n.Kernel.Concurrency.rwLock_cancel_not_queued
#check @SeLe4n.Kernel.Concurrency.rwLock_release_preserves_not_queued
#check @SeLe4n.Kernel.Concurrency.LockState.bracket
#check @SeLe4n.Kernel.Concurrency.withLockSet_fst_locks
#check @SeLe4n.Kernel.Concurrency.LockState.bracket_unheld

/-! ## WS-LC LC5 — the timed execution.

A bound in lock operations is unconditional given fairness; a bound in cycles
needs a per-critical-section ceiling, stated as a hypothesis rather than
derived; a bound in hardware ticks needs a counter frequency and therefore
lives with the platform.  Each cycle form collapses back to its step form at
unit cost, so the denomination is a refinement and not a weakening. -/
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.stepCost
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.elapsed
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.BoundedCriticalSection
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.CostedCriticalSection
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.elapsed_unit_cost
#check @SeLe4n.Kernel.Concurrency.releaseBudgetCycles
#check @SeLe4n.Kernel.Concurrency.rwLock_writer_admitted_within_cycle_budget
#check @SeLe4n.Kernel.Concurrency.rwLock_queued_admitted_within_cycle_budget
#check @SeLe4n.Kernel.Concurrency.rwLock_writer_cycle_budget_at_unit_cost

#check @SeLe4n.Kernel.Concurrency.KernelTransitionInstance.ofWithLockSet_followsStrict2PL
-- SM3.E.5 — commutativity (the realistic write/write observational lemma).
#check @SeLe4n.Kernel.Concurrency.updateObjectAt_objStoreEquiv_comm
-- SM3.E.6 — single-core proof preservation (Corollary 2.1.11).
#check @SeLe4n.Kernel.Concurrency.withLockSet_singleCore_proof_preservation
-- SM3.E.3 — unconditional serializability of a read-only schedule (non-vacuity).
#check @SeLe4n.Kernel.Concurrency.KernelTransitionInstance.serializability_of_readOnly_schedule
-- SM3.E.3/E.5 — OBSERVATIONAL serializability (covers write/write on distinct objects).
#check @SeLe4n.Kernel.Concurrency.KernelTransitionInstance.serializability_under_2pl_obs
-- SM3.E.2 — atomicity bridge (applySequential models the withLockSet execution).
#check @SeLe4n.Kernel.Concurrency.applySequentialWithLockSet_observation

-- ============================================================================
-- §7 — Decidable structural examples
-- ============================================================================

/-! ## Aggregator structure (SM2.D.7) -/

example : SeLe4n.Kernel.Concurrency.lockPrimitives.length = 30 := by decide

example :
    (SeLe4n.Kernel.Concurrency.lockPrimitives.filter
      (·.category = SeLe4n.Kernel.Concurrency.LockPrimitiveCategory.memoryModel)).length = 1 := by
  decide

example :
    (SeLe4n.Kernel.Concurrency.lockPrimitives.filter
      (·.category = SeLe4n.Kernel.Concurrency.LockPrimitiveCategory.ticketLock)).length = 9 := by
  decide

example :
    (SeLe4n.Kernel.Concurrency.lockPrimitives.filter
      (·.category = SeLe4n.Kernel.Concurrency.LockPrimitiveCategory.rwLock)).length = 17 := by
  decide

example :
    (SeLe4n.Kernel.Concurrency.lockPrimitives.filter
      (·.category = SeLe4n.Kernel.Concurrency.LockPrimitiveCategory.refinement)).length = 3 := by
  decide

-- ============================================================================
-- §8 — Runtime structural assertions
-- ============================================================================

private def assertBool (msg : String) (b : Bool) : IO Unit :=
  if b then pure () else throw (IO.userError s!"FAIL: {msg}")

/-- Run the lock-inventory, serializability and information-flow checks at
    runtime.  The test executable links no HAL, so nothing here calls a
    `Platform.FFI` symbol. -/
def runSmpSurfaceAnchorChecks : IO Unit := do
  IO.println "WS-SM SM2.D.6 — Verified-lock-primitive surface anchor suite"
  IO.println "============================================================"

  IO.println "--- §3 Aggregator size + per-category counts ---"
  assertBool "the lock inventory has its full entry count"
    (decide (SeLe4n.Kernel.Concurrency.lockPrimitives.length = 30))
  assertBool "memory-model count = 1"
    (decide
      ((SeLe4n.Kernel.Concurrency.lockPrimitives.filter
        (·.category =
          SeLe4n.Kernel.Concurrency.LockPrimitiveCategory.memoryModel)).length = 1))
  assertBool "TicketLock count = 9"
    (decide
      ((SeLe4n.Kernel.Concurrency.lockPrimitives.filter
        (·.category =
          SeLe4n.Kernel.Concurrency.LockPrimitiveCategory.ticketLock)).length = 9))
  assertBool "the RwLock category has its full count"
    (decide
      ((SeLe4n.Kernel.Concurrency.lockPrimitives.filter
        (·.category =
          SeLe4n.Kernel.Concurrency.LockPrimitiveCategory.rwLock)).length = 17))
  assertBool "refinement count = 3"
    (decide
      ((SeLe4n.Kernel.Concurrency.lockPrimitives.filter
        (·.category =
          SeLe4n.Kernel.Concurrency.LockPrimitiveCategory.refinement)).length = 3))

  IO.println "--- §7 WS-SM SM3.E.8 — serializability major-theorem reachability ---"
  -- The SM3.E inventory size witness reached and evaluates (the 8 major-theorem
  -- `#check` anchors above are elaboration-time gates; this exercises the
  -- runtime path of the SM3.E inventory aggregator).
  assertBool "SM3.E inventory has 96 entries"
    (decide (SeLe4n.Kernel.Concurrency.serializabilityTheorems.length = 96))

  IO.println "--- §8 WS-SM SM8 — the information-flow headline surface ---"
  -- The plan (§5 SM8.E.1) names this file as the SM8 anchor home, and SM8.E.1
  -- is where the list is completed: every theorem the plan's §6.1 "what SM8
  -- proves" enumeration names now resolves here, across all five sub-phases.
  -- The *exhaustive* per-symbol anchors live in
  -- `tests/SmpInformationFlowSuite.lean` next to the runtime groups that
  -- exercise them; what is pinned here is the phase's headline surface, so a
  -- rename that slipped past the dedicated suite still fails this file.
  -- Elaboration-time only — the checks above are the runtime part of this
  -- suite.
  -- Assertion labels below name the *semantics*, not the phase: the Tier-3
  -- companion greps them from a shell string, where the identifier-naming
  -- gate reads a phase code as code rather than as prose.  The phase is
  -- named in the comments above, which are exempt.
  assertBool "per-core observer surface resolves (observer, partition, decidability)"
    (have _o : Nonempty (SeLe4n.Kernel.LabelingContext → SeLe4n.Kernel.Concurrency.CoreId →
        SeLe4n.Kernel.SecurityLabel → SeLe4n.Model.SystemState → SeLe4n.Kernel.ObservableState) :=
      ⟨SeLe4n.Kernel.ObservableState.onCore⟩
     have _f : ∀ v : SeLe4n.Kernel.ObservableState,
        SeLe4n.Kernel.ObservableState.ofFragments v.sharedFragment v.perCoreFragment = v :=
      SeLe4n.Kernel.ObservableState.ofFragments_eta
     true)
  assertBool "per-core independence + clearance monotonicity headlines resolve"
    (have _i := @SeLe4n.Kernel.onCore_perCore_independence
     have _m := @SeLe4n.Kernel.onCore_label_monotone
     have _s := @SeLe4n.Kernel.onCore_label_monotone_smp
     have _p := @SeLe4n.Kernel.onCore_isProjection_of_globalProjection
     true)
  assertBool "cross-core non-interference + per-core lift headlines resolve"
    (have _x := @SeLe4n.Kernel.crossCoreNonInterference
     have _n := @SeLe4n.Kernel.nonInterference_perCore
     have _c := @SeLe4n.Kernel.observableSlotsConfinedToCore
     have _s := @SeLe4n.Kernel.sharedViewUnchanged
     have _v := @SeLe4n.Kernel.niStepCoverage_perCore
     have _b := @SeLe4n.Kernel.crossCoreLeakage_bounded
     true)
  assertBool "lock-set non-interference + the covert-channel inventory resolve"
    (have _w := @SeLe4n.Kernel.withLockSet_preserves_projection
     have _u := @SeLe4n.Kernel.nonInterference_perCore_underLockSet
     have _e : SeLe4n.Kernel.enforcementBoundaryPerCore.length = 71 :=
       SeLe4n.Kernel.enforcementBoundaryPerCore_count
     -- PR #861 review round 4: the boundary now also classifies the live
     -- cross-core wrappers, and the SMP completeness half audits them.  Rounds
     -- 10 and 12 took that set from seven to fourteen — the two priority arms
     -- and `.send`/`.tcbResume` were rerouted off boot-pinned operations, and
     -- the three SM7.D/SM7.F architecture wrappers had been live all along.
     -- Round 37's widened routing gate found the fifteenth, `.tcbSetAffinity`.
     have _x := @SeLe4n.Kernel.operationEnforcementNamePerCore
     have _c := SeLe4n.Kernel.enforcementBoundaryPerCore_is_complete_crossCore
     -- (Seven since CC-8 and CC-9 retired with what they described.)
     have _i : SeLe4n.Kernel.acceptedCovertChannelsPerCore.length = 7 :=
       SeLe4n.Kernel.acceptedCovertChannel_perCoreCount
     have _l := SeLe4n.Kernel.acceptedCovertChannel_lockContention
     have _r := @SeLe4n.Kernel.endpointPolicyRestricted_perCore
     true)
  -- WS-SM SM8.C: the live per-endpoint flow gate, which narrows the label gate
  -- and never widens it.
  assertBool "the live endpoint flow gate resolves"
    (have _g := @SeLe4n.Kernel.endpointFlowGate
     have _s := @SeLe4n.Kernel.endpointFlowGate_implies_securityFlowsTo
     have _w := @SeLe4n.Kernel.linearOrder_is_not_faithful_to_legacy
     true)
  -- WS-SM SM8.D: information flow under fine locks.  The headline is that a
  -- lock write is invisible by type: the lock table is ghost state beside the
  -- kernel state, so a lock-only step leaves the kernel half unchanged (WS-LS).  The bound is the other
  -- half: CC-5 is accepted, not closed, and SM8.D says how much it carries.
  assertBool "fine-lock invisibility, the contention bound and the integrity twins resolve"
    (have _p := @SeLe4n.Kernel.lockWritesOnly_preserves_projection
     have _i := @SeLe4n.Kernel.onCore_lock_indistinguishable
     have _l := @SeLe4n.Kernel.lockWritesOnly_preserves_onCore
     have _r := @SeLe4n.Kernel.readerMultiplicity_not_observable
     have _a := @SeLe4n.Kernel.blockedAcquirer_observes_nothing
     have _d := @SeLe4n.Kernel.lockContention_delay_bounded
     -- The two §6.1 headline names the SM8.D landing left unanchored here: the
     -- per-observation alphabet and the run-length capacity built on it.  A
     -- bound on the delay alone is not a bound on the channel.
     have _ab := @SeLe4n.Kernel.lockContentionChannel_alphabet_bounded
     have _tc := @SeLe4n.Kernel.lockContentionChannel_trace_capacity
     have _rc := @SeLe4n.Kernel.lockContentionChannel_run_capacity
     -- …and the unit the bound is denominated in: lock OPERATIONS, with the
     -- wall-clock reading conditional on a cost model.
     have _wc := @SeLe4n.Kernel.lockContention_wallClock_bounded
     have _re := @SeLe4n.Kernel.lockContentionChannel_rate_per_elapsed_time
     have _o := @SeLe4n.Kernel.lockContentionObservation_is_own_acquisition
     have _t := @SeLe4n.Kernel.lockContentionChannel_observation_rate_bounded
     have _f := @SeLe4n.Kernel.lockContention_unbounded_without_fairness
     have _k := @SeLe4n.Kernel.Concurrency.readerWaitDepth_bounded
     have _h := @SeLe4n.Kernel.blockedReader_admitted_by_writer_release
     have _rt := @SeLe4n.Kernel.blockedReaderContention_delay_bounded
     have _wt := @SeLe4n.Kernel.writerContention_delay_bounded
     have _ml := @SeLe4n.Kernel.Concurrency.rwLock_queued_liveness
     have _ma := @SeLe4n.Kernel.Concurrency.rwLock_queued_admissionStepAfter_bounded
     have _n := @SeLe4n.Kernel.syscallEntryUnderDeclaredLockSet_undeclared
     have _b := @SeLe4n.Kernel.bibaIntegrity_underLockSet
     have _u := @SeLe4n.Kernel.authorityIntegrity_underLockSet
     have _w := @SeLe4n.Kernel.secureInformationFlow_underFineLocks
     have _2c := @SeLe4n.Kernel.lockContentionChannel_two_codes_reachable
     have _ge := @SeLe4n.Kernel.acceptedContentionCode_ge_two
     have _ac := @SeLe4n.Kernel.secureInformationFlow_underFineLocks_atCore
     have _ai := @SeLe4n.Kernel.authorityIntegrity_underLockSet
     have _c : SeLe4n.Kernel.FineLockClaimId.all.length = 9 :=
       SeLe4n.Kernel.fineLockClaims_count
     have _e := SeLe4n.Kernel.fineLockClaimEvidence
     true)
  -- WS-SM SM8.E.3: the 2PL bracket promoted into the CANONICAL enforcement
  -- boundary, which is the count SM8.B deliberately left for this phase to
  -- move.  Pinned here as the equation rather than as a name, so a promotion
  -- that silently reverted — or a second entry added without reconciling the
  -- per-core list — fails the anchor file too, not only the dedicated suite.
  assertBool "the canonical enforcement boundary carries the two-phase-locking bracket"
    (have _e : SeLe4n.Kernel.enforcementBoundaryExtended.length = 57 :=
       SeLe4n.Kernel.enforcementBoundaryExtended_count
     have _c := SeLe4n.Kernel.enforcementBoundary_classifies_withLockSet
     have _o := SeLe4n.Kernel.enforcementBoundaryPerCore_classifies_withLockSet_once
     have _x := SeLe4n.Kernel.crossCoreEnforcementEntries_omits_withLockSet
     have _p := @SeLe4n.Kernel.enforcementBoundary_prefix_of_perCore
     -- The promotion is count-neutral for the per-core list, which is the whole
     -- reason the entry was appended last: the extension is the plain
     -- `canonical ++ crossCore`, so the canonical count is the only thing that
     -- moves when a syscall joins.
     decide (SeLe4n.Kernel.enforcementBoundaryPerCore.length
       = SeLe4n.Kernel.enforcementBoundaryExtended.length
         + SeLe4n.Kernel.crossCoreEnforcementEntries.length))

  IO.println "============================================================"
  IO.println "All SM2.D + SM3.E.8 + SM8.A + SM8.B + SM8.C + SM8.D + SM8.E \
surface anchor checks PASS."

end SeLe4n.Testing.SmpSurfaceAnchors

def main : IO Unit :=
  SeLe4n.Testing.SmpSurfaceAnchors.runSmpSurfaceAnchorChecks
