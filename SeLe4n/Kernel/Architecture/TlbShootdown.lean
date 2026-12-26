-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Concurrency.Types
import SeLe4n.Kernel.Architecture.TlbInvalidation
import SeLe4n.Kernel.Architecture.TlbShootdownLanes
import SeLe4n.Model.GhostVector

/-!
# WS-SM SM7.A — TLB shootdown descriptor + per-core pending/ack state

This module lands the SM7.A slice of the TLB/cache shootdown phase
(WS-SM SM7 §5): the typed shootdown
descriptor, the per-core pending-shootdown queues, the per-core
acknowledged-generation slots, the `enqueueShootdown` / `drainShootdowns`
state operations, and the pending-queue capacity bound — together
with the store/load algebra and preservation theorems the SM7.B
protocol proofs (`tlbShootdownBroadcast_invalidatesAllCores`,
Theorem 3.3.1) compose over.

## Protocol context (plan §3.2)

A TLB shootdown for an `(asid, vaddr)` operand initiated by core
`c₀` proceeds as:

  1. `beginShootdownRound c₀` — the round's generation is allocated
     (`roundGeneration + 1`) and the initiator's acknowledged-generation
     slot is advanced to it, so the initiator is born-acknowledged (it
     performs its own invalidation locally).  **Nothing is reset**: a
     target counts as unacknowledged because the round generation has
     moved past the generation its slot names, not because a flag was
     cleared.  That is what makes a stale acknowledgment from an earlier
     round unable to satisfy this one (SM7.F.3).
  2. For each target core `c ≠ c₀`: `enqueueShootdown c desc`
     (under the pending-shootdown lock), then a `.tlbShootdownReq`
     SGI (`SgiKind.tlbShootdownReq`, INTID 1) to `c`.
  3. The initiator executes its local broadcast-variant TLBI via
     `tlbiForSharing` and waits for `allAcked`.
  4. Each target's SGI handler: `drainShootdowns c` (returning the
     complete FIFO queue), one local TLBI per drained descriptor,
     then `acknowledgeShootdown c` (a release-store in the Rust
     runtime; see below).

Steps 2–4 are the SM7.B transitions (`TlbShootdownProtocol.lean`:
`tlbShootdownBroadcast` / `handleTlbShootdownReqOnCore`, LIVE behind
the `completeShootdownRounds` dispatch seam); this module supplies
the state layer they are built from, factored so the handler's TLBI
executions sit *between* the drain and the acknowledgment — the
pure ops deliberately do not fuse drain-and-ack, because the Rust
runtime must not publish the ack before the drained invalidations
have retired (`dsb`-completed) on the target core.

## Runtime correspondence

`TlbShootdownState` is the pure model of runtime state that lives
on the Rust side of the FFI seam:

* `pendingShootdowns` models the per-core descriptor queues the
  kernel maintains under the pending-shootdown lock discipline
  (SM7.B.7 declares the lock-set).
* `shootdownAck` models `rust/sele4n-hal/src/shootdown.rs`'s
  `SHOOTDOWN_ACK` — one cache-line-aligned slot per core, holding the
  highest round generation that core has discharged.  Since v0.32.113
  this is a `Vector Nat`, not a `Vector Bool`: an acknowledgment names
  the round it discharged, mirroring the Rust `acked_gen : AtomicU64`
  advanced by a release `fetch_max`.  `ackOnCore` is the derived
  predicate `roundGeneration ≤ ackedGenOnCore c`.  The release-store /
  acquire-load pairing that makes cross-core propagation sound is
  realised by the Rust atomics and proven against the SM2.A memory
  model at SM7.B.4 (`shootdownAck_release_acquire`).

The quiescent state (no shootdown round in flight) has every queue
empty and every core's acknowledged generation at or above the open
round — "nobody is being waited on".  `TlbShootdownState.initial` (the
boot state) is quiescent at generation 0, matching the Rust boot value:
nothing is cleared to open a round, so a core that has never
acknowledged anything already satisfies the round-0 test.

## Round serialisation contract (SM7.A audit; SM7.B.7 obligation)

Rounds are serialised system-wide under the single global
`ShootdownRoundLockId` (below), acquired before any per-core
`ShootdownQueueLockId`.  The plan §3.2 precondition (the initiator
holds the VSpaceRoot write lock) is **not** sufficient — two initiators
shooting down *different* VSpaces hold different VSpaceRoot locks and
would interleave.

**Why, now that acknowledgments carry round identity.**  The SM7.A
audit justified this contract by two failure modes of a *Boolean* ack
vector: (a) initiator B's round marking B's flag while A still waited
on that core, letting A's poll exit early — the SMP-C4 hazard; and (b)
B's reset clearing A's born-`true` flag, a mutual hang.  Both are now
closed by the representation itself and neither is the live reason:
`ackOnCore` tests `roundGeneration ≤ ackedGenOnCore c`, so a later
round only ever *raises* the bar rather than satisfying an older wait,
and nothing is cleared to open a round, so there is no flag to lose.

What still requires serialisation is the runtime's single shared
operand mailbox and the SGI/wait pairing around it: the initiator
publishes one round's operands, fires the SGIs, and blocks until its
targets acknowledge *that* round.  Two rounds interleaved there would
have the second overwrite the first's operands mid-flight, which no
generation on the acknowledgment side can repair.  That is what
`SHOOTDOWN_ROUND_LOCK` brackets.

**Two generations, and which is which (SM7.F.3).**  The word
"generation" names two distinct counters, and conflating them was the
v0.32.112 security defect, so they are kept apart deliberately:

* The **model** generation — `roundGeneration` here, advanced by
  `beginShootdownRound{,For}` and stamped onto each posted descriptor
  (`TlbShootdownDescriptor.generation`).  It is allocated at *commit
  time*, inside the atomic state transition, and its job is to answer
  "which descriptors belong to this commit?" — which is what makes the
  window drain (`drainShootdownsInWindow`) exact.
* The **runtime** generation — `SHOOTDOWN_ROUND_SEQ` in
  `rust/sele4n-hal/src/shootdown.rs`, allocated by `fetch_add` *while
  holding the round lock*, so allocation order is hardware execution
  order by construction.  It answers "which hardware round is this,
  relative to the rounds whose acknowledgments could satisfy its
  wait?", and it is the one the Rust `acked_gen` comparison uses.

They cannot be the same counter: the model's is ordered by commit and
the hardware round is bracketed by a lock taken *afterwards*, so a
round committed earlier can execute later.  Keying the acknowledgment
wait on the model counter let an older round be certified by a newer
round's acknowledgments with its operands still resident in every
remote TLB — the SMP-C4 hazard, fixed at v0.32.112.

The model's own acknowledgment channel mirrors the runtime's shape
(monotone, generation-valued, never reset) rather than abstracting it
to a Boolean, so the property that matters — an acknowledgment names
the round it discharged — is stated here and not merely promised by the
FFI.

## Capacity bound (SM7.A.6)

Every pending queue is bounded by `maxPendingPerCore = 16` (plan §4.1)
and the bound is deliberately conservative — it is an envelope over
what a target can accumulate *between drains*, which is one descriptor
per round posted against it.  That is **not** one round: a single
commit can open several rounds (the retype wrappers open one per
flushed ASID — `retypeShootdownAsids`), and posting happens in the
pure transition while the catch-up drain happens in the dispatch
entry, so a concurrently committed round can post into the same queue
in between.  The bound is therefore maintained by construction rather
than by a counting argument: `enqueueShootdown` is fail-closed — at
capacity it returns `none` rather than silently dropping or unboundedly
growing — its coalescing sibling `enqueueShootdownOrCoalesce` collapses
a full queue to a single covering `.vmalle1` (a superset, never an
under-invalidation), and `pendingBounded` is preserved by every
operation in this module.

## Production reachability

**Production** (SM7.A completion cut): `Model/State.lean` mounts this
state as `SystemState.tlbShootdown`, realising the plan §4.1
"`pendingShootdowns … in ConcurrencyState`" placement in the
codebase's actual state architecture (`SystemState` *is* the kernel's
runtime state; the SM3.A `objStoreLock` field landed the same way).
The module therefore imports only pure layers (`Concurrency.Types` +
the SM7.A-extracted `TlbInvalidation`), NOT the (now production)
`TlbiForSharing` FFI dispatcher — `Platform.FFI` sits above
`Kernel.API` in the import graph and would cycle through
`Model/State.lean`.  The SM7.B protocol transitions
(`TlbShootdownProtocol.lean`) are the sole mutators of the mounted
field; every other kernel transition frames it (no such transition
mentions the field, so `{ st with … }` updates preserve it
definitionally — the `…_tlbShootdown_eq` frame families in
`VSpace.lean` / `CleanupPreservation.lean` pin this per operation).

## Deliberately deferred (recorded design decisions)

* **ASID-generation tagging**: `TlbEntry.asidGeneration` (AK7-J)
  detects stale entries after ASID reuse.  Descriptors deliberately do
  NOT carry a generation: the shootdown *removes* entries (over-
  invalidation is always safe), so a stale-generation descriptor can
  only invalidate more than strictly needed — never less.  If SM7.C's
  per-core TLB effect semantics or SM7.B.10's ASID-retire path need
  generation-selective invalidation, the field is added there,
  alongside the effect semantics that would consume it.
* **Global invariant-bundle integration — LANDED at SM7.B**:
  `pendingBounded st.tlbShootdown` is the 12th conjunct of
  `proofLayerInvariantBundle` (`Architecture/Invariant.lean`).  The
  boot witness is `default_tlbShootdown_pendingBounded`; the adapter
  preservation proofs transport it definitionally (non-shootdown
  transitions frame the field); the live shootdown paths carry it via
  the `…_preserves_pendingBounded` family
  (`TlbShootdownProtocol.lean` §bundle-carriage +
  `completeShootdownOnCore_preserves_pendingBounded` below).
  `shootdownQuiescent` deliberately stays out of the bundle: it is a
  *between-rounds* property, false mid-round by design (the round
  capstones `shootdownRound_restores_quiescent` /
  `shootdownRoundFor_restores_quiescent` prove its restoration
  instead).
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Kernel.Concurrency

-- ============================================================================
-- SM7.A.1 — Shootdown descriptor
-- ============================================================================

/-- **WS-SM SM7.A.1**: one pending TLB-invalidation request queued for a
remote core.

* `op` — the typed invalidation operand (`TlbInvalidation`, SM1.E.4).
  Carrying the full inductive rather than a bare `(asid, vaddr)` pair
  lets the same descriptor drive every SM7.B shootdown flavour: page
  unmap (`.vae1` / `.vale1`), ASID retirement (`.aside1`, SM7.B.10),
  and full-space flush (`.vmalle1`, retype-with-page-free, SM7.B.11)
  — without a second descriptor type.
* `initiator` — the core that started the shootdown round.  The
  primary ack channel is the shared `shootdownAck` flag vector (the
  target sets its *own* flag; the initiator polls), so the handler
  does not need this field for correctness; it identifies the round
  owner for the optional direct-ack SGI (`SgiKind.tlbShootdownAck`,
  plan §3.2 step 4d) and for post-mortem trace attribution.
* `generation` (SM7.F.3) — the round that posted this descriptor,
  allocated by `beginShootdownRound{,For}` from the monotone
  `TlbShootdownState.roundGeneration` counter.  It is what lets a
  round's deferred catch-up drain **only its own** descriptors: the
  model posting and the model catch-up are two separate atomic steps
  (`syscallDispatchCrossCoreEntry`'s commit, then
  `completeShootdownRounds`'s commit), neither under the hardware
  round lock, so without a round identity one round's catch-up fold
  would drain a *concurrently posted* round's freshly-queued
  descriptors and claim quiescence before that round's SGIs had
  fired.  See `drainShootdownsInWindow` for the selective drain and
  `shootdownCatchUpPerCoreInWindow` (`PerCoreTlbModel.lean`) for the
  live seam that uses it. -/
structure TlbShootdownDescriptor where
  op : TlbInvalidation
  initiator : CoreId
  generation : Nat
  deriving DecidableEq

/-- `TlbShootdownDescriptor`'s default, for proofs only: no kernel code asks for one, so it
compiles to nothing (WS-KI KI2). -/
noncomputable instance : Inhabited TlbShootdownDescriptor := ⟨by first | (constructor <;> exact default) | constructor⟩

-- ============================================================================
-- SM7.A.6 — Pending-queue capacity bound
-- ============================================================================

/-- **WS-SM SM7.A.6**: upper bound on each core's pending-shootdown
queue length (plan §4.1).  Every SM7.B caller enqueues one descriptor
per target per round, so this is a conservative envelope over the
rounds a target can accumulate between drains — several per commit for
the multi-ASID retype wrappers, plus any concurrently committed round
that posts before this commit's catch-up (see the module header's
capacity-bound section).  `enqueueShootdown` fails closed at this
bound; `enqueueShootdownOrCoalesce` collapses to a covering
`.vmalle1`. -/
def maxPendingPerCore : Nat := lanePendingCapacity

/-- **WS-SM SM7.A.6**: the capacity bound admits at least one pending
descriptor — `drainShootdowns` followed by `enqueueShootdown` on the
same core therefore always succeeds
(`enqueueShootdown_isSome_after_drain`). -/
theorem maxPendingPerCore_pos : 0 < maxPendingPerCore := by
  unfold maxPendingPerCore lanePendingCapacity laneSlots numCores; decide

-- ============================================================================
-- SM7.A.2 + SM7.A.3 — Per-core shootdown state
-- ============================================================================

/-- **WS-SM SM7.A.2 + SM7.A.3**: the per-core TLB-shootdown state.

* `pendingShootdowns` (SM7.A.2) — core `c`'s slot holds the FIFO
  queue of invalidation requests other cores have posted for `c`.
  Writers append under the pending-shootdown lock discipline
  (SM7.B.7); core `c`'s `.tlbShootdownReq` SGI handler drains the
  whole queue (`drainShootdowns`).
* `shootdownAck` (SM7.A.3; generation-valued since v0.32.113) — core
  `c`'s slot holds the highest round generation `c` has completed (and
  locally retired every invalidation of); `ackOnCore` reads it as
  "has `c` discharged the open round?" and the initiator's wait loop
  polls for `allAcked`.  Models the Rust `SHOOTDOWN_ACK` per-core
  `acked_gen : AtomicU64` array (release `fetch_max` on acknowledge,
  acquire-load on poll; formalised at SM7.B.4).

* `roundGeneration` (SM7.F.3) — the number of shootdown rounds opened
  so far; `beginShootdownRound{,For}` increments it and stamps the
  round's descriptors with the resulting value, so generations are
  allocated `1, 2, 3, …` in **commit** order (`0` is the boot value,
  which no descriptor ever carries).  Monotone by construction: no
  operation in this module decreases it.

  **This is NOT the generation the runtime rounds run under** (PR #854
  review P1).  The two counters answer different questions and are
  deliberately independent:

  - *this* one orders **commits**, and keys the SM7.F.3 window drain —
    "which descriptors belong to this commit?" — so it must be
    allocated by the pure transition, inside the atomic state commit;
  - the runtime's `SHOOTDOWN_ROUND_SEQ` orders **hardware rounds**, and
    keys the acknowledgment channel — "which round is this, relative to
    the rounds whose acknowledgments could satisfy its wait?" — so it is
    allocated by `completeShootdownRounds` while holding the round lock,
    which is what makes allocation order equal execution order.

  Conflating them is the ordering bug the review found: nothing relates
  a commit's position to its position in the round-lock queue, so under
  concurrency a round committed earlier can execute later and have its
  monotone `acked_gen >= gen` wait satisfied by a newer round's
  acknowledgments — returning from a round no target serviced, with the
  operands still live in every remote TLB.  What
  `rust/sele4n-hal/src/shootdown.rs` publishes into
  `ShootdownOpMailbox::generation`, and what each target's handler
  acknowledges (`ack_round`), is therefore the **runtime** generation,
  never this field.

All three fields default to the quiescent boot values: empty queues,
every core's acknowledged generation `0`, and round generation `0` —
so `roundGeneration ≤ ackedGenOnCore c` holds for every core at boot
("no round in flight, nobody waited on"), matching
`initial_shootdownQuiescent` and the Rust boot state. -/
structure TlbShootdownState where
  /-- The pending queues, for proofs only: the compiled kernel keeps what each
  initiator owes each target in `lanes`, and `pendingInLanes` says the two
  agree. -/
  pendingShootdowns : SeLe4n.GhostVector (List TlbShootdownDescriptor) numCores :=
    SeLe4n.GhostVector.replicate numCores []
  /-- **WS-SM SM7.F.3 (PR #854 review)**: the **highest round generation**
  each core has acknowledged — the model mirror of the Rust
  `ShootdownAckSlot.acked_gen`, which the same review's P1 fix made the
  sole runtime acknowledgment channel.  Proof-only: the runtime's
  acknowledgment lives in the HAL, and nothing compiled reads this one.

  This was a `Vector Bool` until v0.32.113.  A flag cannot say *which*
  round it discharged, so a catch-up that deliberately drained only its
  own generation window still wrote `true` and thereby claimed every
  concurrently-posted round as acknowledged — `allAcked` could read true
  with a foreign round's descriptors still pending.  A generation says
  what it discharged. -/
  shootdownAck : SeLe4n.GhostVector Nat numCores :=
    SeLe4n.GhostVector.replicate numCores 0
  /-- The number of rounds opened so far, for proofs only (`roundGeneration`). -/
  roundGenerationGhost : SeLe4n.Erased Nat := SeLe4n.Erased.mk 0
  /-- For each core, the generation of the last round it opened, for proofs
  only: the round its next catch-up acknowledges (`openedThroughOnCore`). -/
  openedThrough : SeLe4n.GhostVector Nat numCores := SeLe4n.GhostVector.replicate numCores 0
  /-- What each initiator owes each target, as words: the compiled form of the
  pending queues. -/
  lanes : ShootdownLanes := ShootdownLanes.empty

namespace TlbShootdownState

/-- The number of rounds opened so far (see the structure's documentation). -/
noncomputable def roundGeneration (st : TlbShootdownState) : Nat := st.roundGenerationGhost.out

/-- `st` with `g` rounds opened; computes nothing. -/
@[macro_inline] def withRoundGeneration (st : TlbShootdownState) (g : Nat) : TlbShootdownState :=
  { st with roundGenerationGhost := SeLe4n.Erased.mk g }

@[simp] theorem withRoundGeneration_roundGeneration (st : TlbShootdownState) (g : Nat) :
    (st.withRoundGeneration g).roundGeneration = g := SeLe4n.Erased.out_mk g

/-- **WS-SM SM7.A.2**: the quiescent boot state — every pending queue
empty, every acknowledged-generation slot `0` against a round
generation of `0`, so every core reads as acknowledged (no round has
been opened to be waited on).  Witnessed quiescent by
`initial_shootdownQuiescent` and bounded by `initial_pendingBounded`. -/
def initial : TlbShootdownState := {}

/-! ### Per-core accessors (path-a)

Per the SM4.B path-a discipline (WS-SM SM4
§3.1), every per-core field is read through an explicit
`…OnCore (c : CoreId)` accessor and written through a matching
`set…OnCore` setter, so every callsite names the core it reasons
about and the store/load algebra below controls proof normalisation.
The accessors are intentionally **not** `@[simp]`. -/

/-- Per-core pending-shootdown queue of `st` on core `c`. -/
noncomputable def pendingOnCore (st : TlbShootdownState) (c : CoreId) :
    List TlbShootdownDescriptor :=
  st.pendingShootdowns.get c

/-- **WS-SM SM7.F.3 (PR #854 review)**: the highest round generation core
`c` has acknowledged — the raw slot, mirroring the Rust
`ShootdownAckSlot.acked_gen`. -/
noncomputable def ackedGenOnCore (st : TlbShootdownState) (c : CoreId) : Nat :=
  st.shootdownAck.get c

/-- Per-core shootdown-acknowledgment flag of `st` on core `c`: has `c`
acknowledged the round currently open?

Derived from `ackedGenOnCore` since v0.32.113 rather than stored, by the
same *shape* of comparison the Rust initiator uses — but against the
model's `roundGeneration`, which is a different counter answering a
different question, so the two are not interchangeable.  The runtime's
`acked_gen >= gen` compares against the lock-allocated
`SHOOTDOWN_ROUND_SEQ` generation, where allocation order is execution
order and the comparison therefore *does* mean "every round up to `gen`
was serviced".  Here it does not — see `allAcked`, which records the
consequence and the reachable counterexample.

Keeping this a `Bool` keeps the SM7.A/B acknowledgment theorems stated in
terms of a core being acknowledged or not; what changed underneath is
that "acknowledged" names a round instead of asserting a bare flag. -/
noncomputable def ackOnCore (st : TlbShootdownState) (c : CoreId) : Bool :=
  st.roundGeneration ≤ st.ackedGenOnCore c

/-- The generation of the last round core `c` opened: what `c`'s next
catch-up acknowledges on the cores it drains. -/
noncomputable def openedThroughOnCore (st : TlbShootdownState) (c : CoreId) : Nat :=
  st.openedThrough.get c

/-- Write core `c`'s pending-shootdown queue slot; computes nothing (the
queues are proof-only, so a write leaves the lanes as they were). -/
@[macro_inline] def setPendingOnCore (st : TlbShootdownState) (c : CoreId)
    (q : List TlbShootdownDescriptor) : TlbShootdownState :=
  { st with pendingShootdowns := st.pendingShootdowns.set c.val q c.isLt }

/-- Write core `c`'s acknowledged-generation slot; computes nothing. -/
@[macro_inline] def setAckedGenOnCore (st : TlbShootdownState) (c : CoreId) (g : Nat) :
    TlbShootdownState :=
  { st with shootdownAck := st.shootdownAck.set c.val g c.isLt }

/-- Record `g` as the last round core `c` opened; computes nothing. -/
@[macro_inline] def setOpenedThroughOnCore (st : TlbShootdownState) (c : CoreId) (g : Nat) :
    TlbShootdownState :=
  { st with openedThrough := st.openedThrough.set c.val g c.isLt }

@[simp] theorem setOpenedThroughOnCore_openedThroughOnCore_self (st : TlbShootdownState)
    (c : CoreId) (g : Nat) : (st.setOpenedThroughOnCore c g).openedThroughOnCore c = g := by
  simp [setOpenedThroughOnCore, openedThroughOnCore]

@[simp] theorem setOpenedThroughOnCore_openedThroughOnCore_ne (st : TlbShootdownState)
    (c c' : CoreId) (g : Nat) (h : c ≠ c') :
    (st.setOpenedThroughOnCore c g).openedThroughOnCore c' = st.openedThroughOnCore c' := by
  simp only [setOpenedThroughOnCore, openedThroughOnCore]
  exact SeLe4n.GhostVector.get_set_ne st.openedThrough c c' g h

@[simp] theorem setOpenedThroughOnCore_pendingOnCore (st : TlbShootdownState) (c c' : CoreId)
    (g : Nat) : (st.setOpenedThroughOnCore c g).pendingOnCore c' = st.pendingOnCore c' := rfl

@[simp] theorem setOpenedThroughOnCore_ackedGenOnCore (st : TlbShootdownState) (c c' : CoreId)
    (g : Nat) : (st.setOpenedThroughOnCore c g).ackedGenOnCore c' = st.ackedGenOnCore c' := rfl

@[simp] theorem setOpenedThroughOnCore_roundGeneration (st : TlbShootdownState) (c : CoreId)
    (g : Nat) : (st.setOpenedThroughOnCore c g).roundGeneration = st.roundGeneration := rfl

@[simp] theorem setOpenedThroughOnCore_lanes (st : TlbShootdownState) (c : CoreId)
    (g : Nat) : (st.setOpenedThroughOnCore c g).lanes = st.lanes := rfl

@[simp] theorem setPendingOnCore_lanes (st : TlbShootdownState) (c : CoreId)
    (q : List TlbShootdownDescriptor) : (st.setPendingOnCore c q).lanes = st.lanes := rfl

@[simp] theorem setAckedGenOnCore_lanes (st : TlbShootdownState) (c : CoreId)
    (g : Nat) : (st.setAckedGenOnCore c g).lanes = st.lanes := rfl

@[simp] theorem setPendingOnCore_openedThroughOnCore (st : TlbShootdownState) (c c' : CoreId)
    (q : List TlbShootdownDescriptor) :
    (st.setPendingOnCore c q).openedThroughOnCore c' = st.openedThroughOnCore c' := rfl

@[simp] theorem setAckedGenOnCore_openedThroughOnCore (st : TlbShootdownState) (c c' : CoreId)
    (g : Nat) : (st.setAckedGenOnCore c g).openedThroughOnCore c' = st.openedThroughOnCore c' := rfl

@[simp] theorem withRoundGeneration_pendingOnCore (st : TlbShootdownState) (g : Nat) (c : CoreId) :
    (st.withRoundGeneration g).pendingOnCore c = st.pendingOnCore c := rfl

@[simp] theorem withRoundGeneration_ackedGenOnCore (st : TlbShootdownState) (g : Nat) (c : CoreId) :
    (st.withRoundGeneration g).ackedGenOnCore c = st.ackedGenOnCore c := rfl

@[simp] theorem withRoundGeneration_openedThroughOnCore (st : TlbShootdownState) (g : Nat)
    (c : CoreId) : (st.withRoundGeneration g).openedThroughOnCore c = st.openedThroughOnCore c := rfl

@[simp] theorem withRoundGeneration_lanes (st : TlbShootdownState) (g : Nat) :
    (st.withRoundGeneration g).lanes = st.lanes := rfl

/-! ### Store/load reduction algebra

The per-core setter/accessor algebra, mirroring the SM4.B phase-2
`SchedulerState` discipline: reading core `c`'s slot after writing
core `c` returns the written value (`_self`); reading another core's
slot of the same field (`_ne`), or any slot of the *other* field, is
unaffected.  All `@[simp]` so post-write reads reduce automatically. -/

@[simp] theorem setPendingOnCore_pendingOnCore_self (st : TlbShootdownState)
    (c : CoreId) (q : List TlbShootdownDescriptor) :
    (st.setPendingOnCore c q).pendingOnCore c = q := by
  simp [setPendingOnCore, pendingOnCore]

@[simp] theorem setPendingOnCore_pendingOnCore_ne (st : TlbShootdownState)
    (c c' : CoreId) (q : List TlbShootdownDescriptor) (h : c ≠ c') :
    (st.setPendingOnCore c q).pendingOnCore c' = st.pendingOnCore c' := by
  simp only [setPendingOnCore, pendingOnCore]
  exact SeLe4n.GhostVector.get_set_ne st.pendingShootdowns c c' q h

@[simp] theorem setPendingOnCore_ackOnCore (st : TlbShootdownState)
    (c c' : CoreId) (q : List TlbShootdownDescriptor) :
    (st.setPendingOnCore c q).ackOnCore c' = st.ackOnCore c' := by
  rfl

@[simp] theorem setAckedGenOnCore_ackedGenOnCore_self (st : TlbShootdownState)
    (c : CoreId) (g : Nat) :
    (st.setAckedGenOnCore c g).ackedGenOnCore c = g := by
  simp [setAckedGenOnCore, ackedGenOnCore]

@[simp] theorem setAckedGenOnCore_ackedGenOnCore_ne (st : TlbShootdownState)
    (c c' : CoreId) (g : Nat) (h : c ≠ c') :
    (st.setAckedGenOnCore c g).ackedGenOnCore c' = st.ackedGenOnCore c' := by
  simp only [setAckedGenOnCore, ackedGenOnCore]
  exact SeLe4n.GhostVector.get_set_ne st.shootdownAck c c' g h

/-- **WS-SM SM7.F.3**: writing core `c`'s generation leaves every *other*
core's acknowledgment verdict untouched. -/
@[simp] theorem setAckedGenOnCore_ackOnCore_ne (st : TlbShootdownState)
    (c c' : CoreId) (g : Nat) (h : c ≠ c') :
    (st.setAckedGenOnCore c g).ackOnCore c' = st.ackOnCore c' := by
  simp only [TlbShootdownState.ackOnCore, setAckedGenOnCore_ackedGenOnCore_ne _ _ _ _ h]
  rfl

@[simp] theorem setAckedGenOnCore_pendingOnCore (st : TlbShootdownState)
    (c c' : CoreId) (g : Nat) :
    (st.setAckedGenOnCore c g).pendingOnCore c' = st.pendingOnCore c' := by
  simp [setAckedGenOnCore, pendingOnCore]

/-- **WS-SM SM7.F.3**: writing a pending queue never allocates a round —
the generation counter is advanced only by `beginShootdownRound{,For}`. -/
@[simp] theorem setPendingOnCore_roundGeneration (st : TlbShootdownState)
    (c : CoreId) (q : List TlbShootdownDescriptor) :
    (st.setPendingOnCore c q).roundGeneration = st.roundGeneration := rfl

/-- **WS-SM SM7.F.3**: acknowledging never allocates a round. -/
@[simp] theorem setAckedGenOnCore_roundGeneration (st : TlbShootdownState)
    (c : CoreId) (g : Nat) :
    (st.setAckedGenOnCore c g).roundGeneration = st.roundGeneration := rfl

/-- **WS-SM SM7.F.3**: writing core `c`'s generation to a value at or
above the current round makes exactly `c` acknowledged. -/
@[simp] theorem setAckedGenOnCore_ackOnCore_self (st : TlbShootdownState)
    (c : CoreId) (g : Nat) :
    (st.setAckedGenOnCore c g).ackOnCore c = (st.roundGeneration ≤ g) := by
  simp [ackOnCore]

/-- **WS-SM SM7.A.2**: per-core extensionality.  Two shootdown states
are equal once their pending queues and ack slots agree at *every*
`CoreId` and their round-generation counters agree.  Named
`ext_perCore` to avoid clashing with the structure's auto-generated
`TlbShootdownState.ext`; each per-core hypothesis lifts to `Vector`
equality via `SeLe4n.PerCoreVector.ext`. -/
theorem ext_perCore {s₁ s₂ : TlbShootdownState}
    (hPend : ∀ c : CoreId, s₁.pendingOnCore c = s₂.pendingOnCore c)
    (hAck : ∀ c : CoreId, s₁.ackedGenOnCore c = s₂.ackedGenOnCore c)
    (hGen : s₁.roundGeneration = s₂.roundGeneration)
    (hOpened : ∀ c : CoreId, s₁.openedThroughOnCore c = s₂.openedThroughOnCore c)
    (hLanes : s₁.lanes = s₂.lanes) :
    s₁ = s₂ := by
  have h1 : s₁.pendingShootdowns = s₂.pendingShootdowns :=
    SeLe4n.GhostVector.ext fun c => hPend c
  have h2 : s₁.shootdownAck = s₂.shootdownAck :=
    SeLe4n.GhostVector.ext fun c => hAck c
  have h3 : s₁.roundGenerationGhost = s₂.roundGenerationGhost := SeLe4n.Erased.ext hGen
  have h4 : s₁.openedThrough = s₂.openedThrough := SeLe4n.GhostVector.ext fun c => hOpened c
  obtain ⟨p₁, a₁, g₁, o₁, l₁⟩ := s₁
  obtain ⟨p₂, a₂, g₂, o₂, l₂⟩ := s₂
  simp_all

/-- **WS-SM SM7.A.2**: the boot state has an empty pending queue on
every core (`Vector.replicate` reduction). -/
@[simp] theorem initial_pendingOnCore (c : CoreId) :
    initial.pendingOnCore c = [] := by
  simp [initial, pendingOnCore, SeLe4n.GhostVector.replicate_get]

@[simp] theorem initial_lanes : initial.lanes = ShootdownLanes.empty := rfl

/-- **WS-SM SM7.A.3**: every core reads as acknowledged at boot —
`roundGeneration` and every slot are `0`, and `ackOnCore` is the
comparison `roundGeneration ≤ ackedGenOnCore`, so this holds because no
round has been opened rather than because a flag was initialised.
Matches the Rust `ShootdownAckSlot.acked_gen` boot value. -/
@[simp] theorem initial_ackOnCore (c : CoreId) :
    initial.ackOnCore c = true := by
  simp [initial, ackOnCore, ackedGenOnCore, roundGeneration, SeLe4n.GhostVector.replicate_get]

/-- **WS-SM SM7.F.3**: no round has been opened at boot, so the
generation counter starts at `0` — a value no descriptor ever carries
(`beginShootdownRound{,For}` stamps `roundGeneration + 1`). -/
@[simp] theorem initial_roundGeneration : initial.roundGeneration = 0 := SeLe4n.Erased.out_mk 0

end TlbShootdownState

-- ============================================================================
-- SM7.F.3 — The descriptor a round posts
-- ============================================================================

/-- **WS-SM SM7.F.3**: the descriptor a round opened from `sd` posts to
each of its targets.

Factored out so the round's *generation* is written once: a round open
(`beginShootdownRound{,For}`) advances `sd.roundGeneration` by one, so
the descriptors the posting fold appends must carry
`sd.roundGeneration + 1` — the generation of the round *being opened*,
not of the pre-state.  `roundDescriptor_generation_eq_opened` pins that
agreement, and it is what makes every posted descriptor land inside its
own commit's window (`inRoundWindow`). -/
noncomputable def roundDescriptor (sd : TlbShootdownState) (initiator : CoreId)
    (op : TlbInvalidation) : TlbShootdownDescriptor :=
  { op := op, initiator := initiator, generation := sd.roundGeneration + 1 }

/-- **WS-SM SM7.F.3**: the round descriptor carries the round's operand. -/
@[simp] theorem roundDescriptor_op (sd : TlbShootdownState)
    (initiator : CoreId) (op : TlbInvalidation) :
    (roundDescriptor sd initiator op).op = op := rfl

/-- **WS-SM SM7.F.3**: the round descriptor is attributed to the round's
initiator. -/
@[simp] theorem roundDescriptor_initiator (sd : TlbShootdownState)
    (initiator : CoreId) (op : TlbInvalidation) :
    (roundDescriptor sd initiator op).initiator = initiator := rfl

/-- **WS-SM SM7.F.3**: the round descriptor carries the generation the
round open allocates. -/
@[simp] theorem roundDescriptor_generation (sd : TlbShootdownState)
    (initiator : CoreId) (op : TlbInvalidation) :
    (roundDescriptor sd initiator op).generation = sd.roundGeneration + 1 :=
  rfl

-- ============================================================================
-- SM7.A.6 — State invariants
-- ============================================================================

/-- **The lanes hold the queues**: for every target `t` and initiator `c`, the
lane of `(t, c)` holds exactly the operands of `c`'s descriptors queued on `t`,
in order.  The queues are proof-only and the lanes are what the kernel keeps,
so this is what makes the compiled state mean what the specification says.

It also bounds the queues: a lane has `laneSlots` slots, so no initiator has
more than `laneSlots` descriptors queued on a target (`pendingBounded.owed_le`),
and no target more than `maxPendingPerCore` in all (`pendingBounded.length_le`).
Established at boot (`initial_pendingBounded`) and preserved by every shootdown
operation; the raw `setPendingOnCore` setter writes the queue alone and is not
an invariant boundary. -/
def pendingBounded (st : TlbShootdownState) : Prop :=
  ∀ t c : CoreId,
    st.lanes.view t c = ((st.pendingOnCore t).filter (·.initiator = c)).map (·.op)

/-- The descriptors initiator `c` has queued on a target, in order. -/
def owedBy (c : CoreId) (q : List TlbShootdownDescriptor) : List TlbShootdownDescriptor :=
  q.filter (·.initiator = c)

theorem owedBy_def (c : CoreId) (q : List TlbShootdownDescriptor) :
    owedBy c q = q.filter (·.initiator = c) := rfl

/-- Under the tie, no initiator owes a target more than a lane holds. -/
theorem pendingBounded.owed_le {st : TlbShootdownState} (h : pendingBounded st) (t c : CoreId) :
    ((st.pendingOnCore t).filter (·.initiator = c)).length ≤ laneSlots := by
  have := congrArg List.length (h t c)
  rw [List.length_map, ShootdownLanes.length_view] at this
  omega

/-- A queue is the sum of what each core owes on it. -/
theorem length_eq_owed_sum (q : List TlbShootdownDescriptor) :
    q.length = (q.filter (·.initiator = ⟨0, by decide⟩)).length +
      (q.filter (·.initiator = ⟨1, by decide⟩)).length +
      (q.filter (·.initiator = ⟨2, by decide⟩)).length +
      (q.filter (·.initiator = ⟨3, by decide⟩)).length := by
  induction q with
  | nil => rfl
  | cons d q ih =>
    obtain ⟨op, ⟨i, hi⟩, g⟩ := d
    have h4 : numCores = 4 := rfl
    rw [h4] at hi
    simp only [List.filter_cons, List.length_cons]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp [Fin.ext_iff] at ih ⊢ <;> omega

/-- Under the tie, no target holds more than `maxPendingPerCore` descriptors. -/
theorem pendingBounded.length_le {st : TlbShootdownState} (h : pendingBounded st) (t : CoreId) :
    (st.pendingOnCore t).length ≤ maxPendingPerCore := by
  rw [length_eq_owed_sum]
  have h0 := h.owed_le t ⟨0, by decide⟩
  have h1 := h.owed_le t ⟨1, by decide⟩
  have h2 := h.owed_le t ⟨2, by decide⟩
  have h3 := h.owed_le t ⟨3, by decide⟩
  unfold maxPendingPerCore lanePendingCapacity numCores
  unfold laneSlots at *
  omega

/-- **WS-SM SM7.F.3 (PR #854 review)**: well-formedness — no core has
acknowledged a round that has not been opened.

Boot satisfies it (`0 ≤ 0`) and every transition preserves it: a round
open raises `roundGeneration` and writes exactly the new generation to
the cores born-acknowledged, an acknowledgment writes a generation the
opener already minted, and the drains/enqueues do not touch the vector.

It is what makes "a target starts a round unacknowledged" true —
`beginShootdownRound_ackOnCore_target` and the two `_ackOnCore_iff`
characterisations take it as a hypothesis, because without it a slot
carrying a fabricated future generation would read as already
acknowledging the round about to open. -/
def ackBounded (st : TlbShootdownState) : Prop :=
  ∀ c : CoreId, st.ackedGenOnCore c ≤ st.roundGeneration

noncomputable instance (st : TlbShootdownState) : Decidable (ackBounded st) :=
  inferInstanceAs (Decidable (∀ c : CoreId, st.ackedGenOnCore c ≤ _))

/-- **WS-SM SM7.A.3**: every core has acknowledged at or beyond the round
currently open — the initiator wait-loop's exit condition (plan §3.2
step 5).  Decidable so the SM7.B wait loop and the test suite can
evaluate it directly.

**Not a completion predicate on its own** (PR #854 review).  It is a
high-water mark, so reading it as "every round up to `roundGeneration`
has been serviced" is a *prefix* claim, and since v0.32.112 that claim
does not hold of the model: commit generations are allocated by the pure
transition and hardware rounds execute in round-lock order, and the two
orders are deliberately independent.  Concretely — round A commits
generation 1 and stalls before the lock while round B commits generation
2 and runs first; B's catch-up records `hi = 2` on every target, so
every core reads acknowledged, while A's generation-1 descriptors are
still queued and A's round has never run.  `SmpTlbShootdownSuite` §8.5
computes exactly that state, so this limitation is machine-checked
rather than asserted.

The model's source of truth for outstanding work is the **pending
queues**, so the sound completion predicate is `shootdownQuiescent`,
which conjoins them and is correctly false in that scenario.  Every
round capstone concludes `shootdownQuiescent`, and
`shootdownRound_allAcked` derives this from a *quiescent* pre-state —
where no earlier round is outstanding and the prefix reading is
therefore recovered — so no landed theorem depends on the unsound
reading.

The ack vector's role here is to mirror the Rust `acked_gen`, where the
prefix reading **is** valid: runtime generations are allocated under the
round lock, so allocation order is execution order and a target
acknowledging generation `g` has necessarily serviced every round it was
sent up to `g`.  Representing the model's discharged generations as a
**set** rather than a high-water mark — which would make the model
independently sound rather than sound-relative-to-quiescence — is
registered as tracked debt in WS-SM SM7
§SM7.F.3. -/
def allAcked (st : TlbShootdownState) : Prop :=
  ∀ c : CoreId, st.ackOnCore c = true

noncomputable instance (st : TlbShootdownState) : Decidable (allAcked st) :=
  inferInstanceAs (Decidable (∀ c : CoreId, st.ackOnCore c = true))

/-- **WS-SM SM7.A**: no shootdown round in flight — every queue empty
and every core's acknowledged generation at or beyond the current round
generation.  This is the state between rounds; the
boot state satisfies it (`initial_shootdownQuiescent`). -/
def shootdownQuiescent (st : TlbShootdownState) : Prop :=
  (∀ c : CoreId, st.pendingOnCore c = []) ∧ allAcked st

noncomputable instance (st : TlbShootdownState) : Decidable (shootdownQuiescent st) :=
  inferInstanceAs (Decidable ((∀ c : CoreId, st.pendingOnCore c = []) ∧
    allAcked st))
/-! ### The acknowledgment mark is not a serviced prefix

**WS-SM SM7.F.3 (PR #854 review).**  `ackedGenOnCore` is a monotone
high-water mark and `ackOnCore` compares it with `≤`, which reads as
"every round up to the open one was serviced".  On the **runtime** side
that reading is sound: `SHOOTDOWN_ROUND_SEQ` is allocated under the
round lock, so allocation order *is* execution order and a core that
acknowledged `g` necessarily serviced every round it was a target of.

The **model** generation orders *commits*, and since v0.32.112 commit
order is deliberately not execution order — that separation is what
fixed the P1.  So under a reverse interleaving (A commits generation 1
and stalls; B commits 2 and runs its catch-up first) every core's mark
reaches 2 while A's generation-1 descriptors are still queued.

The two theorems below pin the resulting division of labour, so it is
enforced by proof rather than by remembering it:

* `allAcked` is the *wait predicate* — "every core acknowledged the open
  round".  It does **not** imply that every posted descriptor was
  drained, and `allAcked_not_serviced_prefix` exhibits a well-formed
  state where it holds and work is outstanding.
* `shootdownQuiescent` is the *completion predicate*.  Its queue half is
  generation-exact, so it means what `allAcked` alone does not; every
  round capstone (`shootdownRound_allAcked`, `coalescingRound_allAcked`)
  accordingly derives from a **quiescent** pre-state rather than from an
  acknowledgment mark. -/

/-- **WS-SM SM7.F.3 (PR #854 review)** — the load-bearing negative:
`allAcked` is not a serviced-prefix claim.

A well-formed state (`ackBounded`) can satisfy `allAcked` while an
earlier round's descriptors are still pending, so no future refactor may
strengthen `allAcked` into "every round completed" without this
existence proof failing.  Reachability through the real transitions —
A posts, B commits, B's catch-up runs first — is exercised by
`SmpTlbShootdownSuite` §8.5. -/
theorem allAcked_not_serviced_prefix :
    ∃ st : TlbShootdownState,
      ackBounded st ∧ allAcked st ∧ ¬ shootdownQuiescent st := by
  let d : TlbShootdownDescriptor := { op := .vmalle1, initiator := bootCoreId, generation := 1 }
  refine ⟨{ pendingShootdowns := SeLe4n.GhostVector.ofVector
              ((Vector.replicate numCores ([] : List TlbShootdownDescriptor)).set 0 [d]),
            shootdownAck := SeLe4n.GhostVector.replicate numCores 2,
            roundGenerationGhost := SeLe4n.Erased.mk 2 }, ?_, ?_, ?_⟩
  · intro c
    simp [TlbShootdownState.ackedGenOnCore, TlbShootdownState.roundGeneration]
  · intro c
    simp [TlbShootdownState.ackOnCore, TlbShootdownState.ackedGenOnCore,
      TlbShootdownState.roundGeneration]
  · intro h
    have := h.1 ⟨0, by decide⟩
    simp [TlbShootdownState.pendingOnCore, SeLe4n.GhostVector.get, Vector.get, Vector.set,
      Array.getElem_set] at this
    exact this rfl

/-- **WS-SM SM7.F.3 (PR #854 review)**: the queues are the source of
truth — quiescence genuinely means every posted descriptor was drained,
which is the property `allAcked` alone does not carry. -/
theorem shootdownQuiescent_pending_nil {st : TlbShootdownState}
    (h : shootdownQuiescent st) (c : CoreId) :
    st.pendingOnCore c = [] := h.1 c

/-- **WS-SM SM7.A.6**: the boot state satisfies the capacity bound. -/
theorem initial_pendingBounded : pendingBounded TlbShootdownState.initial := by
  intro t c
  rw [TlbShootdownState.initial_pendingOnCore, TlbShootdownState.initial_lanes,
    ShootdownLanes.view_empty]
  rfl

/-- **WS-SM SM7.F.3 (PR #854 review)**: the boot state is ack-bounded —
every slot and the round counter are `0`.

The base case of the 15th `proofLayerInvariantBundle` conjunct. -/
theorem initial_ackBounded : ackBounded TlbShootdownState.initial := by
  intro c
  simp [TlbShootdownState.ackedGenOnCore, TlbShootdownState.initial,
    TlbShootdownState.roundGeneration, SeLe4n.GhostVector.replicate_get]

/-- **WS-SM SM7.A.3**: the boot state is fully acknowledged. -/
theorem initial_allAcked : allAcked TlbShootdownState.initial := fun c =>
  TlbShootdownState.initial_ackOnCore c

/-- **WS-SM SM7.A**: the boot state is quiescent. -/
theorem initial_shootdownQuiescent :
    shootdownQuiescent TlbShootdownState.initial :=
  ⟨fun c => TlbShootdownState.initial_pendingOnCore c, initial_allAcked⟩

-- ============================================================================
-- SM7.A.6 — Posting: one lane per initiator, a full flush when it is full
-- ============================================================================

/-- **WS-SM SM7.A.6**: the queue `q` after posting `d`: appended while its
initiator owes the target fewer than `laneSlots` descriptors, and otherwise
with every descriptor that initiator owed replaced by one full flush in its
name.

The bounded-batching escape hatch (over-invalidation is always safe;
under-invalidation never is): a full flush supersedes every invalidation it
replaces and the new request alike, so none is lost
(`enqueueShootdownOrCoalesce_request_covered`,
`enqueueShootdownOrCoalesce_pending_covered`).  The collapse never crosses
initiators: what other cores posted stays queued as it was, so their own
catch-ups still find it, and each initiator's descriptors stay in the lane
only that initiator writes. -/
def pushOwedFor (q : List TlbShootdownDescriptor) (d : TlbShootdownDescriptor) :
    List TlbShootdownDescriptor :=
  if (q.filter (·.initiator = d.initiator)).length < laneSlots then q ++ [d]
  else q.filter (·.initiator ≠ d.initiator) ++ [{ d with op := .vmalle1 }]

/-- What each initiator owes after a posting: the poster's lane grows, or
collapses to one full flush; every other initiator's is as it was. -/
theorem filter_pushOwedFor (q : List TlbShootdownDescriptor) (d : TlbShootdownDescriptor)
    (c : CoreId) :
    (pushOwedFor q d).filter (·.initiator = c) =
      if c = d.initiator then
        (if (q.filter (·.initiator = d.initiator)).length < laneSlots then
          q.filter (·.initiator = c) ++ [d]
        else [{ d with op := .vmalle1 }])
      else q.filter (·.initiator = c) := by
  unfold pushOwedFor
  by_cases hc : c = d.initiator
  · subst hc
    split <;> simp [List.filter_append, List.filter_filter]
  · have hd : ¬d.initiator = c := fun h => hc h.symm
    split <;> simp [List.filter_append, List.filter_filter, hd]
    · apply List.filter_congr; intro x _; by_cases h : x.initiator = c <;> simp [h, hc]

/-- **WS-SM SM7.A.6**: post `d` on `target`'s queue: the queue, which is
proof-only, takes `pushOwedFor`, and the lane of `target` and `d`'s initiator
takes the same posting (`ShootdownLanes.enqueue`), so the two stay tied
(`enqueueShootdownOrCoalesce_preserves_pendingBounded`).  The kernel runs it
as `postRoundOwed`, which reads no descriptor. -/
noncomputable def enqueueShootdownOrCoalesce (st : TlbShootdownState) (target : CoreId)
    (d : TlbShootdownDescriptor) : TlbShootdownState :=
  { st.setPendingOnCore target (pushOwedFor (st.pendingOnCore target) d) with
      lanes := st.lanes.enqueue target d.initiator d.op }

/-- The posting as the kernel runs it: `initiator` posts `op` on `target` in
the round opened from `sd`.  Only the lane is written; the descriptor exists
for the proof-only queue (`postRoundOwed_eq`). -/
@[inline] def postRoundOwed (st sd : TlbShootdownState) (target initiator : CoreId)
    (op : TlbInvalidation) : TlbShootdownState :=
  { st.setPendingOnCore target (pushOwedFor (st.pendingOnCore target) (roundDescriptor sd initiator op)) with
      lanes := st.lanes.enqueue target initiator op }

theorem postRoundOwed_eq (st sd : TlbShootdownState) (target initiator : CoreId)
    (op : TlbInvalidation) :
    postRoundOwed st sd target initiator op =
      enqueueShootdownOrCoalesce st target (roundDescriptor sd initiator op) := rfl

@[simp] theorem enqueueShootdownOrCoalesce_pending_self (st : TlbShootdownState)
    (target : CoreId) (d : TlbShootdownDescriptor) :
    (enqueueShootdownOrCoalesce st target d).pendingOnCore target =
      pushOwedFor (st.pendingOnCore target) d := by
  simp [enqueueShootdownOrCoalesce, TlbShootdownState.pendingOnCore, TlbShootdownState.setPendingOnCore]

theorem enqueueShootdownOrCoalesce_lanes (st : TlbShootdownState) (target : CoreId)
    (d : TlbShootdownDescriptor) :
    (enqueueShootdownOrCoalesce st target d).lanes = st.lanes.enqueue target d.initiator d.op := rfl

/-- **WS-SM SM7.A.6**: the coalescing enqueue frames every other core's
queue. -/
theorem enqueueShootdownOrCoalesce_frame_pending (st : TlbShootdownState)
    {target c : CoreId} (hc : c ≠ target) (d : TlbShootdownDescriptor) :
    (enqueueShootdownOrCoalesce st target d).pendingOnCore c =
      st.pendingOnCore c :=
  TlbShootdownState.setPendingOnCore_pendingOnCore_ne st target c _ hc.symm

@[simp] theorem enqueueShootdownOrCoalesce_ackedGenOnCore (st : TlbShootdownState)
    (target c : CoreId) (d : TlbShootdownDescriptor) :
    (enqueueShootdownOrCoalesce st target d).ackedGenOnCore c = st.ackedGenOnCore c := rfl

@[simp] theorem enqueueShootdownOrCoalesce_roundGeneration (st : TlbShootdownState)
    (target : CoreId) (d : TlbShootdownDescriptor) :
    (enqueueShootdownOrCoalesce st target d).roundGeneration = st.roundGeneration := rfl

@[simp] theorem enqueueShootdownOrCoalesce_openedThroughOnCore (st : TlbShootdownState)
    (target c : CoreId) (d : TlbShootdownDescriptor) :
    (enqueueShootdownOrCoalesce st target d).openedThroughOnCore c = st.openedThroughOnCore c := rfl

/-- **WS-SM SM7.A.6**: the coalescing enqueue never touches any ack
flag. -/
theorem enqueueShootdownOrCoalesce_frame_ack (st : TlbShootdownState)
    (target c : CoreId) (d : TlbShootdownDescriptor) :
    (enqueueShootdownOrCoalesce st target d).ackOnCore c = st.ackOnCore c := rfl

/-- **WS-SM SM7.A.6**: the coalescing enqueue keeps the lanes tied to the
queues **unconditionally**: the lane takes the posting the queue takes. -/
theorem enqueueShootdownOrCoalesce_preserves_pendingBounded
    {st : TlbShootdownState} (hB : pendingBounded st) (target : CoreId)
    (d : TlbShootdownDescriptor) :
    pendingBounded (enqueueShootdownOrCoalesce st target d) := by
  intro t c
  rw [enqueueShootdownOrCoalesce_lanes, ShootdownLanes.view_enqueue]
  by_cases ht : t = target
  · subst ht
    rw [enqueueShootdownOrCoalesce_pending_self, filter_pushOwedFor]
    by_cases hc : c = d.initiator
    · subst hc
      simp only [and_self, ite_true]
      unfold ShootdownLanes.pushOwed
      rw [hB t d.initiator, List.length_map]
      split
      · simp
      · rfl
    · simp only [hc, and_false, ite_false]
      exact hB t c
  · simp only [ht, false_and, ite_false]
    rw [enqueueShootdownOrCoalesce_frame_pending st ht]
    exact hB t c

/-- **WS-SM SM7.F.3 (PR #854 review)**: the coalescing enqueue preserves
well-formedness — it frames both the ack vector and the counter. -/
theorem enqueueShootdownOrCoalesce_preserves_ackBounded
    {st : TlbShootdownState} (hW : ackBounded st) (target : CoreId)
    (d : TlbShootdownDescriptor) :
    ackBounded (enqueueShootdownOrCoalesce st target d) := hW

/-- **WS-SM SM7.A.6**: the coalescing enqueue never loses a request —
the descriptor is pending, or a full-flush descriptor (which supersedes
it) is. -/
theorem enqueueShootdownOrCoalesce_request_covered (st : TlbShootdownState)
    (target : CoreId) (d : TlbShootdownDescriptor) :
    d ∈ (enqueueShootdownOrCoalesce st target d).pendingOnCore target ∨
      ∃ d' ∈ (enqueueShootdownOrCoalesce st target d).pendingOnCore target,
        d'.op = TlbInvalidation.vmalle1 := by
  rw [enqueueShootdownOrCoalesce_pending_self]
  unfold pushOwedFor
  split
  · exact Or.inl (by simp)
  · exact Or.inr ⟨{ d with op := .vmalle1 }, by simp, rfl⟩

/-- **WS-SM SM7.A.6 (audit)**: the coalescing enqueue never loses a
*previously queued* request either — every descriptor that was pending
on the target before the call is still pending afterwards, or a
full-flush descriptor (which supersedes it) is. -/
theorem enqueueShootdownOrCoalesce_pending_covered (st : TlbShootdownState)
    (target : CoreId) (d : TlbShootdownDescriptor) :
    ∀ dOld ∈ st.pendingOnCore target,
      dOld ∈ (enqueueShootdownOrCoalesce st target d).pendingOnCore target ∨
        ∃ d' ∈ (enqueueShootdownOrCoalesce st target d).pendingOnCore target,
          d'.op = TlbInvalidation.vmalle1 := by
  intro dOld hOld
  rw [enqueueShootdownOrCoalesce_pending_self]
  unfold pushOwedFor
  split
  · exact Or.inl (List.mem_append_left _ hOld)
  · exact Or.inr ⟨{ d with op := .vmalle1 }, by simp, rfl⟩

/-- **WS-SM SM7.A.6**: when the poster's lane is full, the poster's
descriptors on the target collapse to one full flush in its name; every
other initiator's stay. -/
theorem enqueueShootdownOrCoalesce_of_full {st : TlbShootdownState}
    {target : CoreId} (d : TlbShootdownDescriptor)
    (h : laneSlots ≤ ((st.pendingOnCore target).filter (·.initiator = d.initiator)).length) :
    (enqueueShootdownOrCoalesce st target d).pendingOnCore target =
      (st.pendingOnCore target).filter (·.initiator ≠ d.initiator) ++
        [{ d with op := .vmalle1 }] := by
  rw [enqueueShootdownOrCoalesce_pending_self]
  unfold pushOwedFor
  rw [ite_eq_right (by omega)]

-- ============================================================================
-- SM7.A.4 — enqueueShootdown
-- ============================================================================

/-- **WS-SM SM7.A.4**: post one invalidation request onto a target
core's pending queue, refusing when the poster's lane is full.

Appends at the tail so `drainShootdowns` observes requests in FIFO
order.  Fail-closed at the lane's capacity: when the poster already owes
the target `laneSlots` descriptors the operation returns `none` and the
state is unchanged — it never drops a descriptor silently (a dropped
invalidation would leave a stale TLB entry on the target, the exact
SMP-C4 hazard SM7 exists to close).  Below capacity it is the coalescing
enqueue, which then appends. -/
noncomputable def enqueueShootdown (st : TlbShootdownState) (target : CoreId)
    (d : TlbShootdownDescriptor) : Option TlbShootdownState :=
  if ((st.pendingOnCore target).filter (·.initiator = d.initiator)).length < laneSlots then
    some (enqueueShootdownOrCoalesce st target d)
  else
    none

/-- **WS-SM SM7.A.4**: `enqueueShootdown` succeeds exactly when the
poster's lane on the target has room. -/
theorem enqueueShootdown_isSome_iff (st : TlbShootdownState)
    (target : CoreId) (d : TlbShootdownDescriptor) :
    (enqueueShootdown st target d).isSome ↔
      ((st.pendingOnCore target).filter (·.initiator = d.initiator)).length < laneSlots := by
  unfold enqueueShootdown
  split <;> simp_all

/-- **WS-SM SM7.A.6**: `enqueueShootdown` fails exactly when the
poster's lane is full — the fail-closed dual of
`enqueueShootdown_isSome_iff`. -/
theorem enqueueShootdown_eq_none_iff (st : TlbShootdownState)
    (target : CoreId) (d : TlbShootdownDescriptor) :
    enqueueShootdown st target d = none ↔
      laneSlots ≤ ((st.pendingOnCore target).filter (·.initiator = d.initiator)).length := by
  unfold enqueueShootdown
  split <;> simp_all <;> omega

/-- **WS-SM SM7.A.6**: at capacity the enqueue is rejected outright. -/
theorem enqueueShootdown_eq_none_of_full {st : TlbShootdownState}
    {target : CoreId} (d : TlbShootdownDescriptor)
    (h : laneSlots ≤ ((st.pendingOnCore target).filter (·.initiator = d.initiator)).length) :
    enqueueShootdown st target d = none :=
  (enqueueShootdown_eq_none_iff st target d).mpr h

/-- **WS-SM SM7.A.6**: a successful strict enqueue is the coalescing one. -/
theorem enqueueShootdownOrCoalesce_eq_enqueue {st st' : TlbShootdownState}
    {target : CoreId} {d : TlbShootdownDescriptor}
    (h : enqueueShootdown st target d = some st') :
    enqueueShootdownOrCoalesce st target d = st' := by
  unfold enqueueShootdown at h
  split at h
  · injection h
  · simp at h

/-- **WS-SM SM7.A.4**: a successful enqueue appends the descriptor at
the tail of the target's queue — the FIFO-order witness
`drainShootdowns` relies on. -/
theorem enqueueShootdown_pending_target {st st' : TlbShootdownState}
    {target : CoreId} {d : TlbShootdownDescriptor}
    (h : enqueueShootdown st target d = some st') :
    st'.pendingOnCore target = st.pendingOnCore target ++ [d] := by
  unfold enqueueShootdown at h
  split at h
  · rename_i hlt
    injection h with h
    subst h
    rw [enqueueShootdownOrCoalesce_pending_self]
    unfold pushOwedFor
    rw [ite_eq_left hlt]
  · simp at h

/-- **WS-SM SM7.A.4**: the enqueued descriptor is pending on the target
— no request is lost between posting and the SGI handler's drain. -/
theorem enqueueShootdown_mem {st st' : TlbShootdownState}
    {target : CoreId} {d : TlbShootdownDescriptor}
    (h : enqueueShootdown st target d = some st') :
    d ∈ st'.pendingOnCore target := by
  rw [enqueueShootdown_pending_target h]
  simp

/-- **WS-SM SM7.A.4**: a successful enqueue grows the target queue by
exactly one descriptor. -/
theorem enqueueShootdown_length {st st' : TlbShootdownState}
    {target : CoreId} {d : TlbShootdownDescriptor}
    (h : enqueueShootdown st target d = some st') :
    (st'.pendingOnCore target).length =
      (st.pendingOnCore target).length + 1 := by
  rw [enqueueShootdown_pending_target h]
  simp

/-- **WS-SM SM7.A.4**: enqueueing onto `target` leaves every *other*
core's pending queue untouched — the cross-core frame that makes
per-target posting independent. -/
theorem enqueueShootdown_frame_pending {st st' : TlbShootdownState}
    {target : CoreId} {d : TlbShootdownDescriptor}
    (h : enqueueShootdown st target d = some st')
    {c : CoreId} (hc : c ≠ target) :
    st'.pendingOnCore c = st.pendingOnCore c := by
  rw [← enqueueShootdownOrCoalesce_eq_enqueue h]
  exact enqueueShootdownOrCoalesce_frame_pending st hc d

/-- **WS-SM SM7.A.4**: enqueueing never touches any core's ack slot —
posting a request and acknowledging completion are disjoint effects. -/
theorem enqueueShootdown_frame_ack {st st' : TlbShootdownState}
    {target : CoreId} {d : TlbShootdownDescriptor}
    (h : enqueueShootdown st target d = some st') (c : CoreId) :
    st'.ackOnCore c = st.ackOnCore c := by
  rw [← enqueueShootdownOrCoalesce_eq_enqueue h]; rfl

/-- **WS-SM SM7.F.3 (PR #854 review)**: the raw-generation form of the
posting frame. -/
theorem enqueueShootdown_frame_ackedGen {st st' : TlbShootdownState}
    {target : CoreId} {d : TlbShootdownDescriptor}
    (h : enqueueShootdown st target d = some st') (c : CoreId) :
    st'.ackedGenOnCore c = st.ackedGenOnCore c := by
  rw [← enqueueShootdownOrCoalesce_eq_enqueue h]; rfl

/-- **WS-SM SM7.F.3**: posting a descriptor never allocates a round —
the generation is allocated once, by the round open, and every
descriptor of the round carries that same value. -/
theorem enqueueShootdown_frame_roundGeneration {st st' : TlbShootdownState}
    {target : CoreId} {d : TlbShootdownDescriptor}
    (h : enqueueShootdown st target d = some st') :
    st'.roundGeneration = st.roundGeneration := by
  rw [← enqueueShootdownOrCoalesce_eq_enqueue h]; rfl

/-- **WS-SM SM7.A.6**: a successful enqueue keeps the lanes tied. -/
theorem enqueueShootdown_preserves_pendingBounded {st st' : TlbShootdownState}
    {target : CoreId} {d : TlbShootdownDescriptor}
    (hB : pendingBounded st) (h : enqueueShootdown st target d = some st') :
    pendingBounded st' := by
  rw [← enqueueShootdownOrCoalesce_eq_enqueue h]
  exact enqueueShootdownOrCoalesce_preserves_pendingBounded hB target d

/-! ### SM7.A.6 — Capacity sufficiency for a serialised round

Each round posts **one** descriptor per target, and each target's queue was
drained of the poster's descriptors by the end of its previous round.  The
theorems below discharge that argument formally: posting onto an empty queue
always succeeds, and a whole round's posting fold succeeds whenever the
targets are distinct and start empty — which
`shootdownRound_restores_quiescent` (below) shows is exactly the state every
completed round leaves behind. -/

/-- **WS-SM SM7.A.6**: posting onto an empty queue always succeeds
(`0 < laneSlots`). -/
theorem enqueueShootdown_isSome_of_empty {st : TlbShootdownState}
    {target : CoreId} (h : st.pendingOnCore target = [])
    (d : TlbShootdownDescriptor) :
    (enqueueShootdown st target d).isSome := by
  rw [enqueueShootdown_isSome_iff, h]
  simp [laneSlots]

/-- **WS-SM SM7.A.6**: a round's posting fold — one descriptor per
target — succeeds whenever the targets are distinct and their queues
start empty.  This is the formal §4.1 capacity-sufficiency argument:
under round serialisation an initiator can never legitimately hit the
bound. -/
theorem foldlM_enqueueShootdown_isSome (targets : List CoreId) :
    ∀ (st : TlbShootdownState), targets.Nodup →
      (∀ c ∈ targets, st.pendingOnCore c = []) →
      ∀ d : TlbShootdownDescriptor,
        (targets.foldlM (fun s c => enqueueShootdown s c d) st).isSome := by
  induction targets with
  | nil => intro st _ _ d; rfl
  | cons t ts ih =>
    intro st hnd hempty d
    rw [List.foldlM_cons]
    obtain ⟨st', hst'⟩ := Option.isSome_iff_exists.mp
      (enqueueShootdown_isSome_of_empty (hempty t (List.mem_cons_self ..)) d)
    rw [hst']
    -- `some st' >>= k` reduces to `k st'` definitionally in `Option`.
    exact ih st' (List.nodup_cons.mp hnd).2
      (fun c hc => by
        have hct : c ≠ t := fun he => (List.nodup_cons.mp hnd).1 (he ▸ hc)
        rw [enqueueShootdown_frame_pending hst' hct]
        exact hempty c (List.mem_cons_of_mem _ hc)) d

/-- **WS-SM SM7.A.4**: the posting fold never touches any ack slot —
the fold-level form of `enqueueShootdown_frame_ack`. -/
theorem foldlM_enqueueShootdown_frame_ack {targets : List CoreId} :
    ∀ {st posted : TlbShootdownState} {d : TlbShootdownDescriptor},
      targets.foldlM (fun s c => enqueueShootdown s c d) st = some posted →
      ∀ c : CoreId, posted.ackOnCore c = st.ackOnCore c := by
  induction targets with
  | nil =>
    intro st posted d h c
    injection h with h
    subst h
    rfl
  | cons t ts ih =>
    intro st posted d h c
    rw [List.foldlM_cons] at h
    cases heq : enqueueShootdown st t d with
    | none => rw [heq] at h; simp at h
    | some st' =>
      rw [heq] at h
      -- `some st' >>= k` reduces to `k st'` definitionally in `Option`.
      rw [ih h c, enqueueShootdown_frame_ack heq c]

/-- **WS-SM SM7.A.4**: the posting fold leaves every non-target core's
queue untouched — the fold-level form of
`enqueueShootdown_frame_pending`. -/
theorem foldlM_enqueueShootdown_frame_pending {targets : List CoreId} :
    ∀ {st posted : TlbShootdownState} {d : TlbShootdownDescriptor},
      targets.foldlM (fun s c => enqueueShootdown s c d) st = some posted →
      ∀ {c : CoreId}, c ∉ targets →
        posted.pendingOnCore c = st.pendingOnCore c := by
  induction targets with
  | nil =>
    intro st posted d h c _
    injection h with h
    subst h
    rfl
  | cons t ts ih =>
    intro st posted d h c hnc
    rw [List.foldlM_cons] at h
    cases heq : enqueueShootdown st t d with
    | none => rw [heq] at h; simp at h
    | some st' =>
      rw [heq] at h
      -- `some st' >>= k` reduces to `k st'` definitionally in `Option`.
      have hct : c ≠ t := fun he => hnc (he ▸ List.mem_cons_self ..)
      rw [ih h (fun hm => hnc (List.mem_cons_of_mem _ hm)),
          enqueueShootdown_frame_pending heq hct]

-- ============================================================================
-- SM7.A.5 — drainShootdowns
-- ============================================================================

/-- **WS-SM SM7.A.5**: drain a core's pending-shootdown queue.

The model of the *target* core's `.tlbShootdownReq` handler servicing
everything queued for it: returns the complete FIFO queue (for the handler
to execute one local TLBI per descriptor) and the state with that core's
queue, and every lane posted to it, emptied.

Deliberately does **not** set the ack slot: the handler must retire
the drained invalidations (`tlbiForSharing` + `dsb`) *before*
acknowledging, so the ack is a separate `acknowledgeShootdown` step —
fusing them here would let the pure model claim an acknowledgment the
runtime had not yet earned, breaking the SM7.B.4 release-acquire
correspondence. -/
noncomputable def drainShootdowns (st : TlbShootdownState) (c : CoreId) :
    List TlbShootdownDescriptor × TlbShootdownState :=
  (st.pendingOnCore c, { st.setPendingOnCore c [] with lanes := st.lanes.clearTarget c })

/-- **WS-SM SM7.A.5**: the drain returns the *entire* pending queue in
FIFO order — the completeness half of Theorem 3.3.1's remote-core case
(every posted invalidation reaches the handler). -/
theorem drainShootdowns_fst (st : TlbShootdownState) (c : CoreId) :
    (drainShootdowns st c).1 = st.pendingOnCore c := rfl

/-- **WS-SM SM7.A.5**: a descriptor is drained iff it was pending —
membership form of `drainShootdowns_fst`. -/
theorem mem_drainShootdowns_fst_iff (st : TlbShootdownState) (c : CoreId)
    (d : TlbShootdownDescriptor) :
    d ∈ (drainShootdowns st c).1 ↔ d ∈ st.pendingOnCore c := Iff.rfl

/-- **WS-SM SM7.A.5**: after the drain the core's queue is empty. -/
@[simp] theorem drainShootdowns_pending_self (st : TlbShootdownState)
    (c : CoreId) :
    (drainShootdowns st c).2.pendingOnCore c = [] :=
  TlbShootdownState.setPendingOnCore_pendingOnCore_self st c []

/-- **WS-SM SM7.A.5**: draining core `c` leaves every other core's
queue untouched. -/
theorem drainShootdowns_frame_pending (st : TlbShootdownState)
    {c c' : CoreId} (h : c' ≠ c) :
    (drainShootdowns st c).2.pendingOnCore c' = st.pendingOnCore c' :=
  TlbShootdownState.setPendingOnCore_pendingOnCore_ne st c c' [] h.symm

/-- **WS-SM SM7.A.5**: draining never touches any ack slot (the ack is
the separate, post-TLBI `acknowledgeShootdown` step). -/
theorem drainShootdowns_frame_ack (st : TlbShootdownState) (c c' : CoreId) :
    (drainShootdowns st c).2.ackOnCore c' = st.ackOnCore c' := rfl

/-- **WS-SM SM7.F.3**: the raw-generation form of the frame above. -/
theorem drainShootdowns_frame_ackedGen (st : TlbShootdownState)
    (c c' : CoreId) :
    (drainShootdowns st c).2.ackedGenOnCore c' = st.ackedGenOnCore c' := rfl

@[simp] theorem drainShootdowns_openedThroughOnCore (st : TlbShootdownState) (c c' : CoreId) :
    (drainShootdowns st c).2.openedThroughOnCore c' = st.openedThroughOnCore c' := rfl

/-- **WS-SM SM7.F.3 (PR #854 review)**: draining preserves
well-formedness — it touches neither the ack vector nor the counter. -/
theorem drainShootdowns_preserves_ackBounded {st : TlbShootdownState}
    (hW : ackBounded st) (c : CoreId) :
    ackBounded (drainShootdowns st c).2 := hW

/-- **WS-SM SM7.A.6**: draining keeps the lanes tied: the drained queue and
every lane posted to it are empty, and the rest are framed. -/
theorem drainShootdowns_preserves_pendingBounded {st : TlbShootdownState}
    (hB : pendingBounded st) (c : CoreId) :
    pendingBounded (drainShootdowns st c).2 := by
  intro t i
  show (st.lanes.clearTarget c).view t i = _
  rw [ShootdownLanes.view_clearTarget]
  by_cases ht : t = c
  · subst ht; simp
  · rw [ite_eq_right ht, drainShootdowns_frame_pending st ht]
    exact hB t i

/-- **WS-SM SM7.A.5**: a second drain of the same core returns nothing
— draining is exhaustive, so a spurious duplicate `.tlbShootdownReq`
SGI is harmless (the handler TLBIs nothing and re-acknowledges). -/
theorem drainShootdowns_drain_twice (st : TlbShootdownState) (c : CoreId) :
    (drainShootdowns (drainShootdowns st c).2 c).1 = [] := by
  rw [drainShootdowns_fst]
  simp

/-- **WS-SM SM7.A.6**: draining restores capacity — an enqueue onto a
just-drained core always succeeds (`0 < laneSlots`). -/
theorem enqueueShootdown_isSome_after_drain (st : TlbShootdownState)
    (c : CoreId) (d : TlbShootdownDescriptor) :
    (enqueueShootdown (drainShootdowns st c).2 c d).isSome :=
  enqueueShootdown_isSome_of_empty (drainShootdowns_pending_self st c) d

/-- **WS-SM SM7.F.3**: draining never allocates a round. -/
theorem drainShootdowns_frame_roundGeneration (st : TlbShootdownState)
    (c : CoreId) :
    (drainShootdowns st c).2.roundGeneration = st.roundGeneration := rfl

/-- **WS-SM SM7.A.4 + SM7.A.5**: enqueue/drain round trip — the target's
handler drains exactly the pre-existing queue with the new descriptor
appended, in FIFO order. -/
theorem drainShootdowns_after_enqueue {st st' : TlbShootdownState}
    {target : CoreId} {d : TlbShootdownDescriptor}
    (h : enqueueShootdown st target d = some st') :
    (drainShootdowns st' target).1 = st.pendingOnCore target ++ [d] := by
  rw [drainShootdowns_fst, enqueueShootdown_pending_target h]

-- ============================================================================
-- SM7.F.3 — The initiator's drain (a commit's catch-up drains its own work)
-- ============================================================================
--
-- `drainShootdowns` empties a core's queue wholesale.  That is the right
-- model of a *target's own* `.tlbShootdownReq` handler, but the wrong model
-- of the **initiator's deferred catch-up**, which is a second atomic step
-- taken *after* the hardware round and NOT under the round lock.  Between a
-- commit's posting step and its catch-up step another core's commit can post
-- its own round; a wholesale drain would swallow those freshly-queued
-- descriptors and declare the model quiescent before that round's SGIs had
-- fired.  The drain below takes only what the catch-up's own core posted —
-- the descriptors in that core's lane — and leaves every other initiator's
-- work pending.  A core runs its catch-up before it commits again, so what
-- its lane holds at its catch-up is exactly what its commit posted.

/-- **WS-SM SM7.F.3**: drain exactly the descriptors initiator `i` posted
onto core `c`, leaving every *other* initiator's queued work pending.

Returns the drained descriptors in FIFO order (`List.filter` is
order-preserving, so the SM7.A.5 FIFO contract carries) together with the
state whose queue retains the complement and whose lane of `(c, i)` is empty.
This is the operation the live catch-up seam runs; when a core's queue holds
only `i`'s descriptors it coincides with the wholesale `drainShootdowns`
(`drainShootdownsFrom_eq_drainShootdowns`), which is how every SM7.A/B round
theorem carries over unchanged. -/
noncomputable def drainShootdownsFrom (st : TlbShootdownState) (c i : CoreId) :
    List TlbShootdownDescriptor × TlbShootdownState :=
  ((st.pendingOnCore c).filter (·.initiator = i),
   { st.setPendingOnCore c ((st.pendingOnCore c).filter (·.initiator ≠ i)) with
       lanes := st.lanes.clear c i })

/-- **WS-SM SM7.F.3**: the drain returns the poster's order-preserving
sublist of the pending queue. -/
theorem drainShootdownsFrom_fst (st : TlbShootdownState) (c i : CoreId) :
    (drainShootdownsFrom st c i).1 = (st.pendingOnCore c).filter (·.initiator = i) := rfl

theorem drainShootdownsFrom_lanes (st : TlbShootdownState) (c i : CoreId) :
    (drainShootdownsFrom st c i).2.lanes = st.lanes.clear c i := rfl

/-- **WS-SM SM7.F.3**: a descriptor is drained iff it was pending *and*
was posted by the draining initiator. -/
theorem mem_drainShootdownsFrom_fst_iff (st : TlbShootdownState)
    (c i : CoreId) (d : TlbShootdownDescriptor) :
    d ∈ (drainShootdownsFrom st c i).1 ↔ (d ∈ st.pendingOnCore c ∧ d.initiator = i) := by
  rw [drainShootdownsFrom_fst, List.mem_filter]; simp

/-- **WS-SM SM7.F.3**: every drained descriptor was pending — the drain
never invents work. -/
theorem mem_pending_of_mem_drainShootdownsFrom_fst {st : TlbShootdownState}
    {c i : CoreId} {d : TlbShootdownDescriptor}
    (h : d ∈ (drainShootdownsFrom st c i).1) :
    d ∈ st.pendingOnCore c :=
  ((mem_drainShootdownsFrom_fst_iff st c i d).mp h).1

/-- **WS-SM SM7.F.3**: after the drain, core `c`'s queue is exactly what
the other initiators posted. -/
@[simp] theorem drainShootdownsFrom_pending_self (st : TlbShootdownState) (c i : CoreId) :
    (drainShootdownsFrom st c i).2.pendingOnCore c =
      (st.pendingOnCore c).filter (·.initiator ≠ i) :=
  TlbShootdownState.setPendingOnCore_pendingOnCore_self st c _

/-- **WS-SM SM7.F.3 (the race-freedom lemma)**: a descriptor another core
posted is still pending after the drain.

This is the model-fidelity property: a concurrently-posted round's
descriptors survive another round's catch-up, so the model can never claim a
core clean of an invalidation whose SGI has not yet fired. -/
theorem drainShootdownsFrom_preserves_foreign {st : TlbShootdownState}
    {c i : CoreId} {d : TlbShootdownDescriptor}
    (hmem : d ∈ st.pendingOnCore c) (hout : d.initiator ≠ i) :
    d ∈ (drainShootdownsFrom st c i).2.pendingOnCore c := by
  rw [drainShootdownsFrom_pending_self, List.mem_filter]
  exact ⟨hmem, by simp [hout]⟩

/-- **WS-SM SM7.F.3**: the dual — a descriptor the draining initiator
posted is gone from the queue afterwards (the catch-up genuinely
completes its own work). -/
theorem drainShootdownsFrom_drains_own {st : TlbShootdownState}
    {c i : CoreId} {d : TlbShootdownDescriptor} (hin : d.initiator = i) :
    d ∉ (drainShootdownsFrom st c i).2.pendingOnCore c := by
  rw [drainShootdownsFrom_pending_self, List.mem_filter]
  simp [hin]

/-- **WS-SM SM7.F.3**: the drain touches only core `c`'s queue. -/
theorem drainShootdownsFrom_frame_pending (st : TlbShootdownState)
    {c c' : CoreId} (h : c' ≠ c) (i : CoreId) :
    (drainShootdownsFrom st c i).2.pendingOnCore c' = st.pendingOnCore c' :=
  TlbShootdownState.setPendingOnCore_pendingOnCore_ne st c c' _ h.symm

/-- **WS-SM SM7.F.3**: the drain never touches an ack slot (the
acknowledgment is the separate, post-TLBI step). -/
theorem drainShootdownsFrom_frame_ack (st : TlbShootdownState) (c c' i : CoreId) :
    (drainShootdownsFrom st c i).2.ackOnCore c' = st.ackOnCore c' := rfl

/-- **WS-SM SM7.F.3**: the raw-generation form of the frame above. -/
theorem drainShootdownsFrom_frame_ackedGen (st : TlbShootdownState) (c c' i : CoreId) :
    (drainShootdownsFrom st c i).2.ackedGenOnCore c' = st.ackedGenOnCore c' := rfl

/-- **WS-SM SM7.F.3**: the drain never allocates a round. -/
theorem drainShootdownsFrom_frame_roundGeneration (st : TlbShootdownState) (c i : CoreId) :
    (drainShootdownsFrom st c i).2.roundGeneration = st.roundGeneration := rfl

@[simp] theorem drainShootdownsFrom_openedThroughOnCore (st : TlbShootdownState)
    (c i c' : CoreId) :
    (drainShootdownsFrom st c i).2.openedThroughOnCore c' = st.openedThroughOnCore c' := rfl

/-- **WS-SM SM7.F.3 (PR #854 review)**: the drain preserves
well-formedness — it touches neither the ack vector nor the counter. -/
theorem drainShootdownsFrom_preserves_ackBounded {st : TlbShootdownState}
    (hW : ackBounded st) (c i : CoreId) :
    ackBounded (drainShootdownsFrom st c i).2 := hW

/-- **WS-SM SM7.A.6**: the drain keeps the lanes tied: the drained lane and
the drained initiator's descriptors are both gone, and the rest are framed. -/
theorem drainShootdownsFrom_preserves_pendingBounded
    {st : TlbShootdownState} (hB : pendingBounded st) (c i : CoreId) :
    pendingBounded (drainShootdownsFrom st c i).2 := by
  intro t j
  rw [drainShootdownsFrom_lanes, ShootdownLanes.view_clear]
  by_cases ht : t = c
  · subst ht
    rw [drainShootdownsFrom_pending_self, List.filter_filter]
    by_cases hj : j = i
    · subst hj
      simp
    · simp only [hj, and_false, ite_false]
      rw [hB t j]
      congr 1
      apply List.filter_congr
      intro x _
      by_cases h : x.initiator = j <;> simp [h, hj]
  · simp only [ht, false_and, ite_false]
    rw [drainShootdownsFrom_frame_pending st ht]
    exact hB t j

/-- **WS-SM SM7.F.3 (the bridge)**: when every descriptor pending on core
`c` was posted by `i` — the round-serialisation regime, where a core's queue
holds only the in-flight round's work — the initiator's drain **is** the
wholesale `drainShootdowns`.  The lanes agree because, under the tie, a lane
whose initiator owes nothing has a zero count, so emptying it changes nothing.

Every SM7.A/B round theorem is stated against `drainShootdowns`; this is
what carries them to the live seam. -/
theorem drainShootdownsFrom_eq_drainShootdowns {st : TlbShootdownState}
    {c i : CoreId} (hB : pendingBounded st)
    (hall : ∀ d ∈ st.pendingOnCore c, d.initiator = i) :
    drainShootdownsFrom st c i = drainShootdowns st c := by
  have hself : (st.pendingOnCore c).filter (·.initiator = i) = st.pendingOnCore c :=
    List.filter_eq_self.mpr (fun d hd => by simp [hall d hd])
  have hcomp : (st.pendingOnCore c).filter (·.initiator ≠ i) = [] := by
    refine List.filter_eq_nil_iff.mpr fun d hd => ?_
    simp [hall d hd]
  have hnil : ∀ j, j ≠ i → st.lanes.view c j = [] := by
    intro j hj
    rw [hB c j, List.filter_eq_nil_iff.mpr (fun d hd => by simp; intro h; exact hj (h ▸ hall d hd))]
    rfl
  have hlanes : st.lanes.clear c i = st.lanes.clearTarget c := by
    unfold ShootdownLanes.clearTarget
    have key : ∀ (cs : List CoreId) (L : ShootdownLanes),
        (∀ j, j ≠ i → L.view c j = []) →
        cs.foldl (fun L j => L.clear c j) L =
          if i ∈ cs then L.clear c i else L := by
      intro cs
      induction cs with
      | nil => intro L _; simp
      | cons j cs ih =>
        intro L hL
        rw [List.foldl_cons]
        by_cases hj : j = i
        · subst hj
          have hL' : ∀ k, k ≠ j → (L.clear c j).view c k = [] := by
            intro k hk; rw [ShootdownLanes.view_clear]; simp [hk, hL k hk]
          rw [ih _ hL']
          by_cases hm : j ∈ cs
          · simp [hm]
            exact ShootdownLanes.clear_of_view_nil (by rw [ShootdownLanes.view_clear]; simp)
          · simp [hm]
        · rw [ShootdownLanes.clear_of_view_nil (hL j hj), ih L hL]
          simp [Ne.symm hj]
    rw [key _ _ hnil]
    simp [List.mem_finRange]
  simp only [drainShootdownsFrom, drainShootdowns, hself, hcomp, hlanes]

-- ============================================================================
-- SM7.A.3 — Acknowledgment operations
-- ============================================================================

/-- **WS-SM SM7.A.3 + SM7.F.3 (PR #854 review)**: record that core `c`
has serviced every round up to and including generation `g`.

The target's SGI handler calls this *after* its drained invalidations
have retired locally (plan §3.2 step 4c).  In the Rust runtime this is
`acked_gen.fetch_max(g, Release)` — the release edge of the SM7.B.4
release-acquire pairing that lets the initiator's acquire-poll conclude
the target's TLBIs happened-before the generation it observes.

`max` rather than a plain store, mirroring `fetch_max`: an
acknowledgment may only ever move a core's generation forward, so a
late-delivered handler run for an *older* round can re-affirm that
older generation without retracting a newer one.  The generation
argument is what makes the acknowledgment name the round it
discharged — a window drain passes its own window's upper bound and
therefore cannot claim a concurrently-posted round it did not
drain. -/
@[macro_inline] def acknowledgeShootdown (st : TlbShootdownState) (c : CoreId) (g : Nat) :
    TlbShootdownState :=
  st.setAckedGenOnCore c (max (st.ackedGenOnCore c) g)

/-- **WS-SM SM7.F.3**: acknowledging never allocates a round. -/
@[simp] theorem acknowledgeShootdown_roundGeneration (st : TlbShootdownState)
    (c : CoreId) (g : Nat) :
    (acknowledgeShootdown st c g).roundGeneration = st.roundGeneration := rfl

/-- **WS-SM SM7.F.3**: acknowledging generation `g` leaves the caller's
slot at least `g`. -/
@[simp] theorem acknowledgeShootdown_ackedGenOnCore_self
    (st : TlbShootdownState) (c : CoreId) (g : Nat) :
    (acknowledgeShootdown st c g).ackedGenOnCore c =
      max (st.ackedGenOnCore c) g := by
  simp [acknowledgeShootdown]

/-- **WS-SM SM7.A.3**: acknowledging the round currently open marks the
caller acknowledged — the generation form of the original flag set. -/
@[simp] theorem acknowledgeShootdown_ackOnCore_self (st : TlbShootdownState)
    (c : CoreId) {g : Nat} (h : st.roundGeneration ≤ g) :
    (acknowledgeShootdown st c g).ackOnCore c = true := by
  simp only [TlbShootdownState.ackOnCore, acknowledgeShootdown_ackedGenOnCore_self,
    acknowledgeShootdown_roundGeneration, decide_eq_true_eq]
  exact Nat.le_trans h (Nat.le_max_right _ _)

/-- **WS-SM SM7.A.3**: acknowledging leaves every *other* core's slot
untouched — each target answers only for itself. -/
theorem acknowledgeShootdown_ackOnCore_ne (st : TlbShootdownState)
    {c c' : CoreId} (g : Nat) (h : c' ≠ c) :
    (acknowledgeShootdown st c g).ackOnCore c' = st.ackOnCore c' := by
  simp only [acknowledgeShootdown]
  exact TlbShootdownState.setAckedGenOnCore_ackOnCore_ne st c c' _ h.symm

/-- **WS-SM SM7.F.3**: the raw-generation form of the frame above. -/
theorem acknowledgeShootdown_ackedGenOnCore_ne (st : TlbShootdownState)
    {c c' : CoreId} (g : Nat) (h : c' ≠ c) :
    (acknowledgeShootdown st c g).ackedGenOnCore c' = st.ackedGenOnCore c' := by
  simp only [acknowledgeShootdown]
  exact TlbShootdownState.setAckedGenOnCore_ackedGenOnCore_ne st c c' _ h.symm

/-- **WS-SM SM7.A.3**: acknowledging never touches any pending queue. -/
theorem acknowledgeShootdown_frame_pending (st : TlbShootdownState)
    (c c' : CoreId) (g : Nat) :
    (acknowledgeShootdown st c g).pendingOnCore c' = st.pendingOnCore c' := by
  simp [acknowledgeShootdown]

/-- **WS-SM SM7.A.6**: acknowledging preserves the capacity invariant. -/
theorem acknowledgeShootdown_preserves_pendingBounded {st : TlbShootdownState}
    (hB : pendingBounded st) (c : CoreId) (g : Nat) :
    pendingBounded (acknowledgeShootdown st c g) := by
  intro c'
  rw [acknowledgeShootdown_frame_pending]
  exact hB c'

/-- **WS-SM SM7.F.3**: acknowledging a generation the opener has already
minted preserves well-formedness. -/
theorem acknowledgeShootdown_preserves_ackBounded {st : TlbShootdownState}
    (hW : ackBounded st) (c : CoreId) {g : Nat} (h : g ≤ st.roundGeneration) :
    ackBounded (acknowledgeShootdown st c g) := by
  intro c'
  rw [acknowledgeShootdown_roundGeneration]
  by_cases hc : c' = c
  · subst hc
    rw [acknowledgeShootdown_ackedGenOnCore_self]
    exact Nat.max_le.mpr ⟨hW c', h⟩
  · rw [acknowledgeShootdown_ackedGenOnCore_ne _ _ hc]
    exact hW c'

/-- **WS-SM SM7.A.3**: acknowledgments only accumulate — an acknowledged
core stays acknowledged under further acknowledgments.  Monotonicity is
what makes the initiator's wait loop's exit condition stable
(`allAcked` cannot regress mid-round; only `beginShootdownRound`
advances the generation, and the global round lock — the module-header
round-serialisation contract — serialises rounds). -/
theorem acknowledgeShootdown_monotone (st : TlbShootdownState)
    (c c' : CoreId) (g : Nat) (h : st.ackOnCore c' = true) :
    (acknowledgeShootdown st c g).ackOnCore c' = true := by
  by_cases hc : c' = c
  · subst hc
    simp only [TlbShootdownState.ackOnCore, acknowledgeShootdown_ackedGenOnCore_self,
      acknowledgeShootdown_roundGeneration, decide_eq_true_eq]
    simp only [TlbShootdownState.ackOnCore, decide_eq_true_eq] at h
    exact Nat.le_trans h (Nat.le_max_left _ _)
  · rw [acknowledgeShootdown_ackOnCore_ne st g hc]
    exact h

/-- **WS-SM SM7.A.3**: an already-acknowledged core survives any fold
of further acknowledgments — the inductive engine behind
`allCores_foldl_acknowledgeShootdown_allAcked`. -/
theorem foldl_acknowledgeShootdown_monotone {l : List CoreId} {g : Nat}
    {st : TlbShootdownState} {c : CoreId} (h : st.ackOnCore c = true) :
    (l.foldl (fun s x => acknowledgeShootdown s x g) st).ackOnCore c = true := by
  induction l generalizing st with
  | nil => simpa using h
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact ih (acknowledgeShootdown_monotone st x c g h)

/-- **WS-SM SM7.A.3**: folding acknowledgments of the round currently
open over a list marks every core in the list acknowledged. -/
theorem foldl_acknowledgeShootdown_sets {l : List CoreId} {g : Nat}
    {st : TlbShootdownState} {c : CoreId} (hc : c ∈ l)
    (hg : st.roundGeneration ≤ g) :
    (l.foldl (fun s x => acknowledgeShootdown s x g) st).ackOnCore c = true := by
  induction l generalizing st with
  | nil => cases hc
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hc with hEq | hMem
    · subst hEq
      exact foldl_acknowledgeShootdown_monotone
        (acknowledgeShootdown_ackOnCore_self st _ hg)
    · exact ih hMem (hg)

/-- **WS-SM SM7.A.3**: once every core has acknowledged the round
currently open, `allAcked` holds — the state-level termination anchor
for the SM7.B.5 initiator wait loop
(`shootdown_wait_loop_terminates`): the loop's exit condition is
*reachable* because acknowledging each core in `allCores` (every
`CoreId`, by `allCores` completeness) yields a fully-acknowledged
state, and monotonicity keeps it stable. -/
theorem allCores_foldl_acknowledgeShootdown_allAcked
    (st : TlbShootdownState) {g : Nat} (hg : st.roundGeneration ≤ g) :
    allAcked (allCores.foldl (fun s x => acknowledgeShootdown s x g) st) := by
  intro c
  have hmem : c ∈ allCores := by
    simp [SeLe4n.Kernel.Concurrency.allCores]
  exact foldl_acknowledgeShootdown_sets hmem hg

-- ============================================================================
-- SM7.A.3 — Round initialization (plan §3.2 step 1)
-- ============================================================================

/-- **WS-SM SM7.A.3**: open a new shootdown round.

Allocates the round's generation and advances the initiator's
acknowledged-generation slot to it, so the initiator is born-acknowledged:
it performs its own invalidation locally (plan §3.2 steps 1 + 3) and is
never waited on.

**Nothing is cleared.**  This was a reset of a `Vector Bool` until
v0.32.113; a target is now unacknowledged because `roundGeneration` has
advanced past the generation its slot names, which is what stops an
acknowledgment left over from an earlier round satisfying this one
(`beginShootdownRound_ackOnCore_target` needs `ackBounded` for exactly
that reason — there is no reset to appeal to).  The SM7.B
`tlbShootdownBroadcast` transition calls this exactly once per round,
*before* enqueueing descriptors and firing `.tlbShootdownReq` SGIs;
the single global round lock (`ShootdownRoundLockId` — the
module-header round-serialisation contract; the per-VSpace VSpaceRoot
lock alone is NOT sufficient) serialises rounds, so a reset can never
race a straggling acknowledgment from a previous round (the previous
initiator only released the round lock after observing `allAcked`,
which happens-after every previous ack-set).

**Generation allocation (SM7.F.3)**: the round open is also where the
round's identity is minted — `roundGeneration` is incremented, and the
posting fold stamps every descriptor of the round with the resulting
value.  The counter is monotone (nothing in this module decreases it),
so generations are allocated `1, 2, 3, …` in commit order and a
descriptor's generation totally orders it against every other round. -/
def beginShootdownRound (st : TlbShootdownState) (initiator : CoreId) :
    TlbShootdownState :=
  ((st.withRoundGeneration (st.roundGeneration + 1)).setAckedGenOnCore
    initiator (st.roundGeneration + 1)).setOpenedThroughOnCore initiator (st.roundGeneration + 1)

/-- **WS-SM SM7.F.3**: opening a round allocates the next generation. -/
@[simp] theorem beginShootdownRound_roundGeneration (st : TlbShootdownState)
    (initiator : CoreId) :
    (beginShootdownRound st initiator).roundGeneration =
      st.roundGeneration + 1 := by
  simp [beginShootdownRound]

/-- The generation a round open leaves in each core's slot: the new one for
the initiator, the old one elsewhere. -/
theorem beginShootdownRound_ackedGenOnCore (st : TlbShootdownState) (initiator c : CoreId) :
    (beginShootdownRound st initiator).ackedGenOnCore c =
      if c = initiator then st.roundGeneration + 1 else st.ackedGenOnCore c := by
  unfold beginShootdownRound
  rw [TlbShootdownState.setOpenedThroughOnCore_ackedGenOnCore]
  by_cases h : c = initiator
  · subst h; rw [TlbShootdownState.setAckedGenOnCore_ackedGenOnCore_self]; simp
  · rw [TlbShootdownState.setAckedGenOnCore_ackedGenOnCore_ne _ _ _ _ (fun e => h e.symm)]
    simp [h]

/-- **WS-SM SM7.A.3**: the initiator is born-acknowledged — it performs
its own invalidation locally and is never waited on. -/
@[simp] theorem beginShootdownRound_ackOnCore_initiator
    (st : TlbShootdownState) (initiator : CoreId) :
    (beginShootdownRound st initiator).ackOnCore initiator = true := by
  simp [TlbShootdownState.ackOnCore, beginShootdownRound_ackedGenOnCore]

/-- **WS-SM SM7.A.3**: every non-initiator core starts the round
unacknowledged — the initiator genuinely waits on each target.

Needs `ackBounded` since v0.32.113: with generations there is no reset
to make a target unacknowledged, so what makes it so is that its slot
cannot already name the round about to be opened. -/
theorem beginShootdownRound_ackOnCore_target (st : TlbShootdownState)
    (hW : ackBounded st) {initiator c : CoreId} (h : c ≠ initiator) :
    (beginShootdownRound st initiator).ackOnCore c = false := by
  have := hW c
  simp [TlbShootdownState.ackOnCore, beginShootdownRound_ackedGenOnCore, h]
  omega

/-- **WS-SM SM7.A.3**: at round start, a core is acknowledged iff it is
the initiator — the exact plan §3.2 step-1 postcondition. -/
theorem beginShootdownRound_ackOnCore_iff (st : TlbShootdownState)
    (hW : ackBounded st) (initiator c : CoreId) :
    (beginShootdownRound st initiator).ackOnCore c = true ↔ c = initiator := by
  by_cases h : c = initiator
  · subst h
    simp
  · simp [beginShootdownRound_ackOnCore_target st hW h, h]

/-- **WS-SM SM7.F.3**: opening a round preserves well-formedness — the
initiator is written exactly the generation just minted and every other
slot was already bounded by the smaller previous generation. -/
theorem beginShootdownRound_preserves_ackBounded {st : TlbShootdownState}
    (hW : ackBounded st) (initiator : CoreId) :
    ackBounded (beginShootdownRound st initiator) := by
  intro c
  have := hW c
  rw [beginShootdownRound_ackedGenOnCore, beginShootdownRound_roundGeneration]
  split <;> omega

/-- **WS-SM SM7.A.3**: opening a round never touches any pending queue
(descriptors are posted by the subsequent per-target enqueues). -/
theorem beginShootdownRound_frame_pending (st : TlbShootdownState)
    (initiator c : CoreId) :
    (beginShootdownRound st initiator).pendingOnCore c =
      st.pendingOnCore c := rfl

theorem beginShootdownRound_lanes (st : TlbShootdownState) (initiator : CoreId) :
    (beginShootdownRound st initiator).lanes = st.lanes := rfl

/-- **WS-SM SM7.A.6**: opening a round keeps the lanes tied. -/
theorem beginShootdownRound_preserves_pendingBounded
    {st : TlbShootdownState} (hB : pendingBounded st) (initiator : CoreId) :
    pendingBounded (beginShootdownRound st initiator) := hB

-- ============================================================================
-- SM7.A — Target-masked round initialization (PR #838 review P1)
-- ============================================================================

/-- **WS-SM SM7.F.3 (PR #854 review)**: closed form for a fold of
per-core generation writes — a core's slot is `g` exactly when the fold
visited it, and untouched otherwise.

Replaces the pre-v0.32.113 `foldl_setAckedGen_ackedGenOnCore`.  A masked
round used to *clear* the targets' flags; with generations there is no
clear at all — the round open raises `roundGeneration` and writes the
new generation to the cores that are born-acknowledged, which leaves
every target behind automatically.  That is the same change the Rust
side made when SM7.F.3 deleted `reset_for_round`. -/
theorem foldl_setAckedGen_ackedGenOnCore (l : List CoreId) (g : Nat) :
    ∀ (st : TlbShootdownState) (c : CoreId),
      (l.foldl (fun (s : TlbShootdownState) x => s.setAckedGenOnCore x g)
          st).ackedGenOnCore c =
        if c ∈ l then g else st.ackedGenOnCore c := by
  induction l with
  | nil => intro st c; simp
  | cons x xs ih =>
    intro st c
    rw [List.foldl_cons, ih]
    by_cases hcx : c ∈ xs
    · simp [hcx, List.mem_cons]
    · by_cases hce : c = x
      · subst hce
        simp [hcx]
      · rw [ite_eq_right hcx, ite_eq_right (by simp [List.mem_cons, hce, hcx])]
        exact TlbShootdownState.setAckedGenOnCore_ackedGenOnCore_ne st x c g
          (fun h => hce h.symm)

/-- **WS-SM SM7.F.3**: a fold of generation writes never touches any
pending queue. -/
theorem foldl_setAckedGen_pendingOnCore (l : List CoreId) (g : Nat) :
    ∀ (st : TlbShootdownState) (c : CoreId),
      (l.foldl (fun (s : TlbShootdownState) x => s.setAckedGenOnCore x g)
          st).pendingOnCore c =
        st.pendingOnCore c := by
  induction l with
  | nil => intro st c; rfl
  | cons x xs ih =>
    intro st c
    rw [List.foldl_cons, ih]
    simp

/-- **WS-SM SM7.F.3**: a fold of generation writes never allocates a
round. -/
theorem foldl_setAckedGen_roundGeneration (l : List CoreId) (g : Nat) :
    ∀ st : TlbShootdownState,
      (l.foldl (fun (s : TlbShootdownState) x => s.setAckedGenOnCore x g)
          st).roundGeneration = st.roundGeneration := by
  induction l with
  | nil => intro st; rfl
  | cons x xs ih =>
    intro st
    rw [List.foldl_cons, ih]
    rfl

/-- **WS-SM SM7.F.3**: the cores a masked round opens
born-acknowledged — every core that is not a target. -/
noncomputable def bornAcknowledged (targets : List CoreId) : List CoreId :=
  allCores.filter (fun c => decide (c ∉ targets))

/-- **WS-SM SM7.F.3**: membership in the born-acknowledged set is
exactly non-membership in the target set (every `CoreId` is in
`allCores`). -/
@[simp] theorem mem_bornAcknowledged (targets : List CoreId) (c : CoreId) :
    c ∈ bornAcknowledged targets ↔ c ∉ targets := by
  simp [bornAcknowledged, SeLe4n.Kernel.Concurrency.allCores]

/-- **WS-SM SM7.A (PR #838 review P1)**: open a shootdown round against
an explicit **target set** — only the targets start unacknowledged;
every non-target (and the initiator) is born-`true`.

This is the model of the runtime's online-masked round (SM7.F.3
removed the ack reset, so the mask now lives on the *wait* —
`all_acked_for_round_in_slice`, `shootdown.rs`, driven by the
`smp::CORE_IRQ_READY` IRQ-serviceable snapshot — PR #839 review P1):
a core that is offline (a partial-core boot — `smp_enabled=false`, the
v1.0.0 default — an `smp_max_cores` cap, or a PSCI CPU_ON rejection),
still mid-bring-up before `enable_irq`, or wedged in the timer-init-
failure halt loop can never take the `.tlbShootdownReq` SGI and
acknowledge, so clearing its flag would make `allAcked` permanently
unreachable and hang the initiator's wait loop.  Leaving it
born-acknowledged is safe: such a core holds no invalidatable TLB
entry — every secondary bring-up runs `tlbi vmalle1` before enabling
its MMU (`rust/sele4n-hal/src/mmu.rs::init_mmu_secondary`), and a core
between MMU-enable and `enable_irq` (or a halted one) executes only
fixed boot / halt-loop mappings that are never unmapped.  SM7.B's
target-set computation must pass exactly the IRQ-serviceable
non-initiator cores, and rounds must not race core bring-up (bring-up
completes during boot, before any user mapping exists to shoot down).

`beginShootdownRoundFor · allCores` is exactly `beginShootdownRound`
(`beginShootdownRoundFor_allCores_eq`) — the fully-online
configuration. -/
noncomputable def beginShootdownRoundFor (st : TlbShootdownState) (initiator : CoreId)
    (targets : List CoreId) : TlbShootdownState :=
  (((bornAcknowledged targets).foldl
      (fun (s : TlbShootdownState) c =>
        s.setAckedGenOnCore c (st.roundGeneration + 1))
      (st.withRoundGeneration (st.roundGeneration + 1))).setAckedGenOnCore
    initiator (st.roundGeneration + 1)).setOpenedThroughOnCore initiator (st.roundGeneration + 1)

/-- Whether `c` is in `cs`, compared on core indices: the membership test as a
first-order loop, with no equality closure. -/
def coreListed : List CoreId → CoreId → Bool
  | [], _ => false
  | d :: ds, c => d.val == c.val || coreListed ds c

theorem coreListed_eq_decide : ∀ (cs : List CoreId) (c : CoreId),
    coreListed cs c = decide (c ∈ cs)
  | [], _ => rfl
  | d :: ds, c => by
    simp only [coreListed, coreListed_eq_decide ds c, List.mem_cons]
    by_cases h : c = d
    · subst h; simp
    · have : ¬ d.val = c.val := fun e => h (Fin.ext e).symm
      simp [h, this]

theorem foldl_setAckedGen_lanes (l : List CoreId) (g : Nat) (st : TlbShootdownState) :
    (l.foldl (fun s c => s.setAckedGenOnCore c g) st).lanes = st.lanes := by
  induction l generalizing st with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih]; rfl

theorem foldl_setAckedGen_openedThroughOnCore (l : List CoreId) (g : Nat) (st : TlbShootdownState)
    (c : CoreId) :
    (l.foldl (fun s c => s.setAckedGenOnCore c g) st).openedThroughOnCore c =
      st.openedThroughOnCore c := by
  induction l generalizing st with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih]; rfl

/-- The masked round open as it runs: every field it writes is proof-only,
so it is the state itself, with those fields sealed
(`beginShootdownRoundFor_eq_once`). -/
@[inline] def beginShootdownRoundForOnce (st : TlbShootdownState) (initiator : CoreId)
    (targets : List CoreId) : TlbShootdownState :=
  { st with
      shootdownAck := (beginShootdownRoundFor st initiator targets).shootdownAck.sealed
      roundGenerationGhost := SeLe4n.Erased.mk (st.roundGeneration + 1)
      openedThrough := st.openedThrough.set initiator.val (st.roundGeneration + 1) initiator.isLt }

/-- **WS-SM SM7.F.3**: the generation a masked round leaves in each
core's slot — the new generation for the initiator and every
non-target, and the core's previous value for a target.

The single closed form the masked-round characterisations below are
read off, so they cannot drift from the definition or each other. -/
theorem beginShootdownRoundFor_ackedGenOnCore (st : TlbShootdownState)
    (initiator : CoreId) (targets : List CoreId) (c : CoreId) :
    (beginShootdownRoundFor st initiator targets).ackedGenOnCore c =
      if c = initiator ∨ c ∉ targets then st.roundGeneration + 1
      else st.ackedGenOnCore c := by
  unfold beginShootdownRoundFor
  rw [TlbShootdownState.setOpenedThroughOnCore_ackedGenOnCore]
  by_cases hci : c = initiator
  · subst hci
    rw [TlbShootdownState.setAckedGenOnCore_ackedGenOnCore_self,
      ite_eq_left (Or.inl rfl)]
  · rw [TlbShootdownState.setAckedGenOnCore_ackedGenOnCore_ne _ _ _ _
      (fun h => hci h.symm), foldl_setAckedGen_ackedGenOnCore]
    by_cases hct : c ∈ targets
    · rw [ite_eq_right (by simpa using hct), ite_eq_right (by simp [hci, hct])]
      rfl
    · rw [ite_eq_left (by simpa using hct), ite_eq_left (Or.inr hct)]

/-- **WS-SM SM7.F.3**: opening a masked round advances the generation. -/
@[simp] theorem beginShootdownRoundFor_roundGeneration (st : TlbShootdownState)
    (initiator : CoreId) (targets : List CoreId) :
    (beginShootdownRoundFor st initiator targets).roundGeneration =
      st.roundGeneration + 1 := by
  unfold beginShootdownRoundFor
  rw [TlbShootdownState.setOpenedThroughOnCore_roundGeneration,
    TlbShootdownState.setAckedGenOnCore_roundGeneration,
    foldl_setAckedGen_roundGeneration, TlbShootdownState.withRoundGeneration_roundGeneration]

@[csimp] theorem beginShootdownRoundFor_eq_once :
    @beginShootdownRoundFor = @beginShootdownRoundForOnce := by
  funext st initiator targets
  refine (TlbShootdownState.ext_perCore (fun c => ?_) (fun c => ?_) ?_ (fun c => ?_) ?_).symm
  · show st.pendingOnCore c = _
    unfold beginShootdownRoundFor
    simp only [TlbShootdownState.setOpenedThroughOnCore_pendingOnCore,
      TlbShootdownState.setAckedGenOnCore_pendingOnCore, foldl_setAckedGen_pendingOnCore,
      TlbShootdownState.withRoundGeneration_pendingOnCore]
  · show (SeLe4n.GhostVector.sealed _).get c = _
    rw [SeLe4n.GhostVector.sealed_eq]; rfl
  · show (SeLe4n.Erased.mk (st.roundGeneration + 1)).out = _
    rw [SeLe4n.Erased.out_mk, beginShootdownRoundFor_roundGeneration]
  · show (st.openedThrough.set initiator.val (st.roundGeneration + 1) initiator.isLt).get c = _
    unfold beginShootdownRoundFor
    by_cases h : initiator = c
    · subst h
      rw [SeLe4n.GhostVector.get_set_eq, TlbShootdownState.setOpenedThroughOnCore_openedThroughOnCore_self]
    · rw [SeLe4n.GhostVector.get_set_ne _ _ _ _ h,
        TlbShootdownState.setOpenedThroughOnCore_openedThroughOnCore_ne _ _ _ _ h,
        TlbShootdownState.setAckedGenOnCore_openedThroughOnCore, foldl_setAckedGen_openedThroughOnCore]
      rfl
  · show st.lanes = _
    unfold beginShootdownRoundFor
    rw [TlbShootdownState.setOpenedThroughOnCore_lanes, TlbShootdownState.setAckedGenOnCore_lanes,
      foldl_setAckedGen_lanes]
    rfl

/-- **WS-SM SM7.A (PR #838 review P1)**: the initiator and every
non-target are born-acknowledged at a masked round's start.

The direction the liveness capstones use, and it needs no
well-formedness hypothesis: these cores are *written* the round's own
generation, so they are acknowledged outright rather than by an argument
about what their slot cannot already hold. -/
theorem beginShootdownRoundFor_ackOnCore_of_born (st : TlbShootdownState)
    (initiator : CoreId) (targets : List CoreId) {c : CoreId}
    (h : c = initiator ∨ c ∉ targets) :
    (beginShootdownRoundFor st initiator targets).ackOnCore c = true := by
  simp only [TlbShootdownState.ackOnCore, beginShootdownRoundFor_roundGeneration,
    beginShootdownRoundFor_ackedGenOnCore, decide_eq_true_eq, ite_eq_left h]
  exact Nat.le_refl _

/-- **WS-SM SM7.A (PR #838 review P1)**: at a masked round's start, a
core is acknowledged iff it is the initiator or not a target — the
non-target ("offline") cores are never waited on.

Needs `ackBounded` since v0.32.113: with generations a target is
unacknowledged because its slot still names an *earlier* round, so the
characterisation depends on no slot naming a round that has not been
opened. -/
theorem beginShootdownRoundFor_ackOnCore_iff (st : TlbShootdownState)
    (hW : ackBounded st) (initiator : CoreId) (targets : List CoreId)
    (c : CoreId) :
    (beginShootdownRoundFor st initiator targets).ackOnCore c = true ↔
      (c = initiator ∨ c ∉ targets) := by
  simp only [TlbShootdownState.ackOnCore, beginShootdownRoundFor_roundGeneration,
    beginShootdownRoundFor_ackedGenOnCore, decide_eq_true_eq]
  by_cases h : c = initiator ∨ c ∉ targets
  · rw [ite_eq_left h]
    exact iff_of_true (Nat.le_refl _) h
  · rw [ite_eq_right h]
    exact iff_of_false (Nat.not_le.mpr (Nat.lt_succ_of_le (hW c))) h

/-- **WS-SM SM7.A (PR #838 review P1)**: opening a masked round never
touches any pending queue. -/
theorem beginShootdownRoundFor_frame_pending (st : TlbShootdownState)
    (initiator : CoreId) (targets : List CoreId) (c : CoreId) :
    (beginShootdownRoundFor st initiator targets).pendingOnCore c =
      st.pendingOnCore c := by
  unfold beginShootdownRoundFor
  rw [TlbShootdownState.setOpenedThroughOnCore_pendingOnCore,
    TlbShootdownState.setAckedGenOnCore_pendingOnCore,
    foldl_setAckedGen_pendingOnCore]
  rfl

theorem beginShootdownRoundFor_lanes (st : TlbShootdownState)
    (initiator : CoreId) (targets : List CoreId) :
    (beginShootdownRoundFor st initiator targets).lanes = st.lanes := by
  unfold beginShootdownRoundFor
  rw [TlbShootdownState.setOpenedThroughOnCore_lanes, TlbShootdownState.setAckedGenOnCore_lanes,
    foldl_setAckedGen_lanes]
  rfl

@[simp] theorem beginShootdownRoundFor_openedThroughOnCore_self (st : TlbShootdownState)
    (initiator : CoreId) (targets : List CoreId) :
    (beginShootdownRoundFor st initiator targets).openedThroughOnCore initiator =
      st.roundGeneration + 1 := by
  unfold beginShootdownRoundFor
  rw [TlbShootdownState.setOpenedThroughOnCore_openedThroughOnCore_self]

/-- **WS-SM SM7.F.3**: opening a masked round preserves
well-formedness. -/
theorem beginShootdownRoundFor_preserves_ackBounded {st : TlbShootdownState}
    (hW : ackBounded st) (initiator : CoreId) (targets : List CoreId) :
    ackBounded (beginShootdownRoundFor st initiator targets) := by
  intro c
  rw [beginShootdownRoundFor_roundGeneration, beginShootdownRoundFor_ackedGenOnCore]
  by_cases h : c = initiator ∨ c ∉ targets
  · rw [ite_eq_left h]
    exact Nat.le_refl _
  · rw [ite_eq_right h]
    exact Nat.le_succ_of_le (hW c)

/-- **WS-SM SM7.A (PR #838 review P1)**: opening a masked round
preserves the capacity invariant. -/
theorem beginShootdownRoundFor_preserves_pendingBounded
    {st : TlbShootdownState} (hB : pendingBounded st) (initiator : CoreId)
    (targets : List CoreId) :
    pendingBounded (beginShootdownRoundFor st initiator targets) := by
  intro t c
  rw [beginShootdownRoundFor_frame_pending, beginShootdownRoundFor_lanes]
  exact hB t c

/-- **WS-SM SM7.F.3**: the generation a masked round mints is strictly
above every generation the pre-state could hold — the freshness fact
that makes a round's descriptors distinguishable from every earlier
round's. -/
theorem beginShootdownRoundFor_roundGeneration_gt (st : TlbShootdownState)
    (initiator : CoreId) (targets : List CoreId) :
    st.roundGeneration <
      (beginShootdownRoundFor st initiator targets).roundGeneration := by
  rw [beginShootdownRoundFor_roundGeneration]
  omega

/-- **WS-SM SM7.F.3**: the descriptor the posting fold appends carries
exactly the generation the round open allocated — the agreement that
makes `roundDescriptor` well-formed against `beginShootdownRoundFor`.
Stated as an equation rather than baked into `roundDescriptor`'s
definition so a refactor that changes the round open's allocation
strategy breaks here rather than silently mis-stamping descriptors. -/
theorem roundDescriptor_generation_eq_opened (sd : TlbShootdownState)
    (initiator : CoreId) (targets : List CoreId) (op : TlbInvalidation) :
    (roundDescriptor sd initiator op).generation =
      (beginShootdownRoundFor sd initiator targets).roundGeneration := by
  rw [roundDescriptor_generation, beginShootdownRoundFor_roundGeneration]

/-- **WS-SM SM7.A (PR #838 review P1)**: with every core targeted, the
masked round-open is exactly `beginShootdownRound` — the fully-online
configuration collapses to the unmasked form (mechanically mirrored on
the Rust side by `wait_matches_conjunction_exhaustively`, whose
all-online rows are the unmasked wait). -/
theorem beginShootdownRoundFor_allCores_eq (st : TlbShootdownState)
    (initiator : CoreId) :
    beginShootdownRoundFor st initiator allCores =
      beginShootdownRound st initiator := by
  refine TlbShootdownState.ext_perCore ?_ ?_ ?_ ?_ ?_
  case _ =>
    intro c
    rw [beginShootdownRoundFor_frame_pending, beginShootdownRound_frame_pending]
  case _ =>
    intro c
    have hmem : c ∈ allCores := by
      simp [SeLe4n.Kernel.Concurrency.allCores]
    rw [beginShootdownRoundFor_ackedGenOnCore]
    by_cases hci : c = initiator
    · subst hci
      rw [ite_eq_left (Or.inl rfl)]
      rw [beginShootdownRound_ackedGenOnCore, ite_eq_left rfl]
    · rw [ite_eq_right (by simp [hci, hmem]), beginShootdownRound_ackedGenOnCore, ite_eq_right hci]
  case _ =>
    rw [beginShootdownRoundFor_roundGeneration,
        beginShootdownRound_roundGeneration]
  case _ =>
    intro c
    unfold beginShootdownRoundFor beginShootdownRound
    by_cases h : initiator = c
    · subst h
      rw [TlbShootdownState.setOpenedThroughOnCore_openedThroughOnCore_self,
        TlbShootdownState.setOpenedThroughOnCore_openedThroughOnCore_self]
    · rw [TlbShootdownState.setOpenedThroughOnCore_openedThroughOnCore_ne _ _ _ _ h,
        TlbShootdownState.setOpenedThroughOnCore_openedThroughOnCore_ne _ _ _ _ h,
        TlbShootdownState.setAckedGenOnCore_openedThroughOnCore,
        TlbShootdownState.setAckedGenOnCore_openedThroughOnCore,
        foldl_setAckedGen_openedThroughOnCore]
  case _ =>
    rw [beginShootdownRoundFor_lanes, beginShootdownRound_lanes]

-- ============================================================================
-- SM7.A — Round-level composition (the SM7.B protocol's state skeleton)
-- ============================================================================

/-- **WS-SM SM7.A**: the state-level effect of core `c` completing its
shootdown work — queue drained, flag acknowledged.

This is the *state projection* of the `.tlbShootdownReq` handler
(plan §3.2 step 4), **not** an operation the runtime performs
atomically: the handler executes `drainShootdowns`, then retires one
local TLBI per drained descriptor (`dsb`-completed — an effect on the
SM7.C per-core TLB model, disjoint from this state type), and only
then `acknowledgeShootdown`.  The composition exists so round-level
theorems (`shootdownRound_restores_quiescent`) can fold one step per
target; `completeShootdownOnCore_eq` pins it to the two-step form the
runtime actually takes. -/
noncomputable def completeShootdownOnCore (st : TlbShootdownState) (c : CoreId) :
    TlbShootdownState :=
  acknowledgeShootdown (drainShootdowns st c).2 c st.roundGeneration

/-- **WS-SM SM7.A**: the round step is definitionally the drain
followed by the acknowledgment — the handler's two state writes, in
the protocol's order.

The acknowledged generation is the round currently open: a whole-queue
drain retires every descriptor posted so far, so it genuinely discharges
every round up to the current one. -/
theorem completeShootdownOnCore_eq (st : TlbShootdownState) (c : CoreId) :
    completeShootdownOnCore st c =
      acknowledgeShootdown (drainShootdowns st c).2 c st.roundGeneration := rfl

/-- **WS-SM SM7.B**: the handler's round step preserves the capacity
invariant — draining empties the handled core's queue and the
acknowledgment touches no queue at all.  Composes the drain and ack
preservation theorems for the `.tlbShootdownReq` handler's
`pendingBounded` bundle carriage. -/
theorem completeShootdownOnCore_preserves_pendingBounded
    {st : TlbShootdownState} (hB : pendingBounded st) (c : CoreId) :
    pendingBounded (completeShootdownOnCore st c) :=
  acknowledgeShootdown_preserves_pendingBounded
    (drainShootdowns_preserves_pendingBounded hB c) c _

/-- **WS-SM SM7.F.3 (PR #854 review)**: the whole-queue round step
preserves well-formedness — it acknowledges the round currently open,
which is by definition not ahead of the counter. -/
theorem completeShootdownOnCore_preserves_ackBounded {st : TlbShootdownState}
    (hW : ackBounded st) (c : CoreId) :
    ackBounded (completeShootdownOnCore st c) := by
  rw [completeShootdownOnCore_eq]
  exact acknowledgeShootdown_preserves_ackBounded
    (drainShootdowns_preserves_ackBounded hW c) c
    (Nat.le_of_eq (drainShootdowns_frame_roundGeneration st c).symm)

/-- **WS-SM SM7.A**: a completed core's queue is empty. -/
@[simp] theorem completeShootdownOnCore_pendingOnCore_self
    (st : TlbShootdownState) (c : CoreId) :
    (completeShootdownOnCore st c).pendingOnCore c = [] := by
  unfold completeShootdownOnCore
  rw [acknowledgeShootdown_frame_pending]
  simp

/-- **WS-SM SM7.A**: a completed core's flag is acknowledged. -/
@[simp] theorem completeShootdownOnCore_ackOnCore_self
    (st : TlbShootdownState) (c : CoreId) :
    (completeShootdownOnCore st c).ackOnCore c = true := by
  unfold completeShootdownOnCore
  exact acknowledgeShootdown_ackOnCore_self _ _
    (Nat.le_of_eq (drainShootdowns_frame_roundGeneration st c).symm)

/-- **WS-SM SM7.A**: completing core `c` frames every other core's
queue. -/
theorem completeShootdownOnCore_frame_pending (st : TlbShootdownState)
    {c c' : CoreId} (h : c' ≠ c) :
    (completeShootdownOnCore st c).pendingOnCore c' = st.pendingOnCore c' := by
  unfold completeShootdownOnCore
  rw [acknowledgeShootdown_frame_pending, drainShootdowns_frame_pending st h]

/-- **WS-SM SM7.F.3**: the whole-queue round step never allocates a
round. -/
@[simp] theorem completeShootdownOnCore_roundGeneration
    (st : TlbShootdownState) (c : CoreId) :
    (completeShootdownOnCore st c).roundGeneration = st.roundGeneration := rfl

/-- **WS-SM SM7.F.3**: a whole-queue round step records the round
currently open. -/
@[simp] theorem completeShootdownOnCore_ackedGenOnCore_self
    (st : TlbShootdownState) (c : CoreId) :
    (completeShootdownOnCore st c).ackedGenOnCore c =
      max (st.ackedGenOnCore c) st.roundGeneration := by
  rw [completeShootdownOnCore_eq, acknowledgeShootdown_ackedGenOnCore_self,
    drainShootdowns_frame_ackedGen]

/-- **WS-SM SM7.F.3**: completing core `c` frames every other core's
acknowledged generation. -/
theorem completeShootdownOnCore_frame_ackedGen (st : TlbShootdownState)
    {c c' : CoreId} (h : c' ≠ c) :
    (completeShootdownOnCore st c).ackedGenOnCore c' = st.ackedGenOnCore c' := by
  rw [completeShootdownOnCore_eq, acknowledgeShootdown_ackedGenOnCore_ne _ _ h,
    drainShootdowns_frame_ackedGen]

/-- **WS-SM SM7.A**: completing core `c` frames every other core's
flag. -/
theorem completeShootdownOnCore_frame_ack (st : TlbShootdownState)
    {c c' : CoreId} (h : c' ≠ c) :
    (completeShootdownOnCore st c).ackOnCore c' = st.ackOnCore c' := by
  unfold completeShootdownOnCore
  rw [acknowledgeShootdown_ackOnCore_ne _ _ h, drainShootdowns_frame_ack]

/-- **WS-SM SM7.F.3**: the initiator's round step — the state projection
of initiator `i`'s deferred catch-up for core `c`.

Identical to `completeShootdownOnCore` except that the drain takes only
`i`'s descriptors, so a concurrently-posted round's descriptors survive
(`completeShootdownOnCoreFrom_preserves_foreign`).

**PR #854 review**: the acknowledgment names the last round `i` opened
(`openedThroughOnCore`) — this commit's own round — rather than the round
currently open.  Until v0.32.113 it set a bare flag, so a catch-up that
deliberately drained only its own work still claimed *every* round as
acknowledged, and `allAcked` could read true with a concurrently-posted
round's descriptors still pending.  Acknowledging its own round says exactly
what was discharged, which is what the runtime's `acked_gen` has said since
the same review's P1 fix. -/
noncomputable def completeShootdownOnCoreFrom (st : TlbShootdownState) (c i : CoreId) :
    TlbShootdownState :=
  acknowledgeShootdown (drainShootdownsFrom st c i).2 c (st.openedThroughOnCore i)

/-- **WS-SM SM7.F.3**: the initiator's round step is definitionally its
drain followed by the acknowledgment of its own round. -/
theorem completeShootdownOnCoreFrom_eq (st : TlbShootdownState) (c i : CoreId) :
    completeShootdownOnCoreFrom st c i =
      acknowledgeShootdown (drainShootdownsFrom st c i).2 c (st.openedThroughOnCore i) := rfl

theorem completeShootdownOnCoreFrom_lanes (st : TlbShootdownState) (c i : CoreId) :
    (completeShootdownOnCoreFrom st c i).lanes = st.lanes.clear c i := rfl

@[simp] theorem completeShootdownOnCoreFrom_openedThroughOnCore (st : TlbShootdownState)
    (c i c' : CoreId) :
    (completeShootdownOnCoreFrom st c i).openedThroughOnCore c' = st.openedThroughOnCore c' := rfl

/-- **WS-SM SM7.F.3 (the race-freedom lemma, round-step form)**: a
descriptor another core posted survives the catch-up step. -/
theorem completeShootdownOnCoreFrom_preserves_foreign
    {st : TlbShootdownState} {c i : CoreId}
    {d : TlbShootdownDescriptor} (hmem : d ∈ st.pendingOnCore c)
    (hout : d.initiator ≠ i) :
    d ∈ (completeShootdownOnCoreFrom st c i).pendingOnCore c := by
  rw [completeShootdownOnCoreFrom_eq, acknowledgeShootdown_frame_pending]
  exact drainShootdownsFrom_preserves_foreign hmem hout

/-- **WS-SM SM7.F.3**: the initiator's round step acknowledges its core —
when the initiator's own round is the round currently open.

The hypothesis is the honest one: a catch-up whose round is older than the
current generation (because a *later* round has been committed since)
discharges only its own round, and must not read as acknowledging the newer
one.  That is exactly the PR #854 review finding. -/
@[simp] theorem completeShootdownOnCoreFrom_ackOnCore_self
    (st : TlbShootdownState) (c i : CoreId)
    (hhi : st.roundGeneration ≤ st.openedThroughOnCore i) :
    (completeShootdownOnCoreFrom st c i).ackOnCore c = true := by
  rw [completeShootdownOnCoreFrom_eq]
  exact acknowledgeShootdown_ackOnCore_self _ _
    (Nat.le_trans (Nat.le_of_eq (drainShootdownsFrom_frame_roundGeneration st c i)) hhi)

/-- **WS-SM SM7.F.3 (PR #854 review)**: the initiator's round step records
exactly the round it drained — a core's acknowledged generation after a
catch-up is its previous value joined with the initiator's own round, and
never more. -/
@[simp] theorem completeShootdownOnCoreFrom_ackedGenOnCore_self
    (st : TlbShootdownState) (c i : CoreId) :
    (completeShootdownOnCoreFrom st c i).ackedGenOnCore c =
      max (st.ackedGenOnCore c) (st.openedThroughOnCore i) := by
  rw [completeShootdownOnCoreFrom_eq, acknowledgeShootdown_ackedGenOnCore_self,
    drainShootdownsFrom_frame_ackedGen _ c c i]

/-- **WS-SM SM7.F.3 (PR #854 review, the headline)**: a catch-up whose own
round is below a foreign round's generation does **not** acknowledge that
round.

The acknowledgment dual of `completeShootdownOnCoreFrom_preserves_foreign`:
that lemma says the foreign *descriptors* survive the drain, this one says
the foreign *round* is still owed.  Together they are what makes a
concurrently-committed round's work genuinely outstanding in the model
rather than merely present-but-declared-done. -/
theorem completeShootdownOnCoreFrom_not_acks_foreign
    {st : TlbShootdownState} {c i : CoreId} {g : Nat}
    (hW : st.ackedGenOnCore c < g) (hout : st.openedThroughOnCore i < g) :
    (completeShootdownOnCoreFrom st c i).ackedGenOnCore c < g := by
  rw [completeShootdownOnCoreFrom_ackedGenOnCore_self]
  exact Nat.max_lt.mpr ⟨hW, hout⟩

/-- **WS-SM SM7.F.3 (PR #854 review)**: the initiator's round step preserves
well-formedness, for an initiator whose own round has been opened (every
round open records a generation it has just minted, so the live seam has
this from `ackBounded`'s companion `openedBounded`). -/
theorem completeShootdownOnCoreFrom_preserves_ackBounded
    {st : TlbShootdownState} (hW : ackBounded st) (c i : CoreId)
    (hhi : st.openedThroughOnCore i ≤ st.roundGeneration) :
    ackBounded (completeShootdownOnCoreFrom st c i) := by
  rw [completeShootdownOnCoreFrom_eq]
  exact acknowledgeShootdown_preserves_ackBounded
    (drainShootdownsFrom_preserves_ackBounded hW c i) c
    (Nat.le_trans hhi (Nat.le_of_eq (drainShootdownsFrom_frame_roundGeneration st c i).symm))

/-- **WS-SM SM7.F.3**: the initiator's round step frames every other core's
queue. -/
theorem completeShootdownOnCoreFrom_frame_pending (st : TlbShootdownState)
    {c c' : CoreId} (h : c' ≠ c) (i : CoreId) :
    (completeShootdownOnCoreFrom st c i).pendingOnCore c' = st.pendingOnCore c' := by
  rw [completeShootdownOnCoreFrom_eq, acknowledgeShootdown_frame_pending,
      drainShootdownsFrom_frame_pending st h]

/-- **WS-SM SM7.F.3**: the initiator's round step frames every other core's
flag. -/
theorem completeShootdownOnCoreFrom_frame_ack (st : TlbShootdownState)
    {c c' : CoreId} (h : c' ≠ c) (i : CoreId) :
    (completeShootdownOnCoreFrom st c i).ackOnCore c' = st.ackOnCore c' := by
  rw [completeShootdownOnCoreFrom_eq, acknowledgeShootdown_ackOnCore_ne _ _ h,
      drainShootdownsFrom_frame_ack]

/-- **WS-SM SM7.F.3**: the initiator's round step never allocates a round. -/
theorem completeShootdownOnCoreFrom_frame_roundGeneration
    (st : TlbShootdownState) (c i : CoreId) :
    (completeShootdownOnCoreFrom st c i).roundGeneration = st.roundGeneration := rfl

/-- **WS-SM SM7.F.3**: the initiator's round step keeps the lanes tied. -/
theorem completeShootdownOnCoreFrom_preserves_pendingBounded
    {st : TlbShootdownState} (hB : pendingBounded st) (c i : CoreId) :
    pendingBounded (completeShootdownOnCoreFrom st c i) :=
  acknowledgeShootdown_preserves_pendingBounded
    (drainShootdownsFrom_preserves_pendingBounded hB c i) c _

/-- **WS-SM SM7.F.3 (the bridge, round-step form)**: under the
round-serialisation regime — every descriptor pending on `c` was posted by
`i`, whose own round is the round currently open — the initiator's round
step **is** the wholesale `completeShootdownOnCore`.

Without serialisation the acknowledgments differ — that difference is the
whole point of the PR #854 review fix, and dropping `hhi` would re-assert
the identity the fix exists to deny. -/
theorem completeShootdownOnCoreFrom_eq_complete {st : TlbShootdownState}
    {c i : CoreId} (hB : pendingBounded st)
    (hall : ∀ d ∈ st.pendingOnCore c, d.initiator = i)
    (hhi : st.openedThroughOnCore i = st.roundGeneration) :
    completeShootdownOnCoreFrom st c i = completeShootdownOnCore st c := by
  rw [completeShootdownOnCoreFrom_eq, completeShootdownOnCore_eq,
      drainShootdownsFrom_eq_drainShootdowns hB hall, hhi]

/-- **WS-SM SM7.B**: round steps at *distinct* cores commute — each
step writes only its own core's queue and flag.  This is the
shootdown-state half of the handler-fold order-independence
(`handleTlbShootdownReqOnCore_comm` in `TlbShootdownProtocol.lean`):
the runtime's catch-up fold may visit targets in any order. -/
theorem completeShootdownOnCore_comm {c₁ c₂ : CoreId} (h : c₁ ≠ c₂)
    (st : TlbShootdownState) :
    completeShootdownOnCore (completeShootdownOnCore st c₁) c₂ =
      completeShootdownOnCore (completeShootdownOnCore st c₂) c₁ := by
  refine TlbShootdownState.ext_perCore ?_ ?_ rfl (fun _ => rfl)
    (ShootdownLanes.clearTarget_comm _ _ _)
  · intro c
    by_cases h1 : c = c₁
    · subst h1
      rw [completeShootdownOnCore_frame_pending _ h,
          completeShootdownOnCore_pendingOnCore_self,
          completeShootdownOnCore_pendingOnCore_self]
    · by_cases h2 : c = c₂
      · subst h2
        rw [completeShootdownOnCore_pendingOnCore_self,
            completeShootdownOnCore_frame_pending _ (Ne.symm h),
            completeShootdownOnCore_pendingOnCore_self]
      · rw [completeShootdownOnCore_frame_pending _ h2,
            completeShootdownOnCore_frame_pending _ h1,
            completeShootdownOnCore_frame_pending _ h1,
            completeShootdownOnCore_frame_pending _ h2]
  · intro c
    by_cases h1 : c = c₁
    · subst h1
      simp [completeShootdownOnCore_frame_ackedGen _ h]
    · by_cases h2 : c = c₂
      · subst h2
        simp [completeShootdownOnCore_frame_ackedGen _ (Ne.symm h)]
      · simp [completeShootdownOnCore_frame_ackedGen _ h1,
              completeShootdownOnCore_frame_ackedGen _ h2]

/-- **WS-SM SM7.A**: closed form for a fold of round steps — a core's
queue is empty exactly when the fold visited it, and untouched
otherwise. -/
theorem foldl_completeShootdownOnCore_pendingOnCore (l : List CoreId) :
    ∀ (st : TlbShootdownState) (c : CoreId),
      (l.foldl completeShootdownOnCore st).pendingOnCore c =
        if c ∈ l then [] else st.pendingOnCore c := by
  induction l with
  | nil => intro st c; simp
  | cons x xs ih =>
    intro st c
    rw [List.foldl_cons, ih]
    by_cases hcx : c ∈ xs
    · simp [hcx, List.mem_cons]
    · by_cases hce : c = x
      · subst hce
        simp [hcx]
      · rw [ite_eq_right hcx, ite_eq_right (by simp [List.mem_cons, hce, hcx]),
            completeShootdownOnCore_frame_pending st hce]

/-- **WS-SM SM7.A**: closed form for a fold of round steps — a core's
flag is acknowledged exactly when the fold visited it, and untouched
otherwise. -/
theorem foldl_completeShootdownOnCore_ackOnCore (l : List CoreId) :
    ∀ (st : TlbShootdownState) (c : CoreId),
      (l.foldl completeShootdownOnCore st).ackOnCore c =
        if c ∈ l then true else st.ackOnCore c := by
  induction l with
  | nil => intro st c; simp
  | cons x xs ih =>
    intro st c
    rw [List.foldl_cons, ih]
    by_cases hcx : c ∈ xs
    · simp [hcx, List.mem_cons]
    · by_cases hce : c = x
      · subst hce
        simp [hcx]
      · rw [ite_eq_right hcx, ite_eq_right (by simp [List.mem_cons, hce, hcx]),
            completeShootdownOnCore_frame_ack st hce]

/-- **WS-SM SM7.A.6**: from a quiescent state, opening a round and
posting one descriptor to each of a duplicate-free target list always
succeeds — the round-level capacity-sufficiency witness the plan §4.1
prose appeals to. -/
theorem beginRound_foldlM_enqueueShootdown_isSome
    {st : TlbShootdownState} (hq : shootdownQuiescent st)
    (initiator : CoreId) {targets : List CoreId} (hnd : targets.Nodup)
    (d : TlbShootdownDescriptor) :
    (targets.foldlM (fun s c => enqueueShootdown s c d)
      (beginShootdownRound st initiator)).isSome := by
  refine foldlM_enqueueShootdown_isSome targets _ hnd (fun c _ => ?_) d
  rw [beginShootdownRound_frame_pending]
  exact hq.1 c

/-- **WS-SM SM7.A capstone**: a complete shootdown round restores
quiescence.

From any quiescent state: open a round (`beginShootdownRound`), post
one descriptor per target (the `foldlM` posting fold — success is a
hypothesis here and is guaranteed from quiescence by
`beginRound_foldlM_enqueueShootdown_isSome`), then let every target
complete (`completeShootdownOnCore` per target).  Provided the targets
cover every non-initiator core (plan §3.2 step 2 — `allCores \ {c₀}`),
the final state is quiescent again: every queue empty, every flag
acknowledged — so the *next* round's posting fold succeeds too, closing
the induction that keeps `maxPendingPerCore` sufficient forever.

Generalises the concrete 4-core walk in
`tests/SmpTlbShootdownSuite.lean` §3.7 to arbitrary initiators, target
lists, and descriptors; no `Nodup` hypothesis is needed (a duplicated
target is drained twice — the second drain returns nothing,
`drainShootdowns_drain_twice`). -/
theorem shootdownRound_restores_quiescent
    {st : TlbShootdownState} (hq : shootdownQuiescent st)
    (initiator : CoreId) {targets : List CoreId}
    (hcov : ∀ c : CoreId, c ≠ initiator → c ∈ targets)
    {d : TlbShootdownDescriptor} {posted : TlbShootdownState}
    (hpost : targets.foldlM (fun s c => enqueueShootdown s c d)
      (beginShootdownRound st initiator) = some posted) :
    shootdownQuiescent (targets.foldl completeShootdownOnCore posted) := by
  constructor
  · intro c
    rw [foldl_completeShootdownOnCore_pendingOnCore]
    by_cases hc : c ∈ targets
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc, foldlM_enqueueShootdown_frame_pending hpost hc,
          beginShootdownRound_frame_pending]
      exact hq.1 c
  · intro c
    rw [foldl_completeShootdownOnCore_ackOnCore]
    by_cases hc : c ∈ targets
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      have hci : c = initiator :=
        Decidable.byContradiction fun hne => hc (hcov c hne)
      subst hci
      rw [foldlM_enqueueShootdown_frame_ack hpost c,
          beginShootdownRound_ackOnCore_initiator]

/-- **WS-SM SM7.A (PR #838 review P1)**: a masked round's posting fold
from a quiescent state always succeeds — the partial-online analogue of
`beginRound_foldlM_enqueueShootdown_isSome`. -/
theorem beginRoundFor_foldlM_enqueueShootdown_isSome
    {st : TlbShootdownState} (hq : shootdownQuiescent st)
    (initiator : CoreId) {targets : List CoreId} (hnd : targets.Nodup)
    (d : TlbShootdownDescriptor) :
    (targets.foldlM (fun s c => enqueueShootdown s c d)
      (beginShootdownRoundFor st initiator targets)).isSome := by
  refine foldlM_enqueueShootdown_isSome targets _ hnd (fun c _ => ?_) d
  rw [beginShootdownRoundFor_frame_pending]
  exact hq.1 c

/-- **WS-SM SM7.A capstone, masked form (PR #838 review P1)**: a
complete round against an arbitrary target set restores quiescence —
no coverage hypothesis needed, because non-targets ("offline" cores)
are born-acknowledged rather than waited on.  This is the round
SM7.B actually runs on a partial-core boot: targets = the online
non-initiator cores; the liveness half of the review-P1 fix, stated
generally. -/
theorem shootdownRoundFor_restores_quiescent
    {st : TlbShootdownState} (hq : shootdownQuiescent st)
    (initiator : CoreId) {targets : List CoreId}
    {d : TlbShootdownDescriptor} {posted : TlbShootdownState}
    (hpost : targets.foldlM (fun s c => enqueueShootdown s c d)
      (beginShootdownRoundFor st initiator targets) = some posted) :
    shootdownQuiescent (targets.foldl completeShootdownOnCore posted) := by
  constructor
  · intro c
    rw [foldl_completeShootdownOnCore_pendingOnCore]
    by_cases hc : c ∈ targets
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc, foldlM_enqueueShootdown_frame_pending hpost hc,
          beginShootdownRoundFor_frame_pending]
      exact hq.1 c
  · intro c
    rw [foldl_completeShootdownOnCore_ackOnCore]
    by_cases hc : c ∈ targets
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc, foldlM_enqueueShootdown_frame_ack hpost c]
      exact beginShootdownRoundFor_ackOnCore_of_born st initiator targets
        (Or.inr hc)

-- ============================================================================
-- SM7.A — Round + per-core pending-queue lock identifiers (the SM7.B.7 seam)
-- ============================================================================

/-- **WS-SM SM7.A audit**: identifier for THE single global
shootdown-round lock — the serialiser the module-header
round-serialisation contract requires.

The ack vector carries no round identity, so rounds must not overlap
system-wide; the per-VSpace VSpaceRoot lock cannot guarantee that
across distinct VSpaces (see the module header for the concrete
stale-TLB and mutual-hang interleavings).  SM7.B.7's
`lockSet_tlbShootdown_correct` acquires this lock first — before the
VSpaceRoot object lock's TLBI section completes and before any
per-core `ShootdownQueueLockId` — and releases it only after the
initiator observes `allAcked`.

The type is deliberately fieldless: there is exactly one round lock
(`ShootdownRoundLockId.singleton` — every two values are equal), which
structurally encodes "at most one round *holding the lock*".  Note
that this bounds the hardware round (publish → SGI → wait), not the
model's pending queues: posting precedes the lock and the catch-up
drain follows it, so a queue can hold several rounds' descriptors —
which is why the drain is window-restricted (SM7.F.3). -/
structure ShootdownRoundLockId where
  deriving DecidableEq

/-- **WS-SM SM7.A audit**: the round lock is unique — the type has one
value, so a lock-set can never name two distinct round locks. -/
theorem ShootdownRoundLockId.singleton (a b : ShootdownRoundLockId) :
    a = b := rfl

/-- **WS-SM SM7.A**: identifier for core `c`'s pending-shootdown-queue
lock — the "PendingShootdown lock" of plan §3.2 step 2, at per-core
granularity per the WS-SM per-object-fine-locks decision.

Like the scheduler's `LockKey.runQueue`, the guarded state is keyed by
`CoreId` rather than `ObjId`, so this is **not** a `LockKind`/`LockId`
(the SM0.I object-lock hierarchy is deliberately closed at ten kinds);
SM7.B.7 (`lockSet_tlbShootdown_correct`) integrates it into the
protocol's cross-domain lock-set the same way `LockKey` wraps the
run-queue locks.

**Acquisition order**: strictly ascending `core` (the total order
below), always after the global `ShootdownRoundLockId`.  Under the
module-header round-serialisation contract at most one initiator holds
queue locks at a time, so the total order is defense-in-depth rather
than load-bearing today: it (a) declares the 2PL write footprint of
the round's multi-queue posting under the SM3 discipline, and (b)
future-proofs any post-1.0 relaxation of round serialisation (e.g.
round-identity-tagged acks), where two concurrent initiators posting
to each other's cores WOULD deadlock without it (A holding queue 1
wanting queue 2 against B holding queue 2 wanting queue 1). -/
structure ShootdownQueueLockId where
  core : CoreId
  deriving DecidableEq

namespace ShootdownQueueLockId

noncomputable instance : LE ShootdownQueueLockId := ⟨fun a b => a.core.val ≤ b.core.val⟩
noncomputable instance : LT ShootdownQueueLockId := ⟨fun a b => a.core.val < b.core.val⟩

instance (a b : ShootdownQueueLockId) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.core.val ≤ b.core.val))

instance (a b : ShootdownQueueLockId) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.core.val < b.core.val))
/-- **WS-SM SM7.A**: the queue-lock order is reflexive. -/
theorem le_refl (a : ShootdownQueueLockId) : a ≤ a := Nat.le_refl _

/-- **WS-SM SM7.A**: the queue-lock order is transitive. -/
theorem le_trans {a b c : ShootdownQueueLockId}
    (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := Nat.le_trans h₁ h₂

/-- **WS-SM SM7.A**: the queue-lock order is antisymmetric — distinct
cores' queue locks are strictly ordered, so an ascending acquisition
sequence visits each at most once. -/
theorem le_antisymm {a b : ShootdownQueueLockId}
    (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by
  cases a with | mk ca =>
  cases b with | mk cb =>
  have hval : ca.val = cb.val := Nat.le_antisymm h₁ h₂
  rw [Fin.ext hval]

/-- **WS-SM SM7.A**: the queue-lock order is total — any two queue
locks are comparable, so the SM7.B.7 multi-target acquisition sequence
can always be sorted ascending. -/
theorem le_total (a b : ShootdownQueueLockId) : a ≤ b ∨ b ≤ a :=
  Nat.le_total a.core.val b.core.val

/-- **WS-SM SM7.A**: distinct queue locks are strictly comparable —
the deadlock-freedom precondition for concurrent initiators (see the
structure docstring). -/
theorem lt_or_gt_of_ne {a b : ShootdownQueueLockId} (h : a ≠ b) :
    a < b ∨ b < a := by
  cases Nat.lt_or_ge a.core.val b.core.val with
  | inl hlt => exact Or.inl hlt
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq =>
      exact absurd (le_antisymm (Nat.le_of_eq heq.symm) (Nat.le_of_eq heq)) h
    | inr hlt => exact Or.inr hlt

end ShootdownQueueLockId

end SeLe4n.Kernel.Architecture
