# WS-PK — The invariant carried across kernel entries

> **Workstream**: WS-PK (one invariant pack, held by the state every kernel
> entry takes and returns).
> **Status**: **PLANNED** — registered at `v0.37.36` by WS-SX SX8 (D29); this
> plan written at `v0.37.203`. By the owner's decision of 2026-12-26 it takes
> in WS-CK's CK1 and WS-FZ's FZ1 and FZ2; WS-FZ's FZ3 moves to WS-KI, and
> WS-CK's CK2–CK4 close with the state-hold pin at 0 (the zero-pins work).
> **Placement**: after WS-SX closes, and before WS-CB, which then keeps the
> pack across the transitions it adds (CLAUDE.md: a transition goes live only
> with the proofs that cover it).
> **Baseline**: none yet. Every `file:line` and estimate is measured at the
> first row's start (the owner's rule, 2026-12-06); the citations below are
> `v0.37.202`'s and only locate things.
> **Rows**: PK1–PK4, in execution order, one PR each; each consumes only
> lower-numbered rows. No two rows run in parallel.

## 1. The problem

- **F1. No theorem concludes the pack at every entry's committed state.**
  `ipcReachable` (`SeLe4n/Kernel/IPC/Invariant/Reachability.lean:111`) is the
  pre-state the IPC theorems read, and parts of it are carried by stage
  families (`RecordsStage`, `RunQueueStage`, `QueueLabelsStage`), but the
  syscall payoff concludes `ipcInvariantFull` alone and the timer, reschedule,
  FP/SIMD, interrupt, fault and unknown-syscall entries conclude nothing of it.
  So the per-entry theorems take the donation-chain facts,
  `replyCallerLinkageReciprocal` and `objects.invExt` as premises, and a trace
  is carried only by hand (`docs/REGISTERED_DEBT.md`, "`ipcReachable` is not
  carried across a trace of kernel entries").
- **F2. `objects.invExt` is a hypothesis the code cannot test.** Checks-first
  forms keep an in-place guard, or a hypothesis, only because a read across a
  store at another key needs `invExt` (WS-SX D60, D63).
- **F3. The kernel's state is a bare `SystemState`.**
  `kernelStateRef : IO.Ref SystemState` (`SeLe4n/Platform/FFI.lean:1030`),
  installed by `initialiseKernelState` (`:1081`); the boot bridge
  (`bootToRuntime_invariantBridge_installed`,
  `SeLe4n/Platform/Boot/InitialThreads.lean:1278`) proves the bundle of the
  installed state, but nothing ties the state an entry runs on to it.

seL4 proves that every kernel entry preserves `invs` (`call_kernel`), so each
entry's premises are the previous entry's conclusion. This workstream does the
same, and makes the state carry the proof.

## 2. Rules

- **One pack, one owner.** `runtimeInvariant` is defined once, here: the
  proof-layer bundle (`proofLayerInvariantBundle`,
  `SeLe4n/Kernel/Architecture/Invariant.lean:214`) and `ipcReachable`, with
  any conjunct a later workstream adds. Every entry theorem concludes it, and
  nothing else restates it.
- **Nothing compiled changes** in PK1 and PK2, and PK3 changes no export's
  generated C.
- **Restated, not weakened.** Every theorem that takes a conjunct as a premise
  is restated to take `runtimeInvariant`; none is deleted for being
  inconvenient.

## 3. Rows

| Row | Change | Proofs | Gates and acceptance |
|---|---|---|---|
| PK1 | **The object table carries `objects.invExt` in its type** (CK1, the owner's ruling of 2026-11-26): every insert and erase returns it, and readers take it from the type. Each checks-first form's equality to its specification becomes unconditional; the defensive arms that run only off `invExt` retire as unreachable by type (WS-SX D60's two reply-receive `.error` arms), and `dispatchReplyRecvAfterReply` reads the receive capability after the reply in every case, its entry-order branch gone (WS-SX D63). | The store's lemmas over the carried proof; each checks-first equality without its guard. | Every `@[csimp]` on a checks-first form unconditional; every heap reading and census pin unchanged or lower. |
| PK2 | **Every committing entry concludes `runtimeInvariant`** (WS-PK proper, and FZ1): the syscall, timer, reschedule, FP/SIMD, interrupt, fault and unknown-syscall entries, each from `runtimeInvariant` alone; the boot's installed state establishes it (the boot bridge restated). The per-entry theorems that took its conjuncts as premises take it instead, and the non-interference composition over a trace reads its standing facts from it. | One theorem per committing export. | The committing-export census (`SeLe4n/Testing/ExportCommitDisciplineCensus.lean`) gains a preservation column: each export it derives names its theorem, and one that names none fails. Boundary cell: an export that commits on one arm only names a theorem covering every arm. Closes the debt row of F1. |
| PK3 | **The runtime state carries the pack** (FZ2's switch): `kernelStateRef` holds `{ state : SystemState, inv : runtimeInvariant state }`; the boot installs it from the checked boot's `.ok` arm with PK2's boot theorem; the four state accessors take and return it, each export passing its PK2 theorem. The proof is erased. | `initialiseKernelState`'s state is the drained, fresh-copied boot state, and the pack holds of it. | **Generated C as an enumerated budget**: each kernel-image export's C identical before and after, modulo symbol names; the boot's alone may change, by the same cells. QEMU heap readings at their pins. |
| PK4 | **Non-interference for the observer's own steps, over a whole trace (Odo X9).** `NonInterferenceTrace` (`SeLe4n/Kernel/InformationFlow/Invariant/Composition.lean:485`) admits only steps the observer cannot see, and each link takes `objects.invExt`, `objectIndexSetComplete` and `bindingLabelsEqual` as premises. This row adds the other half: every committing entry, run from two low-equivalent states that satisfy `runtimeInvariant`, ends in low-equivalent states (two-run step consistency, as l4v's `reads_respects`), and one trace type admits both kinds of step, each link's facts read from `runtimeInvariant` (PK2). Two-run theorems that exist for single operations (the notification lend, the domain switch) become cases of it. Needs WS-SX SX53.6's configured domains, so that the trace speaks of any number of isolated VMs. Measured at its start; parts by entry family if one PR cannot hold it. | One two-run theorem per committing entry; the trace theorem over both kinds of step. | The committing-export census (`SeLe4n/Testing/ExportCommitDisciplineCensus.lean`) gains a two-run column beside PK2's preservation column: each export names its two-run theorem, and one that names none fails. |

**Moved to WS-KI:** FZ3, *no builder operation is reachable after boot*: the
compiled-reachability gate refuses any path from a kernel-image export other
than the boot root to the builder's namespaces (`SeLe4n.Model.Builder`,
`IntermediateState`'s operations), tested by planting such a call.

## 4. What this closes

- `docs/REGISTERED_DEBT.md`: "`ipcReachable` is not carried across a trace of
  kernel entries" (PK2); "No single theorem carries
  `capabilityInvariantBundle` across every kernel entry" (PK2, with its
  two-state kind-stability clause), where the bundle is a conjunct of the pack.
- WS-CK and WS-FZ, retired into this plan and the zero-pins work.
- Odo's X9 (PK4).
