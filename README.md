<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo_dark.png" />
    <img src="assets/logo.png" alt="seLe4n logo" width="200" />
  </picture>
</p>

<p align="center">
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/lean_action_ci.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=CI" alt="CI" /></a>
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/platform_security_baseline.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=Security&amp;nameFilter=Security%20Signal%20%2F%20Secret%20%2B%20Dependency%20%2B%20CodeQL" alt="Security" /></a>
  <img src="https://img.shields.io/badge/version-0.38.33-blue" alt="Version" />
  <img src="https://img.shields.io/badge/Lean-v4.37.1-blueviolet" alt="Lean 4" />
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-GPLv3-blue" alt="License" /></a>
</p>

<p align="center">
  A microkernel written in Lean 4 with machine-checked proofs, inspired by the
  <a href="https://sel4.systems">seL4</a> architecture. First hardware target:
  <strong>Raspberry Pi 5</strong>.
</p>
<p align="center">
  <div align="center">
    Created thoughtfully with the help of:
  </div>
  <div align="center">
    claude :robot: :heart: :robot: codex
  </div>
  <div align="center">
    <strong>TREAT THIS KERNEL ACCORDINGLY</strong>
  </div>
</p>

<p align="center">
  <a href="docs/i18n/zh-CN/README.md">简体中文</a> ·
  <a href="docs/i18n/es/README.md">Español</a> ·
  <a href="docs/i18n/ja/README.md">日本語</a> ·
  <a href="docs/i18n/ko/README.md">한국어</a> ·
  <a href="docs/i18n/ar/README.md">العربية</a> ·
  <a href="docs/i18n/fr/README.md">Français</a> ·
  <a href="docs/i18n/pt-BR/README.md">Português</a> ·
  <a href="docs/i18n/ru/README.md">Русский</a> ·
  <a href="docs/i18n/de/README.md">Deutsch</a> ·
  <a href="docs/i18n/hi/README.md">हिन्दी</a> ·
  <a href="docs/i18n/uk/README.md">Українська</a>
</p>

---

## What is seLe4n?

seLe4n is a microkernel built from the ground up in Lean 4. Every kernel
transition is an executable pure function, and every invariant is checked by
the Lean kernel: the production proof surface has zero `sorry` and zero
`axiom`. The same Lean code is compiled to native code and linked, with a
small hardware layer, into the kernel image that boots on the target. That
layer is Rust today and is moving into Lean (see
[Work in flight](#work-in-flight)).

The project keeps seL4's capability-based security model and, increasingly,
seL4's user-visible ABI, while using Lean to prove more about it and to harden
it where seL4 leaves a gap. The full specification is
[`docs/spec/SELE4N_SPEC.md`](docs/spec/SELE4N_SPEC.md); the items below are
pointers into it.

### seL4's ABI

- **seL4-MCS's syscall set** — the eleven MCS syscalls (`Call` … `Yield`),
  numbered as seL4 numbers them in `x7`; the operation is chosen from the
  syscall, the invoked capability's type and the message label
  (`Syscall.selectOperation`), as in seL4
- **seL4's error and fault payloads** — `LookupFault`, the error frame's
  payload words in seL4's message-register order, receive-side capability
  faults, the `Restart` thread state, capability arguments passed as extra
  capabilities, and the guard held in the capability with one
  `resolveAddressBits`
- **seL4's invocations** — CNode, untyped retype and reset, frame and page
  table, ASID control and pool (pool delete included), cache maintenance and
  `GetAddress`, IRQ, scheduling-context invocations, and the TCB's priority,
  space, IPC buffer, suspend, resume, notification and timeout-endpoint
  invocations, at seL4's labels, each checking the right seL4 checks (or
  none, where seL4 checks none). One row per seL4 syscall and invocation
  label, with seLe4n's status, is the conformance table
  [`SeLe4n/Testing/Sel4ConformanceTable.lean`](SeLe4n/Testing/Sel4ConformanceTable.lean),
  checked against the kernel by `sel4LabelRows_agree`
- The rest of the seL4 ABI work is the active WS-SX workstream: seL4's thread
  states, the timeout fault's re-raise on a reply (timeout fault delivery, the
  timeout handler slot and `TCB_SetTimeoutEndpoint` are in), the error label as seL4's code, and the
  remaining TCB and domain invocations. Its rows are in
  [`docs/planning/SEL4_ABI_FIDELITY_PLAN.md`](docs/planning/SEL4_ABI_FIDELITY_PLAN.md)

### Scheduling and real-time

- **Scheduling contexts as capabilities** — CPU time is a kernel object.
  A `SchedContext` holds seL4-MCS's budget, period and refills, is configured
  through the core's `SchedControl` authority, and is bound to threads through
  capabilities; its invariants (`budgetWithinBounds`, `refillsConserved`) are
  part of the top-level bundle. Bandwidth isolation is `refill_window_bound`:
  a context runs at most its budget in any window of one period, seL4-MCS's
  sliding-window guarantee. A hierarchical constant-bandwidth scheduler with
  an EDF root, which adds the converse (an admitted server receives its
  budget every window), is the planned WS-CB workstream
  ([`docs/planning/HIERARCHICAL_CBS_PLAN.md`](docs/planning/HIERARCHICAL_CBS_PLAN.md))
- **Passive servers** — a server runs on the scheduling context its client
  donates during IPC; `donationChainAcyclic` rules out circular donation
- **Constant-time scheduling** — one ready queue per domain and priority with a
  bitmap, as in seL4: picking, queuing and removing a thread take a fixed number
  of steps, and the pick is proven to be the highest-priority one
  (`chooseThreadEffectiveOnCore_selects_highest`)
- **Bounded latency** — a parametric worst-case response-time bound,
  `wcrtBound D L_max N B P = D × L_max + N × (B + P)`
  (`bounded_scheduling_latency_exists`, with a per-core form), proven over the
  modules in `SeLe4n/Kernel/Scheduler/Liveness/`

### Kernel objects and memory

- **Objects carved from untyped memory** — retype carves an object from an
  untyped capability's region, and an untyped reset is seL4's (it clears the
  region preemptibly before a childless capability's next retype). Threads,
  endpoints, notifications, replies, scheduling contexts and CNodes are built
  inside their untyped's own range (`carvesIntoRange`), so their carve takes
  no kernel heap; moving the remaining kinds there and retiring the kernel
  heap check (`CarveRequest.heapAdmitted`) is the rest of the active WS-UC
  workstream
- **A kernel entry allocates nothing** — the compiled syscall, fault and
  interrupt entries make no heap allocation; a retype's carve allocates at
  most the new object's own cells, and none for a kind built in its
  untyped's range. The QEMU heap gate
  (`scripts/test_qemu_heap_allocations_per_syscall.sh`) reads every entry on
  the booted image and fails on any other count
- **Data structures** — the object store is an array indexed by object id
  (`ObjectStore`), so a lookup or a write touches one cell; each address
  space's mappings live in its translation tables, which the kernel walks
  and writes in place; a CNode is a flat array of `2^radix` slots, as in
  seL4; run queues, endpoint and notification queues and reply waiters are
  rings linked through the TCBs, each with a ghost abstract queue the links
  are proven to agree with. An endpoint is one wait ring and seL4's state
  bit (senders or receivers wait), and waiters are held by priority as in
  seL4-MCS (`WaitRing.insertByPriority`)
- **Checks before writes** — a kernel operation decides every refusal before
  its first write, so a refused call changes nothing and the compiled kernel
  never holds the old state across a write; the state-hold gate
  (`tests/StateHoldGate.lean`) refuses any such hold
- **Capability derivation tree linked through the slots** — each slot holds
  its parent, first-child and sibling links (seL4's mapping database), proven
  to agree with the tree; delete, revoke (seL4's `cteRevoke` loop) and slot
  transfer walk the links
- **VSpace** — ARMv8 page tables, rights and attributes masked as seL4 masks
  them, and memory-type checks that refuse an uncached alias of RAM; the
  kernel's own mappings are W^X

### Security and verification

- **N-domain information flow** — parameterised flow policies over any
  number of security domains; an enforcement boundary whose length is pinned
  by `enforcementBoundaryExtended_count` (and by
  `enforcementBoundaryPerCore_count` for the per-core boundary); a
  non-interference theorem for every `NonInterferenceStep` constructor (flows
  through the kernel's IPC-buffer stores are not yet covered: see
  [`docs/CLAIM_EVIDENCE_INDEX.md`](docs/CLAIM_EVIDENCE_INDEX.md) §4); and a
  bounded, fail-closed declassification audit trail read through an
  `auditTrail` capability
- **Composed proof layer** — `proofLayerInvariantBundle`
  (`SeLe4n/Kernel/Architecture/Invariant.lean`) conjoins every subsystem's
  invariant bundle (scheduler, capability, IPC and its scheduler coupling,
  lifecycle, VSpace, cross-subsystem, TLB and I-cache
  coherence, TLB shootdown, the declassification audit log, and the
  agreement of every linked structure with its ghost) into one obligation
  carried from boot through every operation
- **Multi-core** — per-core scheduling, cross-core IPC and wake, and TLB
  shootdown in per-initiator lanes; every kernel entry runs under one
  kernel-entry ticket lock, as seL4's SMP kernel runs under its big lock. The
  proofs hold for any core count up to `maxCoreCount` (`numCores_pos`,
  `numCores_le_max`), and both deployments run four cores; the SMP
  completion workstream (WS-SM) is in flight
- **Boot from a checked builder** — boot builds the initial state through
  `Builder` operations on an `IntermediateState`, each carrying the state's
  invariant witnesses, then installs the state it built; the boot checks
  refuse a platform configuration that would break them

## Work in flight

Each item below will change something this README says. Status is in
[`docs/agent_guide/WORKSTREAM_CONTEXT.md`](docs/agent_guide/WORKSTREAM_CONTEXT.md)
and [`docs/REGISTERED_DEBT.md`](docs/REGISTERED_DEBT.md).

- **The hardware layer moves into Lean** — the kernel's system instructions
  become inline primitives of Lean's generated C
  (`SeLe4n/Kernel/Architecture/AArch64Primitives.lean`; TLB maintenance and
  the core index so far), and boot computes its translation tables in Lean
  (`BootTranslation.lean`). The aim is a kernel image with no Rust in it,
  behind architecture, interrupt-controller, timer and board interfaces so
  the kernel can move to other hardware; Rust stays in the user-space
  wrapper crates. The interfaces are described in
  [`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](docs/planning/HYPERVISOR_SUPPORT_PLAN.md) §4
- **Every object in untyped memory** (WS-UC) — the remaining kinds move into
  their untyped's range, object ids become 32-bit words, and the kernel heap
  check retires
  ([`docs/planning/UNTYPED_BACKED_CELLS_PLAN.md`](docs/planning/UNTYPED_BACKED_CELLS_PLAN.md))
- **The rest of seL4's ABI** (WS-SX) — timeout fault delivery, seL4's thread
  states, the error label as seL4's code, the TCB register, configure and
  domain invocations, then the workstream's close
- **Virtualization for Odo** (WS-VZ) — the kernel already stays at EL2
  on a core with the host extensions (since v0.38.18); next come guest
  address spaces under stage-2 translation (the
  descriptor is modelled in `SeLe4n/Kernel/Architecture/Stage2Descriptor/`),
  virtual CPUs, guest exits, virtual interrupts and time, and devices behind
  a kernel-owned Arm SMMUv3
  ([`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](docs/planning/HYPERVISOR_SUPPORT_PLAN.md))
- **The core count read at boot** — the proofs already hold for any count;
  the deployments still fix four
- **Then, in order** — the invariant carried across entries (WS-PK,
  [`INVARIANT_ACROSS_ENTRIES_PLAN.md`](docs/planning/INVARIANT_ACROSS_ENTRIES_PLAN.md)),
  hierarchical constant-bandwidth servers (WS-CB), uncached RAM for devices
  that do not snoop the caches (WS-UR) and a proved time bound on every
  kernel entry (WS-ET,
  [`ENTRY_TIME_BOUND_PLAN.md`](docs/planning/ENTRY_TIME_BOUND_PLAN.md))

## Current state

<!-- The three code-figure rows below are written by
     ./scripts/sync_documentation_metrics.sh from the readme_sync section of
     docs/codebase_map.json, which it generates and git never holds. -->

| Attribute | Value |
|-----------|-------|
| **Version** | `0.38.33` |
| **Lean toolchain** | `v4.37.1` |
| **Production Lean LoC** | 722,275 across 893 files |
| **Test Lean LoC** | 86,173 across 69 test suites |
| **Proved declarations** | 29,097 theorem/lemma declarations (zero sorry/axiom) |
| **Rust crates** | `sele4n-types`, `sele4n-abi`, `sele4n-sys` (user-space wrappers), `sele4n-hal` (the kernel's hardware layer and image), `sele4n-lean-runtime` (the freestanding runtime Lean-compiled code links against), and the host test `sele4n-lean-boundary` |
| **Target hardware** | Raspberry Pi 5 (BCM2712 / ARM Cortex-A76 / ARMv8-A) |
| **Boot lanes** | Every QEMU lane boots the Raspberry Pi 5 image on [rpi5_machine](https://github.com/swva-technologies/rpi5_machine)'s `raspi5b` machine first, then the `virt` image on QEMU's `virt`; `scripts/rpi5_bench.sh` boots CI's image on a real board |
| **Workstreams** | Status of every open workstream: [`docs/agent_guide/WORKSTREAM_CONTEXT.md`](docs/agent_guide/WORKSTREAM_CONTEXT.md); index and debt register: [`docs/REGISTERED_DEBT.md`](docs/REGISTERED_DEBT.md) |
| **Audits** | [`docs/audits/`](docs/audits/README.md) — the active audit's artefacts; earlier audits are archived |
| **Codebase map** | `codebase_map.json`, the machine-readable declaration inventory: never committed; CI publishes it for every push to `main` as the `codebase-map` artifact |

The code figures are counted from the tree by
`./scripts/generate_codebase_map.py` into the map's `readme_sync` key.
`./scripts/sync_documentation_metrics.sh` generates the map locally and
writes the figures into this table, the specification and the GitBook
chapters that quote them (verify-only: `--check`);
`./scripts/report_current_state.py` remains a manual cross-check.

## Quick start

```bash
./scripts/setup_lean_env.sh    # install the Lean toolchain and test dependencies
source ~/.elan/env
lake build                     # build the default targets
lake exe sele4n                # run the trace harness
./scripts/test_smoke.sh        # hygiene + build + trace + negative-state
```

`lake build` builds only what `Main.lean` and the test executables reach;
before committing a `.lean` file, build its module by name
(`lake build <Module.Path>`). The full workflow is in
[`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md), and the rules every contributor
follows are in [`CLAUDE.md`](CLAUDE.md).

## Documentation

| Start here | Then |
|------------|------|
| [`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md) — workflow, validation, PR checklist | [`docs/spec/SELE4N_SPEC.md`](docs/spec/SELE4N_SPEC.md) — specification and milestones |
| [`docs/gitbook/README.md`](docs/gitbook/README.md) — full handbook | [`docs/spec/SEL4_SPEC.md`](docs/spec/SEL4_SPEC.md) — seL4 reference semantics |
| [`docs/CLAIM_EVIDENCE_INDEX.md`](docs/CLAIM_EVIDENCE_INDEX.md) — every public claim, with the check that holds it | [`docs/REGISTERED_DEBT.md`](docs/REGISTERED_DEBT.md) — every deferred item, with an owner |
| [`CONTRIBUTING.md`](CONTRIBUTING.md) — contribution mechanics | [`CHANGELOG.md`](CHANGELOG.md) — index of the per-version entries in [`docs/changelog/`](docs/changelog/) |

The codebase map is the source of truth for project metrics. Git never
holds it: `./scripts/generate_codebase_map.py --pretty` writes it to
`docs/codebase_map.json` locally, and CI's Tier 0 job publishes it for
every push to `main` as the `codebase-map` artifact, which feeds
[seLe4n.org](https://github.com/hatter6822/hatter6822.github.io).

## Validation commands

```bash
./scripts/test_fast.sh      # Tier 0+1: hygiene + build
./scripts/test_smoke.sh     # + Tier 2: trace + negative-state
./scripts/test_full.sh      # + Tier 3: invariant surface anchors + Lean #check
NIGHTLY_ENABLE_EXPERIMENTAL=1 ./scripts/test_nightly.sh  # + Tier 4: nightly determinism

./scripts/test_rust.sh                 # host Rust: build, tests, fmt, clippy
./scripts/test_aarch64_cross_build.sh  # the kernel HAL's real target

./scripts/test_qemu.sh                 # boot the image on raspi5b, then on virt
./scripts/test_qemu.sh --lean-kernel   # the Lean-linked images, on four cores
./scripts/test_qemu_release_console.sh # the silent release image hands its console over

./scripts/rpi5_bench.sh boot           # a real Raspberry Pi 5, from the computer beside it
```

Run at least `test_smoke.sh` before any PR, and `test_full.sh` when changing
theorems, invariants, or Tier 3 anchors. A tier stops at its first failing
check; pass `--continue` to collect every failure in one pass.

After any change under `rust/`, run **both** Rust lanes. They cover disjoint
halves of the same crate: on the host every `#[cfg(target_arch = "aarch64")]`
block is removed before rustc or clippy sees it, so the host lane cannot see
the cfg-gated blocks, `asm!` sites and `.S` sources that make up most of the
HAL. The cross lane builds `sele4n-hal` for `aarch64-unknown-none-softfloat`
in both profiles, verifies the assembly sources really assembled, lints the
cross target, and disassembles the release objects to prove they use no
FP/SIMD register (the kernel traps its own FP/SIMD use from its first
instruction, at EL2 or EL1). It is a build rather than a `cargo check`, because `check` stops
before code generation and never reaches an assembler.

The QEMU lanes build rpi5_machine at the commit pinned in
`scripts/setup_rpi5_machine.sh` on first use. A lane whose prerequisite is
missing reports NOT RUN rather than passing. The full list of QEMU gates is
in [`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md).

The bench drives a real board that network-boots from the computer beside it,
prints on its debug UART and is powered through a smart plug, so a run needs
nobody at the board. `scripts/rpi5_bench_host_setup.sh` prepares that
computer once and `scripts/rpi5_bench_eeprom.sh` the board's bootloader; the
usage is at the top of `scripts/rpi5_bench.sh`. A release build (no HAL
feature `kernel_console`) prints nothing and hands the board's debug port to a
user program; every test image is the debug build, which keeps it.

## Architecture

seLe4n is organized as layered contracts, each with executable transitions and
machine-checked invariant preservation proofs:

```
┌──────────────────────────────────────────────────────────────────────┐
│   Kernel entries  (syscall, fault, interrupt, per-core timer tick)   │
│                 Kernel API  (SeLe4n/Kernel/API.lean)                 │
├──────────────┬─────────────┬────────────┬────────────────────────────┤
│  Scheduler   │  Capability │    IPC     │         Lifecycle          │
│   RunQueue   │  CSpace/CDT │  WaitRing  │          Untyped           │
│ SchedContext │             │  Donation  │           Retype           │
├──────────────┴─────────────┴────────────┴────────────────────────────┤
│         Information Flow  (Policy, Projection, Enforcement)          │
├──────────────────────────────────────────────────────────────────────┤
│ Architecture (VSpace, tables, TLB/cache, decode, AArch64 primitives) │
├──────────────────────────────────────────────────────────────────────┤
│         Concurrency  (locks, memory model, per-core state)           │
├──────────────────────────────────────────────────────────────────────┤
│                     Model  (Object, State, CDT)                      │
├──────────────────────────────────────────────────────────────────────┤
│             Foundations  (Prelude, Machine, MachineConfig)           │
├──────────────────────────────────────────────────────────────────────┤
│ Platform (Contract, Boot, Console, Sim, RPi5, QemuVirt)  ← bindings  │
├──────────────────────────────────────────────────────────────────────┤
│  Hardware layer (rust/sele4n-hal: boot, traps, GIC, MMU, SMP, image) │
└──────────────────────────────────────────────────────────────────────┘
```

## Source layout

```
SeLe4n/
├── Prelude.lean                 Typed identifiers, KernelM monad
├── Machine.lean                 Register file, memory, timer
├── Model/                       Object types, SystemState, object store, slot links, boot builder
├── Kernel/
│   ├── API.lean                 Unified public API + apiInvariantBundle
│   ├── *Entry.lean              Compiled syscall, fault, interrupt and per-core timer entries
│   ├── Scheduler/               Run queues, selection, domains, liveness (WCRT)
│   ├── SchedContext/            Scheduling contexts, seL4-MCS refills, SchedControl
│   ├── Capability/              CSpace operations, derivation tree, authority proofs
│   ├── IPC/                     Priority wait rings, donation, faults, cross-core IPC
│   ├── Lifecycle/               Untyped retype, carve and reset, thread suspend/resume
│   ├── Architecture/            VSpace, page tables, TLB/cache, decode, AArch64 primitives
│   ├── InformationFlow/         N-domain policy, projection, enforcement, NI proofs
│   ├── Concurrency/             Lock model, memory model, per-core runtime
│   └── CrossSubsystem.lean      Cross-subsystem invariant composition
├── Platform/
│   ├── Contract.lean            PlatformBinding typeclass and boundary contracts
│   ├── Boot.lean, Boot/         Boot sequence: root server, initial threads, IRQ nodes
│   ├── FFI.lean                 The Lean side of the HAL boundary
│   ├── Console.lean             Console binding: kept (debug build) or handed over (release)
│   ├── Exerciser.lean, Exerciser/  The allocation exerciser's deployment (QEMU heap gate)
│   ├── Sim/                     Simulation platform (permissive contracts for testing)
│   ├── RPi5/                    Raspberry Pi 5 (BCM2712, GIC-400, MMIO, boot VSpace)
│   └── QemuVirt/                QEMU `virt` binding and boot entry
├── Testing/                     Test harness, state builder, invariant checks, censuses
Main.lean                        Executable entry point
tests/                           Executable test suites + fixtures
rust/                            sele4n-types, sele4n-abi, sele4n-sys, sele4n-hal, sele4n-lean-runtime, sele4n-lean-boundary
```

Each subsystem follows the **Operations/Invariant split**: transitions in
`Operations.lean`, proofs in `Invariant.lean`. The unified `apiInvariantBundle`
aggregates all subsystem invariants into a single proof obligation. The
subsystem map is [`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md) §5; for the full
per-file inventory, see the codebase map.

## Comparison with seL4

| Feature | seL4 | seLe4n |
|---------|------|--------|
| **Syscall ABI** | MCS syscall set, invocation labels, error and fault payloads | The same syscalls, numbering and label-selected invocations, held to seL4 17.0.0 row by row by the conformance table, and seL4's error payload words; the error label as seL4's code and the remaining invocations are WS-SX rows |
| **Scheduling** | MCS scheduling contexts with sporadic-server refills | The same refill engine, with its conservation invariant and the one-budget-per-window bound (`refill_window_bound`) proven; a hierarchical CBS with an EDF root is planned (WS-CB) |
| **Passive servers** | SchedContext donation | Verified donation with the `donationChainAcyclic` invariant |
| **IPC** | One queue per endpoint, linked through the TCBs | The same shape: one wait ring per endpoint with seL4's state bit, linked through the TCBs and held by priority as in seL4-MCS, with O(1) removal from any position and the links proven to agree with a ghost queue |
| **Information flow** | Intransitive non-interference between the partitions of a configured system | N-domain configurable policy, an enforcement boundary pinned by `enforcementBoundaryExtended_count`, a non-interference theorem per step, and a capability-gated audit trail for every authorized declassification |
| **Bounded latency** | No formal WCRT bound | `wcrtBound D L_max N B P = D × L_max + N × (B + P)`, proven over the liveness modules |
| **Object store** | Objects at physical addresses, in their untyped's memory | An array indexed by object id: a lookup or a write is one cell; CNodes are flat slot arrays as in seL4; threads, endpoints, notifications, replies, scheduling contexts and CNodes are built in their untyped's range, and the other kinds follow in WS-UC |
| **Memory mapping** | W^X of user pages left to user space | The same; memory-type checks refuse an uncached alias of RAM |
| **Proofs** | Isabelle/HOL, over C via refinement | Lean 4, co-located with the executable transitions; zero sorry/axiom (count in the [Current state](#current-state) table) |
| **Platform** | C-level HAL | `PlatformBinding` typeclass with typed boundary contracts; a Rust hardware layer, whose instructions are moving into Lean (`AArch64Primitives`) |


## License and third-party attributions

seLe4n itself is licensed under the GNU General Public License v3.0 or later
(GPLv3+); see [`LICENSE`](LICENSE) for the full text. The user-space crates
`sele4n-types`, `sele4n-abi` and `sele4n-sys` are MIT-licensed instead, so that
a program for seLe4n can choose its own license; each crate directory carries
its `LICENSE`. Third-party build
dependencies (`cc`, `find-msvc-tools`, `shlex`, all dual-licensed
`MIT OR Apache-2.0`) are used under the MIT option; their upstream copyright
and permission notices are reproduced verbatim in
[`THIRD_PARTY_LICENSES.md`](THIRD_PARTY_LICENSES.md). No runtime-linked
third-party code is present in the kernel binary — the HAL is `#![no_std]`
and uses only `core::*`.
