# WS-AS — Checks for what the proofs do not reach

> **Workstream**: WS-AS (the trusted base below the Lean definitions, and
> leaks found before review).
> **Status**: planned, registered at `v0.38.25`, docs only. No row has started.
> **Rows**: AS1–AS8, numbered in the order they are implemented. AS7 runs
> beside the minimal trusted Rust plan's primitive steps and AS8 on the
> Raspberry Pi 5 bench, each in parallel with the others; no other row runs in
> parallel.
> **Placement**: a track beside the queue in `docs/REGISTERED_DEBT.md`. AS1
> and AS2 follow WS-PF PF1. AS3–AS5 follow the visible-caller
> non-interference theorems (the second of their two PRs). AS6 follows WS-SX SX84, the test root
> task.
> **Home of the trusted base**: `docs/THREAT_MODEL.md` §4, Boundary F. This
> plan adds checks; the list of what is trusted is stated only there.

## 1. The problem

The proofs are about Lean definitions. What runs on the board passes through
Lean's compiler, a C compiler, the Lean runtime remainder, the HAL's Rust and
assembly, and the hardware. Today's gates read the compiled IR for its shape
(reach, allocation, loops, state holds), not its meaning. The leaks closed at
`v0.38.23` (label gates on GetAddress, the consumed-time read, YieldTo and the
TCB register calls) passed every proof because no theorem covered a caller the
observer can see; `v0.38.30` (register state in the view),
`v0.38.31` (a visible-caller theorem for the calls that act on what they name)
and the information-flow PR after it (every other entry, with a build check)
close that gap in the proofs. This plan adds checks that run on every PR and
would have caught such a leak first.

## 2. Rows

| Row | Check | Catches | Depends on |
|---|---|---|---|
| AS1 | **Compiled kernel against its specification.** Random operation sequences run through the compiled kernel and through the compiled copies of the specifications (`SeLe4n/Testing/SpecCopy.lean`), states compared after every step. A copy is a different program proved equal, so a compiler fault in either shows as a mismatch | Lean compiler faults; a `@[csimp]` form whose compiled code differs from what was proved | PF1's harness |
| AS2 | **Host against target.** The same sequences on a host build with UBSan and ASan, and on the aarch64 image under QEMU, compared step by step; the host build at `-O0` against `-O3` | C compiler faults, undefined behaviour in generated C or the runtime | AS1 |
| AS3 | **Relational non-interference testing.** The compiled kernel runs twice from two states that differ only in a high domain's data; everything a low domain observes (its registers, its memory, the scheduling it sees) is compared | leaks in arms whose proofs do not exist yet, and in the compiled code rather than the model | `v0.38.28` |
| AS4 | **Timing by instruction count.** In AS3's pairs, the instructions each entry takes must not depend on high data; under `-icount shift=0` the count is exact | timing channels the code itself creates | AS3 |
| AS5 | **Flow gates derived from footprints.** Each arm declares the objects it reads and writes; a check derives the flow directions it needs by the `v0.38.23` rule (gate every direction in which a call moves contents or writes state; success, refusal and scheduling bits stay with D81) and fails when the arm's gate differs | an arm added or changed without its gate | AS4 |
| AS6 | **seL4 against seLe4n.** One test root task runs on both kernels on the same emulator, every answer compared (seL4 builds for `qemu-arm-virt` and for the Pi 5's `bcm2712`) | a specification that disagrees with seL4 | WS-SX SX84 |
| AS7 | **HAL primitives.** Kani proofs of each Rust primitive's contract, the contracts the Lean side states as hypotheses (Boundaries D and E); the assembly proofs are a separate later project | a primitive that breaks its stated duty | parallel, beside the minimal trusted Rust plan |
| AS8 | **Hardware facts.** On the Pi 5: cache and TLB stress runs, and a litmus test for each barrier fact the kernel assumes, each tied to its named fact | an assumed hardware fact that is false on the board | parallel, the Pi 5 bench |

## 3. What it does not cover

Verifying Lean's compiler is not in this plan; the later Lean compiler work
owns it. The Lean runtime remainder's checks belong to the minimal trusted Rust
plan (bounded model checking, CBMC once it moves to C). A row's check is a
test, not a proof: it may miss what its inputs do not reach, and each row
states the inputs it draws and the cases it plants to show it fails when it
should.
