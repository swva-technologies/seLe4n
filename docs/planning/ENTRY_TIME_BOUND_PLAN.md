# WS-ET — A proved time bound on every kernel entry

> **Workstream**: WS-ET (entry time). The prefix was checked against the
> identifier-naming gate's family grammar: `et<digit>` matches no identifier
> in the tree.
> **Status**: **PLANNED** — registered at `v0.37.182`, docs only. Nothing in
> this plan has landed.
> **Queue**: after WS-CB and before WS-VZ (the owner's placement on a card,
> 2026-12-24; WS-CK and WS-FZ were merged into WS-PK on 2026-12-26), so the
> queue is WS-SX, WS-PK, WS-CB, WS-UR, WS-ET, WS-VZ; WS-KI closed at `v0.37.217`. The bound is proved once,
> against the final scheduler (WS-CB) and the runtime state that carries its
> invariant (WS-PK), and WS-VZ's new entries are written to meet it.
> **Baseline**: `v0.37.179` (`f88e049`). Every figure below is re-measured by
> ET1 before any other row starts (the owner's rule of 2026-12-06).
> **Axioms and `sorry`**: none.

## 1. The problem

seL4's own caveats say that "a small number of potentially long-running
kernel operations ... are not preemptible (e.g., endpoint deletion, certain
scheduling states, frame and CNode initialisation)", and that its worst-case
execution time values "are defaults only and need to be determined based on
the specific use case" (seL4 `CAVEATS.md`, *Real Time*). No seL4 proof states
how long a kernel entry runs.

seLe4n can state it, because its kernel is a Lean function. Two things are
missing today:

- **The loop census is a census, not a proof.** `SeLe4n/Testing/LoopBounds.lean`
  puts every loop the compiled kernel entries reach under a bound (`Bound`,
  `:25`), and `LoopBoundCensus` compares the rows with the loops found in the
  compiled IR. A row names a constant; no theorem says the loop turns at most
  that many times.
- **The per-lock critical-section cost is a parameter.**
  `admissibleCriticalSection` (`SeLe4n/Kernel/Scheduler/Operations/PerCoreWcrt.lean:261`)
  solves the response budget for a per-lock cost `tCs`, and its docstring says
  "nothing in this tree measures a per-object critical section". The worst-case
  response theorems are therefore conditional on a number nobody has bounded.

## 2. What it gives Odo

- Odo's temporal isolation claim (T7) inherits `refill_window_bound`, which
  does not count time spent inside the kernel. ET makes that time a constant.
- Guest interrupt latency is bounded by the longest stretch between
  preemption points, which ET7 states.
- 2 MiB frame clearing (WS-VZ VZ5.20) and resumable VM destroy (Odo MM6.1)
  rest on the preemption contract of ET4.

## 3. Facts the rows rest on (at the baseline)

- **E1.** The census's groups (`LoopBounds.lean:43-236`): `.turns` rows each
  name a kernel constant (cores, `deleteDescentLimit`, `maxCSpaceDepth`,
  `retypeFanOutLimit`, `asidPoolSize`, `maxInterfaces`,
  `shootdownRoundLockAcquireFuel`, …); `.boot` rows are fixed by the boot;
  `.halted` is the parked core; `.asSeL4` holds four walks seL4 also does
  without a preemption point (`cancelEndpointQueueImpl`,
  `cancelNotificationQueueImpl`, `drainDueOnCore`, `releasePredBefore`); and
  six `.owed` groups, which the loop work is closing (`docs/REGISTERED_DEBT.md`,
  the row "Loops whose length a user program sets"). The priority-inheritance
  walks in the scheduler's group (`propagatePipChain*`,
  `revertPriorityInheritance`, `maxWaiterCode`) close by removal, not by a
  bound: the owner chose on 2026-12-23 to remove priority inheritance in the
  last loop PR, so ET1's refreshed census has no row for them and ET2 owes
  them no theorem.
- **E2.** Which invocations may stop and restart is `invocationPreemptible`
  (`SeLe4n/Kernel/RefusalCarryingInvocation.lean:1284`); the delete loop stops
  after a fixed number of units per call, as seL4's `reduceZombie` does.
- **E3.** `maxLockSetSize` bounds every declared lock footprint, and the
  per-lock cost the 1 ms tick admits is computed from it
  (`PerCoreWcrt.lean:261` and the figures after it).

## 4. Rows (numbered in execution order)

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| ET1 | Refresh: re-run the census on the tree WS-CB leaves; record each entry's loops and their groups; confirm no `.owed` row is left (the loop work's closure) and list the `.asSeL4` rows | — | the plan's facts are restated against that tree; a remaining `.owed` row stops the workstream until its owner closes it | S |
| ET2 | A turn theorem per `.turns` row: the loop, stated over the specification the compiled form is proved equal to, makes at most the named constant's turns (or that constant times another the kernel fixes). Each census row names its theorem, and a gate checks the theorem's statement names that loop (claims state their subject) | ET1 | every `.turns` and `.boot` row cites a proved theorem; removing a theorem or pointing a row at a theorem about another loop fails the gate | M |
| ET3 | The `.asSeL4` walks get preemption points: cancelling the waiters of a deleted endpoint or notification, draining due contexts and the release queue's insertion stop after a fixed number of units and resume, so no walk's length is set by a user program. seL4 leaves these unpreemptible | ET2 | the `.asSeL4` group is empty; each walk has a turn theorem under a kernel constant | M |
| ET4 | One preemption contract for every long operation (delete, revoke, untyped reset and its clearing, which WS-UC UC8 makes preemptible, the walks of ET3): a call does at most a fixed number of units, records its progress in the object it works on, and a repeated call continues; repeated calls end, and their result equals the operation's specification run whole | ET3 | `preemptible_terminates` and `preemptible_refines` for each operation `invocationPreemptible` marks; the marked set is derived, not listed | M |
| ET5 | The per-entry bound: for every compiled kernel entry (syscall, fault and interrupt), the turns of all loops it runs in one call are at most a constant of a table the kernel defines, composed from ET2–ET4 | ET4 | `entryTurns_le` for every entry; a new entry without a bound fails the gate that already enumerates the entries | M |
| ET6 | The figure, in AArch64 instructions so ET8 compares like with like: a gate takes each entry's loops and call graph from the compiled IR (`SeLe4n/Testing/LoopAnalysis.lean`) and each function's longest path in instructions from the cross-built kernel's disassembly, and bounds the entry by ET5's turns times its loop bodies' paths. Every runtime primitive and HAL routine the entry reaches, which the IR graph does not contain, is charged a worst-case instruction cost from its own disassembly; one with a loop of its own needs a bound from this plan, and one the gate cannot classify fails the gate. The figures are pinned shrink-only | ET5 | each entry has a figure in instructions; a planted extra turn in a loop's body raises it and fails the pin; an unclassified primitive fails the gate | M |
| ET7 | Interrupt latency: the longest stretch with interrupts masked is the largest per-call work of any entry, and the per-lock critical section of `admissibleCriticalSection` is bounded by ET6's figure for the operations that hold a lock | ET6 | `maskedStretch_le` stated over the kernel constants, in instructions; the WCRT theorems, whose operands are elapsed time, take `tCs` as ET6's figure times one platform parameter, the worst-case time per instruction, so the free `tCs` becomes a figure the code fixes and one hardware constant. That constant stays a hypothesis until Odo's benchmark profile (VM19.1) measures it on the board, as §5 says | M |
| ET8 | The QEMU check: an exerciser drives each entry at its worst case (every capacity threshold crossed, the owner's rule for audits) and reads instruction counts under deterministic counting on `raspi5b`; each reading, in instructions as ET6's figure is, is at or below its entry's figure | ET6 | the exerciser fails on any reading above its figure; the heap gate reads 0 | M |
| ET9 | The rule for new code: `CLAUDE.md` gains one line, "every kernel entry has a proved turn bound", once the code meets it; WS-VZ's rows meet it from their first dispatch | ET8 | the line is in `CLAUDE.md`; WS-VZ's plan cites it in its dispatch rows | S |
| ET10 | Documentation and closure: specification, claim index (a new claim: a bound per entry), workstream context, debt register; the plan moves to `docs/dev_history/planning/` | ET9 | the documentation rules' list is satisfied | S |

## 5. What it does not do

- It does not turn instructions into cycles. Cycles per instruction are a
  property of the Cortex-A76 and its caches, measured on the board by Odo's
  benchmark profile (VM19.1); ET gives the count that measurement multiplies.
- It does not bound user-level time. Odo's cores bound their own steps (Odo T4).
