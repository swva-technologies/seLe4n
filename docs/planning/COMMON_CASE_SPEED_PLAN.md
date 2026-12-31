# WS-PF — The common case at seL4's speed

> **Workstream**: WS-PF (per-operation cost of the compiled kernel).
> **Status**: active. Registered at `v0.38.25`; PF1 landed at `v0.38.27`.
> **Rows**: PF1–PF9, numbered in the order they are implemented. PF9 runs
> beside the others on the Raspberry Pi 5 bench; no other row runs in parallel.
> **Placement**: a track beside the queue in `docs/REGISTERED_DEBT.md`, with
> four fixed points: PF1 landed at `v0.38.27` (moved to the front, the owner's foundations-first order of 2026-12-31) and PF2 follows it;
> PF4 lands after the core-count window; PF5 and PF6 land after the file layout
> move; **PF7 lands before WS-CB opens** (the owner's card, 2026-12-31).
> **Baseline**: measured on `main` at `v0.38.22` (`d6c74a3`) and again at
> `v0.38.23` (`023b4c0c`). Each row measures again at its start and moves its
> target to what the measurement supports.

## 1. The problem

Every common operation costs the compiled kernel 16 to 80 times what it costs
seL4, measured the same way on the same emulator:

| Operation | seLe4n, kernel only | seL4 MCS, user to user | Ratio |
|---|---|---|---|
| Call, server waiting, short message | 15,040 | 208 (fast path) | 72x |
| ReplyRecv | 20,990 | 264 (fast path) | 80x |
| Send to a waiting receiver | 12,606 | 777 | 16x |
| Signal, nobody waiting | 8,923 | 448 | 20x |
| Signal to a waiting thread | 11,171 | 696 | 16x |
| Yield | 9,849 | about 480 | 20x |
| Map a page | about 11,900 | 631 | 19x |
| Call refused at decode | 7,300 to 8,600 | not measured | |
| Long message, about 120 words | 445,163 | 933 (10 words) | about 480x |

Figures are instructions retired under QEMU with `-icount shift=0`, where the
cycle counter equals instructions. seLe4n's are the QEMU allocation exerciser's
round trips (`rust/sele4n-hal/src/smp_exercisers.rs`), counted inside
`dispatch_svc` (`rust/sele4n-hal/src/svc_dispatch.rs:381`), so they leave out
the exception entry and exit that seL4's sel4bench figures include. seL4 is
MCS with its fast path, release build, `qemu-arm-virt`. The mean over all
11,539 exerciser round trips is 42,309 and the median 15,208: retypes that
clear pages dominate the mean.

The cost is a fixed floor, not a hotspot. A signal runs 111 functions and 265
calls. Its 8,923 instructions, attributed by function from a per-instruction
profile:

| Cause | About | What seL4 does instead |
|---|---|---|
| Entry and exit stages with nothing to do: shootdown rounds, stalls, residency, the separation check, the FP owner, the entry report, heap readings, the translation base and ASID reloaded, the context restored | 2,700 | tests one scheduler word; reloads the translation only on a switch |
| Rust entry glue: the trap frame copied (`memmove`), entry counters compared (`memcmp`), staged copies | 1,050 | saves the registers once, into the thread's context |
| Selection computed three times, the capability walked four times | 1,850 | decodes once, walks once |
| 64-bit reads built from eight byte loads (`WordVec.readAt`, about 30 each) | 1,000 | one load |
| Object lookups (`objectEntry?`, 33 calls), rebuilt objects, reference counts | 1,200 | a pointer and a field load |
| The signal itself | 1,100 | about 150 |

A long message spends 68% of its time in `IpcBufferRead.syncedWordLoop`
(`SeLe4n/Kernel/Architecture/IpcBufferRead.lean:296`), one word per turn.

**What the measurement rules out.** Whole-program optimisation of the Lean
archive (ThinLTO, `ld.lld -r --lto-O3`) takes 4% off the median operation
(signal 8,923 to 8,494). Compiling it without `-mstrict-align` takes 6% (signal
8,313; a call refused at decode 27%), because the compiler then folds eight
byte loads into one. Neither touches the work itself, so the rows remove work,
and a compiler change enters only where it was measured (PF2).

## 2. Rules every row keeps

- The specification does not change. A row adds a compiled form and joins it
  to the specification by an unconditional proved `@[csimp]` equality.
- A row allocates nothing on a kernel entry, adds no pin row and grows no
  shrink-only pin.
- A row states its before and after figures per operation in its PR, read
  from PF1's gate.
- A fast path is proved equal to the general path where its conditions hold,
  and each condition has a QEMU case where it fails and the general path runs.

## 3. Rows

| Row | Change | Basis | Target |
|---|---|---|---|
| PF1 | **Landed `v0.38.27`.** Per-operation instruction counts in CI. The allocation exerciser prints each round trip's count, read on either side of `dispatch_svc`; on `raspi5b` under `-icount shift=0` a QEMU plugin (`scripts/qemu_plugin_vcpu_instructions.c`) gives each PE its own count, since the cycle counter there counts every PE. `tests/fixtures/operation_cost_budget.json` holds one ceiling per operation and the median, `scripts/check_operation_cost.py` fails a reading above its ceiling, a gain it has not locked in, and a ceiling raised without a reason; seL4's sel4bench figures for the same emulator print beside them. Once the test root task runs (WS-SX SX84), the counts include exception entry and exit. Tests and scripts only | no per-operation figure in CI | every PR shows its effect per operation |
| PF2 | A word read is one load. The Lean archive is compiled without `-mstrict-align`, except the modules reached before the MMU is on (from `lean_boot_table_word`), which keep it; a check derives that set from the reach graph and holds the flags to it. `WordVec` reads and writes take a word index and are inlined. No extern: the kernel's externs are all `BaseIO` by gate, and the compiler already makes one load of Lean's own byte reads once alignment is not forced (checked on the toolchain's clang) | about 30 instructions a read, 29 reads a signal; the flag alone measured 6% | every operation at least 10% lower |
| PF3 | Long messages in one pass per side: the entry capture reads the words the message declares with one bounded copy, and the rendezvous writes them as one physical-write ledger range, so the kernel still reads memory only at entry. The ledger's owner agrees the record | 68% of a 120-word message | a 120-word message costs a short one plus under 400 |
| PF4 | Entry and exit at seL4's shape. The entry stub saves the registers once, straight into the running thread's register words (a per-core pointer set at each switch), so entry neither copies the frame nor folds it into the TCB, and the model's TCB still holds them as it does today; those words are held exclusively, checked as the state cell is; one per-core pending-work word, set by whatever creates work (shootdown, stall, residency, FP owner, reschedule), so an idle exit tests one word; the translation base and ASID are reloaded only when the next thread's address space differs; entry counters, heap readings and the entry report exist only in exerciser builds, held by an image symbol check. Agreed with the core-count window's per-core block and the one-entry step of the minimal trusted Rust plan, which edit the same code | about 3,750 a signal | under 300 when idle |
| PF5 | Objects in place. Lookups are inline and borrowed, so a read changes no reference count; one bounds check; an update runs in place under one exclusivity check per level and rebuilds no option or record; no `memmove` or `memcmp` on the path. A check over the generated C refuses reference-count operations in the converted functions | about 1,200 a signal | under 250 |
| PF6 | Decode once. One decode returns the operation, slot, rights, object and badge as words; capture, routing and the refusal record take those words; each capability is walked once, on PF5's lookups | about 1,850 a signal | under 300 |
| PF7 | The proved IPC fast path for Call and ReplyRecv under seL4's conditions (short message, no capability, partner waiting, same core, no fault), written on PF2–PF6's words and lookups: dispatch takes it when they hold, and a theorem says it equals the general path there | Call 15,040, ReplyRecv 20,990 | under 400 inside the kernel; with entry and exit, within twice seL4 by v1.0.0 |
| PF8 | Fast paths for Signal, Wait and fault delivery (Odo's guest exits are faults) | Signal 8,923, fault reply about 23,600 | set from PF2–PF6's results |
| PF9 | Cycles on the Pi 5 for both kernels, with caches, beside the instruction figures; a per-board `-mcpu=cortex-a76` (atomics in one instruction) is measured there and kept only if cycles fall | none | the gap in cycles |

**Why this order.** PF2 comes first because every later row reads words
through it, and it is one module and one flag. PF4 comes before the fast path
because a fast path pays entry and exit too, as seL4's does. PF5 comes before
PF6 because the decode reads capabilities and objects through PF5's lookups,
and PF7 is written on all of them, so its equality proof covers a short
general path. PF3 stays early because it is the largest single gain and stays
inside one module. Page clearing, which dominates the mean, is WS-UC's and
WS-PK's.

**Designs considered and not taken.** Flat word tables per object kind (a
struct of arrays) would make a field one load with no object pointer, but they
change the state's type and restate every theorem over objects, while a
borrowed record read already costs a pointer and a field load; PF5 measures
record access at its end, and a row opens only if it stays above a tenth of an
operation. An aligned-load extern would match PF2's flag, at the price of a
trusted C body and a hole in the `BaseIO` extern gate. ThinLTO is measured
above.

The targets rest on seL4's general path, 450 to 1,000 instructions per call:
after PF6 the general floor is under 1,500, and under 1,000 is the aim by
v1.0.0. PF2 is measured in part (its flag); PF3–PF8 are not prototyped.

## 4. What it does not cover

The worst-case time of an entry is WS-ET's (it reuses PF1's harness for its
QEMU check). The first boot on the board is WS-BP's. The budgets PF1 pins are
ceilings that fall, not counts meant to reach zero.
