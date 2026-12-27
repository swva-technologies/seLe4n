# WS-KI — the kernel image holds only kernel code

**Status:** CLOSED at `v0.37.217` (registered at `v0.37.70`, D70 of
[`SEL4_ABI_FIDELITY_PLAN.md`](../../planning/SEL4_ABI_FIDELITY_PLAN.md);
opened 2026-12-25 beside the wait-queue replacement, by the owner's choice).
Every row landed; no row stays open and none moved elsewhere.

**Closing measurement.**  Both images were built by
`scripts/test_lean_aarch64_archive.sh`, the "before" one from a worktree at
main `7658450c` (`v0.37.190`, the measurement this plan opened on), the "after"
one from the closing tree; the sizes are `llvm-size -A` and the archive
script's own counts.  The QEMU `virt` image has the same section sizes as the
Raspberry Pi 5 image at the close.  The difference is the whole tree between
the two commits, so it also holds the other workstreams that landed meanwhile
(the wait queues, the zero-target pins); WS-KI's own share is not separated.

| Measured on the Raspberry Pi 5 Lean image | Before (main `7658450c`, `v0.37.190`) | After (`v0.37.217`, on main `v0.37.216`) |
|---|---:|---:|
| `kernel8.img` (loaded extent) | 7,030,080 B (6.70 MiB) | 4,060,136 B (3.87 MiB) |
| `.text` | 6,643,712 | 3,985,408 |
| `.rodata` | 360,448 | 49,152 |
| `.data` | 17,728 | 17,384 |
| `.bss` | 233,120 | 88,144 |
| instructions in the image | 1,661,043 | 996,344 |
| symbols defined (the Lean kernel's) | 46,862 (12,512) | 5,511 (3,302) |
| archive: modules, compiled IR declarations | 554, 41,682 | 537, 30,247 |
| IR declarations reached from the roots | 3,707 | 3,430 |
| pins: `unreached`, `classTwoOnly`, survivors per board | 2,289, 1,161, 980 | 0, 0, none (the survivor pin retired) |

Every row's acceptance holds on the closing tree: the survivor check finds no
constant outside the roots' call graph on either board (KI1); both
compiled-reach lists are empty, so no derived instance, `_auto` constant or
tactic declaration is on them (KI2, KI3, KI4); the post-boot reach holds no
boot builder and the witness that routes a post-boot root through one fails
(KI5).  Nothing was moved elsewhere.  How KI4 met "kernel code only a suite
calls is driven through the compiled arm instead" is the owner's choice of
2026-12-26: the suites run generated copies of the specifications
(`test_copy_all`), so the specifications stay out of the image while tests
still evaluate them.  Not part of this plan, and left open: the reached kernel
code itself (about 4 MB of text, each routed syscall arm 100–156 KB) is a code
size question for a later workstream.

## Why

SX40 measured the whole kernel image, not only the code its roots reach.
`libsele4n.a` compiles every module the `SeLe4n` library imports, proofs,
invariants and test helpers among them. Three pins record what it found, and
each may only shrink:

- `scripts/compiled_reach_pins.json` `unreached`: compiled IR declarations that
  no root reaches;
- `scripts/compiled_reach_pins.json` `classTwoOnly`: kernel code that only
  `Main`, the suites or the probes reach, each entry with its reason;
- `scripts/kernel_image_survivors.json`: declarations outside the roots' call
  graph that survive as symbols of the two linked images.

WS-KI empties them. Every row shrinks them, and none may grow them.

## Measured before KI1 (main `7658450c`, Lean 4.37.1, 2026-12-25)

| Pin | Entries | What they are |
|---|---|---|
| `unreached` | 2,289 | 659 constructor eliminators (`T.c.elim`, `T.ctorElim`); 308 `Repr`; 295 `_auto` autoParam syntax; 184 `DecidableEq`; 134 `Inhabited`; 117 tactic and macro declarations; 52 `ofNat`; 540 other definitions |
| `classTwoOnly` | 1,161 | 859 kernel functions a suite, the harness or a probe calls; 135 the frozen stack; 116 replaced specifications; 51 library functions specialised for those callers |
| survivors | 980 per board | 295 `_auto`; 123 `Repr`; 107 `Inhabited`; 44 tactic declarations; 411 constants whose value the compiler had already inlined |

Only 321 of the `unreached` entries are in proof or invariant modules; 1,967
are in code modules. Moving proofs behind an import boundary, the first row of
the original plan, would have removed little, so the rows were reordered by
what removes the most.

Every survivor was there for one reason: the boot called Lean's module
initializers, and they assign every top-level constant of every module and
reference each one, so the `--gc-sections` link kept them all. A test link of
the archive without the initializer among its roots kept 5.53 MB of Lean text
instead of 6.50 MB.

## Rows (numbered in execution order)

| Row | Content | Acceptance |
|---|---|---|
| KI1 | **LANDED at `v0.37.191`.** The image initializes only the constants its code reads. The archive builder reads each generated initializer into its imports and its per-constant groups, appends one function per constant running its group verbatim, finds the constants whose global the gc link from the kernel's roots keeps (a fixpoint, since a live constant's own initialization reads others), and writes one initializer per image that runs exactly those in Lean's order. The HAL calls it in place of `initialize_seLe4n_SeLe4n`; no module initializer is reachable, and the compiled-reach gate refuses a HAL call into one. Objects compile with `-mno-global-merge`, so each global has a section of its own. | The survivor pin is empty on both boards. |
| KI2 | **Part 1 LANDED at `v0.37.191`**: every `Repr` and `ToString` of a kernel type, and the 168 comparison and default instances no kernel code or proof names, are in `SeLe4n.Testing.ObjectRepr` and `SeLe4n.Testing.ObjectComparison` (pins: `unreached` 2,289 → 1,676, `classTwoOnly` 1,161 → 1,081). **Part 2 LANDED at `v0.37.196`**: the 29 instances only proofs name compare through `decEqVia` (an injective map into a type with equality, which `decide` reduces as before) or state their default, and are `noncomputable`; the suites take computable copies from `SeLe4n.Testing.ObjectComparison` (`unreached` 1,676 → 1,625, `classTwoOnly` 1,081 → 1,078). The six left are named by compiled specifications or the frozen stack's suites, and KI4 decides them with their users. No derived `Repr`, `ToString`, `BEq`, `Hashable`, `DecidableEq` or `Inhabited` instance on a kernel type that kernel code does not use. The harness's and the suites' instances move into testing modules; where kernel code compares values it uses a field-comparing instance. | No such instance of a kernel type is in `unreached`; the pin shrinks by those entries. |
| KI3 | **LANDED at `v0.37.196`, by reclassification.** Lean marks every autoParam binder's tactic script, tactic syntax and macro rule `meta` (`isMarkedMeta`), and only the elaborator runs that code. The compiled-reach gate reads the marking into a class of its own, exempt from the pins: compile-time code a kernel-image root reaches fails the gate, and the image check refuses any that survives the link. Code Lean does not mark stays unreached. This replaced the rewrite first planned here (about 1,500 call sites given explicit proofs, the tactics moved with their proofs out of the kernel's imports), which would have changed no byte of the image: the 411 entries left the pin, none left the code. The six autoParam frame lemmas the theorem-liveness pins held name model functions or state fields, so by the census's rule they are guarantees, listed in `KernelGuaranteeCensus`. | No `_auto` constant and no syntax, macro or tactic declaration is in `unreached`. |
| KI4 | The rest of `unreached` and `classTwoOnly`. A definition no proof, specification or compiled root names is deleted ([`CLAUDE.md`](../../../CLAUDE.md)'s retired-code rule); one a proof or specification names is made `noncomputable`; kernel code only a suite calls is driven through the compiled arm instead, or moved into a testing module. The constructor eliminators were decided at `v0.37.196`, from the measurement: all 659 such pins are `T.ctorElim` and `T.ctor.elim`, which Lean generates and compiles for every inductive type with no option to turn it off and marks `isAuxRecursor`; the gate exempts them by that marking, and the image check refuses any that survives (leaving `unreached` at 548). **Step 1 LANDED at `v0.37.197`**: 301 specifications only proofs name are `noncomputable` (`unreached` 548 → 240); the boxed adapters Lean generates for `@[extern]` declarations are a gate class read from the attribute (240 → 192); and the duplicate frozen stack is deleted (Adam's card, bringing WS-FZ FZ2's retirement forward), with five specifications whose only compiled callers were frozen made `noncomputable` (`unreached` 182, `classTwoOnly` 1,087 → 897). **Step 2 LANDED at `v0.37.198`**: the Robin Hood library is deleted (182 → 177); about 150 more specifications only proofs name are `noncomputable`, constants the compiler folds are `@[inline]`, and the theorem inventories stop compiling references to the theorems they list (177 → 65); the enumeration decoders Lean's `DecidableEq` derivation compiles are a gate class read from the theorem it adds beside them (65 → 46). **Step 3 LANDED at `v0.37.202`**: the gate runs once per test executable, in that executable's own environment (`--exe-named`), and reads what its code names before optimisation; a declaration otherwise reached by nothing that a suite names this way is kernel code reached only from class (2), held by a witness (29 entries move to the suite-only list); the other 17 were specifications only proofs name and are `noncomputable` (`unreached` 46 → 0, `classTwoOnly` 912 after the wait-queue work). Measured then: every one of the 912 is called by a suite, the harness or a probe (66 executables; 396 entries by one alone), so none can be made `noncomputable` without changing its callers. **Step 4 LANDED at `v0.37.208`** (Adam's card: generated test copies, one PR): `SeLe4n.Testing.SpecCopies` imports every kernel module and runs `test_copy_all` (`SeLe4n.Testing.SpecCopy`), which, for each `SeLe4n` definition with no compiled form (no compiled `@[csimp]` or `@[implemented_by]` target, and `noncomputable` itself), adds an `unsafe` copy built from its unfolding equation, a safe `TestCopy` constant `implemented_by` that copy, and an `rfl` `@[csimp]` equation from the specification to it. The suites, the harness and the probes import it; no kernel module does, so the kernel image is unchanged and the specification is still what runs in tests. Copies are derived from the environment, so there is no list to keep; a definition whose body reads a ghost value cannot be copied and is left out. With the copies in place, about 1,300 specifications and helpers only proofs and tests need are `noncomputable` (`classTwoOnly` 912 → 158; kernel reach unchanged). Measured then: most of the 158 are the lock sets and brackets the compiled entries build and then discard (the brackets are ghost), and the derived equality of kernel types; step 5 takes the brackets out of the compiled entries' code and replaces those instances. **Step 5 LANDED at `v0.37.217`**: a bracket's declared lock set is a ghost function, so the entries no longer build one; the lock sets only proofs and the census name are `noncomputable`; the derived equality of kernel types is written out as `noncomputable` instances (or `deriving noncomputable instance`), and where kernel code compares values the comparison reads the fields' words inline; each remaining definition is `@[inline]` where the compiler already inlined it into a kernel caller, or `noncomputable` with the specification-only callers that reach it. The platform binding's runtime contract, which nothing read and which carried the board's register-context and memory-access decisions into the image, is removed. `classTwoOnly` 158 → 0, kernel reach unchanged. | Both lists of `compiled_reach_pins.json` are empty. |
| KI5 | **LANDED at `v0.37.217`.** Measured: the 11 post-boot roots reach 2,578 IR declarations and no boot builder, so the rule landed with nothing to remove; counting the boot entries as post-boot fails it on 106 builders, and a planted witness (a post-boot root routed through a builder of a witness boot-state type) is refused while the same builder under a boot entry is not. The type test closes over type definitions and the constructor types of inductives, so a structure carrying an `IntermediateState` field counts. No operation that builds boot state is reachable after boot (from WS-FZ FZ3, Adam 2026-12-26). The compiled-reach gate computes reach a second time from the post-boot roots alone, every kernel-image `@[export]` other than the `lean_kernel_main*` boot entries (so the secondary-core start, the syscall, fault and interrupt entries, the timer tick, the reschedule and the cross-core call), and fails on any boot builder it reaches. A boot builder is derived from its type, not listed: a compiled declaration whose type mentions `IntermediateState` or `PlatformConfig`, the two types only boot builds and reads. The rule fails closed: a declaration the gate cannot type is a failure. Measure first: the declarations of those types the post-boot roots reach today, each removed from the post-boot path or shown not to build boot state before the rule lands. | The gate's post-boot reach contains no boot builder; a test that routes a post-boot entry through a boot builder fails it. |

Each row is measured and refreshed immediately before its work starts.

## Standing constraints

- The duplicate frozen stack was deleted in KI4 step 1 (Adam's card), and WS-FZ
  is retired: its FZ3 rule is KI5 here.
- A definition named by a proof or another specification is live: it is made
  `noncomputable` where no compiled root reaches its code, not deleted.
- A theorem stating a kernel guarantee is not dead code, whatever names it
  (D76).
