#!/usr/bin/env bash
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
#
# WS-BP BP8.4: the one way the Tier-4 exerciser gates boot the test image and
# read its console.  Sourced after `test_lib.sh` and `qemu_boot_lib.sh`; never
# executed.
#
# Every exerciser gate boots the same kernel with the in-image drivers
# (`smp_exercisers`, `rust/sele4n-hal/src/smp_exercisers.rs`) on four PEs at
# EL2, the Raspberry Pi 5 firmware's entry level, HAL-only or, with
# `--lean-kernel`, Lean-linked, and holds the log to the banners its driver
# prints.  WS-RB RB3: it boots the Raspberry Pi 5 image on rpi5_machine's
# `raspi5b` first, then the `virt` image as the second lane, and holds both
# logs to the same banners and the same pins: the kernel and the deployment
# are the same on both boards (`SeLe4n/Platform/Exerciser/Deployment.lean`),
# so a count that differs between them is a finding, not a second pin.  The four drivers run in one boot, so a gate that reads one
# driver's banners still boots all four; `scripts/test_qemu_smp_exercisers.sh`
# reads all of them from one boot, which is what the Lean archive lane runs.
#
# Until WS-BP BP8.4 every one of these gates SKIPped on every run: each asked
# for a kernel ELF no target built and looked for its driver's banner in that
# image with `strings`.  The drivers exist now, in a test image no board boots.
#
# A banner is a line (WS-BP BP8.2's rule): a driver's lines are matched whole,
# and a console tag anywhere but at a line's start is a torn line and a
# failure.  What each driver's lines must say is a relation, not a token: the
# acknowledged generations must reach the round's, every core's stress lines
# must be exactly the iterations 0..31 once each, and the stress rounds must
# carry 32 distinct generations — one per round, which is what the round lock
# serialising them means.

EXERCISER_SUMMARY="[smp-test] exercisers: "
EXERCISER_DRIVERS=(sgi-round-trip kprintln-stress tlb-shootdown tlb-shootdown-stress per-core-stats heap-allocations-per-syscall ledger-high-water remote-stall state-exclusive)

# exerciser_parse_args "$@": `--lean-kernel` selects the Lean-linked image
# (LEAN_KERNEL=1); any other argument is an error.
exerciser_parse_args() {
    LEAN_KERNEL=0
    local arg
    for arg in "$@"; do
        case "${arg}" in
            --lean-kernel) LEAN_KERNEL=1 ;;
            *) echo "${0##*/}: unknown argument: ${arg}" >&2; exit 2 ;;
        esac
    done
}

# exerciser_boot LABEL: build the exerciser image for the selected board
# (`qemu_select_board`; Lean-linked when LEAN_KERNEL is 1), boot it on four PEs
# until its summary line, and name the log in EXERCISER_LOG.  The caller has
# required the board's tools (`qemu_gate_boards`).
#
# Both images run under `-icount shift=0,sleep=off`, the HAL-only one included,
# because the drivers' verdicts are **bounded waits** — a round's acknowledgment
# wait (`ROUND_WAIT_TIMEOUT_TICKS`, 540000 ticks, the seam's own budget), the
# round lock's acquisition fuel and every command's two-second timeout — and
# under multi-threaded TCG the guest's counter is the host's wall clock.  A vCPU
# thread the host preempts for longer than a round's 8.6 ms budget then misses
# the round, which halts the system as the seam does on hardware: measured, the
# HAL-only stress passed on an idle 4-CPU host and failed with exactly that
# signature — a round timed out with one core's acknowledgment lagging and the
# other initiators out of lock fuel — with two CPU hogs beside it.  That is a
# verdict about the host's scheduler, not the protocol.  Under `-icount` the
# clock counts guest instructions, so every wait is decided by what the guest
# does.  (The Lean-linked image needed it first for the reason
# `scripts/test_qemu.sh` states: one emulated Lean tick outlasts the 1 ms
# period.)
exerciser_boot() {
    local label="$1" deadline extra=(-icount "shift=0,sleep=off")
    # WS-PF PF1: on the Raspberry Pi 5's emulator, which this repository builds
    # with its plugin interface, the Lean-linked image's cost readings come
    # from `scripts/qemu_plugin_vcpu_instructions.c`, one count per PE (the
    # cycle counter under `-icount` counts every PE).  A plugin that cannot be
    # built leaves EXERCISER_PER_PE_COUNTS at 0, and the cost check refuses
    # the board.
    EXERCISER_PER_PE_COUNTS=0
    if [[ "${LEAN_KERNEL}" -eq 1 && "${QEMU_BOARD}" == rpi5 ]]; then
        local header plugin
        header="$(dirname "${QEMU_BIN}")/qemu-plugin.h"
        qemu_temp_file plugin qemu_vcpu_instructions
        # shellcheck disable=SC2046  # pkg-config's flags are words
        if [[ -f "${header}" ]] && cc -O2 -shared -fPIC -Wall -Wextra -Werror \
                $(pkg-config --cflags glib-2.0) -I "$(dirname "${header}")" \
                -o "${plugin}" "${REPO_ROOT}/scripts/qemu_plugin_vcpu_instructions.c"; then
            extra+=(-plugin "${plugin}")
            EXERCISER_PER_PE_COUNTS=1
        else
            log_section "TRACE" "the per-PE instruction plugin could not be built against ${header}"
        fi
    fi
    qemu_build_image "${LEAN_KERNEL}" 1
    qemu_cut_image
    qemu_temp_file EXERCISER_LOG qemu_exercisers
    deadline="${QEMU_TIMEOUT:-300}"
    log_section "TRACE" "RUN: ${label} — -machine ${QEMU_BOARD_MACHINE} -smp 4 (deadline: ${deadline}s)"
    # The summary is the third `[smp-test] exercisers: ` line — the
    # announcement, the window, the tally.  A run that never prints it runs to
    # the deadline and fails the check below.
    qemu_run "${label}" "${EXERCISER_LOG}" "${QEMU_BOARD_MACHINE}" 4 "${deadline}" \
        "${EXERCISER_SUMMARY}" 3 "${extra[@]}"
}

# exerciser_check LABEL DRIVER...: hold EXERCISER_LOG to the named drivers'
# banners — each of `sgi-round-trip`, `kprintln-stress`, `tlb-shootdown`,
# `tlb-shootdown-stress`, `per-core-stats` (WS-BP BP8.5; the Lean-linked image
# only, since the reader and the verdict are the kernel's),
# `heap-allocations-per-syscall` (WS-CV CV0.1; Lean-linked only, it measures a
# syscall through the Lean kernel), `remote-stall` (the remote-core stall's
# protocol between the boot core and each secondary), `state-exclusive` (the
# kernel state's cell is the state's only holder at every kernel entry, on
# every core; Lean-linked only), or `all` for every
# driver the image runs and the summary tally.  Records a failure per finding;
# returns 1 on any.
exerciser_check() {
    local label="$1" verdict kinds="" kinds_status=0
    shift
    # WS-UC UC1: the object kinds an untyped retype can name, derived from the
    # retype's own decode (`scripts/retype_object_kinds.lean`, run by Lean) and
    # not listed here: the allocation gate holds each to a carve scenario and
    # to a delete of the carved capability.  A derivation that fails, or
    # answers nothing, fails the gate; it is never read as no kinds.
    if [[ "${LEAN_KERNEL}" -eq 1 ]]; then
        ensure_lake_available || kinds_status=$?
        if [[ "${kinds_status}" -eq 0 ]]; then
            kinds=$(cd "${REPO_ROOT}" && lake env lean --run scripts/retype_object_kinds.lean 2>&1) \
                || kinds_status=$?
        fi
    fi
    verdict=$(RETYPE_OBJECT_KINDS="${kinds}" RETYPE_OBJECT_KINDS_STATUS="${kinds_status}" \
        EXERCISER_REPO_ROOT="${REPO_ROOT}" python3 - "${EXERCISER_LOG}" "${LEAN_KERNEL}" "$@" <<'PY'
import os
import re
import subprocess
import sys

log_path, lean, drivers = sys.argv[1], sys.argv[2] == "1", sys.argv[3:]
with open(log_path, encoding="utf-8", errors="replace") as handle:
    lines = handle.read().split("\n")
failures = []
if not any(lines):
    failures.append("QEMU produced no output (hung or dead kernel)")
for number, line in enumerate(lines, 1):
    # A torn line: a console tag anywhere but at the start.
    if re.search(r".\[(smp|boot|sched|tick|smp-test|gic|kernel-entry|core \d)\] ", line):
        failures.append(f"line {number} is torn: {line!r}")
    if re.search(r"(?i)fatal|panic|unhandled.*exception|serror", line):
        failures.append(f"line {number} reports a fatal condition: {line!r}")

def require(text):
    if text not in lines:
        failures.append(f"{text!r} missing")

def matches(pattern):
    return [m for m in (re.fullmatch(pattern, line) for line in lines) if m]

require("[smp-test] exercisers: test image; the Tier-4 in-image drivers follow")
for line in lines:
    if line.startswith("[smp-test] exercisers: not run"):
        failures.append(f"the drivers did not run: {line!r}")
if not any(line.startswith("[smp-test] exercisers: window installed at ") for line in lines):
    failures.append("the exercisers' window was not installed")
# WS-VZ VZ1.4: both boards enter at EL2 on a core with the host extensions
# (the Cortex-A76 both boards run here, `QEMU_CPU`), so every driver runs
# with the kernel at EL2 in the EL2&0 regime: the TLB, shootdown and
# retired-translation scenarios included.
require("[boot] Entered at EL2, running at EL2")
every = ["sgi-round-trip", "kprintln-stress", "tlb-shootdown", "tlb-shootdown-stress"]
if lean:
    every.append("per-core-stats")
    every.append("heap-allocations-per-syscall")
    every.append("ledger-high-water")
every.append("remote-stall")
if lean:
    every.append("state-exclusive")
if "all" in drivers:
    drivers = every
    require(f"[smp-test] exercisers: {len(every)} passed, 0 failed")
for driver in drivers:
    for line in lines:
        if line == f"[smp-test] FAIL: {driver}" or line.startswith(f"[smp-test] FAIL: {driver}:"):
            failures.append(f"the driver reported a failure: {line!r}")
    if driver == "sgi-round-trip":
        require("[smp-test] SGI round-trip complete")
        for core in (1, 2, 3):
            require(f"[smp-test] sgi-round-trip: core 0 sending SGI 15 to core {core}")
            require(f"[smp-test] core {core}: received SGI 15 from core 0, sending ack")
            require(f"[smp-test] core 0: ack received from core {core} (SGI source {core})")
            counts = matches(rf"\[smp-test\] sgi-round-trip: core {core} SGI count \+(\d+), core 0 SGI count \+(\d+)")
            if len(counts) != 1:
                failures.append(f"sgi-round-trip: core {core}: expected one SGI count line, found {len(counts)}")
            elif int(counts[0].group(1)) < 1 or int(counts[0].group(2)) < 1:
                failures.append(f"sgi-round-trip: core {core}: an SGI counter did not move: {counts[0].group(0)!r}")
    elif driver == "kprintln-stress":
        require("[smp-test] kprintln-stress: every core printed 32 lines")
        for core in range(4):
            iterations = sorted(int(m.group(1)) for m in matches(rf"\[core {core}\] stress iter (\d+)"))
            if iterations != list(range(32)):
                failures.append(f"kprintln-stress: core {core} printed iterations {iterations}, expected 0..31 once each")
    elif driver == "tlb-shootdown":
        require("[smp-test] tlb-shootdown: stale translation removed")
        if len(matches(r"\[smp-test\] tlb-shootdown: core 0 generation 1: round (\d+) complete")) != 1:
            failures.append("tlb-shootdown: expected one completed round from core 0")
        acknowledged = matches(r"\[smp-test\] tlb-shootdown: round generation (\d+) acknowledged: core 1 at (\d+), core 2 at (\d+), core 3 at (\d+)")
        if len(acknowledged) != 1:
            failures.append(f"tlb-shootdown: expected one acknowledgment line, found {len(acknowledged)}")
        else:
            generation = int(acknowledged[0].group(1))
            for core in (1, 2, 3):
                acked = int(acknowledged[0].group(core + 1))
                if acked < generation:
                    failures.append(f"tlb-shootdown: core {core} acknowledged generation {acked}, below the round's {generation}")
    elif driver == "tlb-shootdown-stress":
        require("[smp-test] tlb-shootdown-stress: all cores completed (8 generations, 32 rounds)")
        rounds = [(int(m.group(1)), int(m.group(2)), int(m.group(3)))
                  for m in matches(r"\[smp-test\] tlb-shootdown-stress: core (\d) generation (\d+): round (\d+) complete")]
        expected = {(core, generation) for core in range(4) for generation in range(2, 10)}
        if len(rounds) != 32 or {(core, generation) for core, generation, _ in rounds} != expected:
            failures.append(f"tlb-shootdown-stress: expected every core to complete generations 2..9 once (32 rounds), found {len(rounds)}")
        generations = [generation for _, _, generation in rounds]
        if len(set(generations)) != len(generations):
            failures.append("tlb-shootdown-stress: two rounds carry one generation, so the round lock did not serialise them")
        for line in lines:
            if line.startswith("[smp-test] tlb-shootdown-stress: stale translation"):
                failures.append(f"a stale translation survived a round: {line!r}")
    elif driver == "per-core-stats":
        # WS-BP BP8.5: the relations, re-derived from the words the seam
        # reported rather than taken from the driver's own verdict -- the
        # verdict `1` beside words that refute it is a seam answering `1`
        # unconditionally, which the driver alone could not see.
        require("[smp-test] per-core-stats: every core's snapshot is plausible, ticked, and inside its own slot's bracket")
        sgis_by_core = {}
        for core in range(4):
            lean_lines = matches(rf"\[smp-test\] per-core-stats: core {core}: lean irqs=(\d+) timer-ticks=(\d+) sgis=(\d+) syscalls=(\d+) plausible=(\d+)")
            rust_lines = matches(rf"\[smp-test\] per-core-stats: core {core}: rust before irqs=(\d+) timer-ticks=(\d+) sgis=(\d+) syscalls=(\d+) after irqs=(\d+) timer-ticks=(\d+) sgis=(\d+) syscalls=(\d+)")
            if len(lean_lines) != 1 or len(rust_lines) != 1:
                failures.append(f"per-core-stats: core {core}: expected one Lean line and one Rust line, found {len(lean_lines)} and {len(rust_lines)}")
                continue
            irqs, ticks, sgis, syscalls, plausible = (int(g) for g in lean_lines[0].groups())
            before = tuple(int(g) for g in rust_lines[0].groups()[:4])
            after = tuple(int(g) for g in rust_lines[0].groups()[4:])
            words = (irqs, ticks, sgis, syscalls)
            if plausible != 1:
                failures.append(f"per-core-stats: core {core}: the verdict is {plausible}, not 1")
            if ticks + sgis > irqs:
                failures.append(f"per-core-stats: core {core}: the words refute the verdict: {ticks} + {sgis} > {irqs}")
            if irqs == 0 or ticks == 0:
                failures.append(f"per-core-stats: core {core}: a serving core reports irqs={irqs} timer-ticks={ticks}")
            if not all(b <= w <= a for b, w, a in zip(before, words, after)):
                failures.append(f"per-core-stats: core {core}: a word is outside its slot's bracket: before {before}, lean {words}, after {after}")
            sgis_by_core[core] = sgis
        if len(set(sgis_by_core.values())) != len(sgis_by_core):
            failures.append(f"per-core-stats: two cores report one SGI count ({sgis_by_core}), so a wrong slot could not be told from the right one")
    elif driver == "state-exclusive":
        # The state-hold gate reads a take from the kernel state's cell as the
        # state's only reference (StateHoldAnalysis, reference cells), and
        # every in-place write depends on it.  Each kernel entry reads the cell
        # before it takes the state and after it puts it back: the boot core
        # and at least one secondary must be read, and no reading may find the
        # value shared.
        readings = matches(r"\[smp-test\] state-exclusive: core (\d+): checked=(\d+) shared=(\d+)")
        cores = {int(m.group(1)): (int(m.group(2)), int(m.group(3))) for m in readings}
        if len(cores) != len(readings):
            failures.append("state-exclusive: a core was reported twice")
        if cores.get(0, (0, 0))[0] == 0:
            failures.append("state-exclusive: no kernel entry on the boot core was read")
        if not any(checked for core, (checked, _) in cores.items() if core != 0):
            failures.append("state-exclusive: no kernel entry on a secondary core was read")
        for core, (checked, shared) in sorted(cores.items()):
            if shared:
                failures.append(f"state-exclusive: core {core}: {shared} of {checked} readings found the state shared")
    elif driver == "remote-stall":
        # The remote-core stall (seL4's remoteTCBStall): per secondary, the
        # poke ended a wait on a core at user, and a core in the kernel was
        # requested and its exit gate refused the return; on the Lean-linked
        # image its next kernel entry also met the request.
        require("[smp-test] remote-stall: every core left user mode before the stall returned")
        for core in (1, 2, 3):
            require(f"[smp-test] remote-stall: core {core}: at user, poked, entered the kernel before the stall returned")
            require(f"[smp-test] remote-stall: core {core}: in the kernel, requested; its exit gate refused the return to user")
            if lean:
                require(f"[smp-test] remote-stall: core {core}: its next kernel entry met the request")
            require(f"[smp-test] remote-stall: core {core}: waiting on the kernel lock, its syscall frame captured without a poke; it took the lock after the release")
    elif driver == "ledger-high-water":
        # Every commit hands the HAL at most the physical writes the kernel
        # proves for its entry (Platform.LedgerRun).  The driver prints each
        # entry kind's highest count beside its bound; the gate reads both and
        # holds every count to its bound itself, and requires every kind the
        # HAL's bracket names, once.
        kinds = {}
        for m in matches(r"\[smp-test\] ledger-high-water: ([a-z-]+): highest (\d+) of proved (\d+)"):
            if m.group(1) in kinds:
                failures.append(f"ledger-high-water: {m.group(1)} reported twice")
            kinds[m.group(1)] = (int(m.group(2)), int(m.group(3)))
        expected = {"syscall": 1024, "fault": 119, "unknown-syscall": 119, "interrupt": 1,
                    "timer-tick": 0, "reschedule": 0, "fp-access": 0, "probe": 0}
        if set(kinds) != set(expected):
            failures.append(f"ledger-high-water: kinds {sorted(kinds)}, expected {sorted(expected)}")
        for kind, (high, bound) in kinds.items():
            if expected.get(kind) != bound:
                failures.append(f"ledger-high-water: {kind}: printed bound {bound}, proved {expected.get(kind)}")
            if high > bound:
                failures.append(f"ledger-high-water: {kind}: {high} writes in one commit, above {bound}")
        if kinds.get("syscall", (0, 0))[0] == 0:
            failures.append("ledger-high-water: no syscall's commit wrote, so the count reaches no write")
        boot = matches(r"\[smp-test\] ledger-high-water: boot: (\d+) of proved 8")
        if len(boot) != 1:
            failures.append(f"ledger-high-water: expected one boot line, found {len(boot)}")
        elif int(boot[0].group(1)) > 8:
            failures.append(f"ledger-high-water: boot: {boot[0].group(1)} writes, above 8")
    elif driver == "heap-allocations-per-syscall":
        # A kernel entry allocates nothing (CLAUDE.md; WS-CV CV0.1, WS-ZA
        # ZA4.1 to ZA6.35).  Each round trip runs twice on the boot core, its
        # first call and its steady state, and every other kernel entry (the
        # timer tick, the reschedule SGI, the fault and interrupt entries) is
        # measured the same way.  The gate holds that each run's reading
        # happened once, after the round trip returned a frame or blocked as it
        # should, is a delta, and is zero, except a retype's: a retype that
        # succeeded names the object it carved and how many
        # (`carved <kind>/<size bits> x<count>`, a retype window carving
        # `count` objects of one kind), and its reading must be exactly that
        # many of that object's own cells.  Each
        # reading also prints the bytes of the cells it counted, by size
        # (WS-UC UC1): the sizes must account for exactly the counted cells
        # and the bytes for exactly the sizes, and the bytes are pinned beside
        # the cells.
        readings = [m for m in matches(r"\[smp-test\] heap-allocations-per-syscall: ([a-z0-9-]+): core 0( \(first call\))?: before=(\d+) after=(\d+) delta=(\d+) bytes=(\d+|unrecorded) sizes=(none|unrecorded|\d+x\d+(?:,\d+x\d+)*)$") if m.group(1) != "secondary-entry"]
        unparsed = [m for m in matches(r"\[smp-test\] heap-allocations-per-syscall: ([a-z0-9-]+): core 0( \(first call\))?: before=.*$") if m.group(1) != "secondary-entry" and not re.fullmatch(r".*: before=\d+ after=\d+ delta=\d+ bytes=(\d+|unrecorded) sizes=(none|unrecorded|\d+x\d+(?:,\d+x\d+)*)", m.group(0))]
        for m in unparsed:
            failures.append(f"heap-allocations-per-syscall: a reading whose bytes could not be read: {m.group(0)!r}")
        returned = matches(r"\[smp-test\] heap-allocations-per-syscall: ([a-z0-9-]+): core 0( \(first call\))?: (?:returned x0=0x[0-9a-f]+ x1=0x[0-9a-f]+|blocked, the other thread restored|resumed with its trapped registers|entered, a thread restored)$")
        carves = matches(r"\[smp-test\] heap-allocations-per-syscall: ([a-z0-9-]+): core 0( \(first call\))?: carved ([a-z-]+/\d+) x(\d+) at (\d+) into (0x[0-9a-f]+/\d+) charged (\d+)$")
        names = [m.group(1) for m in readings]
        # The cells of the object a carve makes, by kind and size bits, and
        # their bytes: the object's record and the cells it is built of, its
        # entry in the object table (the index, index set and type table are
        # proof-only ghosts since WS-UC UC2, and build no cells).  Nothing
        # else a retype does may allocate: not its decode, not its carve
        # request, not the capability it writes.  Pinned here, cells then
        # bytes: a kind whose object changes shape changes its pins, and a
        # kind the exerciser carves that has no pin fails.  The breakdown of
        # each pin is the table in docs/planning/UNTYPED_BACKED_CELLS_PLAN.md.
        # sched-context/9's record is the 280-byte cell since WS-SX SX6.4 (was
        # 288): the generated constructor is `lean_alloc_ctor(0, 32, 11)`,
        # 8 + 32 * 8 + 11 = 275 bytes, where it was 34 boxed fields and 2 scalar
        # bytes (282).  The context lost its priority, deadline and domain (three
        # boxed fields) and gained seL4's badge (a UInt64 scalar), sporadic flag
        # (a Bool scalar) and refill limit `refillMax` (a boxed Nat): the cell
        # count is unchanged and the bytes move by that one size class.
        # WS-SX SX7 gave each a link word to the other (a boxed Nat field):
        # the notification's record is `lean_alloc_ctor(0, 5, 75)`, 8 + 5 * 8 +
        # 75 = 123 bytes, the 128-byte cell (was 4 boxed fields, 115 bytes, the
        # 120-byte cell), and the context's `lean_alloc_ctor(0, 33, 11)`, 283
        # bytes, the 288-byte cell (was 280).  Cell counts are unchanged.
        # WS-SX SX12 deleted the reservation origin: the context lost a boxed
        # field (`lean_alloc_ctor(0, 32, 11)`, the 280-byte cell again, 432
        # bytes), and the thread lost its origin code and its prebuilt
        # `some tid` cell (two boxed fields, the 536-byte record cell, was 552,
        # and one 16-byte cell fewer: 24 cells, 2336 bytes).
        # WS-SX SX53.2 part 8: a MakePool's carve is the pool object's own
        # cells, as a retype's: its record (16) and the pool record (24), its
        # binding array (`AsidPoolTable.freshPool`, the 8192-byte cell), its
        # entry in the object table (16 + 32) and its child record in the
        # untyped (24 + 32): 7 cells, 8336 bytes.  The capability is written
        # over the slot's own record, so it makes none.
        # WS-SX SX53.3 part 3.1 (D101): a page table and an address space
        # each carry their 512 entries, one 8216-byte scalar array (the
        # 24-byte header and 512 x 16 bytes) that the heap serves as a run of
        # three pages, the 12288-byte cell, built at the carve
        # (`TableEntries.fresh`); the array is a boxed field of the object's
        # record, which grows by one word (the page table's 56-byte record
        # cell is now 64, the root's grows by 8 likewise): the page table 9
        # cells, 12528 bytes (was 8, 232), the root 100 cells, 15816 bytes
        # (was 99, 3520).
        # WS-SX SX53.3 part 3.7.4.13: the object table is an array indexed by
        # id, so an object's entry in it is its slot's `some` cell (16), not
        # the hash table's `some` and entry record (16 + 32): every kind is
        # one cell and 32 bytes fewer than above.
        # WS-SX SX53.3: the thread's queue back-pointer is a tag byte and the
        # predecessor's id (`queuePPrevTag`, `queuePPrevThread`) where it was
        # one code: the record gains one boxed field and moves from the
        # 536-byte cell to the 544-byte cell (23 cells, 2312 bytes).
        # WS-SX SX53.3: a carved CNode's empty slots are one replicated array
        # (`carvedCNodeImpl`) where the slot array was built from a function
        # of the slot, whose closure was a 32-byte cell of the carve that is
        # no cell of the object: 21 cells, 1072 bytes (was 22, 1104).
        # WS-SX words row: rights are a byte and epochs, addresses and table
        # slots are words held in the records' scalar area, so cells shrink
        # with no cell gained or lost: the endpoint's carve is 208 bytes
        # (was 216), the thread's 2280 (was 2312) and the CNode's 1040 (was
        # 1072).  An address space's mapping and epoch tables are gone (the
        # leaf tables are the only record of its mappings), so its carve is
        # the page table's shape with a 56-byte record: cells of 16 x 2, 24,
        # 32, 56 and its entries' 12288: 6 cells, 12432 bytes (was 99,
        # 15784).
        # WS-SX words row: a capability's mapped ASID is a 16-bit word and its
        # free index a 64-bit word, both in the record's scalar area where the
        # ASID was a field pointer, so each capability cell a carve writes is 8
        # bytes smaller with no cell gained or lost: the endpoint's carve is
        # 200 bytes (was 208), the thread's 2248 (was 2280), the CNode's 1008
        # (was 1040) and the address space's 12424 (was 12432).
        # WS-SX SX53.3 (link words): a link is a word in the record's scalar
        # area, so the cells that held one are gone.  A reply builds 6 cells,
        # 168 bytes (was 9, 224), a scheduling context 5, 360 bytes (was 7,
        # 400) and an untyped 5, 136 bytes (was 6, 152).  A thread's record
        # gains the replier word of its IPC state: 2256 bytes (was 2248).
        # WS-SX SX53.3 (word slots): a capability is words, in a CNode's slot
        # array or a reply's record.  A CNode builds one array for its slots
        # and one for each of its link and occupancy tables, never a cell for
        # a slot: 8 cells, 784 bytes (was 21, 1008).  A reply names its
        # capability's target by words: 5 cells, 144 bytes (was 6, 168).  A
        # thread's four space slots are one array: 10 cells, 2032 bytes (was
        # 23, 2256).
        # WS-SX SX53.3: an untyped keeps no child records, so every carve is 2
        # cells fewer (the list cell and the record).
        # WS-SX SX53.3: a thread holds no boost, no band links and no waiter
        # list, and its priority is a byte: 1880 bytes (was 1976).  A context's
        # release queue is linked both ways: one word more, 312 bytes (was 304).
        # The kernel keeps no service registry, so an endpoint's record is its
        # four queue words: 3 cells, 72 bytes (was 144).
        # WS-WQ: a notification's waiters are a ring held by its head word,
        # so its tail word is gone: 152 bytes (was 160).  A thread gains the
        # two run-leader links of the ring: 1896 bytes (was 1880).
        # WS-WQ: an endpoint's waiters are one ring held by its head word and
        # a side flag, where it held two queues' head and tail words: 56 bytes
        # (was 72).  A thread drops its three queue link words for the ring's
        # shared pair: 1872 bytes (was 1896).
        # WS-WQ WQ3.2: each ring link pair is two 32-bit codes in one word,
        # so the four ring links take two words: 1856 bytes (was 1872).
        # WS-WQ WQ3.3: the run queue links through the wait pair, so the two
        # run link words go: 1840 bytes (was 1856).
        # WS-SX: the deleted timeout pass's budget and timed-out flag leave the
        # thread: 1832 bytes (was 1840).
        # WS-SX SX68.1: the timeout-handler slot is a fifth capability slot,
        # one 64-byte entry more in the slot array and in its link array:
        # 1960 bytes (was 1832).
        # WS-SX SX74.1: the register file gains FaultIP and TPIDRRO_EL0, and
        # the fault record stops copying the restart PC, SP and LR, which it
        # reads from the registers as seL4 does: 1952 bytes (was 1960).  Its
        # SPSR and x0-x7 copies go the same way, so a register written after
        # the fault is the one a resume restarts with: 1880 bytes (was 1952).
        # WS-UC UC10: a page table, a VSpace root and an ASID pool are built in
        # their range, where a cell takes its own bytes and is not rounded to
        # a page as the heap rounds a large one: a table's 8192-byte entry
        # array is a 8216-byte cell (was 12288), so a table holds 8304 bytes
        # (was 12376) and a root 8280 (was 12352); a pool's 512-word entry
        # array is its 4120 bytes (was 8192), so a pool holds 4176 (was 8248),
        # inside the 8 KiB it is charged.
        carve_cells = {
            "endpoint/0": (3, 56), "notification/0": (3, 152), "reply/0": (3, 88),
            "tcb/0": (8, 1880), "sched-context/9": (3, 312), "cnode/2": (6, 728),
            "frame/0": (3, 64), "page-table/0": (4, 8304), "vspace-root/0": (4, 8280),
            "untyped/12": (3, 64), "untyped/13": (3, 64), "untyped/14": (3, 64),
            "untyped/17": (3, 64),
            "asid-pool/0": (4, 4176),
        }
        # WS-UC UC9: a thread, an endpoint, a notification, a reply, a
        # scheduling context and a CNode are built in their own range of the
        # untyped (`carvesIntoRange`), so a carve of one takes no heap cell:
        # its pins above are the cells its range holds once built, read apart
        # from the heap (`built in range`), and its heap pin is zero.  WS-UC
        # UC10: so are a page table, a VSpace root and an ASID pool; and a
        # frame's and a child untyped's record, built in the place the boot
        # record table keeps for its id (decision D1, amended), so a carve of
        # one takes no heap cell and no byte of its untyped either.
        region_kinds = {"endpoint/0", "notification/0", "reply/0", "tcb/0", "sched-context/9", "cnode/2",
                        "page-table/0", "vspace-root/0", "asid-pool/0", "frame/0",
                        "untyped/12", "untyped/13", "untyped/14", "untyped/17"}
        # The scenario set is pinned: a round trip renamed or dropped from
        # the exerciser (smp_exercisers.rs) must change this set too, so the
        # evidence cannot disappear while the gate stays green.
        expected = {
            "audit-drain", "audit-drain-first",
            "audit-drain-read-only-refused", "audit-drain-wide-count", "audit-read-basis-chunk",
            "audit-read-basis-count", "audit-read-chain-archived", "audit-read-chain-entry",
            "audit-read-chain-predecessor", "audit-read-entry",
            "audit-read-entry-chunk-past", "audit-read-entry-index-past",
            "audit-read-refusal-slot-past", "audit-read-unknown-op", "audit-read-refusal-counters",
            "audit-read-entry-index-wide", "audit-read-entry-chunk-wide",
            "audit-read-refusal-slot-wide", "audit-read-chain-wide",
            "audit-read-archived-chunk-wide",
            "audit-read-refusal-domain", "audit-read-refusal-domain-count",
            "audit-read-refusal-receiver-count",
            "audit-read-refusal-status",
            "audit-read-refusal-subject", "audit-read-refusal-subject-count",
            "audit-read-refusal-tags", "audit-read-refusal-target",
            "audit-read-refusal-target-count", "audit-read-status", "badged-call",
            "badged-send-blocks", "badged-send-to-receiver", "bind-carved-notification",
            "bind-carved-sched-context", "bind-carved-tcb", "bound-notification-delete",
            "bound-sched-context-delete", "bound-tcb-delete", "busy-endpoint-delete",
            "busy-notification-delete", "busy-reply-cap-delete", "busy-reply-delete", "call",
            "child-untyped-delete",
            # WS-SX SX53.3 part 2: a revoke and a zombie delete of 220 units,
            # each stopped twice at a preemption point and finished on its
            # third call, every call a reading.
            "preempted-revoke-restart-0", "preempted-revoke-restart-1", "preempted-revoke",
            "preempted-cnode-delete-restart-0", "preempted-cnode-delete-restart-1",
            "preempted-cnode-delete",
            "call-to-carved-reply", "call-to-reply-receiver", "cap-fault-delivered",
            "cap-fault-delivered-to-reply", "cap-fault-plain-reply",
            "cap-fault-reply", "cap-fault-resume", "cap-fault-suspends",
            "untyped-retype-chain-tcb", "chain-tcb-set-space", "chain-tcb-set-priority",
            "untyped-retype-chain-reply", "chain-reply-cap-mint", "untyped-retype-chain-first",
            "chain-first-set-space", "chain-first-set-priority", "chain-first-ipc-buffer",
            "chain-configure", "chain-bind-first", "chain-resume-first",
            "chain-root-parks-for-first-server", "chain-first-resumes-root",
            "chain-first-receives", "chain-first-made-passive", "chain-bind-chain-server",
            "chain-resume-server", "chain-root-parks-for-chain-server",
            "chain-chain-server-resumes-root", "chain-server-receives",
            "chain-chain-server-made-passive",
            "chain-bind-partner", "chain-resume",
            "chain-root-parks", "chain-partner-resumes-root", "cross-core-home-server",
            "cross-core-partner-calls", "cross-core-home-server-back",
            "chain-root-parks-for-first", "chain-first-calls-server",
            "chain-server-reply-recv", "chain-caps-server-ipc-buffer",
            "chain-caps-first-calls-server", "chain-server-reply-recv-installs-cap",
            "chain-reply-recv-installed-signal", "chain-reply-recv-installed-wait",
            "chain-reply-recv-installed-delete", "chain-long-first-calls-server",
            "chain-server-long-reply-recv", "chain-long-caps-first-calls-server",
            "chain-server-long-reply-recv-installs-cap",
            "chain-long-reply-recv-installed-signal", "chain-long-reply-recv-installed-wait",
            "chain-long-reply-recv-installed-delete", "chain-first-replies",
            "chain-suspend-server", "chain-suspend-first", "chain-resume-root",
            "chain-suspend-partner", "chain-unbind", "chain-tcb-delete",
            "chain-reply-cap-delete", "chain-reply-delete", "chain-first-delete",
            "cnode-delete", "contextless-context-delete",
            "contextless-partner-calls", "contextless-resume-server",
            "contextless-root-parks-for-server",
            "contextless-server-restarts-root", "contextless-root-waits",
            "contextless-server-calls", "contextless-server-receives",
            "contextless-unbind-server",
            "contextless-bind-top",
            "contextless-resume-top",
            "contextless-root-parks-for-top",
            "contextless-top-restarts-root",
            "contextless-suspend-partner",
            "contextless-suspend-top", "contextless-top-cap-delete", "contextless-top-delete",
            "contextless-top-receives",
            "contextless-unbind-top",
            "contextless-root-resumes-partner",
            "contextless-top-waits", "contextless-top-wakes-root", 
            "cspace-copy",
            "cspace-delete", "cspace-mint", "cspace-move", "cspace-revoke",
            # WS-SX SX53.2 part 3: the pool assign's two refusals; part 4:
            # the assign of each carved root the lifecycle scenario uses;
            # SX53.4: pool 0's delete, last, which retires it, then a table
            # map into the stale root refused, the table deleted and a frame
            # unmapped through the stale root.
            "asid-pool-assign-truncated", "asid-pool-assign-named-root",
            "delete-asid-pool-capability", "stale-root-page-table-map",
            "stale-root-page-table-delete", "stale-root-frame-unmap",
            "space-root-asid-pool-assign", "thread-root-asid-pool-assign",
            "tabled-root-asid-pool-assign",
            # A root carved, assigned into the pool the boot took empty (that
            # pool's first write) and deleted; that pool capability's delete
            # after the lifecycle scenario.
            "untyped-retype-empty-pool-root", "empty-pool-root-asid-pool-assign",
            "empty-pool-root-delete", "delete-empty-asid-pool-capability",
            # WS-SX SX53.2 part 6: a pool made from the childless pool-sized
            # untyped (a carve of the pool's own cells), the same make-pool
            # refused `RevokeFirst`, the made pool's capability deleted; a
            # four-page untyped carved, refused `InvalidCapability` and
            # deleted; the ASID-control capability's delete beside the pools'.
            "asid-control-make-pool", "asid-control-make-pool-revoke-first",
            "made-asid-pool-delete", "untyped-retype-four-page-untyped",
            # WS-SX SX53.2 part 8: the pool made from a pool-sized untyped
            # carved from the root task's untyped, deleted after (SX53.4: the
            # pool's delete retires it, so the untyped stays resettable).
            "untyped-retype-pool-untyped", "pool-untyped-delete",
            "asid-control-make-pool-four-page-untyped", "four-page-untyped-delete",
            "asid-control-make-pool-short",
            "delete-asid-control-capability",
            "declassified-signal", "declassified-signal-bound", "declassified-signal-pending",
            # WS-SX SX69.1: the timeout fault delivered, the context not
            # donated, three ticks that drain its refill while the handler
            # holds the thread, the reply that restarts it; then a configure
            # of the queued context before the reply; a round-robin context's
            # use-ups, which fault nothing; and a caller blocked in a Call
            # while the root task uses its lent context up, never timed out.
            "timeout-fault-delivered", "timeout-no-donation-yield-to",
            "timeout-refill-while-held-0", "timeout-refill-while-held-1",
            "timeout-refill-while-held-2", "timeout-reply-runs-client",
            "timeout-fault-before-configure", "timeout-configure-queued-context",
            "timeout-configured-reply-runs-client",
            "timeout-round-robin-overrun-not-faulted-0",
            "timeout-round-robin-overrun-not-faulted-1",
            "timeout-round-robin-overrun-not-faulted-2",
            "timeout-round-robin-yield-not-postponed", "timeout-blocked-call",
            "timeout-blocked-call-use-up-tick", "timeout-blocked-call-drain-tick",
            "blocked-call-not-timed-out",
            "declassified-wait-refused", "bind-upper-notification-refused",
            "sched-context-bind-upper-notification-refused", "sched-context-bind-upper-thread-refused",
            "declassify", "declassify-refused", "declassify-guard-mismatch-refused",
            "declassified-signal-guard-mismatch-refused",
            "endpoint-delete", "exhaust-drain-tick",
            "exhaust-tick", "failed-lookup-depth-mismatch", "failed-lookup-guard-mismatch",
            "receive-reply-cap-guard-mismatch", "reply-recv-reply-cap-guard-mismatch",
            "configure-sched-context-guard-mismatch", "set-space-root-guard-mismatch",
            "bind-notification-guard-mismatch", "set-fault-handler-guard-mismatch",
            "cnode-mint-guard", "cnode-mint-guardless", "cnode-copy-no-source-root",
            "cnode-copy-six-words", "cnode-mint-five-words",
            "cnode-multi-level-copy", "cnode-multi-level-copy-delete",
            "lookup-stops-at-non-cnode", "cnode-mint-guardless-delete",
            "cnode-mint-guard-delete", "cnode-mint-badged-endpoint",
            "cnode-mint-rebadge-refused", "cnode-mint-unbadge-refused",
            "cnode-mint-badged-endpoint-delete", "set-space-root-data",
            "set-space-root-data-refused", "cap-fault-guard-mismatch",
            "cap-fault-guard-mismatch-reply", "receive-reply-cap-wrong-kind",
            "reply-recv-reply-cap-wrong-kind", "wait-notification-bound-elsewhere",
            "receive-side-fault-reply",
            "reply-recv-after-reply-receive-cap-guard-mismatch",
            "reply-recv-after-reply-guard-mismatch-fault-received",
            "reply-recv-after-reply-receive-cap-wrong-kind",
            "reply-recv-after-reply-wrong-kind-fault-received",
            "reply-recv-after-reply-receive-cap-no-right",
            "reply-recv-after-reply-no-right-fault-received",
            "reply-recv-after-reply-receive-flow-denied",
            "reply-recv-after-reply-passive-flow-denied",
            "cancelled-send-restarts",
            "suspend-resume-restarts", "tcb-suspend-self-by-call",
            "self-suspend-resume", "self-suspend-resumes-past-svc",
            "unanswered-call-stops-at-svc", "unanswered-call-resume",
            "unanswered-call-resumes-at-svc", "unanswered-call-reissued",
            "cap-fault-donating-delivered",
            "cap-fault-donating-reply", "unlinked-cap-fault-delivered",
            "unlinked-fault-root-replies", "unlinked-cap-fault-delivered-long",
            "unlinked-fault-root-replies-long", "unlinked-cap-fault-delivered-to-reply-recv",
            "unlinked-fault-root-reply-recv", "unlinked-cap-fault-delivered-to-reply-recv-long",
            "unlinked-fault-root-reply-recv-long",
            "held-cap-fault-delivered-to-reply-recv", "held-fault-root-reply-recv",
            "held-cap-fault-delivered-to-reply-recv-long", "held-fault-root-reply-recv-long",
            "cap-fault-to-handler-without-reply", "irq-wakes-handler-without-reply",
            "failed-lookup-missing-source", "fp-access", "fp-access-partner", "fp-owner-blocks",
            # Two threads of different labels alternating on the FP/SIMD
            # registers: each access loads its own thread's values.
            "fp-domains-root-access", "fp-domains-root-yields",
            "fp-domains-upper-access", "fp-domains-upper-yields",
            "fp-domains-root-access-again", "fp-domains-root-yields-again",
            "fp-domains-upper-access-again", "fp-domains-upper-yields-again",
            # WS-UC UC9: an endpoint carved over a frame revoked while core 1
            # ran under its address space, after the reset cleared it.
            "revoke-mapped-carve-endpoint",
            "fp-owner-wakes-root", "frame-copy-delete", "frame-copy-for-revoke",
            "frame-copy-mapped", "frame-delete", "frame-revoke", "frame-multi-revoke-copy-1",
            "frame-multi-revoke-map-1", "frame-multi-revoke-copy-2", "frame-multi-revoke-map-2",
            "frame-multi-revoke-copy-3", "frame-multi-revoke-map-3", "frame-multi-revoke",
            "head-reply-cap-delete", "head-reply-delete", 
            "inactive-tcb-delete", "irq-control-copy", "irq-control-copy-delete", "irq-control-get",
            "irq-control-mint",
            "irq-control-mint-attenuated", "irq-control-mint-attenuated-delete",
            "irq-control-mint-badged", "irq-control-mint-badged-delete", "irq-control-mint-delete", "irq-handler-ack", "irq-handler-clear",
            "irq-handler-delete", "irq-handler-set-notification", "irq-notification-revoke",
            "irq-revoked-line", "irq-signal-bound", "irq-signal-no-waiter", "irq-signal-waiter",
            "irq-spurious",
            "irq-unbound", "long-send-bind-partner", "long-send-configure",
            "long-send-partner-yield", "long-send-resume-partner", "long-send-root-receives",
            "long-send-suspend", "long-send-to-receiver", "long-send-unbind",
            "middle-reply-cap-delete", "middle-reply-delete",
            "mint-busy-reply-cap", "mint-stashed-reply-cap", "notification-delete",
            "orphan-head-reply-delete", "orphan-holder-delete",
            "orphan-middle-reply-cap-delete", "orphan-middle-reply-delete",
            "orphan-partner-calls", "orphan-recv-partner-waits",
            "orphan-recv-partner-wakes-root", "orphan-recv-reply-cap-delete",
            "orphan-recv-reply-cap-mint", "orphan-recv-reply-delete",
            "untyped-retype-orphan-recv-server-context",
            "orphan-recv-server-context-configure", "orphan-recv-bind-server",
            "orphan-recv-resume-server", "orphan-recv-root-parks-for-server",
            "orphan-recv-server-restarts-root", "orphan-recv-server-receives",
            "orphan-recv-server-context-delete", "orphan-recv-root-resumes-partner",
            "orphan-recv-root-parks", "orphan-recv-partner-calls",
            "orphan-recv-server-resumes-root", "orphan-recv-server-waits",
            "orphan-recv-server-delete",
            "orphan-recv-server-set-priority", "orphan-recv-server-set-space",
            "orphan-recv-suspend-partner", "orphan-reply-cap-delete", "orphan-reply-recv",
            "orphan-resume-server",
            "orphan-root-parks-for-server",
            "orphan-server-restarts-root", "orphan-root-answers-server", "orphan-root-waits",
            "orphan-root-waits-server", "orphan-server-calls", "orphan-server-receives",
            "orphan-unbind-server",
            "orphan-bind-top",
            "orphan-resume-top",
            "orphan-root-parks-for-top",
            "orphan-top-restarts-root",
            "orphan-server-reply-cap-mint", "orphan-server-waits",
            "orphan-server-wakes-root", "orphan-stack-bind-partner", "orphan-stack-configure",
            "orphan-stack-unbind", "orphan-suspend-server", "orphan-top-receives",
            "orphan-unbind-top",
            "orphan-root-resumes-partner",
            "orphan-top-reply-cap-delete", "orphan-top-reply-cap-mint",
            "orphan-bind-server",
            "orphan-top-reply-delete", "orphan-top-set-priority",
            "stack-helper-context-delete",
            "orphan-top-set-space", "orphan-top-waits", "orphan-top-wakes-root",
            "page-table-delete-1", "page-table-delete-2", "page-table-delete-3",
            "page-table-map-1", "page-table-map-2", "page-table-map-3", "page-table-map-3-again",
            "page-table-unmap-1", "page-table-unmap-2", "page-table-unmap-3",
            "page-table-unmap-populated", "page-table-unmap-subtree",
            "page-table-map-2-stale-refused", "page-table-unmap-2-stale",
            "stale-table-map-2-refused", "stale-table-unmap-2-stale",
            "page-table-map-2-after-subtree", "stale-table-map-2", "partner-ipc-buffer-clear",
            "populated-cnode-delete",
            "postpone-bind-partner", "postpone-configure", "postpone-partner-yield",
            "postpone-resume-partner", "postpone-root-receives", "postpone-suspend",
            "postpone-unbind", "postpone-wake-root", "queue-endpoint-delete",
            "queue-partner-receives", "queue-partner-wakes-root", "queue-resume-top",
            "queue-root-parks-for-top",
            "queue-top-restarts-root",
            "queue-root-waits", "queue-suspend-partner",
            "queue-unbind-partner", "queue-suspend-top",
            "queue-top-receives",
            "queue-unbind-top",
            "queue-bind-partner",
            "queue-root-resumes-partner", "queued-tcb-delete",
            "receive-blocks", "receive-for-badged-call", "receive-for-badged-send",
            "receive-for-call", "receive-from-badged-sender", "receive-from-sender",
            "receive-on-carved", "receive-queued-fault", "receive-stashing-reply",
            "range-error-payload",
            # Argument words at or above 2^63, each read as a word, and
            # the measured mint of a badge at 2^63.
            "vspace-map-wide-rights", "vspace-map-wide-vaddr", "vspace-map-wide-attr",
            "vspace-unify-instruction-wide-vaddr", "tcb-set-affinity-wide",
            "mint-wide-badged-notification",
            "receive-tainted", "receive-with-carved-reply",
            "refill-configure", "refill-drain-tick", "refill-root-round-robin",
            "refill-wait-tick",
            "refill-yield", "reply", "reply-cap-delete", "reply-cap-mint",
            "reply-cap-mint-over-copy", "reply-cap-over-copy-delete", "reply-delete",
            "reply-queued-fault", "reply-recv", "reply-to-badged-call", "reschedule-sgi",
            "resume-carved-tcb", "resume-shared-tcb", "root-ipc-buffer-back", "root-set-ipc-buffer",
            # WS-SX SX5: the first syscall reads the boot-built IPC buffer, and
            # the boot's frame capability unmaps and remaps it.
            "root-ipc-buffer-at-boot", "root-ipc-buffer-cap", "root-ipc-buffer-cap-unmap",
            "root-ipc-buffer-cap-remap",
            "sched-context-bind", "sched-context-configure", "sched-context-consumed",
            "sched-context-consumed-reset", "sched-context-rebind", "sched-context-unbind",
            "sched-context-unbind-suspended", "sched-context-unbind-waiting",
            "sched-context-yield-to", "sched-context-yield-to-linked",
            "sched-context-yield-to-requeue", "send-blocks", "send-tainted-blocks",
            "send-to-receiver", "send-to-unstashed-receiver",
            "set-carved-tcb-space", "signal",
            "signal-bound",
            "signal-to-waiter", "signal-wide-badge", "space-cnode-cap-delete",
            "spaced-tcb-delete", "stack-bind-partner",
            "untyped-retype-stack-helper-context",
            "stack-helper-context-configure",
            "untyped-retype-stack-middle",
            "stack-middle-set-space",
            "stack-middle-set-priority",
            "stack-bind-middle",
            "stack-resume-middle",
            "stack-root-parks-for-middle",
            "stack-middle-restarts-root",
            "stack-middle-receives",
            "stack-unbind-middle",
            "stack-bind-server", "stack-configure",
            "stack-context-bind-partner",
            "contextless-bind-server", "stack-context-configure", "stack-partner-calls",
            "stack-middle-calls",
            "stack-resume-server",
            "stack-root-parks-for-server",
            "stack-server-restarts-root",
            "stack-server-calls", "stack-server-delete", "stack-server-receives",
            "stack-unbind-server",
            "stack-bind-top",
            "stack-resume-top",
            "stack-root-parks-for-top",
            "stack-top-restarts-root",
            "stack-server-reply-cap-mint", 
            "stack-server-set-priority", "stack-server-set-space", "stack-suspend-partner",
            "stack-suspend-server", "stack-suspend-top", "stack-top-delete",
            "stack-top-receives",
            "stack-unbind-top",
            "stack-root-resumes-partner",
            "stack-root-parks", "stack-top-reply-cap-mint", 
            "stack-top-resumes-root", "stack-top-set-priority", "stack-top-set-space",
            "stack-top-waits", "stack-unbind",
            "stack-middle-delete", "stashed-reply-cap-delete",
            "stashed-reply-delete",
            "untyped-retype-suspend-donated-server", "suspend-donated-server-set-space",
            "suspend-donated-server-set-priority", "suspend-donated-server-ipc-buffer",
            "suspend-donated-configure", "suspend-donated-bind-server",
            "suspend-donated-resume-server", "suspend-donated-root-parks-for-server",
            "suspend-donated-server-resumes-root", "suspend-donated-server-receives",
            "suspend-donated-server-made-passive",
            "suspend-donated-bind-partner",
            "suspend-donated-resume", "suspend-donated-root-parks",
            "suspend-donated-partner-calls", "suspend-donated-server-resumes-root-again",
            "suspend-donated-server-suspends", "suspend-donated-unbind",
            "suspend-donated-server-delete",
            "untyped-retype-held-pop-server", "held-pop-server-set-space",
            "held-pop-server-set-priority", "held-pop-server-ipc-buffer", "held-pop-configure",
            "held-pop-bind-server", "held-pop-resume-server", "held-pop-root-parks-for-server",
            "held-pop-server-resumes-root", "held-pop-server-receives",
            "held-pop-server-made-passive",
            "held-pop-bind-partner", "held-pop-resume",
            "held-pop-root-parks", "held-pop-partner-calls", "untyped-retype-held-pop-context",
            "held-pop-carved-configure", "held-pop-bind-lender", "held-pop-reply",
            "held-pop-suspend-partner", "held-pop-carved-delete",
            "held-pop-server-resumes-root-again", "held-pop-server-suspends",
            "held-pop-unbind", "held-pop-server-delete",
            "untyped-retype-held-reply-recv-server", "held-reply-recv-server-set-space",
            "held-reply-recv-server-set-priority", "held-reply-recv-server-ipc-buffer",
            "held-reply-recv-configure", "held-reply-recv-bind-server",
            "held-reply-recv-resume-server", "held-reply-recv-root-parks-for-server",
            "held-reply-recv-server-resumes-root", "held-reply-recv-server-receives",
            "held-reply-recv-server-made-passive",
            "held-reply-recv-bind-partner",
            "held-reply-recv-resume", "held-reply-recv-root-parks",
            "held-reply-recv-partner-calls", "untyped-retype-held-reply-recv-context",
            "held-reply-recv-carved-configure", "held-reply-recv-bind-lender",
            "held-reply-recv", "held-reply-recv-partner-wakes-server",
            "held-reply-recv-partner-waits", "held-reply-recv-suspend-partner",
            "held-reply-recv-carved-delete", "held-reply-recv-server-resumes-root-again",
            "held-reply-recv-server-suspends", "held-reply-recv-unbind",
            "held-reply-recv-server-delete",
            "untyped-retype-held-reply-recv-long-server",
            "held-reply-recv-long-server-set-space",
            "held-reply-recv-long-server-set-priority",
            "held-reply-recv-long-server-ipc-buffer", "held-reply-recv-long-configure",
            "held-reply-recv-long-bind-server", "held-reply-recv-long-resume-server",
            "held-reply-recv-long-root-parks-for-server",
            "held-reply-recv-long-server-resumes-root", "held-reply-recv-long-server-receives",
            "held-reply-recv-long-server-made-passive",
            "held-reply-recv-long-bind-partner",
            "held-reply-recv-long-resume", "held-reply-recv-long-root-parks",
            "held-reply-recv-long-partner-calls",
            "untyped-retype-held-reply-recv-long-context",
            "held-reply-recv-long-carved-configure", "held-reply-recv-long-bind-lender",
            "held-reply-recv-long", "held-reply-recv-long-partner-wakes-server",
            "held-reply-recv-long-partner-waits", "held-reply-recv-long-suspend-partner",
            "held-reply-recv-long-carved-delete",
            "held-reply-recv-long-server-resumes-root-again",
            "held-reply-recv-long-server-suspends", "held-reply-recv-long-unbind",
            "held-reply-recv-long-server-delete",
            "untyped-retype-held-reply-recv-installs-cap-server",
            "held-reply-recv-installs-cap-server-set-space",
            "held-reply-recv-installs-cap-server-set-priority",
            "held-reply-recv-installs-cap-server-ipc-buffer",
            "held-reply-recv-installs-cap-configure",
            "held-reply-recv-installs-cap-bind-server",
            "held-reply-recv-installs-cap-resume-server",
            "held-reply-recv-installs-cap-root-parks-for-server",
            "held-reply-recv-installs-cap-server-resumes-root",
            "held-reply-recv-installs-cap-server-receives",
            "held-reply-recv-installs-cap-server-made-passive",
            "held-reply-recv-installs-cap-bind-partner", "held-reply-recv-installs-cap-resume",
            "held-reply-recv-installs-cap-root-parks",
            "held-reply-recv-installs-cap-partner-calls",
            "untyped-retype-held-reply-recv-installs-cap-context",
            "held-reply-recv-installs-cap-carved-configure",
            "held-reply-recv-installs-cap-bind-lender",
            "held-reply-recv-installs-cap",
            "held-reply-recv-installs-cap-installed-signal",
            "held-reply-recv-installs-cap-installed-wait",
            "held-reply-recv-installs-cap-installed-delete",
            "held-reply-recv-installs-cap-partner-wakes-server",
            "held-reply-recv-installs-cap-partner-waits",
            "held-reply-recv-installs-cap-suspend-partner",
            "held-reply-recv-installs-cap-carved-delete",
            "held-reply-recv-installs-cap-server-resumes-root-again",
            "held-reply-recv-installs-cap-server-suspends",
            "held-reply-recv-installs-cap-unbind",
            "held-reply-recv-installs-cap-server-delete",
            "untyped-retype-held-long-reply-recv-installs-cap-server",
            "held-long-reply-recv-installs-cap-server-set-space",
            "held-long-reply-recv-installs-cap-server-set-priority",
            "held-long-reply-recv-installs-cap-server-ipc-buffer",
            "held-long-reply-recv-installs-cap-configure",
            "held-long-reply-recv-installs-cap-bind-server",
            "held-long-reply-recv-installs-cap-resume-server",
            "held-long-reply-recv-installs-cap-root-parks-for-server",
            "held-long-reply-recv-installs-cap-server-resumes-root",
            "held-long-reply-recv-installs-cap-server-receives",
            "held-long-reply-recv-installs-cap-server-made-passive",
            "held-long-reply-recv-installs-cap-bind-partner",
            "held-long-reply-recv-installs-cap-resume",
            "held-long-reply-recv-installs-cap-root-parks",
            "held-long-reply-recv-installs-cap-partner-calls",
            "untyped-retype-held-long-reply-recv-installs-cap-context",
            "held-long-reply-recv-installs-cap-carved-configure",
            "held-long-reply-recv-installs-cap-bind-lender",
            "held-long-reply-recv-installs-cap",
            "held-long-reply-recv-installs-cap-installed-signal",
            "held-long-reply-recv-installs-cap-installed-wait",
            "held-long-reply-recv-installs-cap-installed-delete",
            "held-long-reply-recv-installs-cap-partner-wakes-server",
            "held-long-reply-recv-installs-cap-partner-waits",
            "held-long-reply-recv-installs-cap-suspend-partner",
            "held-long-reply-recv-installs-cap-carved-delete",
            "held-long-reply-recv-installs-cap-server-resumes-root-again",
            "held-long-reply-recv-installs-cap-server-suspends",
            "held-long-reply-recv-installs-cap-unbind",
            "held-long-reply-recv-installs-cap-server-delete",
            "untyped-retype-held-take-reply-recv-server",
            "held-take-reply-recv-server-set-space",
            "held-take-reply-recv-server-set-priority",
            "held-take-reply-recv-server-ipc-buffer", "held-take-reply-recv-configure",
            "held-take-reply-recv-bind-server", "held-take-reply-recv-resume-server",
            "held-take-reply-recv-root-parks-for-server",
            "held-take-reply-recv-server-resumes-root", "held-take-reply-recv-server-receives",
            "held-take-reply-recv-server-made-passive",
            "held-take-reply-recv-bind-partner",
            "held-take-reply-recv-resume", "held-take-reply-recv-root-parks",
            "held-take-reply-recv-partner-calls",
            "untyped-retype-held-take-reply-recv-context",
            "held-take-reply-recv-carved-configure", "held-take-reply-recv-bind-lender",
            "untyped-retype-held-take-reply-recv-sender",
            "held-take-reply-recv-sender-set-space",
            "held-take-reply-recv-sender-set-priority",
            "untyped-retype-held-take-reply-recv-sender-context",
            "held-take-reply-recv-sender-context-configure",
            "held-take-reply-recv-bind-sender", "held-take-reply-recv-resume-sender",
            "held-take-reply-recv-server-waits-sender",
            "held-take-reply-recv-sender-wakes-server", "held-take-reply-recv-sender-sends",
            "held-take-reply-recv", "held-take-reply-recv-suspend-sender",
            "held-take-reply-recv-sender-delete",
            "held-take-reply-recv-sender-context-delete", "held-take-reply-recv-server-receives-again",
            "held-take-reply-recv-partner-wakes-server", "held-take-reply-recv-partner-waits",
            "held-take-reply-recv-suspend-partner", "held-take-reply-recv-carved-delete",
            "held-take-reply-recv-server-resumes-root-again",
            "held-take-reply-recv-server-suspends", "held-take-reply-recv-unbind",
            "held-take-reply-recv-server-delete",
            "untyped-retype-held-take-reply-recv-long-server",
            "held-take-reply-recv-long-server-set-space",
            "held-take-reply-recv-long-server-set-priority",
            "held-take-reply-recv-long-server-ipc-buffer",
            "held-take-reply-recv-long-configure", "held-take-reply-recv-long-bind-server",
            "held-take-reply-recv-long-resume-server",
            "held-take-reply-recv-long-root-parks-for-server",
            "held-take-reply-recv-long-server-resumes-root",
            "held-take-reply-recv-long-server-receives",
            "held-take-reply-recv-long-server-made-passive",
            "held-take-reply-recv-long-bind-partner", "held-take-reply-recv-long-resume",
            "held-take-reply-recv-long-root-parks", "held-take-reply-recv-long-partner-calls",
            "untyped-retype-held-take-reply-recv-long-context",
            "held-take-reply-recv-long-carved-configure",
            "held-take-reply-recv-long-bind-lender",
            "untyped-retype-held-take-reply-recv-long-sender",
            "held-take-reply-recv-long-sender-set-space",
            "held-take-reply-recv-long-sender-set-priority",
            "untyped-retype-held-take-reply-recv-long-sender-context",
            "held-take-reply-recv-long-sender-context-configure",
            "held-take-reply-recv-long-bind-sender",
            "held-take-reply-recv-long-resume-sender",
            "held-take-reply-recv-long-server-waits-sender",
            "held-take-reply-recv-long-sender-wakes-server",
            "held-take-reply-recv-long-sender-sends", "held-take-reply-recv-long",
            "held-take-reply-recv-long-suspend-sender",
            "held-take-reply-recv-long-sender-delete",
            "held-take-reply-recv-long-sender-context-delete",
            "held-take-reply-recv-long-server-receives-again",
            "held-take-reply-recv-long-partner-wakes-server",
            "held-take-reply-recv-long-partner-waits",
            "held-take-reply-recv-long-suspend-partner",
            "held-take-reply-recv-long-carved-delete",
            "held-take-reply-recv-long-server-resumes-root-again",
            "held-take-reply-recv-long-server-suspends", "held-take-reply-recv-long-unbind",
            "held-take-reply-recv-long-server-delete",
            "untyped-retype-held-take-reply-recv-installs-cap-server",
            "held-take-reply-recv-installs-cap-server-set-space",
            "held-take-reply-recv-installs-cap-server-set-priority",
            "held-take-reply-recv-installs-cap-server-ipc-buffer",
            "held-take-reply-recv-installs-cap-configure",
            "held-take-reply-recv-installs-cap-bind-server",
            "held-take-reply-recv-installs-cap-resume-server",
            "held-take-reply-recv-installs-cap-root-parks-for-server",
            "held-take-reply-recv-installs-cap-server-resumes-root",
            "held-take-reply-recv-installs-cap-server-receives",
            "held-take-reply-recv-installs-cap-server-made-passive",
            "held-take-reply-recv-installs-cap-bind-partner",
            "held-take-reply-recv-installs-cap-resume",
            "held-take-reply-recv-installs-cap-root-parks",
            "held-take-reply-recv-installs-cap-partner-calls",
            "untyped-retype-held-take-reply-recv-installs-cap-context",
            "held-take-reply-recv-installs-cap-carved-configure",
            "held-take-reply-recv-installs-cap-bind-lender",
            "untyped-retype-held-take-reply-recv-installs-cap-sender",
            "held-take-reply-recv-installs-cap-sender-set-space",
            "held-take-reply-recv-installs-cap-sender-set-priority",
            "untyped-retype-held-take-reply-recv-installs-cap-sender-context",
            "held-take-reply-recv-installs-cap-sender-context-configure",
            "held-take-reply-recv-installs-cap-bind-sender",
            "held-take-reply-recv-installs-cap-resume-sender",
            "held-take-reply-recv-installs-cap-server-waits-sender",
            "held-take-reply-recv-installs-cap-sender-wakes-server",
            "held-take-reply-recv-installs-cap-sender-sends",
            "held-take-reply-recv-installs-cap",
            "held-take-reply-recv-installs-cap-installed-signal",
            "held-take-reply-recv-installs-cap-installed-wait",
            "held-take-reply-recv-installs-cap-installed-delete",
            "held-take-reply-recv-installs-cap-suspend-sender",
            "held-take-reply-recv-installs-cap-sender-delete",
            "held-take-reply-recv-installs-cap-sender-context-delete",
            "held-take-reply-recv-installs-cap-server-receives-again",
            "held-take-reply-recv-installs-cap-partner-wakes-server",
            "held-take-reply-recv-installs-cap-partner-waits",
            "held-take-reply-recv-installs-cap-suspend-partner",
            "held-take-reply-recv-installs-cap-carved-delete",
            "held-take-reply-recv-installs-cap-server-resumes-root-again",
            "held-take-reply-recv-installs-cap-server-suspends",
            "held-take-reply-recv-installs-cap-unbind",
            "held-take-reply-recv-installs-cap-server-delete",
            "untyped-retype-held-take-long-reply-recv-installs-cap-server",
            "held-take-long-reply-recv-installs-cap-server-set-space",
            "held-take-long-reply-recv-installs-cap-server-set-priority",
            "held-take-long-reply-recv-installs-cap-server-ipc-buffer",
            "held-take-long-reply-recv-installs-cap-configure",
            "held-take-long-reply-recv-installs-cap-bind-server",
            "held-take-long-reply-recv-installs-cap-resume-server",
            "held-take-long-reply-recv-installs-cap-root-parks-for-server",
            "held-take-long-reply-recv-installs-cap-server-resumes-root",
            "held-take-long-reply-recv-installs-cap-server-receives",
            "held-take-long-reply-recv-installs-cap-server-made-passive",
            "held-take-long-reply-recv-installs-cap-bind-partner",
            "held-take-long-reply-recv-installs-cap-resume",
            "held-take-long-reply-recv-installs-cap-root-parks",
            "held-take-long-reply-recv-installs-cap-partner-calls",
            "untyped-retype-held-take-long-reply-recv-installs-cap-context",
            "held-take-long-reply-recv-installs-cap-carved-configure",
            "held-take-long-reply-recv-installs-cap-bind-lender",
            "untyped-retype-held-take-long-reply-recv-installs-cap-sender",
            "held-take-long-reply-recv-installs-cap-sender-set-space",
            "held-take-long-reply-recv-installs-cap-sender-set-priority",
            "untyped-retype-held-take-long-reply-recv-installs-cap-sender-context",
            "held-take-long-reply-recv-installs-cap-sender-context-configure",
            "held-take-long-reply-recv-installs-cap-bind-sender",
            "held-take-long-reply-recv-installs-cap-resume-sender",
            "held-take-long-reply-recv-installs-cap-server-waits-sender",
            "held-take-long-reply-recv-installs-cap-sender-wakes-server",
            "held-take-long-reply-recv-installs-cap-sender-sends",
            "held-take-long-reply-recv-installs-cap",
            "held-take-long-reply-recv-installs-cap-installed-signal",
            "held-take-long-reply-recv-installs-cap-installed-wait",
            "held-take-long-reply-recv-installs-cap-installed-delete",
            "held-take-long-reply-recv-installs-cap-suspend-sender",
            "held-take-long-reply-recv-installs-cap-sender-delete",
            "held-take-long-reply-recv-installs-cap-sender-context-delete",
            "held-take-long-reply-recv-installs-cap-server-receives-again",
            "held-take-long-reply-recv-installs-cap-partner-wakes-server",
            "held-take-long-reply-recv-installs-cap-partner-waits",
            "held-take-long-reply-recv-installs-cap-suspend-partner",
            "held-take-long-reply-recv-installs-cap-carved-delete",
            "held-take-long-reply-recv-installs-cap-server-resumes-root-again",
            "held-take-long-reply-recv-installs-cap-server-suspends",
            "held-take-long-reply-recv-installs-cap-unbind",
            "held-take-long-reply-recv-installs-cap-server-delete",
            "suspend-queued-tcb", "suspend-recv-partner-receives",
            "suspend-recv-configure-partner",
            "suspend-recv-bind-partner",
            # WS-SX SX8: reply_pop's held arm, to a bound lender.
            # WS-SX SX25: the held arm under a reply-receive, each shape in place.
            "suspend-recv-resume", "suspend-recv-root-receives", "suspend-recv-wake-root",
            "suspend-reply-partner-calls",
            "suspend-reply-configure-partner",
            "suspend-reply-bind-partner", "suspend-reply-resume",
            "suspend-reply-root-receives", "suspend-send-partner-sends",
            "suspend-send-configure-partner",
            "suspend-send-bind-partner", "suspend-send-resume",
            "suspend-send-root-receives", "suspend-send-wake-root",
            "suspend-wait-partner-waits",
            "suspend-wait-configure-partner",
            "suspend-wait-bind-partner", "suspend-wait-resume", "suspend-wait-root-receives",
            "suspend-wait-wake-root", "suspended-tcb-delete", "tcb-bind-notification",
            "tcb-resume", "tcb-resume-bound", "tcb-resume-postpone", "tcb-set-affinity",
            "tcb-set-affinity-running", "set-space-fault-handler-cleared",
            "set-space-fault-handler-not-endpoint", "tcb-set-timeout-endpoint",
            "tcb-set-timeout-endpoint-not-endpoint", "tcb-set-timeout-endpoint-no-cap",
            "tcb-set-timeout-endpoint-cleared", "tcb-set-ipc-buffer",
            "tcb-read-registers", "tcb-read-registers-range", "tcb-read-registers-no-count",
            "tcb-write-registers", "tcb-write-registers-short", "tcb-write-registers-no-count",
            "tcb-copy-registers", "tcb-copy-registers-into-caller",
            "tcb-copy-registers-no-source",
            "tcb-set-mc-priority", "tcb-set-priority", "tcb-set-space", "tcb-suspend",
            "tcb-suspend-bound", "tcb-suspend-receive-blocked",
            "suspend-recv-unbind-partner", "tcb-suspend-release-queued",
            "tcb-suspend-reply-blocked",
            "suspend-reply-unbind-partner", "tcb-suspend-reply-donated",
            "tcb-suspend-send-blocked",
            "suspend-send-unbind-partner", "tcb-suspend-wait-blocked",
            "suspend-wait-unbind-partner", "tcb-suspend-waiting",
            "tcb-unbind-notification", "third-bind-partner", "third-configure",
            "third-reply-cap-mint",
            "untyped-retype-third-server-context", "third-server-context-configure",
            "third-bind-server", "third-resume-server", "third-root-parks-for-server",
            "third-server-restarts-root", "head-server-receives",
            "third-server-context-delete", "head-root-resumes-partner", "third-root-parks",
            "head-partner-calls", "head-server-resumes-root", "head-server-waits",
            "third-tcb-set-priority", "third-tcb-set-space", "third-unbind", "timer-tick",
            "unbound-tcb-delete", "unknown-syscall-delivered",
            "unknown-syscall-delivered-to-reply", "unknown-syscall-plain-reply", "unknown-syscall-reply",
            "unknown-syscall-resume", "unknown-syscall-suspends",
            "untyped-retype-bound-notification", "untyped-retype-bound-tcb",
            "untyped-retype-busy-endpoint", "untyped-retype-busy-notification",
            "untyped-retype-busy-reply", 
            "untyped-retype-cnode", "untyped-retype-endpoint",
            "untyped-retype-frame", "untyped-retype-into-cnode",
            "untyped-retype-notification", "untyped-retype-orphan-recv-reply",
            "untyped-retype-orphan-recv-server", "untyped-retype-orphan-server-reply",
            "untyped-retype-orphan-top", "untyped-retype-orphan-top-reply",
            "untyped-retype-page-table-1", "untyped-retype-page-table-2",
            "untyped-retype-page-table-3", "untyped-retype-populated-cnode",
            "untyped-retype-queue-endpoint",
            "queue-bind-top", "untyped-retype-queued-tcb",
            "untyped-retype-region-exhausted",
            "untyped-retype-reply", "untyped-retype-sc-thread", "untyped-retype-sched-context",
            "untyped-retype-shared-tcb", "untyped-retype-slot-occupied",
            "untyped-retype-space-cnode",
            "untyped-retype-spaced-tcb", "untyped-retype-stack-context",
            "untyped-retype-stack-server", "untyped-retype-stack-server-reply",
            "untyped-retype-stack-top", "untyped-retype-stack-top-reply",
            "untyped-retype-stashed-reply", "untyped-retype-tcb", "untyped-retype-third-reply",
            "untyped-retype-third-tcb", "untyped-retype-untyped",
            "untyped-retype-vspace-root", "untyped-retype-waited-reply",
            "upper-notification-delete", "user-exception-delivered",
            "user-exception-delivered-to-reply", "user-exception-plain-reply", "user-exception-reply",
            "user-exception-resume", "user-exception-suspends", "vm-fault-data-delivered",
            "vm-fault-data-delivered-to-reply", "vm-fault-data-plain-reply",
            "vm-fault-data-reply", "vm-fault-data-resume", "vm-fault-data-suspends",
            "vm-fault-instruction-delivered", "vm-fault-instruction-delivered-to-reply",
            "vm-fault-instruction-plain-reply", "vm-fault-instruction-reply",
            "vm-fault-instruction-resume", "vm-fault-instruction-suspends", "vm-fault-queued",
            "vspace-map", "vspace-map-again", "vspace-map-copy", "vspace-map-moved",
            "vspace-map-no-leaf-table",
            # WS-SX SX53.3 part 3.7.2: one refusal of each kind a compiled
            # arm answers in place, each a reading held to 0 (the arm reads
            # the refusal from the state and never runs the specification).
            "cspace-move-source-empty", "cspace-move-occupied", "cspace-copy-occupied",
            "cspace-revoke-empty", "cspace-mint-occupied", "mint-reply-cap-occupied",
            "tcb-bind-notification-already-bound", "tcb-unbind-notification-unbound",
            "tcb-set-space-running", "sched-context-bind-already-bound",
            "sched-context-unbind-object-notification-unbound",
            "sched-context-bind-notification-already-bound",
            "vspace-map-unaligned", "vspace-map-below-window",
            "vspace-unify-instruction-unmapped", "asid-control-make-pool-empty-untyped",
            "irq-control-get-occupied", "irq-handler-set-notification-endpoint",
            "untyped-retype-page-table-present", "page-table-map-levels-present",
            "page-table-present-delete", "cspace-copy-source-empty",
            "cspace-mint-source-empty", "vspace-remap-other-address",
            "untyped-retype-upper-cnode", "cspace-copy-flow-refused",
            "cspace-mint-flow-refused", "upper-cnode-delete",
            "vspace-unify-instruction",
            "vspace-clean-data", "vspace-invalidate-data", "vspace-clean-invalidate-data",
            "page-clean-data", "page-invalidate-data", "page-clean-invalidate-data",
            "page-unify-instruction", "page-get-address", "untyped-describe",
            "cnode-slot-occupied", "cnode-slot-occupied-past-end", "vspace-unmap", "vspace-unmap-first",
            "vspace-root-delete", "vspace-unmap-moved", "vspace-map-beneath", "vspace-unmap-stale", "wait-blocks", "wait-on-carved", "wait-pending",
            "waited-partner-calls", "waited-reply-cap-mint", "waited-root-waits",
            "untyped-retype-waited-helper-context", "waited-helper-context-configure",
            "waited-bind-server", "waited-partner-unbinds-server", "waited-helper-context-delete",
            "waited-server-delete", "waited-server-receives", "waited-server-resumes-partner",
            "waited-server-waits", "waited-server-wakes-root", "waited-wake-server", "yield",
            # The long, short-argument and refused forms the register file
            # routes past the named syscalls.
            "bad-message-info", "high-message-info", "invocation-long-message",
            "sched-context-configure-long", "signal-long-message",
            "wait-long-message", "yield-long-message",
            # The IPC buffer the validator refuses for crossing its page, and the
            # full-length forms with the buffer in its frame's last 1024 bytes.
            "half-aligned-ipc-buffer",
            "tail-partner-ipc-buffer", "tail-partner-ipc-buffer-back",
            "tail-root-ipc-buffer", "tail-root-ipc-buffer-back",
            "tail-send-bind-partner", "tail-send-configure",
            "tail-send-partner-yield", "tail-send-resume-partner",
            "tail-send-root-receives", "tail-send-suspend", "tail-send-to-receiver",
            "tail-send-unbind", "signal-tail-buffer", "wait-tail-buffer",
            "tail-call-configure-partner",
            "tail-call-bind-partner",
            "tail-call-resume", "tail-call-root-receives", "tail-call-to-receiver",
            "tail-call-suspend",
            "tail-call-unbind-partner",
            "tail-call-again-configure-partner",
            "tail-call-again-bind-partner", "tail-call-resume-again", "tail-call-blocks",
            "tail-call-partner-takes", "tail-call-partner-replies", "tail-call-partner-yield",
            "tail-call-suspend-again",
            "tail-call-again-unbind-partner",
            "tail-send-blocks-configure-partner",
            "tail-send-blocks-bind-partner", "tail-send-blocks-resume", "tail-send-blocks",
            "short-call-take-configure-partner",
            "short-call-take-bind-partner",
            "short-call-take-resume", "short-call-blocks", "short-call-partner-takes",
            "short-call-partner-replies", "short-call-partner-yield", "short-call-take-suspend",
            "short-call-take-unbind-partner",
            "tail-send-partner-takes", "tail-send-blocks-partner-yield",
            "tail-send-blocks-suspend",
            "tail-send-blocks-unbind-partner",
            "tail-reply-recv-configure-partner",
            "tail-reply-recv-bind-partner", "tail-reply-recv-resume",
            "tail-reply-recv-call", "tail-reply-recv-takes", "tail-reply-recv-blocks",
            "tail-reply-recv-suspend",
            "tail-reply-recv-unbind-partner",
            "reply-recv-extra-cap-skips-reply-configure-partner",
            "reply-recv-extra-cap-skips-reply-bind-partner",
            "reply-recv-extra-cap-skips-reply-resume", "reply-recv-extra-cap-skips-reply",
            "reply-recv-extra-cap-skips-reply-partner-sends",
            "reply-recv-extra-cap-skips-reply-partner-receives",
            "reply-recv-extra-cap-skips-reply-suspend",
            "reply-recv-extra-cap-skips-reply-unbind-partner",
            "caps-send-blocks-configure-partner",
            "caps-send-blocks-bind-partner",
            # Capability-carrying sends and calls that block.
            "caps-send-blocks-resume", "caps-send-blocks", "caps-send-blocks-suspend-root",
            "caps-send-blocks-resume-root", "caps-send-blocks-suspend",
            "caps-send-blocks-unbind-partner",
            "caps-long-send-blocks-configure-partner",
            "caps-long-send-blocks-bind-partner",
            "caps-long-send-blocks-resume", "caps-long-send-blocks",
            "caps-long-send-blocks-suspend-root", "caps-long-send-blocks-resume-root",
            "caps-long-send-blocks-suspend",
            "caps-long-send-blocks-unbind-partner",
            "caps-call-blocks-configure-partner",
            "caps-call-blocks-bind-partner", "caps-call-blocks-resume", "caps-call-blocks",
            "caps-call-blocks-suspend-root", "caps-call-blocks-resume-root",
            "caps-call-blocks-suspend",
            "caps-call-blocks-unbind-partner",
            "caps-long-call-blocks-configure-partner",
            "caps-long-call-blocks-bind-partner", "caps-long-call-blocks-resume",
            "caps-long-call-blocks", "caps-long-call-blocks-suspend-root",
            "caps-long-call-blocks-resume-root", "caps-long-call-blocks-suspend",
            "caps-long-call-blocks-unbind-partner",
            "caps-send-rendezvous-configure-partner",
            "caps-send-rendezvous-bind-partner",
            # Capability-carrying rendezvous into a closed receive window.
            "caps-send-rendezvous-resume", "caps-send-rendezvous-root-receives",
            "caps-send-rendezvous-to-receiver", "caps-send-rendezvous-yield",
            "caps-send-rendezvous-suspend",
            "caps-send-rendezvous-unbind-partner",
            "caps-three-send-rendezvous-configure-partner",
            "caps-three-send-rendezvous-bind-partner", "caps-three-send-rendezvous-resume",
            "caps-three-send-rendezvous-root-receives",
            "caps-three-send-rendezvous-to-receiver", "caps-three-send-rendezvous-yield",
            "caps-three-send-rendezvous-suspend",
            "caps-three-send-rendezvous-unbind-partner",
            "caps-call-rendezvous-configure-partner",
            "caps-call-rendezvous-bind-partner", "caps-call-rendezvous-resume",
            "caps-call-rendezvous-root-receives", "caps-call-rendezvous-to-receiver",
            "caps-call-rendezvous-suspend",
            "caps-call-rendezvous-unbind-partner",
            "caps-three-call-rendezvous-configure-partner",
            "caps-three-call-rendezvous-bind-partner", "caps-three-call-rendezvous-resume",
            "caps-three-call-rendezvous-root-receives",
            "caps-three-call-rendezvous-to-receiver", "caps-three-call-rendezvous-suspend",
            "caps-three-call-rendezvous-unbind-partner",
            "caps-install-send-configure-partner",
            "caps-install-send-bind-partner",
            "caps-install-send-resume", "caps-install-send-root-receives",
            "caps-install-send-to-receiver", "caps-install-send-yield",
            "caps-install-send-suspend",
            "caps-install-send-unbind-partner", "caps-install-send-delete",
            "caps-unwrap-send-configure-partner",
            "caps-unwrap-send-bind-partner", "caps-unwrap-send-resume",
            "caps-unwrap-send-root-receives", "caps-unwrap-send-to-receiver",
            "caps-unwrap-send-yield", "caps-unwrap-send-suspend",
            "caps-unwrap-send-unbind-partner",
            "caps-three-install-send-configure-partner",
            "caps-three-install-send-bind-partner",
            "caps-three-install-send-resume", "caps-three-install-send-root-receives",
            "caps-three-install-send-to-receiver", "caps-three-install-send-yield",
            "caps-three-install-send-suspend",
            "caps-three-install-send-unbind-partner", "caps-three-install-send-delete",
            "caps-occupied-slot-send-configure-partner",
            "caps-occupied-slot-send-bind-partner",
            "caps-occupied-slot-send-resume", "caps-occupied-slot-send-root-receives",
            "caps-occupied-slot-send-to-receiver", "caps-occupied-slot-send-yield",
            "caps-occupied-slot-send-suspend",
            "caps-occupied-slot-send-unbind-partner",
            "caps-invalid-path-send-configure-partner",
            "caps-invalid-path-send-bind-partner", "caps-invalid-path-send-resume",
            "caps-invalid-path-send-root-receives", "caps-invalid-path-send-to-receiver",
            "caps-invalid-path-send-yield", "caps-invalid-path-send-suspend",
            "caps-invalid-path-send-unbind-partner",
            "caps-no-grant-send-mint",
            "caps-no-grant-send-configure-partner",
            "caps-no-grant-send-bind-partner", "caps-no-grant-send-resume",
            "caps-no-grant-send-root-receives", "caps-no-grant-send-to-receiver",
            "caps-no-grant-send-yield", "caps-no-grant-send-suspend",
            "caps-no-grant-send-unbind-partner",
            "caps-no-grant-send-delete",
            "caps-install-call-configure-partner",
            "caps-install-call-bind-partner",
            "caps-install-call-resume", "caps-install-call-root-receives",
            "caps-install-call-to-receiver", "caps-install-call-suspend",
            "caps-install-call-unbind-partner",
            "caps-install-call-delete",
            "caps-unwrap-call-configure-partner",
            "caps-unwrap-call-bind-partner", "caps-unwrap-call-resume",
            "caps-unwrap-call-root-receives", "caps-unwrap-call-to-receiver",
            "caps-unwrap-call-suspend",
            "caps-unwrap-call-unbind-partner",
            "caps-occupied-slot-call-configure-partner",
            "caps-occupied-slot-call-bind-partner", "caps-occupied-slot-call-resume",
            "caps-occupied-slot-call-root-receives", "caps-occupied-slot-call-to-receiver",
            "caps-occupied-slot-call-suspend",
            "caps-occupied-slot-call-unbind-partner",
            "caps-install-take-configure-partner",
            "caps-install-take-bind-partner", "caps-install-take-resume",
            "caps-install-take-send-blocks", "caps-install-take-partner-takes",
            "caps-install-take-partner-yield", "caps-install-take-suspend",
            "caps-install-take-unbind-partner",
            "caps-install-take-delete",
            "caps-unwrap-take-configure-partner",
            "caps-unwrap-take-bind-partner", "caps-unwrap-take-resume",
            "caps-unwrap-take-send-blocks", "caps-unwrap-take-partner-takes",
            "caps-unwrap-take-partner-yield", "caps-unwrap-take-suspend",
            "caps-unwrap-take-unbind-partner",
            "caps-install-call-take-configure-partner",
            "caps-install-call-take-bind-partner",
            "caps-install-call-take-resume", "caps-install-call-take-blocks",
            "caps-install-call-take-partner-takes",
            "caps-install-call-take-partner-replies",
            "caps-install-call-take-partner-yield",
            "caps-install-call-take-suspend",
            "caps-install-call-take-unbind-partner", "caps-install-call-take-delete",
            "caps-unwrap-call-take-configure-partner",
            "caps-unwrap-call-take-bind-partner",
            "caps-unwrap-call-take-resume", "caps-unwrap-call-take-blocks",
            "caps-unwrap-call-take-partner-takes",
            "caps-unwrap-call-take-partner-replies",
            "caps-unwrap-call-take-partner-yield",
            "caps-unwrap-call-take-suspend",
            "caps-unwrap-call-take-unbind-partner",
            "caps-take-configure-partner",
            "caps-take-bind-partner",
            "caps-take-resume", "caps-take-send-blocks", "caps-take-partner-takes",
            "caps-take-partner-yield", "caps-take-suspend",
            "caps-take-unbind-partner",
            "grant-reply-configure-partner",
            "grant-reply-bind-partner",
            # Granting replies to a caller whose buffer names an empty receive slot.
            "grant-reply-resume", "grant-reply-root-receives", "grant-reply-partner-calls",
            "grant-reply-recv", "grant-reply-partner-calls-again", "grant-reply",
            "grant-reply-cap-root-receives", "grant-reply-cap-partner-calls",
            "grant-reply-installs-cap",
            "grant-reply-installed-signal", "grant-reply-installed-wait",
            "grant-reply-installed-delete", "grant-reply-suspend",
            "grant-reply-unbind-partner",
            "caps-long-install-send-configure-partner",
            "caps-long-install-send-bind-partner",
            # The install and unwrap forms at the longest message.
            "caps-long-install-send-resume", "caps-long-install-send-root-receives",
            "caps-long-install-send-to-receiver", "caps-long-install-send-yield",
            "caps-long-install-send-suspend",
            "caps-long-install-send-unbind-partner", "caps-long-install-send-delete",
            "caps-long-unwrap-send-configure-partner",
            "caps-long-unwrap-send-bind-partner",
            "caps-long-unwrap-send-resume", "caps-long-unwrap-send-root-receives",
            "caps-long-unwrap-send-to-receiver", "caps-long-unwrap-send-yield",
            "caps-long-unwrap-send-suspend",
            "caps-long-unwrap-send-unbind-partner",
            "caps-long-install-call-configure-partner",
            "caps-long-install-call-bind-partner", "caps-long-install-call-resume",
            "caps-long-install-call-root-receives", "caps-long-install-call-to-receiver",
            "caps-long-install-call-suspend",
            "caps-long-install-call-unbind-partner", "caps-long-install-call-delete",
            "caps-long-unwrap-call-configure-partner",
            "caps-long-unwrap-call-bind-partner",
            "caps-long-unwrap-call-resume", "caps-long-unwrap-call-root-receives",
            "caps-long-unwrap-call-to-receiver", "caps-long-unwrap-call-suspend",
            "caps-long-unwrap-call-unbind-partner",
            "caps-long-install-take-configure-partner",
            "caps-long-install-take-bind-partner",
            "caps-long-install-take-resume", "caps-long-install-take-send-blocks",
            "caps-long-install-take-partner-takes", "caps-long-install-take-partner-yield",
            "caps-long-install-take-suspend",
            "caps-long-install-take-unbind-partner", "caps-long-install-take-delete",
            "caps-long-unwrap-take-configure-partner",
            "caps-long-unwrap-take-bind-partner",
            "caps-long-unwrap-take-resume", "caps-long-unwrap-take-send-blocks",
            "caps-long-unwrap-take-partner-takes", "caps-long-unwrap-take-partner-yield",
            "caps-long-unwrap-take-suspend",
            "caps-long-unwrap-take-unbind-partner",
            "caps-long-install-call-take-configure-partner",
            "caps-long-install-call-take-bind-partner", "caps-long-install-call-take-resume",
            "caps-long-install-call-take-blocks", "caps-long-install-call-take-partner-takes",
            "caps-long-install-call-take-partner-replies",
            "caps-long-install-call-take-partner-yield", "caps-long-install-call-take-suspend",
            "caps-long-install-call-take-unbind-partner",
            "caps-long-install-call-take-delete",
            "caps-long-unwrap-call-take-configure-partner",
            "caps-long-unwrap-call-take-bind-partner", "caps-long-unwrap-call-take-resume",
            "caps-long-unwrap-call-take-blocks", "caps-long-unwrap-call-take-partner-takes",
            "caps-long-unwrap-call-take-partner-replies",
            "caps-long-unwrap-call-take-partner-yield", "caps-long-unwrap-call-take-suspend",
            "caps-long-unwrap-call-take-unbind-partner",
            # Installing replies at the longest message, on a donated reply object
            # and to a caller recording no server.
            "grant-long-reply-root-receives", "grant-long-reply-partner-calls",
            "grant-long-reply-installs-cap", "grant-long-reply-installed-signal",
            "grant-long-reply-installed-wait", "grant-long-reply-installed-delete",
            "untyped-retype-donated-reply-caps-server", "donated-reply-caps-server-set-space",
            "donated-reply-caps-server-set-priority", "donated-reply-caps-server-ipc-buffer",
            "donated-reply-caps-configure", "donated-reply-caps-bind-server",
            "donated-reply-caps-resume-server", "donated-reply-caps-root-parks-for-server",
            "donated-reply-caps-server-resumes-root", "donated-reply-caps-server-receives",
            "donated-reply-caps-server-made-passive",
            "donated-reply-caps-bind-partner",
            "donated-reply-caps-resume", "donated-reply-caps-root-parks",
            "donated-reply-caps-partner-calls", "donated-reply-installs-cap",
            "donated-reply-installed-signal", "donated-reply-installed-wait",
            "donated-reply-installed-delete", "donated-reply-caps-suspend-server",
            "donated-reply-caps-resume-root", "donated-reply-caps-suspend",
            "donated-reply-caps-unbind", "donated-reply-caps-server-delete",
            "untyped-retype-unheld-caps-server",
            "unheld-caps-server-set-space", "unheld-caps-server-set-priority",
            "untyped-retype-unheld-caps-reply", "unheld-caps-reply-cap-mint",
            "untyped-retype-unheld-caps-server-context",
            "unheld-caps-server-context-configure", "unheld-caps-bind-server",
            "unheld-caps-resume-server", "unheld-caps-root-parks-for-server",
            "unheld-caps-server-restarts-root", "unheld-caps-server-receives",
            "unheld-caps-server-context-delete", "unheld-caps-root-resumes-partner",
            "unheld-caps-root-parks", "unheld-caps-partner-calls",
            "unheld-caps-server-resumes-root", "unheld-caps-server-waits",
            "unheld-caps-server-delete",
            "unheld-reply-installs-cap", "unheld-reply-installed-signal",
            "unheld-reply-installed-wait", "unheld-reply-installed-delete",
            "unheld-caps-suspend-partner", "unheld-caps-reply-cap-delete",
            "unheld-caps-reply-delete",
            # Granting reply-receives whose reply leg installs: blocking, at the
            # longest message, on a donated reply object and to a caller
            # recording no server.
            "grant-reply-recv-cap-root-receives", "grant-reply-recv-cap-partner-calls",
            "grant-reply-recv-cap-installs-cap", "grant-reply-recv-cap-installed-signal",
            "grant-reply-recv-cap-installed-wait", "grant-reply-recv-cap-installed-delete",
            "grant-reply-recv-cap-partner-calls-again", "grant-reply-recv-cap-root-replies",
            "grant-long-reply-recv-cap-root-receives",
            "grant-long-reply-recv-cap-partner-calls", "grant-long-reply-recv-cap-installs-cap",
            "grant-long-reply-recv-cap-installed-signal",
            "grant-long-reply-recv-cap-installed-wait",
            "grant-long-reply-recv-cap-installed-delete",
            "grant-long-reply-recv-cap-partner-calls-again",
            "grant-long-reply-recv-cap-root-replies", 
            "untyped-retype-unheld-recv-caps-server",
            "unheld-recv-caps-server-set-space", "unheld-recv-caps-server-set-priority",
            "untyped-retype-unheld-recv-caps-reply", "unheld-recv-caps-reply-cap-mint",
            "untyped-retype-unheld-recv-caps-server-context",
            "unheld-recv-caps-server-context-configure", "unheld-recv-caps-bind-server",
            "unheld-recv-caps-resume-server", "unheld-recv-caps-root-parks-for-server",
            "unheld-recv-caps-server-restarts-root", "unheld-recv-caps-server-receives",
            "unheld-recv-caps-server-context-delete", "unheld-recv-caps-root-resumes-partner",
            "unheld-recv-caps-root-parks", "unheld-recv-caps-partner-calls",
            "unheld-recv-caps-server-resumes-root", "unheld-recv-caps-server-waits",
            "unheld-recv-caps-server-delete",
            "unheld-reply-recv-installs-cap", "unheld-reply-recv-installed-signal",
            "unheld-reply-recv-installed-wait", "unheld-reply-recv-installed-delete",
            "unheld-recv-caps-partner-wakes-root", "unheld-recv-caps-partner-waits",
            "unheld-recv-caps-suspend-partner", "unheld-recv-caps-reply-cap-delete",
            "unheld-recv-caps-reply-delete",
            # A reply-receive whose receive leg meets a queued sender, the long
            # donated and unheld reply-receives, and a capability fault answered
            # by a long reply and a long reply-receive.
            "cap-fault-delivered-to-long-reply", "cap-fault-delivered-to-long-reply-recv",
            "cap-fault-long-reply", "cap-fault-long-reply-recv",
            "cap-fault-delivered-to-take-reply-recv", "cap-fault-take-reply-recv",
            "queued-sender-caps-installed-delete",
            "queued-sender-caps-installed-signal", "queued-sender-caps-installed-wait",
            "queued-sender-caps-partner-calls", "queued-sender-caps-reply-recv-installs-cap",
            "queued-sender-caps-configure-partner",
            "queued-sender-caps-bind-partner",
            "queued-sender-caps-resume-partner", "queued-sender-caps-resume-sender",
            "queued-sender-caps-root-receives", "queued-sender-caps-root-waits",
            "queued-sender-caps-sender-sends", "queued-sender-caps-sender-wakes-root",
            "queued-sender-caps-suspend-partner",
            "queued-sender-caps-unbind-partner", "queued-sender-caps-suspend-sender",
            "queued-sender-delete",
            "queued-sender-sender-context-delete", "queued-sender-partner-calls", "queued-sender-reply-recv",
            "queued-sender-requeue-priority",
            "queued-sender-configure-partner",
            "queued-sender-bind-partner",
            "queued-sender-resume-partner",
            "untyped-retype-queued-sender-sender-context",
            "queued-sender-sender-context-configure", "queued-sender-bind-sender", "queued-sender-resume-sender",
            "queued-sender-root-receives", "queued-sender-root-waits",
            "queued-sender-sender-sends", "queued-sender-sender-wakes-root",
            "queued-sender-set-priority", "queued-sender-set-space",
            "queued-sender-suspend-partner",
            "queued-sender-unbind-partner", "queued-sender-suspend-sender",
            "queued-sender-long-caps-installed-delete", "queued-sender-long-caps-installed-signal",
            "queued-sender-long-caps-installed-wait", "queued-sender-long-caps-partner-calls",
            "queued-sender-long-caps-reply-recv-installs-cap",
            "queued-sender-long-caps-configure-partner",
            "queued-sender-long-caps-bind-partner", "queued-sender-long-caps-resume-partner",
            "queued-sender-long-caps-resume-sender", "queued-sender-long-caps-root-receives",
            "queued-sender-long-caps-root-waits", "queued-sender-long-caps-sender-sends",
            "queued-sender-long-caps-sender-wakes-root", "queued-sender-long-caps-suspend-partner",
            "queued-sender-long-caps-unbind-partner",
            "queued-sender-long-caps-suspend-sender", "queued-sender-long-partner-calls",
            "queued-sender-long-reply-recv",
            "queued-sender-long-configure-partner",
            "queued-sender-long-bind-partner", "queued-sender-long-resume-partner",
            "queued-sender-long-resume-sender", "queued-sender-long-root-receives",
            "queued-sender-long-root-waits", "queued-sender-long-sender-sends",
            "queued-sender-long-sender-wakes-root", "queued-sender-long-suspend-partner",
            "queued-sender-long-unbind-partner",
            "queued-sender-long-suspend-sender",
            "unheld-long-recv-caps-installed-delete", "unheld-long-recv-caps-installed-signal",
            "unheld-long-recv-caps-installed-wait", 
            "unheld-long-recv-caps-partner-waits", "unheld-long-recv-caps-partner-wakes-root",
            "unheld-long-recv-caps-reply-cap-delete", "unheld-long-recv-caps-reply-cap-mint",
            "unheld-long-recv-caps-reply-delete",
            "untyped-retype-unheld-long-recv-caps-server-context",
            "unheld-long-recv-caps-server-context-configure",
            "unheld-long-recv-caps-bind-server", "unheld-long-recv-caps-resume-server",
            "unheld-long-recv-caps-root-parks-for-server",
            "unheld-long-recv-caps-server-restarts-root",
            "unheld-long-recv-caps-server-receives",
            "unheld-long-recv-caps-server-context-delete",
            "unheld-long-recv-caps-root-resumes-partner", "unheld-long-recv-caps-root-parks",
            "unheld-long-recv-caps-partner-calls", "unheld-long-recv-caps-server-resumes-root",
            "unheld-long-recv-caps-server-waits",
            "unheld-long-recv-caps-server-delete",
            "unheld-long-recv-caps-server-set-priority",
            "unheld-long-recv-caps-server-set-space", 
            "unheld-long-recv-caps-suspend-partner",
            "unheld-long-recv-partner-waits",
            "unheld-long-recv-partner-wakes-root", "unheld-long-recv-reply-cap-delete",
            "unheld-long-recv-reply-cap-mint", "unheld-long-recv-reply-delete",
            "untyped-retype-unheld-long-recv-server-context",
            "unheld-long-recv-server-context-configure", "unheld-long-recv-bind-server",
            "unheld-long-recv-resume-server", "unheld-long-recv-root-parks-for-server",
            "unheld-long-recv-server-restarts-root", "unheld-long-recv-server-receives",
            "unheld-long-recv-server-context-delete", "unheld-long-recv-root-resumes-partner",
            "unheld-long-recv-root-parks", "unheld-long-recv-partner-calls",
            "unheld-long-recv-server-resumes-root", "unheld-long-recv-server-waits",
            "unheld-long-recv-server-delete", 
            "unheld-long-recv-server-set-priority",
            "unheld-long-recv-server-set-space", 
            "unheld-long-recv-suspend-partner",
            "unheld-long-reply-recv", "unheld-long-reply-recv-installs-cap",
            "untyped-retype-queued-sender", "untyped-retype-unheld-long-recv-caps-reply",
            # A receive through a reply still held by a caller cancels the caller.
            "untyped-retype-busy-reply-sender", "busy-reply-sender-set-space",
            "busy-reply-sender-set-priority",
            "busy-reply-configure-partner",
            "busy-reply-bind-partner", "busy-reply-resume-partner",
            "busy-reply-root-receives", "busy-reply-partner-calls",
            "untyped-retype-busy-reply-sender-context", "busy-reply-sender-context-configure",
            "busy-reply-bind-sender",
            "busy-reply-resume-sender", "busy-reply-root-waits",
            "busy-reply-sender-wakes-root", "busy-reply-sender-sends",
            "receive-busy-reply-cancels-caller", "busy-reply-suspend-sender",
            "busy-reply-suspend-partner",
            "busy-reply-unbind-partner", "busy-reply-sender-delete",
            "busy-reply-sender-context-delete",
            "untyped-retype-unheld-long-recv-caps-server",
            "untyped-retype-unheld-long-recv-reply", "untyped-retype-unheld-long-recv-server",
            # The lifecycle branches: final deletes of untypeds with live
            # children, moved parents, bound and running threads, threads'
            # space slots, installed tables, mapped frames, tabled VSpace
            # roots, registered endpoints, endpoints with blocked senders and
            # callers, and notifications whose last capability is a handler's;
            # the refusals and the empty unmaps beside them.
            "untyped-retype-parent-untyped", "child-retype-endpoint",
            "child-untyped-revoke",
            "child-retype-notification", "childless-revoke", "parent-untyped-delete",
            "adopted-notification-delete", "untyped-retype-moved-parent",
            "moved-parent-copy", "parent-cap-move", "moved-parent-child-delete",
            "moved-parent-delete", "untyped-retype-bound-context",
            "untyped-retype-context-thread", "bind-context-thread",
            "context-bound-tcb-delete", "released-context-delete",
            "untyped-retype-space-tcb", "untyped-retype-space-root",
            "space-root-set-space", "space-root-cap-delete", "space-root-replaced",
            "untyped-retype-replaced-cnode", "replaced-cnode-set-space",
            "replaced-cnode-cap-delete", "replaced-cnode-retired",
            "untyped-retype-zombie-cnode", "untyped-retype-zombie-endpoint",
            "zombie-cnode-set-space", "zombie-cnode-cap-delete",
            "zombie-cnode-replaced", "untyped-retype-nested-cnode",
            "untyped-retype-nested-endpoint", "nested-cnode-set-space",
            "nested-cnode-cap-delete", "nested-space-tcb-delete",
            "untyped-retype-rooted-tcb", "untyped-retype-thread-root",
            "thread-root-set-space", "thread-root-cap-delete", "rooted-tcb-delete",
            "untyped-retype-installed-table-1", "installed-table-map-1",
            "untyped-retype-installed-table-2", "installed-table-map-2",
            "untyped-retype-installed-table-3", "installed-table-map-3",
            "untyped-retype-mapped-frame",
            "mapped-frame-map", "mapped-frame-remap-code", "mapped-frame-remap",
            "mapped-frame-remap-other-vaddr", "mapped-frame-unmap-write",
            "mapped-frame-map-code-after-unmap", "mapped-frame-unmap-code-after-unmap",
            "written-frame-delete",
            "untyped-retype-code-frame", "code-frame-map-after-retype",
            "mapped-frame-unify", "mapped-frame-unmap-code", "mapped-frame-map-again",
            "unmap-nothing",
            "mapped-frame-delete", "installed-table-delete-1", "stale-table-unmap-2",
            "stale-table-delete-2", "stale-table-delete-3",
            "untyped-retype-uninstalled-table", "uninstalled-table-unmap",
            "uninstalled-table-delete",
            "untyped-retype-populated-frame", "untyped-retype-populated-table-3",
            "untyped-retype-populated-table-2", "untyped-retype-populated-table-1",
            "populated-table-map-1", "populated-table-map-2", "populated-table-map-3",
            "populated-frame-map", "populated-table-delete-1", "populated-stale-table-delete-2",
            "populated-stale-table-delete-3", "populated-frame-delete",
            "untyped-retype-four-pages-frame-4", "untyped-retype-four-pages-frame-3",
            "untyped-retype-four-pages-frame-2", "untyped-retype-four-pages-frame-1",
            "untyped-retype-four-pages-table-3", "untyped-retype-four-pages-table-2",
            "untyped-retype-four-pages-table-1", "four-pages-table-map-1",
            "four-pages-table-map-2", "four-pages-table-map-3", "four-pages-frame-map-1",
            "four-pages-frame-map-2", "four-pages-frame-map-3", "four-pages-frame-map-4",
            "four-pages-table-delete-1", "four-pages-stale-table-delete-2",
            "four-pages-stale-table-delete-3", "four-pages-frame-delete-1",
            "four-pages-frame-delete-2", "four-pages-frame-delete-3",
            "four-pages-frame-delete-4",
            "untyped-retype-tabled-root",
            "untyped-retype-tabled-root-table-1", "tabled-root-table-map-1",
            "untyped-retype-tabled-root-table-2", "tabled-root-table-map-2",
            "untyped-retype-tabled-root-table-3", "tabled-root-table-map-3",
            "untyped-retype-tabled-root-frame", "tabled-root-map",
            "tabled-root-frame-other-asid", "two-root-frame-copy",
            "two-root-frame-map-code-no-table", "two-root-frame-copy-delete",
            "tabled-root-delete",
            "orphaned-table-unmap-3", "orphaned-table-delete-3",
            "orphaned-table-delete-2", "orphaned-table-delete-1",
            "orphaned-frame-delete",
            "untyped-retype-send-endpoint", "send-on-carved", "sender-endpoint-delete",
            "untyped-retype-call-endpoint", "call-on-carved", "caller-endpoint-delete",
            "untyped-retype-deleted-endpoint", "carved-endpoint-delete",
            "untyped-retype-irq-notification",
            "irq-handler-set-carved-notification", "irq-notification-cap-delete",
            "irq-handler-set-notification-over-last",
            "untyped-retype-irq-cleared-notification",
            "irq-handler-set-notification-over-copy",
            "irq-cleared-notification-cap-delete", "irq-handler-clear-last",
            "self-tcb-delete", "remote-running-tcb-delete",
            # The call queued with no receiver and the receive and the
            # reply-receive that take it, the priority of a ready thread and of
            # the caller itself set, the one-page long send that blocks.
            "untyped-retype-queued-caller", "queued-caller-set-space",
            "queued-caller-set-priority", "queued-caller-bind",
            "queued-caller-resume-caller", "queued-caller-root-waits",
            "queued-caller-caller-wakes-root", "queued-caller-calls",
            "queued-caller-root-receives", "queued-caller-root-replies",
            "queued-caller-root-parks-after-reply", "queued-caller-resume-root",
            "queued-caller-suspend-caller", "queued-caller-resume-partner",
            "queued-caller-root-takes-partner", "queued-caller-partner-calls",
            "queued-caller-resume-caller-again", "queued-caller-lower-ready",
            "queued-caller-raise-ready", "queued-caller-root-lowers-self",
            "queued-caller-calls-again", "queued-caller-root-raises-self",
            "queued-caller-resume-lowered", "queued-caller-caller-waits",
            "queued-caller-root-wakes-caller", "queued-caller-suspend-lowered",
            "queued-caller-root-waits-again", "queued-caller-caller-wakes-root-again",
            "queued-caller-reply-recv", "queued-caller-root-replies-again",
            "queued-caller-suspend-caller-again", "queued-caller-suspend-partner",
            "queued-caller-root-parks-again", "queued-caller-resume-root-again",
            "queued-caller-unbind", "queued-caller-delete", "untyped-retype-queued-caller-partner-context", "queued-caller-partner-context-configure", "queued-caller-bind-partner", "queued-caller-partner-context-delete",
            "untyped-retype-own-context-call-take-caller",
            "own-context-call-take-caller-set-space", "own-context-call-take-caller-set-priority",
            "own-context-call-take-bind-caller", "own-context-call-take-resume-partner",
            "own-context-call-take-root-receives", "own-context-call-take-partner-calls",
            "own-context-call-take-resume-caller", "own-context-call-take-root-waits",
            "own-context-call-take-caller-wakes-root", "own-context-call-take-calls",
            "own-context-reply-recv-takes-call", "own-context-call-take-root-replies",
            "own-context-call-take-suspend-partner", "own-context-call-take-root-waits-again",
            "own-context-call-take-caller-wakes-root-again",
            "own-context-call-take-caller-suspends", "own-context-call-take-unbind-caller",
            "own-context-call-take-caller-delete", "untyped-retype-own-context-call-take-partner-context", "own-context-call-take-partner-context-configure", "own-context-call-take-bind-partner", "own-context-call-take-partner-context-delete",
            "long-send-blocks-configure-partner",
            "long-send-blocks-bind-partner",
            "long-send-blocks-resume", "long-send-blocks", "long-send-partner-takes",
            "long-send-blocks-partner-yield", "long-send-blocks-suspend",
            "long-send-blocks-unbind-partner",
            "yield-to-lower-partner", "yield-to-resume-partner", "yield-to-raise-partner",
            # Every fault kind queued on a handler with no receiver, and the
            # refusals the entry turns into capability faults on either side
            # of the IPC buffer's TLB fill.
            "vm-fault-instruction-queued", "cap-fault-queued", "unknown-syscall-queued",
            "user-exception-queued", "receive-queued-instruction-fault",
            "receive-queued-cap-fault", "receive-queued-unknown-syscall",
            "receive-queued-user-exception", "reply-queued-instruction-fault",
            "reply-queued-cap-fault", "reply-queued-unknown-syscall",
            "reply-queued-user-exception",
            # WS-SX SX69.1: a register written while the fault is queued is
            # the one its message carries.
            "unknown-syscall-queued-written", "queued-fault-write-registers",
            "receive-queued-fault-written-registers",
            "reply-queued-fault-written-registers",
            # Every fault kind queued and taken by a reply-receive's receive
            # leg, then replied to.
            "vm-fault-queued-for-reply-recv", "vm-fault-instruction-queued-for-reply-recv",
            "cap-fault-queued-for-reply-recv", "unknown-syscall-queued-for-reply-recv",
            "user-exception-queued-for-reply-recv", "reply-recv-queued-fault",
            "reply-recv-queued-instruction-fault", "reply-recv-queued-cap-fault",
            "reply-recv-queued-unknown-syscall", "reply-recv-queued-user-exception",
            "reply-after-reply-recv-queued-fault",
            "reply-after-reply-recv-queued-instruction-fault",
            "reply-after-reply-recv-queued-cap-fault",
            "reply-after-reply-recv-queued-unknown-syscall",
            "reply-after-reply-recv-queued-user-exception",
            "configure-refused-fills", "configure-cap-fault-fills",
            "receive-configure-cap-fault", "reply-configure-cap-fault",
            "configure-fills-ipc-buffer", "configure-cap-fault-held",
            "receive-configure-cap-fault-held", "reply-configure-cap-fault-held",
            "configure-refused-held", "configure-zero-budget-max-period",
            "configure-budget-over-wide-period", "configure-wide-budget-and-period",
            "configure-wide-flags", "configure-held-ipc-buffer",
            "long-send-cap-fault",
            "receive-long-send-cap-fault", "reply-long-send-cap-fault",
            # The buffer's page unmapped: the messages past the inline words
            # clamped to them, as seL4's handleInvocation clamps a message with
            # no IPC buffer, and a long receive reading no overflow word.
            "configure-one-word-unmapped-buffer", "configure-long-unmapped-buffer",
            "long-send-unmapped-buffer-cap-fault",
            "receive-long-send-unmapped-buffer-cap-fault",
            "reply-long-send-unmapped-buffer-cap-fault",
            "long-call-unmapped-buffer-cap-fault",
            "receive-long-call-unmapped-buffer-cap-fault",
            "reply-long-call-unmapped-buffer-cap-fault",
            "long-receive-unmapped-buffer-cap-fault",
            "receive-long-receive-unmapped-buffer-cap-fault",
            "reply-long-receive-unmapped-buffer-cap-fault",
            # The receive phase's capability faults (seL4's `handleRecv`): a
            # capability of the wrong type, or without the right to receive,
            # faults as a failed lookup does.
            "overflowed-receive-cap-fault", "receive-overflowed-receive-cap-fault",
            "reply-overflowed-receive-cap-fault",
            "receive-wrong-type-cap-fault", "receive-receive-wrong-type-cap-fault",
            "reply-receive-wrong-type-cap-fault",
            "wait-wrong-type-cap-fault", "receive-wait-wrong-type-cap-fault",
            "reply-wait-wrong-type-cap-fault",
            "reply-recv-wrong-type-cap-fault", "receive-reply-recv-wrong-type-cap-fault",
            "reply-reply-recv-wrong-type-cap-fault",
            "receive-no-right-mint", "receive-no-right-cap-fault",
            "receive-receive-no-right-cap-fault", "reply-receive-no-right-cap-fault",
            "receive-no-right-delete",
            # The unbound line's handler issued and acknowledged, the
            # notification bound again after the revoke.
            "irq-control-get-unbound", "irq-unbound-ack", "irq-handler-set-notification-again",
            # A remote core's work: a shootdown with a remote target, a
            # syscall on a core another core vacated and the reschedule that
            # ends it, a thread homed back while another core still holds it
            # (deferred, an FP/SIMD access there loads nothing), and the
            # reschedule and access once that core has released it.
            "remote-asid-map", "remote-asid-unmap", "vacated-core-syscall",
            "vacated-core-reschedule", "fp-deferred-home-back", "fp-deferred-root-receives",
            "fp-access-deferred", "fp-released-reschedule", "fp-access-released",
            # Every syscall with a message past its inline words, refused: only
            # an IPC transfer, a five-word invocation and a retype read the overflow words.
            "overflowed-cspace-mint", "overflowed-cspace-copy",
            "overflowed-cspace-move", "overflowed-cspace-delete", "overflowed-cspace-revoke",
            "overflowed-vspace-map", "overflowed-vspace-unmap",
            "overflowed-vspace-unify-instruction", "overflowed-sched-context-bind",
            "overflowed-sched-context-unbind", "overflowed-sched-context-consumed",
            "overflowed-sched-context-yield-to", "overflowed-tcb-suspend", "overflowed-tcb-resume",
            "overflowed-tcb-set-priority", "overflowed-tcb-set-ipc-buffer",
            "overflowed-tcb-set-affinity", "overflowed-tcb-bind-notification",
            "overflowed-tcb-unbind-notification",
            "overflowed-tcb-set-space", "overflowed-mint-reply-cap", "overflowed-irq-handler-ack",
            "overflowed-irq-control-get", "overflowed-irq-handler-set-notification",
            "overflowed-irq-handler-clear", "overflowed-page-table-map",
            "overflowed-page-table-unmap", "overflowed-audit-read", "overflowed-audit-drain",
            "overflowed-declassify",
            "long-declassify-signal", "overflowed-untyped-retype",
            # Every invocation with a truncation minimum, one word short of
            # its arguments: refused TruncatedMessage before any argument read.
            "cspace-mint-short", "cspace-copy-short", "cspace-move-short",
            "cspace-delete-short", "cspace-revoke-short", "cnode-slot-occupied-short",
            "mint-reply-cap-short",
            "untyped-retype-short", "untyped-retype-five-words", "vspace-map-short",
            "vspace-unify-instruction-short", "page-table-map-short",
            "vspace-clean-data-short", "vspace-invalidate-data-short",
            "vspace-clean-invalidate-data-short", "page-clean-data-short",
            "page-invalidate-data-short", "page-clean-invalidate-data-short",
            "page-unify-instruction-short",
            "sched-context-configure-short", "sched-context-bind-short",
            "tcb-bind-notification-short", "tcb-set-priority-short",
            "tcb-set-mc-priority-short", "tcb-set-ipc-buffer-short",
            "tcb-set-affinity-short", "set-space-extra-caps-short", "tcb-set-space-short",
            "irq-control-get-short", "irq-handler-set-notification-short",
            "audit-drain-short", "audit-read-short",
            # Each IPC route's refusal: a send, call, reply and signal on the
            # root CNode's capability, label 0, which no CNode operation
            # takes; the call answered IllegalOperation, the rest resumed.
            "send-wrong-kind-refused", "call-wrong-kind-refused",
            "reply-wrong-kind-refused", "signal-wrong-kind-refused",
            # WS-UC UC4: a capability copied into a carved CNode and out of
            # it, the CNode retired while the copy lives on.
            "untyped-retype-owned-cnode", "owned-cnode-fill", "owned-cnode-copy-out",
            "owned-cnode-slot-delete", "owned-cnode-delete", "owned-cnode-escaped-move",
            "owned-cnode-escaped-delete",
            # WS-SX SX6.5: retype windows -- one past the fan-out limit
            # refused RangeError(1, 26), three endpoints in one retype read as
            # three endpoints' cells, and a full window of 26; each carved
            # slot's capability deleted, leaving the untyped childless.
            # WS-UC UC10: the record table's fills, from a four-page RAM untyped and
            # from the exerciser's device untyped (smp_exercisers.rs
            # `record_fill_steps`), then the device untyped's delete.
            "record-fill-untyped", "record-fill-untyped-delete", "device-untyped-delete",
            "record-fill-four-frames", "record-fill-fifth-frame-refused", "record-fill-frame-delete-0",
            "record-fill-frame-delete-1", "record-fill-frame-delete-2", "record-fill-frame-delete-3",
            "record-fill-four-frames-after-reset", "record-fill-frame-again-delete-0", "record-fill-frame-again-delete-1",
            "record-fill-frame-again-delete-2", "record-fill-frame-again-delete-3", "record-fill-halves",
            "record-fill-quarters", "record-fill-quarter-one-frame", "record-fill-quarter-second-frame-refused",
            "record-fill-quarter-frame-delete", "record-fill-quarter-one-frame-after-reset", "record-fill-quarter-frame-again-delete",
            "record-fill-quarter-delete-0", "record-fill-quarter-delete-1", "record-fill-half-delete-0",
            "record-fill-half-delete-1", "record-fill-halves-after-reset", "record-fill-third-half-refused",
            "record-fill-half-again-delete-0", "record-fill-half-again-delete-1",
            "device-fill-four-frames", "device-fill-fifth-frame-refused", "device-fill-frame-delete-0",
            "device-fill-frame-delete-1", "device-fill-frame-delete-2", "device-fill-frame-delete-3",
            "device-fill-four-frames-after-reset", "device-fill-frame-again-delete-0", "device-fill-frame-again-delete-1",
            "device-fill-frame-again-delete-2", "device-fill-frame-again-delete-3", "device-fill-halves",
            "device-fill-quarters", "device-fill-quarter-one-frame", "device-fill-quarter-second-frame-refused",
            "device-fill-quarter-frame-delete", "device-fill-quarter-one-frame-after-reset", "device-fill-quarter-frame-again-delete",
            "device-fill-quarter-delete-0", "device-fill-quarter-delete-1", "device-fill-half-delete-0",
            "device-fill-half-delete-1", "device-fill-halves-after-reset", "device-fill-third-half-refused",
            "device-fill-half-again-delete-0", "device-fill-half-again-delete-1",
            "untyped-retype-window-over-limit", "untyped-retype-window-three",
            "window-three-delete-0", "window-three-delete-1", "window-three-delete-2",
            "untyped-retype-window-full",
            # WS-SX SX6.3/SX6.6: argument words at or above 2^63 read on the
            # word -- an interrupt line, a page table's address and an IPC
            # buffer's address -- each refused as seL4 refuses it; the page
            # table carved for the address and deleted.
            "irq-control-get-wide-line",
            "untyped-retype-wide-table", "page-table-map-wide-vaddr",
            "wide-table-delete",
            "tcb-set-ipc-buffer-wide-unaligned",
            # WS-SX SX8.1: the reply-capability mint's slot read on the word,
            # refused.
            "mint-reply-cap-wide-slot",
            # The delete's and the revoke's slot read on its word.
            "cspace-delete-empty-slot", "cspace-delete-wide-slot",
            "cspace-revoke-wide-slot",
            # WS-SX SX7: a scheduling context bound to a notification and
            # unbound; a receive and a reply-receive completing on a bound
            # notification's signal; a non-Call's refusal resumed and an
            # NBRecv on an empty endpoint returned; a Call that links no
            # reply, on both sides; and finalisation of either end of a
            # notification-scheduling-context link clearing it.
            "sched-context-bind-notification", "sched-context-unbind-notification",
            # WS-SX SX8.3: UnbindObject on a thread and on a notification.
            "sched-context-bind-for-unbind-object", "sched-context-unbind-object-thread",
            "sched-context-unbind-object-notification", "sched-context-rebind-notification",
            # WS-SX SX44: invocations through capabilities without the right
            # seL4 never asks: Page_Map masked, Page_Unmap and
            # SchedContext_Bind admitted ...
            "frame-read-only-mint", "frame-read-only-map-masked", "frame-read-only-unmap",
            "frame-read-only-delete", "frame-no-read-mint", "frame-no-read-map-kernel-only",
            "frame-no-read-unmap", "frame-no-read-delete",
            "sched-context-read-only-mint", "partner-tcb-read-only-mint",
            "sched-context-bind-without-write", "sched-context-unbind-after-read-only-bind",
            "sched-context-read-only-delete", "partner-tcb-read-only-delete",
            # ... and Untyped_Retype admitted through a copy without `.retype`.
            "child-untyped-read-write-mint", "untyped-retype-without-retype-right",
            "child-untyped-copy-revoke",
            # WS-SX SX8.3 (D22): the unbind of a context held by donation,
            # letting go of the reply stack it heads.
            "untyped-retype-donated-unbind-server", "donated-unbind-server-set-space",
            "donated-unbind-server-set-priority", "untyped-retype-donated-unbind-reply",
            "donated-unbind-reply-cap-mint", "donated-unbind-configure",
            "donated-unbind-bind-partner",
            "untyped-retype-donated-unbind-server-context",
            "donated-unbind-server-context-configure", "donated-unbind-bind-server",
            "donated-unbind-resume-server", "donated-unbind-root-parks-for-server",
            "donated-unbind-server-restarts-root", "donated-unbind-server-receives",
            "donated-unbind-server-context-delete", "donated-unbind-root-resumes-partner",
            "donated-unbind-root-parks", "donated-unbind-partner-calls",
            "donated-unbind-server-resumes-root", "donated-unbind-server-waits",
            "sched-context-unbind-donated", "donated-unbind-server-delete",
            "donated-unbind-root-replies", "donated-unbind-suspend-partner",
            "donated-unbind-reply-cap-delete", "donated-unbind-reply-delete",
            # WS-SX SX8.3: the unlinked reply object answered at the longest
            # message and by a granting reply that installs a capability.
            "untyped-retype-unlinked-long-server", "unlinked-long-server-set-space",
            "unlinked-long-server-set-priority", "untyped-retype-unlinked-long-reply",
            "unlinked-long-reply-cap-mint", "unlinked-long-configure",
            "unlinked-long-bind-partner",
            "untyped-retype-unlinked-long-server-context",
            "unlinked-long-server-context-configure", "unlinked-long-bind-server",
            "unlinked-long-resume-server", "unlinked-long-root-parks-for-server",
            "unlinked-long-server-restarts-root", "unlinked-long-server-receives",
            "unlinked-long-server-context-delete", "unlinked-long-root-resumes-partner",
            "unlinked-long-root-parks", "unlinked-long-partner-calls",
            "unlinked-long-server-resumes-root", "unlinked-long-server-waits",
            "unlinked-long-unbind", "unlinked-long-server-delete", "unlinked-long-root-replies",
            "unlinked-long-suspend-partner", "unlinked-long-reply-cap-delete",
            "unlinked-long-reply-delete", "untyped-retype-unlinked-caps-server",
            "unlinked-caps-server-set-space", "unlinked-caps-server-set-priority",
            "untyped-retype-unlinked-caps-reply", "unlinked-caps-reply-cap-mint",
            "unlinked-caps-configure", "unlinked-caps-bind-partner",
            "untyped-retype-unlinked-caps-server-context",
            "unlinked-caps-server-context-configure", "unlinked-caps-bind-server",
            "unlinked-caps-resume-server", "unlinked-caps-root-parks-for-server",
            "unlinked-caps-server-restarts-root", "unlinked-caps-server-receives",
            "unlinked-caps-server-context-delete", "unlinked-caps-root-resumes-partner",
            "unlinked-caps-root-parks", "unlinked-caps-partner-calls",
            "unlinked-caps-server-resumes-root", "unlinked-caps-server-waits",
            "unlinked-caps-unbind", "unlinked-caps-server-delete",
            "unlinked-reply-installs-cap",
            "unlinked-reply-installed-signal", "unlinked-reply-installed-wait",
            "unlinked-reply-installed-delete",
            "unlinked-caps-suspend-partner", "unlinked-caps-reply-cap-delete",
            "unlinked-caps-reply-delete",
            # WS-SX SX8.3: the reply-receive to a caller recording no server whose receive
            # leg takes a queued sender (unheld and unlinked shapes).
            "orphan-reply-recv-takes", 
            "orphan-take-reply-cap-delete", "orphan-take-reply-cap-mint",
            "orphan-take-reply-delete",
            "untyped-retype-orphan-take-sender-context",
            "orphan-take-sender-context-configure", "orphan-take-bind-sender", "orphan-take-resume-sender",
            "untyped-retype-orphan-take-server-context",
            "orphan-take-server-context-configure", "orphan-take-bind-server",
            "orphan-take-resume-server", "orphan-take-root-parks-for-server",
            "orphan-take-server-restarts-root", "orphan-take-server-receives",
            "orphan-take-server-context-delete", "orphan-take-root-resumes-partner",
            "orphan-take-root-parks", "orphan-take-partner-calls",
            "orphan-take-server-resumes-root", "orphan-take-server-waits",
            "orphan-take-root-waits-sender", "orphan-take-sender-delete",
            "orphan-take-sender-context-delete",
            "orphan-take-sender-sends", "orphan-take-sender-set-priority",
            "orphan-take-sender-set-space", "orphan-take-sender-wakes-root",
            "orphan-take-server-delete", 
            "orphan-take-server-set-priority",
            "orphan-take-server-set-space", 
            "orphan-take-suspend-partner",
            "orphan-take-suspend-sender", "unlinked-reply-recv-takes",
            "untyped-retype-unlinked-call-take-server",
            "unlinked-call-take-server-set-space", "unlinked-call-take-server-set-priority",
            "untyped-retype-unlinked-call-take-reply", "unlinked-call-take-reply-cap-mint",
            "unlinked-call-take-configure", "unlinked-call-take-bind-partner",
            "untyped-retype-unlinked-call-take-server-context",
            "unlinked-call-take-server-context-configure", "unlinked-call-take-bind-server",
            "unlinked-call-take-resume-server", "unlinked-call-take-root-parks-for-server",
            "unlinked-call-take-server-restarts-root", "unlinked-call-take-server-receives",
            "unlinked-call-take-server-context-delete",
            "unlinked-call-take-root-resumes-partner", "unlinked-call-take-root-parks",
            "unlinked-call-take-partner-calls", "unlinked-call-take-server-resumes-root",
            "unlinked-call-take-server-waits",
            "unlinked-call-take-unbind", "unlinked-call-take-server-delete",
            "untyped-retype-unlinked-call-take-caller",
            "unlinked-call-take-caller-set-space", "unlinked-call-take-caller-set-priority",
            "unlinked-call-take-bind-caller", "unlinked-call-take-resume-caller",
            "unlinked-call-take-root-waits-caller", "unlinked-call-take-caller-wakes-root",
            "unlinked-call-take-caller-calls",
            "unlinked-reply-recv-takes-call", "unlinked-call-take-root-replies",
            "unlinked-call-take-root-parks-after-reply", "unlinked-call-take-resume-root",
            "unlinked-call-take-caller-suspends",
            "unlinked-call-take-unbind-caller", "unlinked-call-take-caller-delete",
            "unlinked-call-take-suspend-partner", "unlinked-call-take-reply-cap-delete",
            "unlinked-call-take-reply-delete",
            "unlinked-take-bind-partner", "unlinked-take-configure",
            "unlinked-take-rebind-partner",
            "unlinked-take-reply-cap-delete", "unlinked-take-reply-cap-mint",
            "unlinked-take-reply-delete",
            "untyped-retype-unlinked-take-sender-context",
            "unlinked-take-sender-context-configure", "unlinked-take-bind-sender", "unlinked-take-resume-sender",
            "untyped-retype-unlinked-take-server-context",
            "unlinked-take-server-context-configure", "unlinked-take-bind-server",
            "unlinked-take-resume-server", "unlinked-take-root-parks-for-server",
            "unlinked-take-server-restarts-root", "unlinked-take-server-receives",
            "unlinked-take-server-context-delete", "unlinked-take-root-resumes-partner",
            "unlinked-take-root-parks", "unlinked-take-partner-calls",
            "unlinked-take-server-resumes-root", "unlinked-take-server-waits",
            "unlinked-take-root-waits-sender", "unlinked-take-sender-delete",
            "unlinked-take-sender-context-delete",
            "unlinked-take-sender-sends", "unlinked-take-sender-set-priority",
            "unlinked-take-sender-set-space", "unlinked-take-sender-wakes-root",
            "unlinked-take-server-delete", 
            "unlinked-take-server-set-priority",
            "unlinked-take-server-set-space", 
            "unlinked-take-suspend-partner",
            "unlinked-take-suspend-sender", "unlinked-take-unbind",
            "unlinked-take-unbind-partner", "untyped-retype-orphan-take-reply",
            "untyped-retype-orphan-take-sender", "untyped-retype-orphan-take-server",
            "untyped-retype-unlinked-take-reply", "untyped-retype-unlinked-take-sender",
            "untyped-retype-unlinked-take-server",
            "unheld-reply-recv-takes-installed-delete",
            "unheld-reply-recv-takes-installed-signal",
            "unheld-reply-recv-takes-installed-wait", "unheld-reply-recv-takes-installs-cap",
            "unheld-take-caps-reply-cap-delete",
            "unheld-take-caps-reply-cap-mint", "unheld-take-caps-reply-delete",
            "untyped-retype-unheld-take-caps-sender-context",
            "unheld-take-caps-sender-context-configure", "unheld-take-caps-bind-sender",
            "unheld-take-caps-resume-sender",
            "untyped-retype-unheld-take-caps-server-context",
            "unheld-take-caps-server-context-configure", "unheld-take-caps-bind-server",
            "unheld-take-caps-resume-server", "unheld-take-caps-root-parks-for-server",
            "unheld-take-caps-server-restarts-root", "unheld-take-caps-server-receives",
            "unheld-take-caps-server-context-delete", "unheld-take-caps-root-resumes-partner",
            "unheld-take-caps-root-parks", "unheld-take-caps-partner-calls",
            "unheld-take-caps-server-resumes-root", "unheld-take-caps-server-waits",
            "unheld-take-caps-root-waits-sender",
            "unheld-take-caps-sender-delete",
            "unheld-take-caps-sender-context-delete", "unheld-take-caps-sender-sends",
            "unheld-take-caps-sender-set-priority", "unheld-take-caps-sender-set-space",
            "unheld-take-caps-sender-wakes-root", "unheld-take-caps-server-delete",
            "unheld-take-caps-server-set-priority", "unheld-take-caps-server-set-space",
            "unheld-take-caps-suspend-partner", "unheld-take-caps-suspend-sender",
            "unlinked-reply-recv-takes-installed-delete",
            "unlinked-reply-recv-takes-installed-signal",
            "unlinked-reply-recv-takes-installed-wait",
            "unlinked-reply-recv-takes-installs-cap", "unlinked-take-caps-bind-partner",
            "unlinked-take-caps-configure", 
            "unlinked-take-caps-rebind-partner", "unlinked-take-caps-reply-cap-delete",
            "unlinked-take-caps-reply-cap-mint", "unlinked-take-caps-reply-delete",
            "untyped-retype-unlinked-take-caps-sender-context",
            "unlinked-take-caps-sender-context-configure", "unlinked-take-caps-bind-sender",
            "unlinked-take-caps-resume-sender",
            "untyped-retype-unlinked-take-caps-server-context",
            "unlinked-take-caps-server-context-configure", "unlinked-take-caps-bind-server",
            "unlinked-take-caps-resume-server", "unlinked-take-caps-root-parks-for-server",
            "unlinked-take-caps-server-restarts-root", "unlinked-take-caps-server-receives",
            "unlinked-take-caps-server-context-delete",
            "unlinked-take-caps-root-resumes-partner", "unlinked-take-caps-root-parks",
            "unlinked-take-caps-partner-calls", "unlinked-take-caps-server-resumes-root",
            "unlinked-take-caps-server-waits",
            "unlinked-take-caps-root-waits-sender",
            "unlinked-take-caps-sender-delete",
            "unlinked-take-caps-sender-context-delete", "unlinked-take-caps-sender-sends",
            "unlinked-take-caps-sender-set-priority", "unlinked-take-caps-sender-set-space",
            "unlinked-take-caps-sender-wakes-root", "unlinked-take-caps-server-delete",
            "unlinked-take-caps-server-set-priority", "unlinked-take-caps-server-set-space",
            "unlinked-take-caps-suspend-partner", "unlinked-take-caps-suspend-sender",
            "unlinked-take-caps-unbind", "unlinked-take-caps-unbind-partner",
            "untyped-retype-unheld-take-caps-reply", "untyped-retype-unheld-take-caps-sender",
            "untyped-retype-unheld-take-caps-server", "untyped-retype-unlinked-take-caps-reply",
            "untyped-retype-unlinked-take-caps-sender",
            "untyped-retype-unlinked-take-caps-server",
            # WS-SX SX8.3: the reply-receive on an unlinked reply object, each shape.
            "untyped-retype-unlinked-recv-server", "unlinked-recv-server-set-space",
            "unlinked-recv-server-set-priority", "untyped-retype-unlinked-recv-reply",
            "unlinked-recv-reply-cap-mint", "unlinked-recv-configure",
            "unlinked-recv-bind-partner",
            "untyped-retype-unlinked-recv-server-context",
            "unlinked-recv-server-context-configure", "unlinked-recv-bind-server",
            "unlinked-recv-resume-server", "unlinked-recv-root-parks-for-server",
            "unlinked-recv-server-restarts-root", "unlinked-recv-server-receives",
            "unlinked-recv-server-context-delete", "unlinked-recv-root-resumes-partner",
            "unlinked-recv-root-parks", "unlinked-recv-partner-calls",
            "unlinked-recv-server-resumes-root", "unlinked-recv-server-waits",
            "unlinked-recv-unbind", "unlinked-recv-server-delete",
            "unlinked-recv-rebind-partner", "unlinked-reply-recv",
            "unlinked-recv-partner-wakes-root", "unlinked-recv-partner-waits",
            "unlinked-recv-suspend-partner", "unlinked-recv-unbind-partner",
            "unlinked-recv-reply-cap-delete", "unlinked-recv-reply-delete",
            "untyped-retype-unlinked-recv-caps-server",
            "unlinked-recv-caps-server-set-space", "unlinked-recv-caps-server-set-priority",
            "untyped-retype-unlinked-recv-caps-reply", "unlinked-recv-caps-reply-cap-mint",
            "unlinked-recv-caps-configure", "unlinked-recv-caps-bind-partner",
            "untyped-retype-unlinked-recv-caps-server-context",
            "unlinked-recv-caps-server-context-configure", "unlinked-recv-caps-bind-server",
            "unlinked-recv-caps-resume-server", "unlinked-recv-caps-root-parks-for-server",
            "unlinked-recv-caps-server-restarts-root", "unlinked-recv-caps-server-receives",
            "unlinked-recv-caps-server-context-delete",
            "unlinked-recv-caps-root-resumes-partner", "unlinked-recv-caps-root-parks",
            "unlinked-recv-caps-partner-calls", "unlinked-recv-caps-server-resumes-root",
            "unlinked-recv-caps-server-waits",
            "unlinked-recv-caps-unbind", "unlinked-recv-caps-server-delete",
            "unlinked-recv-caps-rebind-partner", "unlinked-reply-recv-installs-cap",
            "unlinked-reply-recv-installed-signal", "unlinked-reply-recv-installed-wait",
            "unlinked-reply-recv-installed-delete", "unlinked-recv-caps-partner-wakes-root",
            "unlinked-recv-caps-partner-waits", "unlinked-recv-caps-suspend-partner",
            "unlinked-recv-caps-unbind-partner", "unlinked-recv-caps-reply-cap-delete",
            "unlinked-recv-caps-reply-delete", "untyped-retype-unlinked-long-recv-server",
            "unlinked-long-recv-server-set-space", "unlinked-long-recv-server-set-priority",
            "untyped-retype-unlinked-long-recv-reply", "unlinked-long-recv-reply-cap-mint",
            "unlinked-long-recv-configure", "unlinked-long-recv-bind-partner",
            "untyped-retype-unlinked-long-recv-server-context",
            "unlinked-long-recv-server-context-configure", "unlinked-long-recv-bind-server",
            "unlinked-long-recv-resume-server", "unlinked-long-recv-root-parks-for-server",
            "unlinked-long-recv-server-restarts-root", "unlinked-long-recv-server-receives",
            "unlinked-long-recv-server-context-delete",
            "unlinked-long-recv-root-resumes-partner", "unlinked-long-recv-root-parks",
            "unlinked-long-recv-partner-calls", "unlinked-long-recv-server-resumes-root",
            "unlinked-long-recv-server-waits",
            "unlinked-long-recv-unbind", "unlinked-long-recv-server-delete",
            "unlinked-long-recv-rebind-partner", "unlinked-long-reply-recv",
            "unlinked-long-recv-partner-wakes-root", "unlinked-long-recv-partner-waits",
            "unlinked-long-recv-suspend-partner", "unlinked-long-recv-unbind-partner",
            "unlinked-long-recv-reply-cap-delete", "unlinked-long-recv-reply-delete",
            "untyped-retype-unlinked-long-recv-caps-server",
            "unlinked-long-recv-caps-server-set-space",
            "unlinked-long-recv-caps-server-set-priority",
            "untyped-retype-unlinked-long-recv-caps-reply",
            "unlinked-long-recv-caps-reply-cap-mint", "unlinked-long-recv-caps-configure",
            "unlinked-long-recv-caps-bind-partner",
            "untyped-retype-unlinked-long-recv-caps-server-context",
            "unlinked-long-recv-caps-server-context-configure",
            "unlinked-long-recv-caps-bind-server", "unlinked-long-recv-caps-resume-server",
            "unlinked-long-recv-caps-root-parks-for-server",
            "unlinked-long-recv-caps-server-restarts-root",
            "unlinked-long-recv-caps-server-receives",
            "unlinked-long-recv-caps-server-context-delete",
            "unlinked-long-recv-caps-root-resumes-partner",
            "unlinked-long-recv-caps-root-parks", "unlinked-long-recv-caps-partner-calls",
            "unlinked-long-recv-caps-server-resumes-root",
            "unlinked-long-recv-caps-server-waits",
            "unlinked-long-recv-caps-unbind",
            "unlinked-long-recv-caps-server-delete",
            "unlinked-long-recv-caps-rebind-partner",
            "unlinked-long-reply-recv-installs-cap",
            "unlinked-long-recv-caps-installed-signal",
            "unlinked-long-recv-caps-installed-wait",
            "unlinked-long-recv-caps-installed-delete",
            "unlinked-long-recv-caps-partner-wakes-root",
            "unlinked-long-recv-caps-partner-waits",
            "unlinked-long-recv-caps-suspend-partner",
            "unlinked-long-recv-caps-unbind-partner",
            "unlinked-long-recv-caps-reply-cap-delete",
            "unlinked-long-recv-caps-reply-delete",
            "donation-notification-polled", "untyped-retype-donation-receiver", "donation-receiver-set-space",
            "donation-receiver-set-priority", "donation-receiver-ipc-buffer",
            "bound-signal-bind-receiver", "untyped-retype-donation-receiver-context",
            "donation-receiver-context-configure", "donation-receiver-bind-context",
            "donation-receiver-resume", "donation-root-parks-for-receiver",
            "donation-receiver-restarts-root", "donation-receiver-receives",
            "donation-receiver-unbind-context",
            # WS-SX SX8.2: donation on a woken bound receiver, on a woken
            # waiter, none on a completed receive; return at a blocking Wait,
            # receive and reply-receive.
            "donation-bind-notification-context", "bound-signal-signal", "donation-root-parks",
            "donation-receiver-restarts-root-again", "bound-signal-receive-signal",
            "bound-signal-receive", "bound-signal-reply-recv-signal", "bound-signal-reply-recv",
            "donation-receiver-wait-returns", "donation-root-signals-waiter",
            "donation-root-parks-wait", "donation-receiver-restarts-root-wait",
            "donation-receiver-receive-returns", "donation-root-signals-bound-receiver",
            "donation-root-parks-receive", "donation-receiver-restarts-root-receive",
            "donation-receiver-reply-recv-returns", "donation-root-unbinds-context",
            "donation-root-signals-unbound", "bound-signal-unbind-receiver",
            "donation-receiver-delete", "donation-receiver-context-delete",
            "nb-send-bad-cap-silent", "nb-recv-empty-returns", "send-invocation-error-discarded",
            "no-reply-receiver-waits", "call-no-reply-delivers", "call-no-reply-resume-root",
            "call-no-reply-resume-partner", "call-no-reply-blocks",
            "no-reply-receive-takes-call", "no-reply-receive-resume-root",
            "no-reply-receive-resume-partner",
            "untyped-retype-linked-sched-context", "bind-carved-sched-context-notification",
            "linked-sched-context-delete", "untyped-retype-linked-notification",
            "bind-sched-context-carved-notification", "linked-notification-delete",
            # WS-SX SX26: the unheld and unlinked reply-receive takes at the longest message.
            "untyped-retype-orphan-long-take-server", "orphan-long-take-server-set-space",
            "orphan-long-take-server-set-priority", "untyped-retype-orphan-long-take-reply",
            "orphan-long-take-reply-cap-mint",
            "untyped-retype-orphan-long-take-server-context",
            "orphan-long-take-server-context-configure", "orphan-long-take-bind-server",
            "orphan-long-take-resume-server", "orphan-long-take-root-parks-for-server",
            "orphan-long-take-server-restarts-root", "orphan-long-take-server-receives",
            "orphan-long-take-server-context-delete", "orphan-long-take-root-resumes-partner",
            "orphan-long-take-root-parks", "orphan-long-take-partner-calls",
            "orphan-long-take-server-resumes-root", "orphan-long-take-server-waits",
            "orphan-long-take-server-delete", "untyped-retype-orphan-long-take-sender",
            "orphan-long-take-sender-set-space", "orphan-long-take-sender-set-priority",
            "untyped-retype-orphan-long-take-sender-context",
            "orphan-long-take-sender-context-configure", "orphan-long-take-bind-sender",
            "orphan-long-take-resume-sender", "orphan-long-take-root-waits-sender",
            "orphan-long-take-sender-wakes-root", "orphan-long-take-sender-sends",
            "orphan-long-reply-recv-takes", "orphan-long-take-suspend-sender",
            "orphan-long-take-sender-delete",
            "orphan-long-take-sender-context-delete", "orphan-long-take-suspend-partner",
            "orphan-long-take-reply-cap-delete", "orphan-long-take-reply-delete",
            "untyped-retype-unheld-long-take-caps-server",
            "unheld-long-take-caps-server-set-space",
            "unheld-long-take-caps-server-set-priority",
            "untyped-retype-unheld-long-take-caps-reply",
            "unheld-long-take-caps-reply-cap-mint",
            "untyped-retype-unheld-long-take-caps-server-context",
            "unheld-long-take-caps-server-context-configure",
            "unheld-long-take-caps-bind-server", "unheld-long-take-caps-resume-server",
            "unheld-long-take-caps-root-parks-for-server",
            "unheld-long-take-caps-server-restarts-root",
            "unheld-long-take-caps-server-receives",
            "unheld-long-take-caps-server-context-delete",
            "unheld-long-take-caps-root-resumes-partner", "unheld-long-take-caps-root-parks",
            "unheld-long-take-caps-partner-calls", "unheld-long-take-caps-server-resumes-root",
            "unheld-long-take-caps-server-waits",
            "unheld-long-take-caps-server-delete",
            "untyped-retype-unheld-long-take-caps-sender",
            "unheld-long-take-caps-sender-set-space",
            "unheld-long-take-caps-sender-set-priority",
            "untyped-retype-unheld-long-take-caps-sender-context",
            "unheld-long-take-caps-sender-context-configure",
            "unheld-long-take-caps-bind-sender", "unheld-long-take-caps-resume-sender",
            "unheld-long-take-caps-root-waits-sender",
            "unheld-long-take-caps-sender-wakes-root", "unheld-long-take-caps-sender-sends",
            "unheld-long-reply-recv-takes-installs-cap",
            "unheld-long-reply-recv-takes-installed-signal",
            "unheld-long-reply-recv-takes-installed-wait",
            "unheld-long-reply-recv-takes-installed-delete",
            "unheld-long-take-caps-suspend-sender", "unheld-long-take-caps-sender-delete",
            "unheld-long-take-caps-sender-context-delete",
            "unheld-long-take-caps-suspend-partner", "unheld-long-take-caps-reply-cap-delete",
            "unheld-long-take-caps-reply-delete", "untyped-retype-unlinked-long-take-server",
            "unlinked-long-take-server-set-space", "unlinked-long-take-server-set-priority",
            "untyped-retype-unlinked-long-take-reply", "unlinked-long-take-reply-cap-mint",
            "unlinked-long-take-configure", "unlinked-long-take-bind-partner",
            "untyped-retype-unlinked-long-take-server-context",
            "unlinked-long-take-server-context-configure", "unlinked-long-take-bind-server",
            "unlinked-long-take-resume-server", "unlinked-long-take-root-parks-for-server",
            "unlinked-long-take-server-restarts-root", "unlinked-long-take-server-receives",
            "unlinked-long-take-server-context-delete",
            "unlinked-long-take-root-resumes-partner", "unlinked-long-take-root-parks",
            "unlinked-long-take-partner-calls", "unlinked-long-take-server-resumes-root",
            "unlinked-long-take-server-waits",
            "unlinked-long-take-unbind",
            "unlinked-long-take-server-delete", "unlinked-long-take-rebind-partner",
            "untyped-retype-unlinked-long-take-sender", "unlinked-long-take-sender-set-space",
            "unlinked-long-take-sender-set-priority",
            "untyped-retype-unlinked-long-take-sender-context",
            "unlinked-long-take-sender-context-configure", "unlinked-long-take-bind-sender", "unlinked-long-take-resume-sender",
            "unlinked-long-take-root-waits-sender", "unlinked-long-take-sender-wakes-root",
            "unlinked-long-take-sender-sends", "unlinked-long-reply-recv-takes",
            "unlinked-long-take-suspend-sender", "unlinked-long-take-sender-delete",
            "unlinked-long-take-sender-context-delete",
            "unlinked-long-take-suspend-partner", "unlinked-long-take-unbind-partner",
            "unlinked-long-take-reply-cap-delete", "unlinked-long-take-reply-delete",
            "untyped-retype-unlinked-long-take-caps-server",
            "unlinked-long-take-caps-server-set-space",
            "unlinked-long-take-caps-server-set-priority",
            "untyped-retype-unlinked-long-take-caps-reply",
            "unlinked-long-take-caps-reply-cap-mint", "unlinked-long-take-caps-configure",
            "unlinked-long-take-caps-bind-partner",
            "untyped-retype-unlinked-long-take-caps-server-context",
            "unlinked-long-take-caps-server-context-configure",
            "unlinked-long-take-caps-bind-server", "unlinked-long-take-caps-resume-server",
            "unlinked-long-take-caps-root-parks-for-server",
            "unlinked-long-take-caps-server-restarts-root",
            "unlinked-long-take-caps-server-receives",
            "unlinked-long-take-caps-server-context-delete",
            "unlinked-long-take-caps-root-resumes-partner",
            "unlinked-long-take-caps-root-parks", "unlinked-long-take-caps-partner-calls",
            "unlinked-long-take-caps-server-resumes-root",
            "unlinked-long-take-caps-server-waits",
            "unlinked-long-take-caps-unbind", "unlinked-long-take-caps-server-delete",
            "unlinked-long-take-caps-rebind-partner",
            "untyped-retype-unlinked-long-take-caps-sender",
            "unlinked-long-take-caps-sender-set-space",
            "unlinked-long-take-caps-sender-set-priority",
            "untyped-retype-unlinked-long-take-caps-sender-context",
            "unlinked-long-take-caps-sender-context-configure",
            "unlinked-long-take-caps-bind-sender",
            "unlinked-long-take-caps-resume-sender",
            "unlinked-long-take-caps-root-waits-sender",
            "unlinked-long-take-caps-sender-wakes-root", "unlinked-long-take-caps-sender-sends",
            "unlinked-long-reply-recv-takes-installs-cap",
            "unlinked-long-reply-recv-takes-installed-signal",
            "unlinked-long-reply-recv-takes-installed-wait",
            "unlinked-long-reply-recv-takes-installed-delete",
            "unlinked-long-take-caps-suspend-sender", "unlinked-long-take-caps-sender-delete",
            "unlinked-long-take-caps-sender-context-delete",
            "unlinked-long-take-caps-suspend-partner", "unlinked-long-take-caps-unbind-partner",
            "unlinked-long-take-caps-reply-cap-delete", "unlinked-long-take-caps-reply-delete",
            # WS-SX SX26: the held reply-receive takes, each shape.
            # WS-SX SX26: the fault answers' takes over the rendezvous (long), held and unlinked arms.
            "cap-fault-take-reply-recv-long", "cap-fault-delivered-to-take-reply-recv-long",
            "held-fault-take-root-reply-recv", "held-fault-take-root-reply-recv-long",
            "held-cap-fault-delivered-to-take-reply-recv",
            "held-cap-fault-delivered-to-take-reply-recv-long",
            "unlinked-fault-take-root-reply-recv", "unlinked-fault-take-root-reply-recv-long",
            "unlinked-cap-fault-delivered-to-take-reply-recv",
            "unlinked-cap-fault-delivered-to-take-reply-recv-long",
            # WS-SX SX41: the Call takes answering a fault, on the rendezvous,
            # unlinked and held arms and on the rendezvous arm of a server
            # holding its own context, at one word and at 120 words.
            "rendezvous-fault-call-take-reply-recv", "rendezvous-fault-call-take-reply-recv-long",
            "unlinked-fault-call-take-reply-recv", "unlinked-fault-call-take-reply-recv-long",
            "own-context-fault-call-take-reply-recv",
            "own-context-fault-call-take-reply-recv-long",
            "held-fault-call-take-reply-recv", "held-fault-call-take-reply-recv-long",
            # WS-SX SX41: the unheld arm answering a fault, its receive leg taking
            # a queued send and a queued Call, at one word and at 120 words.
            "unheld-fault-take-root-reply-recv", "unheld-fault-take-root-reply-recv-long",
            "unheld-fault-call-take-reply-recv", "unheld-fault-call-take-reply-recv-long",
            # WS-SX SX41: the donated arm answering a fault, its receive leg
            # taking a queued send and a queued Call, at one word and at 120 words.
            "donated-fault-take-root-reply-recv", "donated-fault-take-root-reply-recv-long",
            "donated-fault-call-take-reply-recv", "donated-fault-call-take-reply-recv-long",
            # WS-SX SX41: a server holding its own context answering a fault on
            # the unheld and unlinked arms, taking a queued Call.
            "own-context-unheld-fault-call-take-reply-recv",
            "own-context-unheld-fault-call-take-reply-recv-long",
            "own-context-unlinked-fault-call-take-reply-recv",
            "own-context-unlinked-fault-call-take-reply-recv-long",
            # WS-SX SX41: the held and unheld arms' Call takes, at one word and
            # at 120 words, transferring no capability and granting one.
            "held-reply-recv-takes-call", "held-long-reply-recv-takes-call",
            "held-reply-recv-takes-call-installs-cap",
            "held-long-reply-recv-takes-call-installs-cap",
            # WS-SX SX41: the donated arm's Send and Call takes, at one word and
            # at 120 words, transferring no capability and granting one.
            "donated-reply-recv-takes", "donated-long-reply-recv-takes",
            "donated-reply-recv-takes-installs-cap",
            "donated-long-reply-recv-takes-installs-cap",
            "donated-reply-recv-takes-call", "donated-long-reply-recv-takes-call",
            "donated-reply-recv-takes-call-installs-cap",
            "donated-long-reply-recv-takes-call-installs-cap",
            # WS-SX SX41: a server holding its own context taking a Call on the
            # rendezvous, unheld and unlinked arms, at one word and at 120
            # words, transferring no capability and granting one.
            "own-context-long-reply-recv-takes-call",
            "own-context-reply-recv-takes-call-installs-cap",
            "own-context-long-reply-recv-takes-call-installs-cap",
            "own-context-unheld-reply-recv-takes-call",
            "own-context-unheld-long-reply-recv-takes-call",
            "own-context-unheld-reply-recv-takes-call-installs-cap",
            "own-context-unheld-long-reply-recv-takes-call-installs-cap",
            "own-context-unlinked-reply-recv-takes-call",
            "own-context-unlinked-long-reply-recv-takes-call",
            "own-context-unlinked-reply-recv-takes-call-installs-cap",
            "own-context-unlinked-long-reply-recv-takes-call-installs-cap",
            # WS-SX SX27: the rendezvous and unlinked arms' Call take at 120 words, granting a
            # capability, and both.
            "untyped-retype-unlinked-call-take-long-server",
            "unlinked-call-take-long-server-set-space",
            "unlinked-call-take-long-server-set-priority",
            "untyped-retype-unlinked-call-take-long-reply",
            "unlinked-call-take-long-reply-cap-mint", "unlinked-call-take-long-configure",
            "unlinked-call-take-long-bind-partner",
            "untyped-retype-unlinked-call-take-long-server-context",
            "unlinked-call-take-long-server-context-configure",
            "unlinked-call-take-long-bind-server", "unlinked-call-take-long-resume-server",
            "unlinked-call-take-long-root-parks-for-server",
            "unlinked-call-take-long-server-restarts-root",
            "unlinked-call-take-long-server-receives",
            "unlinked-call-take-long-server-context-delete",
            "unlinked-call-take-long-root-resumes-partner",
            "unlinked-call-take-long-root-parks", "unlinked-call-take-long-partner-calls",
            "unlinked-call-take-long-server-resumes-root",
            "unlinked-call-take-long-server-waits",
            "unlinked-call-take-long-unbind", "unlinked-call-take-long-server-delete",
            "untyped-retype-unlinked-call-take-long-caller",
            "unlinked-call-take-long-caller-set-space",
            "unlinked-call-take-long-caller-set-priority",
            "unlinked-call-take-long-bind-caller", "unlinked-call-take-long-resume-caller",
            "unlinked-call-take-long-root-waits-caller",
            "unlinked-call-take-long-caller-wakes-root", "unlinked-call-take-long-caller-calls",
            "unlinked-long-reply-recv-takes-call", "unlinked-call-take-long-suspend-partner",
            "unlinked-call-take-long-root-replies", "unlinked-call-take-long-root-parks-after-reply",
            "unlinked-call-take-long-resume-root", "unlinked-call-take-long-caller-suspends",
            "unlinked-call-take-long-unbind-caller", "unlinked-call-take-long-caller-delete",
            "unlinked-call-take-long-reply-cap-delete", "unlinked-call-take-long-reply-delete",
            "untyped-retype-unlinked-call-take-caps-server",
            "unlinked-call-take-caps-server-set-space",
            "unlinked-call-take-caps-server-set-priority",
            "untyped-retype-unlinked-call-take-caps-reply",
            "unlinked-call-take-caps-reply-cap-mint", "unlinked-call-take-caps-configure",
            "unlinked-call-take-caps-bind-partner",
            "untyped-retype-unlinked-call-take-caps-server-context",
            "unlinked-call-take-caps-server-context-configure",
            "unlinked-call-take-caps-bind-server", "unlinked-call-take-caps-resume-server",
            "unlinked-call-take-caps-root-parks-for-server",
            "unlinked-call-take-caps-server-restarts-root",
            "unlinked-call-take-caps-server-receives",
            "unlinked-call-take-caps-server-context-delete",
            "unlinked-call-take-caps-root-resumes-partner",
            "unlinked-call-take-caps-root-parks", "unlinked-call-take-caps-partner-calls",
            "unlinked-call-take-caps-server-resumes-root",
            "unlinked-call-take-caps-server-waits",
            "unlinked-call-take-caps-unbind", "unlinked-call-take-caps-server-delete",
            "untyped-retype-unlinked-call-take-caps-caller",
            "unlinked-call-take-caps-caller-set-space",
            "unlinked-call-take-caps-caller-set-priority",
            "unlinked-call-take-caps-bind-caller", "unlinked-call-take-caps-resume-caller",
            "unlinked-call-take-caps-root-waits-caller",
            "unlinked-call-take-caps-caller-wakes-root", "unlinked-call-take-caps-caller-calls",
            "unlinked-reply-recv-takes-call-installs-cap",
            "unlinked-reply-recv-takes-call-installs-cap-installed-signal",
            "unlinked-reply-recv-takes-call-installs-cap-installed-wait",
            "unlinked-reply-recv-takes-call-installs-cap-installed-delete",
            "unlinked-call-take-caps-suspend-partner", "unlinked-call-take-caps-root-replies",
            "unlinked-call-take-caps-root-parks-after-reply", "unlinked-call-take-caps-resume-root",
            "unlinked-call-take-caps-caller-suspends", "unlinked-call-take-caps-unbind-caller",
            "unlinked-call-take-caps-caller-delete", "unlinked-call-take-caps-reply-cap-delete",
            "unlinked-call-take-caps-reply-delete",
            "untyped-retype-unlinked-call-take-long-caps-server",
            "unlinked-call-take-long-caps-server-set-space",
            "unlinked-call-take-long-caps-server-set-priority",
            "untyped-retype-unlinked-call-take-long-caps-reply",
            "unlinked-call-take-long-caps-reply-cap-mint",
            "unlinked-call-take-long-caps-configure",
            "unlinked-call-take-long-caps-bind-partner",
            "untyped-retype-unlinked-call-take-long-caps-server-context",
            "unlinked-call-take-long-caps-server-context-configure",
            "unlinked-call-take-long-caps-bind-server",
            "unlinked-call-take-long-caps-resume-server",
            "unlinked-call-take-long-caps-root-parks-for-server",
            "unlinked-call-take-long-caps-server-restarts-root",
            "unlinked-call-take-long-caps-server-receives",
            "unlinked-call-take-long-caps-server-context-delete",
            "unlinked-call-take-long-caps-root-resumes-partner",
            "unlinked-call-take-long-caps-root-parks",
            "unlinked-call-take-long-caps-partner-calls",
            "unlinked-call-take-long-caps-server-resumes-root",
            "unlinked-call-take-long-caps-server-waits",
            "unlinked-call-take-long-caps-unbind",
            "unlinked-call-take-long-caps-server-delete",
            "untyped-retype-unlinked-call-take-long-caps-caller",
            "unlinked-call-take-long-caps-caller-set-space",
            "unlinked-call-take-long-caps-caller-set-priority",
            "unlinked-call-take-long-caps-bind-caller",
            "unlinked-call-take-long-caps-resume-caller",
            "unlinked-call-take-long-caps-root-waits-caller",
            "unlinked-call-take-long-caps-caller-wakes-root",
            "unlinked-call-take-long-caps-caller-calls",
            "unlinked-long-reply-recv-takes-call-installs-cap",
            "unlinked-long-reply-recv-takes-call-installs-cap-installed-signal",
            "unlinked-long-reply-recv-takes-call-installs-cap-installed-wait",
            "unlinked-long-reply-recv-takes-call-installs-cap-installed-delete",
            "unlinked-call-take-long-caps-suspend-partner",
            "unlinked-call-take-long-caps-root-replies",
            "unlinked-call-take-long-caps-root-parks-after-reply",
            "unlinked-call-take-long-caps-resume-root",
            "unlinked-call-take-long-caps-caller-suspends",
            "unlinked-call-take-long-caps-unbind-caller",
            "unlinked-call-take-long-caps-caller-delete",
            "unlinked-call-take-long-caps-reply-cap-delete",
            "unlinked-call-take-long-caps-reply-delete", "untyped-retype-queued-caller-long",
            "queued-caller-long-set-space", "queued-caller-long-set-priority",
            "queued-caller-long-bind", "queued-caller-long-resume-caller",
            "queued-caller-long-root-waits", "queued-caller-long-caller-wakes-root",
            "queued-caller-long-calls", "queued-caller-long-root-receives",
            "queued-caller-long-root-replies", "queued-caller-long-root-parks-after-reply",
            "queued-caller-long-resume-root", "queued-caller-long-suspend-caller",
            "queued-caller-long-resume-lowered", "queued-caller-long-root-lowers-self",
            "queued-caller-long-caller-waits", "queued-caller-long-root-raises-self",
            "queued-caller-long-root-wakes-caller", "queued-caller-long-suspend-lowered",
            "queued-caller-long-resume-partner", "queued-caller-long-root-takes-partner",
            "queued-caller-long-partner-calls", "queued-caller-long-resume-caller-again",
            "queued-caller-long-lower-ready", "queued-caller-long-raise-ready",
            "queued-caller-long-root-waits-again", "queued-caller-long-caller-wakes-root-again",
            "queued-caller-long-calls-again", "queued-caller-long-reply-recv",
            "queued-caller-long-root-replies-again", "queued-caller-long-suspend-partner",
            "queued-caller-long-root-parks-again", "queued-caller-long-resume-root-again",
            "queued-caller-long-suspend-caller-again", "queued-caller-long-unbind",
            "queued-caller-long-delete", "untyped-retype-queued-caller-long-partner-context", "queued-caller-long-partner-context-configure", "queued-caller-long-bind-partner", "queued-caller-long-partner-context-delete", "untyped-retype-queued-caller-caps",
            "queued-caller-caps-set-space", "queued-caller-caps-set-priority",
            "queued-caller-caps-bind", "queued-caller-caps-resume-caller",
            "queued-caller-caps-root-waits", "queued-caller-caps-caller-wakes-root",
            "queued-caller-caps-calls", "queued-caller-caps-root-receives",
            "queued-caller-caps-root-replies", "queued-caller-caps-root-parks-after-reply",
            "queued-caller-caps-resume-root", "queued-caller-caps-suspend-caller",
            "queued-caller-caps-resume-lowered", "queued-caller-caps-root-lowers-self",
            "queued-caller-caps-caller-waits", "queued-caller-caps-root-raises-self",
            "queued-caller-caps-root-wakes-caller", "queued-caller-caps-suspend-lowered",
            "queued-caller-caps-resume-partner", "queued-caller-caps-root-takes-partner",
            "queued-caller-caps-partner-calls", "queued-caller-caps-resume-caller-again",
            "queued-caller-caps-lower-ready", "queued-caller-caps-raise-ready",
            "queued-caller-caps-root-waits-again", "queued-caller-caps-caller-wakes-root-again",
            "queued-caller-caps-calls-again", "queued-caller-reply-recv-installs-cap",
            "queued-caller-reply-recv-installs-cap-installed-signal",
            "queued-caller-reply-recv-installs-cap-installed-wait",
            "queued-caller-reply-recv-installs-cap-installed-delete",
            "queued-caller-caps-root-replies-again", "queued-caller-caps-suspend-partner",
            "queued-caller-caps-root-parks-again", "queued-caller-caps-resume-root-again",
            "queued-caller-caps-suspend-caller-again", "queued-caller-caps-unbind",
            "queued-caller-caps-delete", "untyped-retype-queued-caller-caps-partner-context", "queued-caller-caps-partner-context-configure", "queued-caller-caps-bind-partner", "queued-caller-caps-partner-context-delete", "untyped-retype-queued-caller-long-caps",
            "queued-caller-long-caps-set-space", "queued-caller-long-caps-set-priority",
            "queued-caller-long-caps-bind", "queued-caller-long-caps-resume-caller",
            "queued-caller-long-caps-root-waits", "queued-caller-long-caps-caller-wakes-root",
            "queued-caller-long-caps-calls", "queued-caller-long-caps-root-receives",
            "queued-caller-long-caps-root-replies", "queued-caller-long-caps-root-parks-after-reply",
            "queued-caller-long-caps-resume-root", "queued-caller-long-caps-suspend-caller",
            "queued-caller-long-caps-resume-lowered",
            "queued-caller-long-caps-root-lowers-self", "queued-caller-long-caps-caller-waits",
            "queued-caller-long-caps-root-raises-self",
            "queued-caller-long-caps-root-wakes-caller",
            "queued-caller-long-caps-suspend-lowered", "queued-caller-long-caps-resume-partner",
            "queued-caller-long-caps-root-takes-partner",
            "queued-caller-long-caps-partner-calls",
            "queued-caller-long-caps-resume-caller-again",
            "queued-caller-long-caps-lower-ready", "queued-caller-long-caps-raise-ready",
            "queued-caller-long-caps-root-waits-again",
            "queued-caller-long-caps-caller-wakes-root-again",
            "queued-caller-long-caps-calls-again", "queued-caller-long-reply-recv-installs-cap",
            "queued-caller-long-reply-recv-installs-cap-installed-signal",
            "queued-caller-long-reply-recv-installs-cap-installed-wait",
            "queued-caller-long-reply-recv-installs-cap-installed-delete",
            "queued-caller-long-caps-root-replies-again",
            "queued-caller-long-caps-suspend-partner",
            "queued-caller-long-caps-root-parks-again",
            "queued-caller-long-caps-resume-root-again",
            "queued-caller-long-caps-suspend-caller-again", "queued-caller-long-caps-unbind",
            "queued-caller-long-caps-delete", "untyped-retype-queued-caller-long-caps-partner-context", "queued-caller-long-caps-partner-context-configure", "queued-caller-long-caps-bind-partner", "queued-caller-long-caps-partner-context-delete",
        } | {f"window-full-delete-{i}" for i in range(26)} | {
            f"populated-cycle-{i}-{step}"
            for i in range(10)
            for step in ("map", "table-unmap", "unmap-stale", "table-map")
        }
        observed = set(names) | {m.group(1) for m in returned}
        if observed != expected:
            failures.append(f"heap-allocations-per-syscall: scenarios {sorted(observed ^ expected)} differ from the pinned set")
        runs = [(m.group(1), m.group(2) is not None) for m in readings]
        trips = [(m.group(1), m.group(2) is not None) for m in returned]
        carved = {}
        for m in carves:
            key = (m.group(1), m.group(2) is not None)
            if key in carved:
                failures.append(f"heap-allocations-per-syscall: {m.group(1)}: named two carves in one run")
            carved[key] = (m.group(3), int(m.group(4)))
            # WS-UC UC7: an object's own cells fit the bytes its carve charged
            # the untyped (the exerciser prints the kernel's charged size, its
            # table held to sele4n-abi's `object_size` and that to the compiled
            # Lean): an honest size is never below what the carve builds.
            # WS-UC UC10 carves the ASID pool's cells into its own range, so the
            # pool is held to it like every other kind.
            if m.group(3) not in carve_cells:
                pass
            elif carve_cells[m.group(3)][1] > int(m.group(7)):
                failures.append(f"heap-allocations-per-syscall: {m.group(1)} carved {m.group(3)}, whose {carve_cells[m.group(3)][1]} bytes exceed the {m.group(7)} its carve charged: {m.group(0)!r}")
        built_re = re.compile(r"\[smp-test\] heap-allocations-per-syscall: ([a-z0-9-]+): core 0( \(first call\))?: built in range (\d+) cells (\d+)(?: read back ([a-z-]+))?$")
        built = {}
        for line in lines:
            m = built_re.fullmatch(line)
            if m:
                key = (m.group(1), m.group(2) is not None)
                if key in built:
                    failures.append(f"heap-allocations-per-syscall: {m.group(1)}: two range readings in one run")
                built[key] = (int(m.group(3)), int(m.group(4)), m.group(5))
        for key, (kind, count) in carved.items():
            if key not in built:
                failures.append(f"heap-allocations-per-syscall: {key[0]}: carved {kind} with no range reading")
                continue
            objects, cells, back = built[key]
            want = (count, carve_cells.get(kind, (0, 0))[0] * count) if kind in region_kinds else (0, 0)
            if (objects, cells) != want:
                failures.append(f"heap-allocations-per-syscall: {key[0]}: carved {kind} x{count} built {objects} objects holding {cells} cells in range, expected {want[0]} holding {want[1]}")
            # WS-UC UC9: the first object, read back through its cell after
            # the carve's commit, is of the carved kind: a commit write that
            # landed on an object built in its range would show here, the
            # make-pool's pool included (WS-UC UC10).
            if back != kind.split("/")[0]:
                failures.append(f"heap-allocations-per-syscall: {key[0]}: carved {kind}, read back {back}")
        for key in built:
            if key not in carved:
                failures.append(f"heap-allocations-per-syscall: {key[0]}: a range reading with no carve")
        # WS-UC UC9: a retype's restarts are each a reset chunk that stopped
        # (UC8) or, for a kind built in its range, the reset that cleared bytes
        # and stopped before the build.  Only retypes restart; the revoked
        # frame's carve below, a one-chunk reset, pins the second to one.
        restart_re = re.compile(r"\[smp-test\] heap-allocations-per-syscall: ([a-z0-9-]+): core 0( \(first call\))?: restarted after its reset (\d+)$")
        for line in lines:
            m = restart_re.fullmatch(line)
            if m and (m.group(1), m.group(2) is not None) not in carved:
                failures.append(f"heap-allocations-per-syscall: {m.group(1)}: restarted after its reset, but carved nothing")
        # WS-UC UC9 and WS-PK B2: the frame revoked while core 1 ran under its
        # address space was acknowledged by core 1 before the revoke returned,
        # and the endpoint carved after the reset was built at its page, once
        # in each run; the carve itself restarted once after its reset.
        for first in (True, False):
            suffix = " (first call)" if first else ""
            if lines.count(f"[smp-test] heap-allocations-per-syscall: revoke-mapped: core 0{suffix}: core 1 acknowledged the revoke's round before it returned; the endpoint was built at the frame's page") != 1:
                failures.append(f"heap-allocations-per-syscall: revoke-mapped{suffix}: no run showed the revoke acknowledged by core 1 and the endpoint built at the frame's page")
            if lines.count(f"[smp-test] heap-allocations-per-syscall: revoke-mapped-carve-endpoint: core 0{suffix}: restarted after its reset 1") != 1:
                failures.append(f"heap-allocations-per-syscall: revoke-mapped-carve-endpoint{suffix}: the carve over the revoked frame did not restart once after its reset")
        for name in sorted(observed | expected):
            for first in (True, False):
                which = "first call" if first else "steady state"
                if runs.count((name, first)) != 1 or trips.count((name, first)) != 1:
                    failures.append(f"heap-allocations-per-syscall: {name} ({which}): expected one reading and one returned, blocked or resumed round trip on core 0")
        for key in carved:
            if key not in trips:
                failures.append(f"heap-allocations-per-syscall: {key[0]}: a carve named with no returned round trip")
        # Every arm the kernel's router routes a syscall to has a measured
        # round trip.  The arms are derived by the router itself
        # (`scripts/exerciser_route_coverage.lean`, run by Lean, which routes
        # every syscall number and message-info shape the ABI decodes); the
        # evidence is each pinned scenario's operation, routed words and answer, as the
        # exerciser printed them beside its reading, routed by the same
        # router.  A tool that cannot run, or answers nonzero, fails the gate.
        routed_re = re.compile(r"\[smp-test\] heap-allocations-per-syscall: ([a-z0-9-]+): core 0( \(first call\))?: routed op=([0-9]+) x7=(0x[0-9a-f]+) x1=(0x[0-9a-f]+) answered (0x[0-9a-f]+|blocked|resumed) instructions=[0-9]+(?: waited=[0-9]+)?")
        # A round trip is evidence for its arm only if its reading's window
        # entered the kernel through the syscall entry: a trip the HAL refused
        # before the kernel ran measured no arm.
        svc_entry_re = re.compile(r"\[smp-test\] heap-allocations-per-syscall: ([a-z0-9-]+): core 0( \(first call\))?: entered (\S+)")
        svc_entered = set()
        for line in lines:
            m = svc_entry_re.fullmatch(line)
            if m and "src/svc_dispatch.rs:" in m.group(3):
                svc_entered.add((m.group(1), m.group(2) is not None))
        evidence = []
        for line in lines:
            m = routed_re.fullmatch(line)
            key = (m.group(1), m.group(2) is not None) if m else None
            if m and m.group(1) in expected and key in runs and key in svc_entered:
                evidence.append(f"{m.group(1)}{'/first' if m.group(2) else ''} {m.group(3)} {m.group(4)} {m.group(5)} {m.group(6)}")
        try:
            coverage = subprocess.run(
                ["lake", "env", "lean", "--run", "scripts/exerciser_route_coverage.lean"],
                cwd=os.environ["EXERCISER_REPO_ROOT"], input="\n".join(evidence) + "\n",
                capture_output=True, text=True, timeout=600)
        except (OSError, KeyError, subprocess.SubprocessError) as error:
            failures.append(f"heap-allocations-per-syscall: the route coverage could not run: {error}")
        else:
            reported = [l[len("FAIL: "):] for l in coverage.stderr.split("\n") if l.startswith("FAIL: ")]
            for finding in reported:
                failures.append(f"heap-allocations-per-syscall: route coverage: {finding}")
            if coverage.returncode != 0 and not reported:
                failures.append(f"heap-allocations-per-syscall: the route coverage answered {coverage.returncode}: {coverage.stderr.strip()!r}")
            if coverage.returncode == 0 and reported:
                failures.append("heap-allocations-per-syscall: the route coverage reported findings and answered 0")
        # Every kernel-entry site has a measured reading that entered it.  The
        # sites are the HAL's own `crate::kernel_entry::with_kernel_entry(`
        # calls, derived from the code by its `build.rs` and printed by the
        # image; each reading names the sites its window entered, tallied by
        # the bracket's caller.  The exerciser's own brackets (its file) are
        # not kernel entries a thread or device takes, the one exclusion.  An
        # entry the table does not name, or a window the image could not
        # attribute, fails the gate.
        site_re = re.compile(r"\[smp-test\] heap-allocations-per-syscall: kernel-entry site (src/[a-z0-9_/]+\.rs:\d+)")
        entered_re = re.compile(r"\[smp-test\] heap-allocations-per-syscall: ([a-z0-9-]+): core \d+( \(first call\))?: entered (\S+)")
        sites = [m.group(1) for m in (site_re.fullmatch(line) for line in lines) if m]
        if not sites:
            failures.append("heap-allocations-per-syscall: the image printed no kernel-entry site")
        if len(set(sites)) != len(sites):
            failures.append(f"heap-allocations-per-syscall: the kernel-entry sites repeat: {sites}")
        entered_sites = set()
        windows = {"secondary-ticks", "secondary-reschedule", "secondary-entry"}
        for line in lines:
            m = entered_re.fullmatch(line)
            if m is None:
                continue
            if m.group(1) not in expected and m.group(1) not in windows:
                failures.append(f"heap-allocations-per-syscall: entered sites named for {m.group(1)}, not a pinned reading: {line!r}")
                continue
            if m.group(3) == "none":
                continue
            for site in m.group(3).split(","):
                if site not in sites:
                    failures.append(f"heap-allocations-per-syscall: {m.group(1)} entered {site}, which is not a kernel-entry site: {line!r}")
                else:
                    entered_sites.add(site)
        for site in sites:
            if not site.startswith("src/smp_exercisers.rs:") and site not in entered_sites:
                failures.append(f"heap-allocations-per-syscall: the kernel-entry site {site} has no measured reading that entered it")
        for m in readings:
            before, after, delta = (int(g) for g in m.groups()[2:5])
            kind, count = carved.get((m.group(1), m.group(2) is not None), (None, 0))
            if kind is not None and kind not in carve_cells:
                failures.append(f"heap-allocations-per-syscall: {m.group(1)} carved {kind}, whose cells the gate does not know: {m.group(0)!r}")
                continue
            if kind is not None and not 1 <= count <= 26:
                failures.append(f"heap-allocations-per-syscall: {m.group(1)} carved {count} objects, not a window of 1 to 26: {m.group(0)!r}")
                continue
            # A window of `count` objects carves each with its own cells: the
            # pin is the object's, times the count.
            pin, byte_pin = (carve_cells[kind][0] * count, carve_cells[kind][1] * count) if kind is not None and kind not in region_kinds else (0, 0)
            if after < before or delta != after - before:
                failures.append(f"heap-allocations-per-syscall: the reading is not a delta: {m.group(0)!r}")
                continue
            if m.group(6) == "unrecorded" or m.group(7) == "unrecorded":
                failures.append(f"heap-allocations-per-syscall: the heap no longer recorded the reading's sizes: {m.group(0)!r}")
                continue
            groups = [] if m.group(7) == "none" else [tuple(int(x) for x in g.split("x")) for g in m.group(7).split(",")]
            sizes = [size for size, _ in groups]
            if sizes != sorted(set(sizes)) or any(count == 0 for _, count in groups):
                failures.append(f"heap-allocations-per-syscall: the sizes are not ascending distinct groups: {m.group(0)!r}")
            elif sum(count for _, count in groups) != delta:
                failures.append(f"heap-allocations-per-syscall: the sizes account for {sum(count for _, count in groups)} cells, the reading counted {delta}: {m.group(0)!r}")
            elif sum(size * count for size, count in groups) != int(m.group(6)):
                failures.append(f"heap-allocations-per-syscall: the bytes are not the sizes' total: {m.group(0)!r}")
            elif delta != pin and kind is not None:
                failures.append(f"heap-allocations-per-syscall: a retype carving {kind} x{count} read {delta}, the objects' own cells are {pin}: {m.group(0)!r}")
            elif int(m.group(6)) != byte_pin and kind is not None:
                failures.append(f"heap-allocations-per-syscall: a retype carving {kind} x{count} read {m.group(6)} bytes, the objects' own cells' bytes are {byte_pin}: {m.group(0)!r}")
            elif delta != pin:
                failures.append(f"heap-allocations-per-syscall: a kernel entry read {delta}, not 0: {m.group(0)!r}")
        # WS-UC UC1: every kind the retype's decode accepts has a carve
        # scenario and a delete of the carved capability, both pinned.  The
        # kinds come from the decode (`retype_object_kinds.lean`), each
        # constructor's name in kebab case, as the driver names a carve.  The
        # relation is read off the log in order: a first-call carve of the kind
        # names its object id and its capability's slot; the first delete of
        # that slot after it, with no other carve into the slot between, is
        # its delete; and the steady-state run of the same carve succeeded at
        # the same id afterwards.  The kernel draws a carve's id from its
        # range's free ids and only a retire returns one (WS-SX SX53.1), and
        # the id each carve logs is read back from the capability it made, so
        # the same id drawn again is the id the delete's retire returned.
        kinds = []
        derived = os.environ.get("RETYPE_OBJECT_KINDS", "")
        if os.environ.get("RETYPE_OBJECT_KINDS_STATUS", "1") != "0":
            failures.append(f"heap-allocations-per-syscall: the retype's object kinds could not be derived: {derived!r}")
        else:
            for line in derived.split("\n"):
                if not line.strip():
                    continue
                m = re.fullmatch(r"(\d+) SeLe4n\.Model\.KernelObjectType\.([a-zA-Z]+)", line.strip())
                if m is None:
                    failures.append(f"heap-allocations-per-syscall: an object kind line the gate cannot read: {line!r}")
                    continue
                kinds.append(re.sub(r"([A-Z])", lambda c: "-" + c.group(1).lower(), m.group(2)))
            if not kinds:
                failures.append("heap-allocations-per-syscall: the retype's decode answered no object kind")
        carve_re = re.compile(r"\[smp-test\] heap-allocations-per-syscall: ([a-z0-9-]+): core 0( \(first call\))?: carved ([a-z-]+)/\d+ x\d+ at (\d+) into (0x[0-9a-f]+/\d+) charged \d+$")
        delete_re = re.compile(r"\[smp-test\] heap-allocations-per-syscall: ([a-z0-9-]+): core 0( \(first call\))?: deleted (0x[0-9a-f]+/\d+)$")
        events = []
        for line in lines:
            m = carve_re.fullmatch(line)
            if m:
                events.append(("carve", m.group(1), m.group(2) is not None, m.group(3), m.group(4), m.group(5)))
                continue
            m = delete_re.fullmatch(line)
            if m:
                events.append(("delete", m.group(1), m.group(2) is not None, None, None, m.group(3)))
        for kind in kinds:
            carved_by = []
            deleted_by = []
            for i, (what, name, first, k, oid, slot) in enumerate(events):
                if what != "carve" or k != kind or not first or name not in expected:
                    continue
                steady = next((j for j in range(i + 1, len(events))
                               if events[j][:3] == ("carve", name, False) and events[j][4] == oid), None)
                if steady is None:
                    continue
                carved_by.append(name)
                for j in range(i + 1, steady):
                    e = events[j]
                    if e[0] == "carve" and e[5] == slot:
                        break
                    if e[0] == "delete" and e[5] == slot:
                        if e[2] and e[1] in expected:
                            deleted_by.append(e[1])
                        break
            if not carved_by:
                failures.append(f"heap-allocations-per-syscall: the retype can carve {kind}, and no pinned scenario carves it in both runs")
            elif not deleted_by:
                failures.append(f"heap-allocations-per-syscall: no pinned scenario deletes a carved {kind}'s capability before its carve runs again")

        # WS-UC UC4: a carve owns its cells, and its retire returns them.  The
        # owned-CNode window runs a CNode's carve, a capability copied into
        # one of its slots and out of it into a root slot, the carved slot's
        # delete and the carved capability's delete (the copy out lives on),
        # and reads this core's allocations and frees across all five: once
        # in each run, the cells allocated and the cells freed are each the
        # CNode's carve pin.  A cell the carve shares with another object, one
        # the escaped copy keeps, or one the retire leaves behind or takes
        # from another object, moves the frees off it.
        owned_re = re.compile(r"\[smp-test\] heap-allocations-per-syscall: owned-cnode-retire: core 0( \(first call\))?: allocated (\d+) freed (\d+) region cells (\d+) freed (\d+)$")
        owned = [m for m in (owned_re.fullmatch(line) for line in lines) if m]
        owned_carves = [carved.get(("untyped-retype-owned-cnode", first)) for first in (True, False)]
        owned_cnode = [c[0] if c is not None and c[1] == 1 else None for c in owned_carves]
        if owned_cnode[0] is None or owned_cnode[0] != owned_cnode[1] or owned_cnode[0] not in carve_cells:
            failures.append(f"heap-allocations-per-syscall: owned-cnode-retire: the carve named {owned_cnode}, not one pinned CNode kind in both runs")
        elif not owned_cnode[0].startswith("cnode/"):
            failures.append(f"heap-allocations-per-syscall: owned-cnode-retire: the carve made {owned_cnode[0]}, not a CNode")
        else:
            owned_pin = carve_cells[owned_cnode[0]][0]
            for first in (True, False):
                window = [m for m in owned if (m.group(1) is not None) == first]
                which = "first call" if first else "steady state"
                if len(window) != 1:
                    failures.append(f"heap-allocations-per-syscall: owned-cnode-retire ({which}): expected one window, found {len(window)}")
                    continue
                allocated, freed = int(window[0].group(2)), int(window[0].group(3))
                region_cells, region_freed = int(window[0].group(4)), int(window[0].group(5))
                # WS-UC UC9: the CNode is built in its range: no heap cell
                # moves, and its range's cells are the ones the retire returns.
                heap_pin = 0 if owned_cnode[0] in region_kinds else owned_pin
                range_pin = owned_pin if owned_cnode[0] in region_kinds else 0
                if allocated != heap_pin or freed != heap_pin:
                    failures.append(f"heap-allocations-per-syscall: owned-cnode-retire ({which}): allocated {allocated} and freed {freed}, the CNode's heap pin is {heap_pin}: {window[0].group(0)!r}")
                if region_cells != range_pin or region_freed != range_pin:
                    failures.append(f"heap-allocations-per-syscall: owned-cnode-retire ({which}): built {region_cells} and freed {region_freed} cells in range, the CNode's cells are {range_pin}: {window[0].group(0)!r}")

        # WS-ZA ZA6.1: each core's first entry, its bring-up reschedule, read
        # once per core (the boot core's after boot, each secondary's as it
        # comes up), each a delta of zero.
        # Each secondary's timer ticks and `.reschedule` SGI once it is up,
        # read on that core's own counter at the driver's start and its end:
        # one reading of each per core and run, with the line that says the
        # window took them, and each 0.
        for kind, took in (("secondary-ticks", r"took \d+ ticks"), ("secondary-reschedule", r"took the SGI")):
            for which in (" (first call)", ""):
                for core in (1, 2, 3):
                    prefix = f"[smp-test] heap-allocations-per-syscall: {kind}: core {core}{which}: "
                    window = [l for l in lines if l.startswith(prefix + "before=")]
                    taken = [l for l in lines if l.startswith(prefix) and re.fullmatch(took, l[len(prefix):])]
                    if len(window) != 1 or len(taken) != 1:
                        failures.append(f"heap-allocations-per-syscall: {kind}: core {core}{which}: expected one reading and one taken line, found {len(window)} and {len(taken)}")
                        continue
                    m = re.fullmatch(r"before=(\d+) after=(\d+) delta=(\d+) bytes=(\d+) sizes=(none|\d+x\d+(?:,\d+x\d+)*)", window[0][len(prefix):])
                    if m is None:
                        failures.append(f"heap-allocations-per-syscall: a reading the gate cannot read: {window[0]!r}")
                        continue
                    before, after, delta = int(m.group(1)), int(m.group(2)), int(m.group(3))
                    if after < before or delta != after - before:
                        failures.append(f"heap-allocations-per-syscall: the reading is not a delta: {window[0]!r}")
                    elif delta != 0:
                        failures.append(f"heap-allocations-per-syscall: a secondary's kernel entries read {delta}, not 0: {window[0]!r}")
        secondary = matches(r"\[smp-test\] heap-allocations-per-syscall: secondary-entry: core (\d+) \(first call\): before=(\d+) after=(\d+) delta=(\d+)$")
        cores = sorted(int(m.group(1)) for m in secondary)
        if cores != [0, 1, 2, 3]:
            failures.append(f"heap-allocations-per-syscall: secondary-entry: readings on cores {cores}, expected one on each of cores [0, 1, 2, 3]")
        for m in secondary:
            before, after, delta = (int(g) for g in m.groups()[1:])
            if after < before or delta != after - before:
                failures.append(f"heap-allocations-per-syscall: the reading is not a delta: {m.group(0)!r}")
            elif delta != 0:
                failures.append(f"heap-allocations-per-syscall: a core's first entry read {delta}, pinned at 0: {m.group(0)!r}")
    else:
        failures.append(f"unknown driver {driver!r}")
for failure in failures:
    print(failure)
PY
    ) || { record_failure "TRACE" "${label}: the exerciser check could not run"; return 1; }
    if [[ -n "${verdict}" ]]; then
        while IFS= read -r failure; do
            record_failure "TRACE" "${label}: ${failure}"
        done <<< "${verdict}"
        log_section "TRACE" "${label}: last 60 lines of the log:"
        tail -n 60 "${EXERCISER_LOG}"
        return 1
    fi
    # WS-PF PF1: each operation's instruction count, which the allocation
    # driver prints on every routed line, held to its ceiling in
    # `tests/fixtures/operation_cost_budget.json`; a ceiling raised against the
    # base revision (`origin/main` unless SELE4N_OPERATION_COST_BASE names
    # another) needs its reason.  The Lean-linked image alone runs the driver.
    local driver
    for driver in "$@"; do
        if [[ "${LEAN_KERNEL}" -eq 1 && ( "${driver}" == all || "${driver}" == heap-allocations-per-syscall ) ]]; then
            if [[ "${QEMU_BOARD}" != rpi5 ]]; then
                log_section "TRACE" "${label}: operation costs are held on raspi5b alone: this QEMU's cycle counter counts every PE"
                break
            fi
            if [[ "${EXERCISER_PER_PE_COUNTS:-0}" -ne 1 ]]; then
                record_failure "TRACE" "${label}: no per-PE instruction counts (the plugin did not load), so no operation cost was read"
                return 1
            fi
            # The log is kept where `--update` can read it after the run.
            mkdir -p "${REPO_ROOT}/.lake/build"
            cp "${EXERCISER_LOG}" "${REPO_ROOT}/.lake/build/exerciser-${QEMU_BOARD}.log"
            if ! python3 "${REPO_ROOT}/scripts/check_operation_cost.py" --log "${EXERCISER_LOG}" \
                    --board "${QEMU_BOARD}" --base "${SELE4N_OPERATION_COST_BASE:-origin/main}"; then
                record_failure "TRACE" "${label}: an operation's instruction count is off its ceiling"
                return 1
            fi
            break
        fi
    done
    log_section "TRACE" "PASS: ${label} ($(wc -l < "${EXERCISER_LOG}") lines, every banner a whole line)"
    return 0
}

# exerciser_gate ID SUBJECT DRIVER... [-- "$@"]: the whole of a single-driver
# gate — parse the arguments, then on each board (the Raspberry Pi 5 on
# `raspi5b`, then `virt`) boot and check, and report.
exerciser_gate() {
    local id="$1" subject="$2" driver="$3" known candidate
    shift 3
    exerciser_parse_args "$@"
    # A gate names a driver the library checks, or `all`; a driver nobody
    # checks would boot the image and decide nothing.
    known=0
    for candidate in "${EXERCISER_DRIVERS[@]}" all; do
        [[ "${driver}" == "${candidate}" ]] && known=1
    done
    if [[ "${known}" -ne 1 ]]; then
        echo "${0##*/}: unknown exerciser driver: ${driver}" >&2
        exit 2
    fi
    local image="HAL-only" board
    [[ "${LEAN_KERNEL}" -eq 1 ]] && image="Lean-linked"
    # Both boards' tools before either boots (`qemu_gate_boards`; the exerciser
    # image is always built, so a named KERNEL_BIN never narrows it), then
    # `raspi5b`, then `virt`.
    qemu_gate_boards 1
    for board in "${QEMU_GATE_BOARDS[@]}"; do
        qemu_select_board "${board}"
        log_section "META" "=== ${id}: ${subject} under ${QEMU_BOARD_LABEL} ==="
        exerciser_boot "${subject}, ${QEMU_BOARD_LABEL}, ${image} image, four PEs, EL2 entry" || true
        if exerciser_check "${subject} on ${QEMU_BOARD_LABEL}" "${driver}"; then
            log_section "META" "PASS: ${subject} on ${QEMU_BOARD_LABEL}"
        else
            log_section "META" "FAIL: ${subject} on ${QEMU_BOARD_LABEL}"
        fi
    done
    finalize_report
}

# exerciser_user_program_gate ID SUBJECT SUITE BANNER: a Tier-4 gate that needs
# a user-level driver program, which the image does not carry.  Reports NOT RUN
# with the reason and the banner the gate will require once it can run, and
# exits SELE4N_SKIP_EXIT; `run_gate_check` records it, and
# `SELE4N_REQUIRE_GATES=1` makes it a failure.
exerciser_user_program_gate() {
    local id="$1" subject="$2" suite="$3" banner="$4"
    echo "[SKIP] ${id}: ${subject} — NOT RUN: needs a user program"
    echo ""
    echo "  This gate drives kernel transitions from user space — a thread issuing the"
    echo "  syscalls on one core while a thread on another core observes the effect — so"
    echo "  it needs a user-level driver program.  The kernel image carries none: the"
    echo "  two initial threads WS-BP BP7.11 starts run no code, and a user program is"
    echo "  SM10's root task.  Until it exists this gate cannot run, and says so rather"
    echo "  than looking for its banner in an image with 'strings', which is what it"
    echo "  did until WS-BP BP8.4.  Registered: docs/REGISTERED_DEBT.md (WS-BP)."
    echo ""
    echo "  The property is established for every execution, machine-checked, by"
    echo "  ${suite}; this gate is its runtime spot-check on emulated cores."
    echo "  Once the driver program exists it must print, as a whole line:"
    echo "    ${banner}"
    exit "${SELE4N_SKIP_EXIT:-77}"
}
