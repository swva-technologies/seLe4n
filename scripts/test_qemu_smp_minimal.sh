#!/usr/bin/env bash
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
#
# WS-SM SM1.H.3 / WS-BP BP6.3 / WS-BP BP8.4 — the PE-withheld boot.
#
# Boots each board's image on TWO PEs, where the kernel expects four, and
# holds each image to what it must do with a machine narrower than it was built
# for.  The Raspberry Pi 5 image runs on rpi5_machine's `raspi5b` first, which
# marks the absent cores' CPU nodes "fail", then the `virt` image under QEMU
# `virt` (WS-RB RB5; both emulators are checked before either boots,
# `qemu_gate_boards`):
#
# * The HAL-only image boots: one secondary comes up, Phase 6 counts exactly
#   one, and no line names a core that does not exist.  (SM1.H.3's minimal
#   bring-up, which used to ask for a kernel ELF no target built.)
# * The Lean-linked image REFUSES: the kernel chose the board's four cores,
#   the firmware refuses CPU_ON for the third, and the start loop halts the
#   boot naming it (`[smp] FATAL: a core the kernel chose did not start`).
#   No core is released until every chosen core has started, so the core
#   that did start never enters its per-core init and nothing dispatches:
#   nothing is served on a machine that lacks a core the kernel chose.  The
#   check requires the refusal and the halt, and forbids a boot refusal
#   beside it, any attempt past the refused core, the started core's init
#   and any dispatch.  That is WS-BP BP6.3's second acceptance box, decided
#   by this run rather than asserted.
#
# Usage:
#   ./scripts/test_qemu_smp_minimal.sh                 # HAL-only: boots on two PEs
#   ./scripts/test_qemu_smp_minimal.sh --lean-kernel   # Lean-linked: refuses two PEs
#
# Exit codes:
#   0   PASS
#   77  SKIP / NOT RUN (SELE4N_SKIP_EXIT) — QEMU, cargo or the cross target is
#       missing.  REQUIRE_QEMU=1 makes an absent QEMU a failure.
#   1   FAIL

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck disable=SC1091
source "${SCRIPT_DIR}/test_lib.sh"
cd "${REPO_ROOT}"
# shellcheck disable=SC1091
source "${SCRIPT_DIR}/qemu_boot_lib.sh"
# shellcheck disable=SC1091
source "${SCRIPT_DIR}/qemu_exerciser_lib.sh"

exerciser_parse_args "$@"

# withheld_board BOARD: build BOARD's image, boot it on two PEs and check it.
withheld_board() {
qemu_select_board "$1"
log_section "META" "=== WS-SM SM1.H.3 / WS-BP BP6.3: the PE-withheld boot under ${QEMU_BOARD_LABEL} (-smp 2) ==="
qemu_build_image "${LEAN_KERNEL}" 0
qemu_cut_image
qemu_temp_file MINIMAL_LOG qemu_minimal

# The HAL-only image is done once its one secondary is ready; the Lean-linked
# one once it has refused (its FATAL line), under `-icount` for the reason
# `scripts/test_qemu.sh` states.
UNTIL_FRAGMENT="[smp] core 1: ready, entering kernel"
DEADLINE="${QEMU_TIMEOUT:-120}"
BOOT_EXTRA=()
LABEL="two PEs, HAL-only image, ${QEMU_BOARD_LABEL}, EL2 entry"
if [[ "${LEAN_KERNEL}" -eq 1 ]]; then
    UNTIL_FRAGMENT="[smp] FATAL:"
    DEADLINE="${QEMU_TIMEOUT:-300}"
    BOOT_EXTRA=(-icount "shift=0,sleep=off")
    LABEL="two PEs, Lean-linked image, ${QEMU_BOARD_LABEL}, EL2 entry"
fi

log_section "TRACE" "RUN: ${LABEL} — -machine ${QEMU_BOARD_MACHINE} -smp 2 (deadline: ${DEADLINE}s)"
qemu_run "${LABEL}" "${MINIMAL_LOG}" "${QEMU_BOARD_MACHINE}" 2 "${DEADLINE}" \
    "${UNTIL_FRAGMENT}" 1 "${BOOT_EXTRA[@]}" || true

verdict=$(python3 - "${MINIMAL_LOG}" "${LEAN_KERNEL}" <<'PY'
import re
import sys

log_path, lean = sys.argv[1], sys.argv[2] == "1"
with open(log_path, encoding="utf-8", errors="replace") as handle:
    lines = handle.read().split("\n")
failures = []
if not any(lines):
    failures.append("QEMU produced no output (hung or dead kernel)")

def require(text):
    if text not in lines:
        failures.append(f"{text!r} missing")

def require_prefix(prefix):
    if not any(line.startswith(prefix) for line in lines):
        failures.append(f"no line starts with {prefix!r}")

for number, line in enumerate(lines, 1):
    if re.search(r".\[(smp|boot|sched|tick|smp-test|gic|kernel-entry)\] ", line):
        failures.append(f"line {number} is torn: {line!r}")
    if re.search(r"(?i)panic|unhandled.*exception|serror", line):
        failures.append(f"line {number} reports a fatal condition: {line!r}")
    if re.match(r"\[smp\] core [23]:", line):
        failures.append(f"line {number} names a PE the machine does not have: {line!r}")
fatal = [line for line in lines if line.startswith("[boot] FATAL:")]
if lean:
    # The Lean kernel chose the board's four cores; the firmware refuses
    # CPU_ON for the third, and the start loop halts there, naming it.
    require_prefix("[smp] core 2 (cpu@0x")
    if not any(line.startswith("[smp] core 2 (cpu@0x") and ": PSCI CPU_ON refused: " in line
               for line in lines):
        failures.append("no line reports core 2's CPU_ON refused")
    require("[smp] FATAL: a core the kernel chose did not start; halting")
    if fatal:
        failures.append(f"a boot refusal beside the start refusal: {fatal!r}")
    for line in lines:
        # The loop stops at the first refusal: the fourth core is never asked.
        if line.startswith("[smp] core 3 ("):
            failures.append(f"the start went on past the refusal: {line!r}")
        # No core is released until every chosen core has started, so the
        # core that did start never enters its per-core init, and nothing
        # dispatches.
        if line.startswith("[smp] core 1: entering per-core init"):
            failures.append(f"a started core was released after the refusal: {line!r}")
        if line.startswith("[sched] core "):
            failures.append(f"a core dispatched in a halted boot: {line!r}")
else:
    require("[smp] core 1: ready, entering kernel")
    require("[boot] Phase 6: 1 secondary core(s) online (max requested: 4)")
    require("[boot] Boot complete")
    if fatal:
        failures.append(f"the HAL-only image refused a two-PE machine: {fatal!r}")
for failure in failures:
    print(failure)
PY
) || { record_failure "TRACE" "${LABEL}: the check could not run"; finalize_report; }
if [[ -n "${verdict}" ]]; then
    while IFS= read -r failure; do
        record_failure "TRACE" "${LABEL}: ${failure}"
    done <<< "${verdict}"
    log_section "TRACE" "${LABEL}: last 40 lines of the log:"
    tail -n 40 "${MINIMAL_LOG}"
    log_section "META" "FAIL: the PE-withheld boot on ${QEMU_BOARD_LABEL}"
else
    log_section "TRACE" "PASS: ${LABEL} ($(wc -l < "${MINIMAL_LOG}") lines)"
    log_section "META" "PASS: the PE-withheld boot on ${QEMU_BOARD_LABEL}"
fi
}

# Both boards' tools first; a HAL-only image named by KERNEL_BIN boots on its
# own board alone (`qemu_gate_boards`).
qemu_gate_boards "${LEAN_KERNEL}"
for board in "${QEMU_GATE_BOARDS[@]}"; do
    withheld_board "${board}"
done
finalize_report
