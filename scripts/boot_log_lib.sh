#!/usr/bin/env bash
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
#
# WS-BP BP8.6: the one way this tree judges a boot log.  `scripts/test_qemu.sh`
# holds an emulated board's serial output to it and `scripts/rpi5_bench.sh`
# holds the Raspberry Pi 5's own to it, so the board and the emulator answer
# "did the kernel boot" by one check, not two.  Sourced, never executed; the
# caller sources `test_lib.sh` first, for `log_section` and `record_failure`.

# The fixture each kind of image is held to: the HAL-only boot's, or the
# Lean-linked boot's.
boot_log_fixture() {
    if [[ "$1" -eq 1 ]]; then
        echo "${REPO_ROOT}/tests/fixtures/qemu_lean_boot_expected.txt"
    else
        echo "${REPO_ROOT}/tests/fixtures/qemu_boot_expected.txt"
    fi
}

# The Lean-linked boot's unordered fragments: every secondary's IRQ readiness,
# which the boot core's Phase 7 counts, and every core's first idle dispatch;
# the fixture orders the boot core's own lines.
# shellcheck disable=SC2034  # read by the scripts that source this library
BOOT_LOG_LEAN_PER_CORE=(
    "[smp] core 1: IRQ-serviceable" "[smp] core 2: IRQ-serviceable" "[smp] core 3: IRQ-serviceable"
    "[sched] core 0: first idle dispatch" "[sched] core 1: first idle dispatch"
    "[sched] core 2: first idle dispatch" "[sched] core 3: first idle dispatch"
)

# A line matching this (case-insensitive basic regular expression) fails a
# boot wherever it appears; a bench run stops waiting once it sees one.
BOOT_LOG_FATAL='fatal\|panic\|unhandled.*exception\|SError'

# boot_log_fixture_verified FIXTURE: the fixture exists and matches its
# `.sha256` companion.
boot_log_fixture_verified() {
    local fixture="$1"
    if [[ ! -f "${fixture}" ]]; then
        record_failure "TRACE" "Boot fixture missing: ${fixture}"
        return 1
    fi
    # The fixture's `.sha256` companion (WS-BP BP8.1): a fixture edit must be
    # paired with a hash refresh in the same commit, as Tier 2 requires of every
    # `.expected` fixture.  Tier 2's sweep reads `*.expected.sha256` only, so the
    # boot check verifies its own.
    if ! (cd "$(dirname "${fixture}")" && sha256sum -c "$(basename "${fixture}").sha256" > /dev/null 2>&1); then
        record_failure "TRACE" "${fixture##*/} does not match its .sha256 companion (cd tests/fixtures && sha256sum ${fixture##*/} > ${fixture##*/}.sha256)"
        return 1
    fi
}

# boot_log_check LABEL LOG FIXTURE LEAN [FRAGMENT...]: the boot LOG holds no
# fatal line, the FIXTURE's fragments IN ORDER, then each extra FRAGMENT
# anywhere, and, when LEAN is 1, the Lean-linked boot's relations.  Every
# failure is recorded; the status is 1 when there was one.
boot_log_check() {
    local label="$1" log="$2" fixture="$3" lean="$4" pass=0
    shift 4
    if [[ ! -s "${log}" ]]; then
        record_failure "TRACE" "${label}: the run produced no output (hung or dead kernel)"
        return 1
    fi
    if grep -qi -- "${BOOT_LOG_FATAL}" "${log}"; then
        record_failure "TRACE" "${label}: fatal exception in boot output: $(grep -i -m1 -- "${BOOT_LOG_FATAL}" "${log}")"
        pass=1
    fi
    # The fixture's fragments in the order the fixture lists them: each must
    # occur on a line after the previous fragment's line.
    local after=0 check_name fragment line
    while IFS='|' read -r check_name fragment; do
        [[ "${check_name}" =~ ^[[:space:]]*# ]] && continue
        [[ -z "${check_name// /}" ]] && continue
        check_name=$(echo "${check_name}" | xargs)
        fragment=$(echo "${fragment}" | xargs)
        # No match is grep's status 1, which `set -e -o pipefail` would turn
        # into a silent exit; it is a missing fragment, and is reported.
        line=$(grep -n -F -m1 -- "${fragment}" < <(tail -n "+$((after + 1))" "${log}") | cut -d: -f1) || line=""
        if [[ -n "${line}" ]]; then
            after=$((after + line))
            log_section "TRACE" "PASS: ${label}: ${check_name} — '${fragment}' at line ${after}"
        else
            record_failure "TRACE" "${label}: ${check_name} — '${fragment}' missing after line ${after}"
            pass=1
        fi
    done < "${fixture}"
    for fragment in "$@"; do
        if grep -q -F -- "${fragment}" "${log}"; then
            log_section "TRACE" "PASS: ${label}: '${fragment}'"
        else
            record_failure "TRACE" "${label}: '${fragment}' missing from boot log"
            pass=1
        fi
    done
    if [[ "${lean}" -eq 1 ]]; then
        lean_boot_relations "${label}" "${log}" || pass=1
    fi
    log_section "TRACE" "${label}: $(wc -l < "${log}") lines of boot output"
    return "${pass}"
}

# lean_boot_relations LABEL LOG (v0.36.31): what the ordered fragments cannot
# state.  WS-BP BP4.2 -- the install precedes the release, and the release
# precedes every secondary's first line, so no secondary ran while the
# unbracketed install wrote the kernel state.  WS-BP BP2.5 -- the census after
# the install counts more live allocations than the one after the library
# initializer: the Lean kernel's own `IO` action allocated on the target and
# completed, with the heap's invariants intact at both points.
lean_boot_relations() {
    local label="$1" log="$2" verdict
    verdict=$(python3 - "${log}" <<'PY'
import re
import sys

with open(sys.argv[1], encoding="utf-8", errors="replace") as handle:
    lines = handle.read().split("\n")
failures = []

def indices(predicate):
    return [i for i, line in enumerate(lines) if predicate(line)]

install = indices(lambda l: l == "[boot] Phase 5: kernel state installed")
release = indices(lambda l: l == "[smp] releasing the secondaries under the install permit")
secondary = indices(lambda l: re.match(r"\[(smp|sched|tick)\] core [1-9]", l) is not None)
if len(install) != 1 or len(release) != 1:
    failures.append(f"expected one install line and one release line, found {len(install)} and {len(release)}")
elif not secondary:
    failures.append("no secondary line at all: the release was not followed by a bring-up")
else:
    if not install[0] < release[0]:
        failures.append("the release precedes the install")
    if not release[0] < secondary[0]:
        failures.append(f"a secondary ran before the release: {lines[secondary[0]]!r}")

census = re.compile(
    r"\[boot\] Lean heap after (the library initializer|the install): (\d+) live "
    r"allocation\(s\), (\d+) of (\d+) page\(s\) in use, invariants hold$")
found = {}
for i, line in enumerate(lines):
    match = census.match(line)
    if match:
        if match.group(1) in found:
            failures.append(f"a second census after {match.group(1)}")
        found[match.group(1)] = (i, int(match.group(2)), int(match.group(3)), int(match.group(4)))
if set(found) != {"the library initializer", "the install"}:
    failures.append(f"expected a census after the library initializer and after the install, found {sorted(found)}")
else:
    (i_init, live_init, used_init, pages_init) = found["the library initializer"]
    (i_boot, live_boot, used_boot, pages_boot) = found["the install"]
    if install and not i_init < install[0] < i_boot:
        failures.append("the censuses do not bracket the install")
    if not 0 < live_init < live_boot:
        failures.append(f"the install did not allocate: {live_init} then {live_boot} live allocation(s)")
    if pages_init != pages_boot or not 0 < used_init <= used_boot <= pages_boot:
        failures.append(f"the page counts are not a heap's: {used_init}/{pages_init} then {used_boot}/{pages_boot}")
for failure in failures:
    print(failure)
PY
) || { record_failure "TRACE" "${label}: the relation check could not run"; return 1; }
    if [[ -n "${verdict}" ]]; then
        while IFS= read -r failure; do
            record_failure "TRACE" "${label}: ${failure}"
        done <<< "${verdict}"
        return 1
    else
        log_section "TRACE" "PASS: ${label}: install, release, then the secondaries; the install allocated, with the heap's invariants intact"
    fi
}
