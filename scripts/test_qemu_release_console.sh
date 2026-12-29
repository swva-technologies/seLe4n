#!/usr/bin/env bash
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
#
# Odo's need X21 (decision D35): the shipped kernel gives the board's console
# to a program and never writes it.
#
# Every other QEMU lane boots a debug image (`kernel_console`), because what
# they check is what the kernel prints.  This lane boots the image as it ships
# (`QEMU_CONSOLE=handed-over` in `scripts/qemu_boot_lib.sh`): built without the
# console feature, held by `scripts/check_kernel_image.py --console
# handed-over` to carrying no console code, and booted on four PEs for each
# board, the Raspberry Pi 5 on rpi5_machine's `raspi5b` and QEMU's `virt`.  With
# nothing printed, the boot is read through QEMU's monitor instead, at the
# image's own symbols:
#
#   * the serial log is empty: not one byte, boot included;
#   * the fatal record (`sele4n_fatal_record`, `rust/sele4n-hal/src/fatal.rs`)
#     holds no record and no claim, so no core stopped;
#   * every PE has taken interrupts (`PER_CPU_STATS[i].irq_count`), so the
#     kernel booted and is running its scheduler on all four, silently.
#
# Exit codes:
#   0   PASS
#   77  SKIP (SELE4N_SKIP_EXIT) — QEMU, cargo or the cross target is missing;
#       REQUIRE_QEMU=1 makes an absent QEMU a failure.
#   1   FAIL

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck disable=SC1091
source "${SCRIPT_DIR}/test_lib.sh"
cd "${REPO_ROOT}"
# shellcheck disable=SC2034  # read by qemu_boot_lib.sh, sourced below
QEMU_CONSOLE="handed-over"
# shellcheck disable=SC1091
source "${SCRIPT_DIR}/qemu_boot_lib.sh"

log_section "META" "=== Odo X21: the shipped kernel boots silently and keeps running (raspi5b and virt, four PEs) ==="

# The window before the monitor reads memory.  A debug boot reaches every
# core's first idle dispatch in about two seconds under `-icount`.
WINDOW="${QEMU_RELEASE_WINDOW:-20}"
CORES=4
PASS=true

# image_symbol NAME: NAME's address in KERNEL_BIN.  The image runs at its link
# addresses (identity-mapped), so the address is the physical one the
# monitor's `xp` reads.
image_symbol() {
    local nm address
    nm=$(python3 -c 'import sys; sys.path.insert(0, sys.argv[1]); from check_fp_simd_free_objects import rust_llvm_tool; print(rust_llvm_tool("llvm-nm"))' "${REPO_ROOT}/scripts")
    address=$("${nm}" --defined-only "${KERNEL_BIN}" | awk -v name="$1" '$3 == name { print $1; exit }')
    if [[ -z "${address}" ]]; then
        record_failure "BUILD" "${KERNEL_BIN} defines no symbol ${1}"
        finalize_report
    fi
    printf '0x%s' "${address}"
}

# monitor_read SOCKET OUT CMD...: run each human monitor command through QMP
# (`human-monitor-command`, so no line editor echoes into the answer), the
# answers written to OUT, then quit QEMU.
monitor_read() {
    local socket="$1" out="$2"
    shift 2
    python3 -I - "${socket}" "${out}" "$@" <<'PY'
import json, socket, sys, time

path, out, commands = sys.argv[1], sys.argv[2], sys.argv[3:]
deadline = time.monotonic() + 10
while True:
    try:
        conn = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        conn.connect(path)
        break
    except OSError:
        if time.monotonic() > deadline:
            sys.exit(f"could not connect to QMP at {path}")
        time.sleep(0.1)
conn.settimeout(10)
stream = conn.makefile("rwb")

def reply():
    """The next answer to a command; asynchronous events are skipped."""
    while True:
        line = stream.readline()
        if not line:
            sys.exit("QMP closed the connection")
        message = json.loads(line)
        if "return" in message:
            return message["return"]
        if "error" in message:
            sys.exit(f"QMP refused a command: {message['error']}")

def execute(name, arguments=None):
    request = {"execute": name}
    if arguments is not None:
        request["arguments"] = arguments
    stream.write(json.dumps(request).encode() + b"\n")
    stream.flush()
    return reply()

json.loads(stream.readline())  # the greeting
execute("qmp_capabilities")
text = [execute("human-monitor-command", {"command-line": c}) for c in commands]
stream.write(b'{"execute": "quit"}\n')
stream.flush()
conn.close()
with open(out, "w") as f:
    f.write("\n".join(text))
PY
}

# words OUT: the 64-bit words of every `xp /Ngx` line in OUT, in order (the
# monitor ends its lines in CR LF).
words() {
    tr -d '\r' < "$1" | grep -E '^[0-9a-f]+: ' | sed -E 's/^[0-9a-f]+: //' | tr ' ' '\n' \
        | grep -E '^0x[0-9a-f]+$' || true
}

# release_boot LABEL MACHINE: boot the release image on MACHINE and read it.
release_boot() {
    local label="$1" machine="$2" log socket out record stats
    qemu_temp_file log qemu_release_log
    qemu_temp_file out qemu_release_monitor
    socket="${log}.monitor"
    QEMU_TEMP_FILES+=("${socket}")
    record=$(image_symbol sele4n_fatal_record)
    stats=$(image_symbol PER_CPU_STATS)
    log_section "TRACE" "RUN: ${label} — -machine ${machine} (${WINDOW}s, then the monitor)"
    qemu_run "${label}" "${log}" "${machine}" "${CORES}" "$((WINDOW + 30))" "" 0 \
        -icount "shift=0,sleep=off" -qmp "unix:${socket},server=on,wait=off" &
    local runner=$!
    sleep "${WINDOW}"
    # The record area: `current` (16 words), `previous` (16 words), `claim`.
    # The stats: one 64-byte slot (8 words) per core, `irq_count` first.
    if ! monitor_read "${socket}" "${out}" "xp /33gx ${record}" "xp /$((CORES * 8))gx ${stats}"; then
        record_failure "TRACE" "${label}: the QEMU monitor could not be read through QMP"
        PASS=false
    fi
    wait "${runner}" || true
    local all=() nonzero=0 core irq
    mapfile -t all < <(words "${out}")
    if [[ "${#all[@]}" -ne $((33 + CORES * 8)) ]]; then
        record_failure "TRACE" "${label}: the monitor returned ${#all[@]} words, not $((33 + CORES * 8)): $(head -c 600 "${out}")"
        PASS=false
        return
    fi
    if [[ -s "${log}" ]]; then
        record_failure "TRACE" "${label}: the shipped kernel wrote $(wc -c < "${log}") byte(s) to the console: $(head -c 200 "${log}" | tr -d '\0')"
        PASS=false
    else
        log_section "TRACE" "${label}: the console log is empty"
    fi
    for word in "${all[@]:0:33}"; do
        (( word != 0 )) && nonzero=$((nonzero + 1))
    done
    if (( nonzero != 0 )); then
        record_failure "TRACE" "${label}: the fatal record is not empty (${nonzero} nonzero word(s)): ${all[*]:0:33}"
        PASS=false
    else
        log_section "TRACE" "${label}: the fatal record is empty"
    fi
    for ((core = 0; core < CORES; core++)); do
        irq=${all[33 + core * 8]}
        if (( irq == 0 )); then
            record_failure "TRACE" "${label}: PE ${core} took no interrupt in ${WINDOW}s"
            PASS=false
        else
            log_section "TRACE" "${label}: PE ${core} took $((irq)) interrupt(s)"
        fi
    done
}

qemu_gate_boards 1
for board in "${QEMU_GATE_BOARDS[@]}"; do
    qemu_select_board "${board}"
    qemu_build_image 1
    qemu_cut_image
    case "${board}" in
        rpi5) release_boot "release image, Raspberry Pi 5, raspi5b, EL2 entry" "${QEMU_BOARD_MACHINE}" ;;
        virt) release_boot "release image, virt, EL1 entry" "virt,gic-version=2" ;;
    esac
done

if [[ "${PASS}" = true ]]; then
    log_section "META" "PASS: the shipped kernel boots silently and keeps running"
else
    log_section "META" "FAIL: the shipped kernel's silent boot"
fi
finalize_report
