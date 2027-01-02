#!/usr/bin/env bash
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
#
# WS-BP BP8.6: the Raspberry Pi 5 bench -- the board itself, driven from the
# computer beside it.  The board network-boots from this computer's TFTP
# server, prints on its debug UART (the 3-pin connector between the micro-HDMI
# ports, the PL011 at 0x10_7D00_1000), and is powered through a Shelly smart
# plug, so a run needs nobody at the board:
#
#   stage  -> the boot files go where the board's bootloader fetches them
#   boot   -> the plug switches the board off, the line is emptied, serial
#             capture starts, the plug switches the board on, the log
#             is held to `boot_log_check` (`scripts/boot_log_lib.sh`), the same
#             check the emulated board's boot is held to
#   release-> the boot files are withdrawn and the board boots its own SD card
#
# The computer is prepared once by `scripts/rpi5_bench_host_setup.sh` and the
# board's bootloader once by `scripts/rpi5_bench_eeprom.sh`; both preview what
# they would change before they change anything.
#
# Usage:
#   scripts/rpi5_bench.sh config                 # the settings in force
#   scripts/rpi5_bench.sh power on|off|cycle|status
#   scripts/rpi5_bench.sh fetch COMMIT DIR       # CI's `rpi5-kernel-image-debug` for COMMIT (gh)
#   scripts/rpi5_bench.sh stage DIR [--armstub FILE]  # DIR holds kernel8.img and config.txt
#   scripts/rpi5_bench.sh boot [--timeout S] [--leave-on] [--log FILE] [--until TEXT]
#   scripts/rpi5_bench.sh release
#   scripts/rpi5_bench.sh self-test              # the bench against a fake plug and UART
#
# Settings: KEY=value lines in ${RPI5_BENCH_CONFIG:-~/.config/sele4n/rpi5-bench.conf}
# (outside the repository, which is public; written by the host setup, mode 600):
#   PI_ADDRESS      the board's IPv4 address (its fixed DHCP lease)
#   PLUG_ADDRESS    the Shelly plug's address (or host:port)
#   PLUG_PASSWORD   the plug's password, when its authentication is on (user admin)
#   SERIAL_DEVICE   the USB serial adapter (a /dev/serial/by-id/ path is stable)
#   TFTP_DIR        where the board's bootloader fetches from
#                   (default /var/lib/tftpboot/sele4n, the EEPROM's TFTP_PREFIX_STR)
#   LOG_DIR         where each run's serial log is kept (default ~/.local/state/sele4n/rpi5-bench)

set -euo pipefail
# A failure inside $(...) fails the command that reads it.
shopt -s inherit_errexit

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# Read by `scripts/boot_log_lib.sh`, which this script sources.
# shellcheck disable=SC2034
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

BENCH_CONFIG="${RPI5_BENCH_CONFIG:-${XDG_CONFIG_HOME:-${HOME}/.config}/sele4n/rpi5-bench.conf}"
BENCH_KEYS=(PI_ADDRESS PLUG_ADDRESS PLUG_PASSWORD SERIAL_DEVICE TFTP_DIR LOG_DIR)
# Every setting is read by name (`printf -v`, `${!key}`).
# shellcheck disable=SC2034
PI_ADDRESS=""
PLUG_ADDRESS=""
PLUG_PASSWORD=""
SERIAL_DEVICE=""
TFTP_DIR="/var/lib/tftpboot/sele4n"
LOG_DIR="${XDG_STATE_HOME:-${HOME}/.local/state}/sele4n/rpi5-bench"

# The boot files the bootloader fetches.  `config.txt` is written last and
# withdrawn first: its presence is what makes the board boot from the network.
BOOT_KERNEL="kernel8.img"
BOOT_CONFIG="config.txt"
BOOT_TREE="bcm2712-rpi-5-b.dtb"
# `stage --armstub FILE` stages FILE under this name and names it in the staged
# config, the way `scripts/rpi5_boot_files.py`'s card names TF-A's BL31: the
# firmware then enters the image through that BL31 instead of its own.
BOOT_ARMSTUB="bl31.bin"
# The bench's one line beyond the packaged `config.txt`: the bootloader prints
# its own progress on the same UART, so a board that never reaches the kernel
# says where it stopped.  `scripts/rpi5_boot_files.py`'s card adds its armstub
# line the same way, to the copy and never to the boot files.
BENCH_CONFIG_LINE="uart_2ndstage=1"
# How long the board stays off: in `power cycle`, where the plug turns itself
# back on after this many seconds (one request, so a cycle completes even if
# this computer stops mid-way), and in a run, before the line is emptied.
# Long enough for the PMIC to drop the board.
POWER_OFF_SECONDS="${RPI5_BENCH_POWER_OFF_SECONDS:-3}"
# After the last awaited line, how long the capture runs on for whatever is
# still in flight on the line.  The self-test shortens both.
DRAIN_SECONDS="${RPI5_BENCH_DRAIN_SECONDS:-1}"

die() { echo "rpi5_bench.sh: $*" >&2; exit 1; }

# load_config: read the settings file as data, never as shell.  Every line is a
# comment, blank or KEY=value for a known KEY; anything else is refused.
load_config() {
    [[ -f "${BENCH_CONFIG}" ]] \
        || die "no settings at ${BENCH_CONFIG}; run scripts/rpi5_bench_host_setup.sh first"
    local number=0 line key value
    while IFS= read -r line || [[ -n "${line}" ]]; do
        number=$((number + 1))
        [[ "${line}" =~ ^[[:space:]]*(#|$) ]] && continue
        [[ "${line}" =~ ^([A-Z_]+)=(.*)$ ]] \
            || die "${BENCH_CONFIG}:${number}: not KEY=value"
        key="${BASH_REMATCH[1]}"
        value="${BASH_REMATCH[2]}"
        case " ${BENCH_KEYS[*]} " in
            *" ${key} "*) printf -v "${key}" '%s' "${value}" ;;
            *) die "${BENCH_CONFIG}:${number}: unknown setting ${key}" ;;
        esac
    done < "${BENCH_CONFIG}"
}

need_setting() {
    local key
    for key in "$@"; do
        [[ -n "${!key}" ]] || die "${key} is not set in ${BENCH_CONFIG}"
    done
}

# ── The plug ───────────────────────────────────────────────────────────────
# Shelly's Gen2+ RPC over HTTP, which the Gen4 plugs speak.  The password, if
# any, reaches curl on its standard input, never on its command line.
plug_rpc() {
    local method="$1" query="${2:-}"
    need_setting PLUG_ADDRESS
    local url="http://${PLUG_ADDRESS}/rpc/${method}${query:+?${query}}"
    if [[ -n "${PLUG_PASSWORD}" ]]; then
        # Inside a curl config file's double quotes, \ and " are escaped.
        local password="${PLUG_PASSWORD//\\/\\\\}"
        password="${password//\"/\\\"}"
        printf 'user = "admin:%s"\n' "${password}" \
            | curl --fail --silent --show-error --max-time 10 --digest -K - -- "${url}"
    else
        curl --fail --silent --show-error --max-time 10 -- "${url}"
    fi
}

# plug_output: the switch's state, `true` or `false`, read off its JSON.
plug_output() {
    plug_rpc Switch.GetStatus "id=0" | python3 -I -c '
import json, sys
output = json.load(sys.stdin).get("output")
if not isinstance(output, bool):
    sys.exit("the plug did not report its output")
print("true" if output else "false")'
}

power() {
    case "${1:-}" in
        on) plug_rpc Switch.Set "id=0&on=true" > /dev/null ;;
        off) plug_rpc Switch.Set "id=0&on=false" > /dev/null ;;
        cycle)
            # Off now; the plug itself switches back on after POWER_OFF_SECONDS.
            # From off, the same request leaves it off, so switch on instead.
            local output
            output=$(plug_output) || die "the plug at ${PLUG_ADDRESS} did not answer"
            if [[ "${output}" == "true" ]]; then
                plug_rpc Switch.Set "id=0&on=false&toggle_after=${POWER_OFF_SECONDS}" > /dev/null
            else
                plug_rpc Switch.Set "id=0&on=true" > /dev/null
            fi
            ;;
        status)
            local output
            output=$(plug_output) || die "the plug at ${PLUG_ADDRESS} did not answer"
            if [[ "${output}" == "true" ]]; then echo "board power: on"; else echo "board power: off"; fi
            ;;
        *) die "power takes on, off, cycle or status" ;;
    esac
}

# ── The boot files ─────────────────────────────────────────────────────────
# bench_tree: the path of the device tree the board boots with -- the one the
# emulated board boots with, from the Raspberry Pi firmware release that
# rpi5_machine's `scripts/firmware` pins and checks by SHA-256, at the
# rpi5_machine commit `scripts/setup_rpi5_machine.sh` pins.  Fetched once into
# the cache.  RPI5_BENCH_TREE names a file to use instead.
bench_tree() {
    if [[ -n "${RPI5_BENCH_TREE:-}" ]]; then
        [[ -s "${RPI5_BENCH_TREE}" ]] || die "RPI5_BENCH_TREE=${RPI5_BENCH_TREE} is not a file"
        echo "${RPI5_BENCH_TREE}"
        return
    fi
    local commit cache file
    commit=$("${SCRIPT_DIR}/setup_rpi5_machine.sh" --commit)
    cache="${XDG_CACHE_HOME:-${HOME}/.cache}/sele4n/rpi5-bench/rpi5_machine-${commit}"
    if [[ ! -s "${cache}/firmware/${BOOT_TREE}" ]]; then
        echo "rpi5_bench.sh: fetching the device tree through rpi5_machine ${commit}'s scripts/firmware" >&2
        # The builder and the one file it reads beside it, at the pinned commit.
        for file in scripts/firmware tests/guest/linux/mainline.config; do
            mkdir -p "$(dirname "${cache}/${file}")"
            curl --fail --silent --show-error --location --retry 3 -o "${cache}/${file}.partial" \
                "https://raw.githubusercontent.com/swva-technologies/rpi5_machine/${commit}/${file}"
            mv -f "${cache}/${file}.partial" "${cache}/${file}"
        done
        bash "${cache}/scripts/firmware" "${cache}/firmware" "${BOOT_TREE}" >&2
    fi
    echo "${cache}/firmware/${BOOT_TREE}"
}

# place SOURCE NAME: SOURCE into TFTP_DIR as NAME, whole or not at all.  The
# copy is a new file in TFTP_DIR, so it takes the directory's SELinux label
# (a file moved in keeps its old label, and the TFTP server may not read it).
place() {
    local source="$1" name="$2"
    install -m 0644 -- "${source}" "${TFTP_DIR}/.${name}.partial"
    mv -f -- "${TFTP_DIR}/.${name}.partial" "${TFTP_DIR}/${name}"
}

stage() {
    local dir="" armstub=""
    while [[ $# -gt 0 ]]; do
        case "$1" in
            --armstub) [[ -f "${2:-}" && -s "${2:-}" ]] || die "--armstub takes a non-empty file"; armstub="$2"; shift 2 ;;
            -*) die "stage: unknown option $1" ;;
            *) [[ -z "${dir}" ]] || die "stage takes one directory"; dir="$1"; shift ;;
        esac
    done
    [[ -n "${dir}" && -d "${dir}" ]] || die "stage takes the directory holding ${BOOT_KERNEL} and ${BOOT_CONFIG}"
    need_setting TFTP_DIR
    [[ -d "${TFTP_DIR}" && -w "${TFTP_DIR}" ]] \
        || die "${TFTP_DIR} is not a directory this user can write; run scripts/rpi5_bench_host_setup.sh"
    [[ -s "${dir}/${BOOT_KERNEL}" ]] || die "${dir}/${BOOT_KERNEL} is missing or empty"
    # The packaged `config.txt` is parsed as the image build wrote it: exactly
    # its keys, each once (`scripts/rpi5_boot_files.py`).  When the linked ELF
    # is beside it, the whole package is checked against it.
    if [[ -f "${dir}/sele4n-kernel" ]]; then
        python3 "${SCRIPT_DIR}/rpi5_boot_files.py" check "${dir}/sele4n-kernel" "${dir}" > /dev/null
    else
        python3 "${SCRIPT_DIR}/rpi5_boot_files.py" machine-options "${dir}" > /dev/null
    fi
    local tree staged
    tree=$(bench_tree)
    staged=$(mktemp)
    # The bench's line goes on a line of its own, even after a last line that
    # has no newline.
    { cat -- "${dir}/${BOOT_CONFIG}"
      if [[ -n "$(tail -c 1 -- "${dir}/${BOOT_CONFIG}")" ]]; then echo; fi
      echo "${BENCH_CONFIG_LINE}"
      if [[ -n "${armstub}" ]]; then echo "armstub=${BOOT_ARMSTUB}"; fi; } > "${staged}"
    # Withdraw the old config first, so the board never boots a mix of two runs.
    rm -f -- "${TFTP_DIR:?}/${BOOT_CONFIG}"
    place "${tree}" "${BOOT_TREE}"
    place "${dir}/${BOOT_KERNEL}" "${BOOT_KERNEL}"
    # A run without --armstub boots the firmware's own BL31, so a previous
    # run's is withdrawn rather than left beside a config that does not name it.
    if [[ -n "${armstub}" ]]; then
        place "${armstub}" "${BOOT_ARMSTUB}"
    else
        rm -f -- "${TFTP_DIR:?}/${BOOT_ARMSTUB}"
    fi
    place "${staged}" "${BOOT_CONFIG}"
    rm -f -- "${staged}"
    echo "staged in ${TFTP_DIR}: ${BOOT_KERNEL} ($(sha256sum "${TFTP_DIR}/${BOOT_KERNEL}" | cut -c1-16)…), ${BOOT_CONFIG}, ${BOOT_TREE}${armstub:+, ${BOOT_ARMSTUB}}"
}

release() {
    need_setting TFTP_DIR
    rm -f -- "${TFTP_DIR:?}/${BOOT_CONFIG}" "${TFTP_DIR:?}/${BOOT_KERNEL}" "${TFTP_DIR:?}/${BOOT_TREE}" \
        "${TFTP_DIR:?}/${BOOT_ARMSTUB}"
    echo "released: the board boots its own SD card from its next power-up"
}

# The bench boots the debug image (`kernel_console`), the one that prints: the
# image a board ships hands its console to a program and prints nothing (Odo's
# need X21), so there would be no log to hold.  The files the image job uploads
# as that artifact (`.github/workflows/lean_action_ci.yml`).  upload-artifact
# roots the archive at the paths' common ancestor, so the entries carry these
# paths, or a tail of them when some file was missing.
ARTIFACT_NAME="rpi5-kernel-image-debug"
ARTIFACT_FILES=(
    "rust/target/console-kept/aarch64-unknown-none-softfloat/release/sele4n-kernel"
    ".lake/build/rpi5-image-debug/kernel8.img"
    ".lake/build/rpi5-image-debug/config.txt"
)

# artifact_file ENTRY: the file name ENTRY is unpacked as, if ENTRY is one of
# ARTIFACT_FILES or a tail of one; `-` for a directory entry on the way to one.
artifact_file() {
    local known
    for known in "${ARTIFACT_FILES[@]}"; do
        if [[ "$1" == "${known}" || "/${known}" == *"/$1" ]]; then
            [[ "$1" == */ ]] && return 1
            echo "${known##*/}"
            return 0
        fi
        if [[ "$1" == */ && "${known}" == "$1"* ]]; then
            echo "-"
            return 0
        fi
    done
    return 1
}

# fetch COMMIT DIR: CI's debug image artifact (ARTIFACT_NAME) built at COMMIT, unpacked
# into the new directory DIR as the flat package `stage` takes.  Needs `gh`,
# signed in.  The archive is untrusted input: every entry must be one of the
# files the image job uploads, and each is written under its own file name,
# never under a path the archive chose.
fetch() {
    local commit="${1:-}" dir="${2:-}" id archive entry name
    local -A wanted=()
    [[ "${commit}" =~ ^[0-9a-f]{40}$ ]] || die "fetch takes a full 40-character commit"
    [[ -n "${dir}" && ! -e "${dir}" ]] || die "fetch takes a directory that does not exist yet"
    command -v gh > /dev/null || die "fetch needs the GitHub CLI (gh), signed in"
    # Page by page, newest first, until COMMIT's artifact or an empty page.
    local page=1 listing count
    id=""
    while [[ -z "${id}" ]]; do
        listing=$(gh api "repos/swva-technologies/seLe4n/actions/artifacts?name=${ARTIFACT_NAME}&per_page=100&page=${page}" \
            --jq "(.artifacts | length), (.artifacts[] | select(.workflow_run.head_sha == \"${commit}\" and (.expired | not)) | .id)") \
            || die "could not list the ${ARTIFACT_NAME} artifacts"
        count=$(head -n 1 <<< "${listing}")
        id=$(sed -n 2p <<< "${listing}")
        [[ "${count}" =~ ^[0-9]+$ ]] || die "the artifact listing did not parse"
        (( count > 0 && page < 100 )) || break
        page=$((page + 1))
    done
    [[ -n "${id}" ]] || die "no unexpired ${ARTIFACT_NAME} artifact for ${commit}"
    archive=$(mktemp)
    gh api "repos/swva-technologies/seLe4n/actions/artifacts/${id}/zip" > "${archive}"
    while IFS= read -r entry; do
        name=$(artifact_file "${entry}") \
            || { rm -f "${archive}"; die "the artifact holds ${entry}, which the image job does not upload"; }
        [[ "${name}" == - ]] && continue
        [[ -z "${wanted[${name}]:-}" ]] || { rm -f "${archive}"; die "the artifact holds ${name} twice"; }
        wanted[${name}]="${entry}"
    done < <(unzip -Z -1 "${archive}")
    [[ -n "${wanted[${BOOT_KERNEL}]:-}" && -n "${wanted[${BOOT_CONFIG}]:-}" ]] \
        || { rm -f "${archive}"; die "the artifact lacks ${BOOT_KERNEL} or ${BOOT_CONFIG}"; }
    mkdir -p -- "${dir}"
    for name in "${!wanted[@]}"; do
        # -p writes the entry's bytes to standard output; the name here is ours.
        unzip -p -- "${archive}" "${wanted[${name}]}" > "${dir}/${name}" \
            || { rm -f "${archive}"; die "could not unpack ${wanted[${name}]}"; }
    done
    rm -f "${archive}"
    echo "fetched ${ARTIFACT_NAME} for ${commit} into ${dir}:"
    find "${dir}" -mindepth 1 -maxdepth 1 -printf '  %f\n'
}

# ── A run ──────────────────────────────────────────────────────────────────
# The board's own lines beyond the fixture's: its banner, the EL2 entry and the
# SMC conduit the Pi 5's firmware gives it -- what the emulated `raspi5b` boot
# requires of the same image (`scripts/test_qemu.sh`) -- and every core's
# readiness and first idle dispatch.
BOARD_FRAGMENTS=("booting on Raspberry Pi 5 (BCM2712)" "Entered at EL2, running at EL2" "PSCI conduit: Smc")

# serial_flush: discard whatever the line holds now.  Called with the board
# off, so nothing a previous powered-on session printed can enter a run's log
# and pass it: the tty's input queue is flushed, then anything still arriving
# from the adapter is read off until the line is quiet.
serial_flush() {
    python3 -I -c '
import os, sys, termios, time
fd = os.open(sys.argv[1], os.O_RDONLY | os.O_NONBLOCK | os.O_NOCTTY)
termios.tcflush(fd, termios.TCIFLUSH)
quiet_since = time.monotonic()
while time.monotonic() - quiet_since < 0.2:
    try:
        if os.read(fd, 4096):
            quiet_since = time.monotonic()
            continue
    except BlockingIOError:
        pass
    time.sleep(0.02)
os.close(fd)' "${SERIAL_DEVICE}"
}

CAPTURE_PID=""
stop_capture() {
    if [[ -n "${CAPTURE_PID}" ]]; then
        kill "${CAPTURE_PID}" 2>/dev/null || true
        wait "${CAPTURE_PID}" 2>/dev/null || true
        CAPTURE_PID=""
    fi
}

boot() {
    local timeout=120 leave_on=0 log="" until=""
    while [[ $# -gt 0 ]]; do
        case "$1" in
            --until) [[ -n "${2:-}" ]] || die "--until takes the text of a line"; until="$2"; shift 2 ;;
            --timeout) [[ "${2:-}" =~ ^[1-9][0-9]*$ ]] || die "--timeout takes whole seconds"; timeout="$2"; shift 2 ;;
            --leave-on) leave_on=1; shift ;;
            --log) [[ -n "${2:-}" ]] || die "--log takes a file"; log="$2"; shift 2 ;;
            *) die "boot: unknown argument $1" ;;
        esac
    done
    need_setting SERIAL_DEVICE PLUG_ADDRESS TFTP_DIR
    [[ -f "${TFTP_DIR}/${BOOT_CONFIG}" ]] || die "nothing is staged in ${TFTP_DIR}; run stage first"
    [[ -r "${SERIAL_DEVICE}" ]] \
        || die "cannot read ${SERIAL_DEVICE}; is the adapter plugged in, and is this user in the dialout group?"
    if [[ -z "${log}" ]]; then
        mkdir -p "${LOG_DIR}"
        log="${LOG_DIR}/$(date -u +%Y%m%dT%H%M%SZ)-boot.log"
    fi
    # shellcheck disable=SC1091
    source "${SCRIPT_DIR}/test_lib.sh"
    # shellcheck disable=SC1091
    source "${SCRIPT_DIR}/boot_log_lib.sh"
    local fixture label="Raspberry Pi 5 board"
    # --until runs an image that is not the kernel (a probe): the log is
    # captured as it is and the run passes when a line holds TEXT, with none
    # of the kernel's checks and no stop at a fatal-looking line, which may be
    # the probe's own result.
    if [[ -z "${until}" ]]; then
        fixture=$(boot_log_fixture 1)
        boot_log_fixture_verified "${fixture}" || finalize_report
    else
        label="Raspberry Pi 5 board, until '${until}'"
    fi
    # The plug answers before anything is captured, so an unreachable plug is
    # reported as itself rather than as a silent board.
    if ! plug_output > /dev/null; then
        record_failure "TRACE" "${label}: the plug at ${PLUG_ADDRESS} did not answer"
        finalize_report
    fi

    # 115200 8N1, raw, and no hang-up on close: the PL011's settings
    # (`rust/sele4n-hal/src/uart.rs`).
    stty -F "${SERIAL_DEVICE}" 115200 cs8 -cstopb -parenb raw -echo -hupcl clocal
    log_section "TRACE" "RUN: ${label} — power cycle, serial ${SERIAL_DEVICE}, log ${log} (timeout: ${timeout}s)"
    # The run's log starts at a reset it made: off, the line emptied while the
    # board cannot print, capture, then on.  Starting capture before a single
    # off-and-back-on request let a previous boot's queued lines pass a board
    # that stayed silent.  Two requests leave the board off, never half-cycled,
    # if this computer stops between them.
    if ! power off; then
        record_failure "TRACE" "${label}: the plug did not switch the board off"
        finalize_report
    fi
    sleep "${POWER_OFF_SECONDS}"
    if ! serial_flush; then
        record_failure "TRACE" "${label}: could not empty ${SERIAL_DEVICE} before the run"
        finalize_report
    fi
    : > "${log}"
    trap stop_capture EXIT
    cat -- "${SERIAL_DEVICE}" >> "${log}" &
    CAPTURE_PID=$!
    if ! power on; then
        stop_capture
        record_failure "TRACE" "${label}: the plug did not switch the board on"
        finalize_report
    fi

    # Until every core's first idle dispatch, a fatal line, or the deadline;
    # with --until, until a line holds TEXT or the deadline.
    local waited=0 seen=0
    while (( waited < timeout * 10 )); do
        if [[ -n "${until}" ]]; then
            grep -q -F -- "${until}" "${log}" && { seen=1; break; }
        else
            seen=$(tr -d '\r' < "${log}" | grep -c -F -- "first idle dispatch") || seen=0
            (( seen >= 4 )) && break
            grep -qi -- "${BOOT_LOG_FATAL}" "${log}" && break
        fi
        kill -0 "${CAPTURE_PID}" 2>/dev/null \
            || { record_failure "TRACE" "${label}: the serial capture stopped"; break; }
        sleep 0.1
        waited=$((waited + 1))
    done
    sleep "${DRAIN_SECONDS}"
    stop_capture
    trap - EXIT
    if [[ -z "${until}" ]]; then
        log_section "TRACE" "${label}: ${seen} of 4 'first idle dispatch' line(s) after $((waited / 10))s"
    fi
    if [[ "${leave_on}" -eq 0 ]]; then
        power off || record_failure "TRACE" "${label}: the plug did not switch the board off"
    fi
    tr -d '\r' < "${log}" > "${log}.txt"
    mv -f -- "${log}.txt" "${log}"
    if [[ -n "${until}" ]]; then
        if (( seen == 1 )); then
            log_section "TRACE" "PASS: ${label}: seen after $((waited / 10))s, $(wc -l < "${log}") lines"
        else
            record_failure "TRACE" "${label}: not seen in ${timeout}s ($(wc -l < "${log}") lines captured)"
        fi
    else
        boot_log_check "${label}" "${log}" "${fixture}" 1 \
            "${BOARD_FRAGMENTS[@]}" "${BOOT_LOG_LEAN_PER_CORE[@]}" || true
    fi
    log_section "META" "serial log: ${log}"
    finalize_report
}

# ── The bench's own test ───────────────────────────────────────────────────
# self-test: the bench run end to end against `scripts/rpi5_bench_fakes.py` --
# a fake plug on a loopback port and a pseudo-terminal for the UART that plays
# a log each time the plug switches on -- on a passing log and on each way a
# run must fail.  Needs no board, no network and no privilege.
SELF_TEST_FAILURES=0
self_check() {
    local name="$1" want="$2"
    shift 2
    local status=0 output
    output=$("$@" 2>&1) || status=$?
    if { [[ "${want}" == pass ]] && (( status == 0 )); } || { [[ "${want}" == fail ]] && (( status != 0 )); }; then
        echo "  ok    ${name}"
    else
        echo "  FAIL  ${name} (exit ${status}, wanted ${want})"
        printf '%s\n' "${output}" | tail -n 15 | sed 's/^/        /'
        SELF_TEST_FAILURES=$((SELF_TEST_FAILURES + 1))
    fi
}

# sample_log FIXTURE: a log a booting board would print -- a bootloader line,
# then the fixture's fragments completed as the Raspberry Pi 5 completes them,
# then every core's per-core lines.
sample_log() {
    local name fragment
    echo "RPi: BOOTLOADER release VERSION:00000000 DATE: 2026/01/01 TIME: 00:00:00"
    while IFS='|' read -r name fragment; do
        [[ "${name}" =~ ^[[:space:]]*(#|$) ]] && continue
        fragment=$(echo "${fragment}" | xargs)
        case "${fragment}" in
            "booting on") echo "seLe4n booting on Raspberry Pi 5 (BCM2712)" ;;
            "[boot] Entered at EL") echo "[boot] Entered at EL2, running at EL2" ;;
            "[boot] PSCI conduit:") echo "[boot] PSCI conduit: Smc" ;;
            "[boot] Lean heap after the library initializer:")
                echo "${fragment} 12 live allocation(s), 3 of 64 page(s) in use, invariants hold" ;;
            "[boot] Lean heap after the install:")
                echo "${fragment} 40 live allocation(s), 5 of 64 page(s) in use, invariants hold" ;;
            *) echo "${fragment}" ;;
        esac
    done < "$1"
    printf '%s\n' "${BOOT_LOG_LEAN_PER_CORE[@]}"
}

FAKE_PID=""
start_fake() {
    local log="$1" work="$2"
    shift 2
    rm -f "${work}/fake.in"
    mkfifo "${work}/fake.in"
    python3 -I "${SCRIPT_DIR}/rpi5_bench_fakes.py" "${log}" "$@" \
        < "${work}/fake.in" > "${work}/fake.out" 2> "${work}/journal" &
    FAKE_PID=$!
    exec 3> "${work}/fake.in"
    local tries=0
    until grep -q '^SERIAL ' "${work}/fake.out" 2>/dev/null; do
        (( tries++ < 50 )) || die "the fake board did not start"
        sleep 0.1
    done
    FAKE_PORT=$(sed -n 's/^PORT //p' "${work}/fake.out")
    FAKE_SERIAL=$(sed -n 's/^SERIAL //p' "${work}/fake.out")
}
stop_fake() {
    exec 3>&-
    if [[ -n "${FAKE_PID}" ]]; then
        wait "${FAKE_PID}" 2>/dev/null || true
    fi
    FAKE_PID=""
}

self_test() {
    # shellcheck disable=SC1091
    source "${SCRIPT_DIR}/boot_log_lib.sh"
    local work fixture
    work=$(mktemp -d)
    # shellcheck disable=SC2064
    trap "exec 3>&- 2>/dev/null; rm -rf '${work}'" EXIT
    fixture=$(boot_log_fixture 1)
    mkdir -p "${work}/image" "${work}/tftp" "${work}/logs"
    head -c 4096 /dev/urandom > "${work}/image/${BOOT_KERNEL}"
    python3 -I -c 'import sys; sys.path.insert(0, sys.argv[1]); import rpi5_boot_files as r; print(r.render_config(0x200000, 0x2000000, 0x2200000), end="")' \
        "${SCRIPT_DIR}" > "${work}/image/${BOOT_CONFIG}"
    head -c 1024 /dev/urandom > "${work}/tree.dtb"
    sample_log "${fixture}" > "${work}/good.log"
    grep -v -F "[sched] core 3: first idle dispatch" "${work}/good.log" > "${work}/core3.log"
    sed '/\[boot\] Phase 5: kernel state installed/a [trap] unhandled synchronous exception at EL1' \
        "${work}/good.log" > "${work}/fatal.log"
    export RPI5_BENCH_TREE="${work}/tree.dtb"
    local bench="${SCRIPT_DIR}/rpi5_bench.sh"
    export RPI5_BENCH_POWER_OFF_SECONDS=0.2 RPI5_BENCH_DRAIN_SECONDS=0.1
    POWER_OFF_SECONDS=0.2

    write_config() {
        export RPI5_BENCH_CONFIG="${work}/bench.conf"
        { echo "# self-test"; echo "PI_ADDRESS=127.0.0.2"; echo "PLUG_ADDRESS=$1"
          echo "SERIAL_DEVICE=$2"; echo "TFTP_DIR=${work}/tftp"; echo "LOG_DIR=${work}/logs"
          if [[ -n "${3:-}" ]]; then echo "PLUG_PASSWORD=$3"; fi; } > "${RPI5_BENCH_CONFIG}"
    }

    echo "rpi5_bench.sh self-test"
    start_fake "${work}/good.log" "${work}"
    write_config "127.0.0.1:${FAKE_PORT}" "${FAKE_SERIAL}"
    self_check "a boot before anything is staged is refused" fail "${bench}" boot --timeout 5
    self_check "stage places the boot files" pass "${bench}" stage "${work}/image"
    self_check "the staged config carries the bench's UART line" pass \
        grep -qx -- "${BENCH_CONFIG_LINE}" "${work}/tftp/${BOOT_CONFIG}"
    self_check "the staged kernel is the image's" pass \
        cmp -s "${work}/image/${BOOT_KERNEL}" "${work}/tftp/${BOOT_KERNEL}"
    self_check "a board that boots every core passes" pass "${bench}" boot --timeout 20
    self_check "the run switched off, then on, then off" pass \
        sh -c "grep -o -e '^/rpc/Switch.Set id=0&on=[a-z]*\$' \"${work}/journal\" | sed 's/.*on=//' | tr '\n' ' ' | grep -qx 'false true false '"
    self_check "the board is off after the run" pass \
        sh -c "\"${bench}\" power status | grep -qx 'board power: off'"
    self_check "a run from off switches the board on" pass "${bench}" boot --timeout 20
    stop_fake

    : > "${work}/silent.log"
    start_fake "${work}/silent.log" "${work}" --stale "${work}/good.log"
    write_config "127.0.0.1:${FAKE_PORT}" "${FAKE_SERIAL}"
    self_check "a previous boot's queued output does not pass a silent board" fail "${bench}" boot --timeout 1
    stop_fake

    # A probe that is not the kernel, staged behind its own BL31 and run to a
    # line of its own; its fatal-looking result line must not end the run.
    head -c 512 /dev/urandom > "${work}/bl31.bin"
    self_check "stage --armstub stages the BL31 and names it last" pass \
        sh -c "\"${bench}\" stage \"${work}/image\" --armstub \"${work}/bl31.bin\" > /dev/null && cmp -s \"${work}/bl31.bin\" \"${work}/tftp/${BOOT_ARMSTUB}\" && tail -n 1 \"${work}/tftp/${BOOT_CONFIG}\" | grep -qx 'armstub=${BOOT_ARMSTUB}'"
    printf '%s\n' "TP1-DSU start" "TP1-DSU fatal-exception kind=1" "TP1-DSU done" > "${work}/probe.log"
    start_fake "${work}/probe.log" "${work}"
    write_config "127.0.0.1:${FAKE_PORT}" "${FAKE_SERIAL}"
    self_check "boot --until passes on its line, past a fatal-looking one" pass \
        "${bench}" boot --until "TP1-DSU done" --timeout 20 --log "${work}/probe-run.log"
    self_check "the --until run kept the whole log" pass grep -qx "TP1-DSU done" "${work}/probe-run.log"
    self_check "boot --until fails at the deadline when its line never comes" fail \
        "${bench}" boot --until "TP1-DSU never" --timeout 1
    stop_fake
    self_check "stage without --armstub withdraws the previous BL31" pass \
        sh -c "\"${bench}\" stage \"${work}/image\" > /dev/null && test ! -e \"${work}/tftp/${BOOT_ARMSTUB}\" && ! grep -q '^armstub=' \"${work}/tftp/${BOOT_CONFIG}\""

    start_fake "${work}/core3.log" "${work}"
    write_config "127.0.0.1:${FAKE_PORT}" "${FAKE_SERIAL}"
    self_check "a core that never dispatches fails at the deadline" fail "${bench}" boot --timeout 1
    stop_fake

    start_fake "${work}/fatal.log" "${work}"
    write_config "127.0.0.1:${FAKE_PORT}" "${FAKE_SERIAL}"
    self_check "a fatal line fails the run" fail "${bench}" boot --timeout 20
    stop_fake

    start_fake "${work}/good.log" "${work}" --password bench-secret
    write_config "127.0.0.1:${FAKE_PORT}" "${FAKE_SERIAL}"
    self_check "a plug with a password refuses a request without one" fail \
        env RPI5_BENCH_CONFIG="${work}/nopw.conf" sh -c "grep -v PLUG_PASSWORD \"${work}/bench.conf\" > \"${work}/nopw.conf\"; \"${bench}\" power status"
    write_config "127.0.0.1:${FAKE_PORT}" "${FAKE_SERIAL}" bench-secret
    self_check "a plug with a password answers with it" pass "${bench}" boot --timeout 20
    stop_fake

    # fetch, against a stand-in `gh` serving archives laid out as upload-artifact
    # lays out the image job's files, and one with an entry it does not upload.
    mkdir -p "${work}/bin"
    # shellcheck disable=SC2016 # the stand-in expands these, not this shell
    # Its listing answers the --jq projection fetch asks for: page 1 holds two
    # other commits' artifacts, page 2 one, the commit's (id 1), and page 3 is
    # empty -- so a fetch that reads one page only finds nothing.
    printf '#!/bin/sh\ncase "$*" in *"/zip"*) cat "$FAKE_ARCHIVE" ;; *"&page=1 "*) echo 2 ;; *"&page=2 "*) printf "1\\n1\\n" ;; *) echo 0 ;; esac\n' > "${work}/bin/gh"
    chmod +x "${work}/bin/gh"
    python3 -I -c '
import sys, zipfile
files = sys.argv[3:]
with zipfile.ZipFile(sys.argv[1], "w") as good, zipfile.ZipFile(sys.argv[2], "w") as bad:
    for name in files:
        good.writestr(name, name)
        bad.writestr(name, name)
    bad.writestr(files[1].rsplit("/", 1)[0] + "/../../../.profile", "x")' \
        "${work}/artifact.zip" "${work}/hostile.zip" "${ARTIFACT_FILES[@]}"
    local commit=0123456789abcdef0123456789abcdef01234567
    self_check "fetch unpacks the image job's archive as a flat package" pass \
        env PATH="${work}/bin:${PATH}" FAKE_ARCHIVE="${work}/artifact.zip" sh -c \
        "\"${bench}\" fetch ${commit} \"${work}/fetched\" > /dev/null && test -f \"${work}/fetched/${BOOT_KERNEL}\" && test -f \"${work}/fetched/${BOOT_CONFIG}\""
    self_check "fetch refuses an archive entry the image job does not upload" fail \
        env PATH="${work}/bin:${PATH}" FAKE_ARCHIVE="${work}/hostile.zip" "${bench}" fetch "${commit}" "${work}/hostile"

    write_config "127.0.0.1:9" "${work}/tree.dtb"
    self_check "an unreachable plug fails the run" fail "${bench}" boot --timeout 5
    echo "EXTRA=1" >> "${RPI5_BENCH_CONFIG}"
    self_check "an unknown setting is refused" fail "${bench}" config
    write_config "127.0.0.1:9" "${work}/tree.dtb"
    mkdir -p "${work}/unterminated"
    cp "${work}/image/${BOOT_KERNEL}" "${work}/unterminated/"
    printf '%s' "$(cat "${work}/image/${BOOT_CONFIG}")" > "${work}/unterminated/${BOOT_CONFIG}"
    self_check "a config.txt with no final newline keeps its last line whole" pass \
        sh -c "\"${bench}\" stage \"${work}/unterminated\" > /dev/null && tail -n 2 \"${work}/tftp/${BOOT_CONFIG}\" | head -n 1 | grep -qx \"\$(tail -n 1 \"${work}/image/${BOOT_CONFIG}\")\""
    mkdir -p "${work}/elsewhere"
    cp "${work}/image/${BOOT_KERNEL}" "${work}/elsewhere/"
    sed "s/^kernel=.*/kernel=missing.img/" "${work}/image/${BOOT_CONFIG}" > "${work}/elsewhere/${BOOT_CONFIG}"
    self_check "a config.txt naming a kernel file the bench does not stage is refused" fail \
        "${bench}" stage "${work}/elsewhere"
    echo "start_x=1" >> "${work}/image/${BOOT_CONFIG}"
    self_check "a config.txt with a key the image build never writes is refused" fail \
        "${bench}" stage "${work}/image"
    self_check "release withdraws the boot files" pass "${bench}" release
    self_check "nothing is left to boot" pass \
        sh -c "test -z \"\$(ls -A '${work}/tftp')\""

    if (( SELF_TEST_FAILURES > 0 )); then
        echo "rpi5_bench.sh self-test: ${SELF_TEST_FAILURES} case(s) failed"
        return 1
    fi
    echo "rpi5_bench.sh self-test: all cases passed"
}

show_config() {
    echo "settings file: ${BENCH_CONFIG}"
    local key
    for key in "${BENCH_KEYS[@]}"; do
        if [[ "${key}" == PLUG_PASSWORD && -n "${PLUG_PASSWORD}" ]]; then
            echo "  ${key}=(set)"
        else
            echo "  ${key}=${!key}"
        fi
    done
}

main() {
    local command="${1:-}"
    [[ $# -gt 0 ]] && shift
    case "${command}" in
        config-path) echo "${BENCH_CONFIG}" ;;
        config) load_config; show_config ;;
        power) load_config; power "$@" ;;
        fetch) fetch "$@" ;;
        stage) load_config; stage "$@" ;;
        boot) load_config; boot "$@" ;;
        release) load_config; release ;;
        self-test) self_test ;;
        *) sed -n '/^# Usage:/,/^# Settings:/p' "${BASH_SOURCE[0]}" | sed '$d; s/^# \{0,1\}//' >&2; exit 2 ;;
    esac
}

main "$@"
