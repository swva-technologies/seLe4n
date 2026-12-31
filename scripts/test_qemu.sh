#!/usr/bin/env bash
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
#
# AG9-A: QEMU Integration Testing for seLe4n on Raspberry Pi 5
#
# Validates the kernel image boots correctly in QEMU, exercising:
# 1. UART boot banner output
# 2. Exception vector table setup (VBAR_EL1)
# 3. GIC-400 interrupt controller initialization
# 4. ARM Generic Timer interrupt delivery
# 5. Syscall dispatch (SVC instruction handling)
#
# Prerequisites:
#   - rpi5_machine's `raspi5b` (WS-RB RB1): `scripts/setup_rpi5_machine.sh`
#     builds it at its pin on first use, or QEMU_RPI5_BIN names one
#   - qemu-system-aarch64 installed (QEMU >= 8.0), for the `virt` lane
#   - Rust toolchain with aarch64-unknown-none-softfloat target
#
# Each board's image is built here: the Raspberry Pi 5 image itself (no board
# feature) booted on `raspi5b` at EL2, then the `virt` image
# (`board_qemu_virt`, WS-BP BP8.1) on QEMU's `virt` at EL1 and at EL2.
#
# Usage:
#   ./scripts/test_qemu.sh              # Boot the HAL-only image on raspi5b, then on virt
#   ./scripts/test_qemu.sh --lean-kernel  # The Lean-linked images, on four PEs to
#                                         # every core's first idle dispatch
#   QEMU_BOARD=… KERNEL_BIN=… QEMU_MACHINE=… ./scripts/test_qemu.sh
#                                       # Boot a named image on a named machine
#   QEMU_TIMEOUT=30 ./scripts/test_qemu.sh  # Custom per-boot timeout (seconds)
#
# CI Integration:
#   A gate that cannot run certifies nothing, so an unavailable prerequisite
#   (no QEMU, no cargo, no cross target, no kernel image, no machine) exits
#   SELE4N_SKIP_EXIT (77) — NOT 0.  Callers must invoke this through
#   `run_gate_check`, which records the gate as NOT RUN; a plain `run_check`,
#   or a direct call under `set -e`, will treat 77 as a failure.  Set
#   REQUIRE_QEMU=1 to fail outright instead of skipping.

set -euo pipefail

# WS-BP BP8.1 slice 3: `--lean-kernel` boots the image that links the Lean
# kernel (`hw_target`) instead of the HAL alone.  It needs the Lean archive
# `scripts/test_lean_aarch64_archive.sh` builds, and that lane runs this mode as
# its last step.
LEAN_KERNEL=0
for arg in "$@"; do
    case "${arg}" in
        --lean-kernel) LEAN_KERNEL=1 ;;
        *) echo "test_qemu.sh: unknown argument: ${arg}" >&2; exit 2 ;;
    esac
done

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck disable=SC1091
source "${SCRIPT_DIR}/test_lib.sh"

cd "${REPO_ROOT}"

# ── Configuration ──────────────────────────────────────────────────────────
# WS-BP BP8.2: the image build, the raw cut and the run are
# `scripts/qemu_boot_lib.sh`'s, shared with the four-PE bring-up gate.
# shellcheck disable=SC1091
source "${SCRIPT_DIR}/qemu_boot_lib.sh"
# WS-BP BP8.6: the boot log is judged by `scripts/boot_log_lib.sh`, which the
# Raspberry Pi 5 bench (`scripts/rpi5_bench.sh`) holds the board's log to.
# shellcheck disable=SC1091
source "${SCRIPT_DIR}/boot_log_lib.sh"
# The HAL-only boot never stops printing, so it runs for a fixed window; the
# Lean-linked boot stops at the fourth first idle dispatch and this is only its
# deadline (measured: about two seconds on either entry level).
if [[ "${LEAN_KERNEL}" -eq 1 ]]; then
    QEMU_TIMEOUT="${QEMU_TIMEOUT:-120}"
else
    QEMU_TIMEOUT="${QEMU_TIMEOUT:-10}"
fi
QEMU_MACHINE="${QEMU_MACHINE:-}"

log_section "META" "=== AG9-A: QEMU Integration Testing ==="
qemu_temp_file QEMU_LOG qemu_boot

FIXTURE="$(boot_log_fixture "${LEAN_KERNEL}")"
BOOT_PASS=true

# How each boot runs.  The HAL-only image boots one PE for a fixed window.  The
# Lean-linked image boots the four its binding declares -- the boot halts at
# Phase 7 unless every one serves the kernel -- until `UNTIL_COUNT` lines carry
# `UNTIL_FRAGMENT`, and under `-icount`: with QEMU's multi-threaded TCG the
# virtual clock follows host time, one Lean scheduler tick emulated takes longer
# than the 1 ms tick period, and four PEs' ticks then hold the kernel-entry lock
# end to end so the boot core never leaves its bring-up (measured, at both entry
# levels).  `-icount shift=0` advances the clock one nanosecond per executed
# instruction -- a 1 GHz PE, slower than a Cortex-A76 -- so a tick costs its
# instruction count, and `sleep=off` skips the idle waits.  That is the kernel's
# own cost measured in instructions, not a longer tick.
BOOT_SMP=1
BOOT_EXTRA=()
UNTIL_FRAGMENT=""
UNTIL_COUNT=0
if [[ "${LEAN_KERNEL}" -eq 1 ]]; then
    BOOT_SMP=4
    BOOT_EXTRA=(-icount "shift=0,sleep=off")
    UNTIL_FRAGMENT="first idle dispatch"
    UNTIL_COUNT=4
fi

# boot_once LABEL MACHINE [FRAGMENT...]: boot the image on MACHINE and hold its
# log to `boot_log_check` (`scripts/boot_log_lib.sh`).
boot_once() {
    local label="$1" machine="$2"
    shift 2
    log_section "TRACE" "RUN: ${label} — -machine ${machine} (timeout: ${QEMU_TIMEOUT}s)"
    qemu_run "${label}" "${QEMU_LOG}" "${machine}" "${BOOT_SMP}" "${QEMU_TIMEOUT}" \
        "${UNTIL_FRAGMENT}" "${UNTIL_COUNT}" "${BOOT_EXTRA[@]}" || BOOT_PASS=false
    boot_log_check "${label}" "${QEMU_LOG}" "${FIXTURE}" "${LEAN_KERNEL}" "$@" || BOOT_PASS=false
}

boot_log_fixture_verified "${FIXTURE}" || finalize_report

# board_dtb_fixture BOARD FIXTURE: the Lean board check is driven against a
# checked-in device tree of the machine BOARD boots on
# (`tests/PlatformBootSuite.lean`); this emulator is asked for its own and the
# two must agree, so the fixture cannot drift from the machine the image boots
# on.
board_dtb_fixture() {
    local board="$1" fixture="$2"
    if ! QEMU_BIN="${QEMU_BIN}" python3 "${REPO_ROOT}/scripts/qemu_dtb_fixture.py" "${board}" --check; then
        record_failure "TRACE" "tests/fixtures/${fixture} could not be confirmed as this emulator's ${board} device tree (scripts/qemu_dtb_fixture.py names the reason above)"
        finalize_report
    fi
}

# boot_board BOARD: boot the selected kind of image (HAL-only, or Lean-linked
# under --lean-kernel) built for BOARD, on BOARD's machine.
#
# WS-RB RB1: `rpi5` is the Raspberry Pi 5 image -- the board the kernel ships
# for, built with no board feature -- on rpi5_machine's `raspi5b`, once, at the
# EL2 entry with PSCI over SMC that the Pi 5's firmware gives it, where the
# kernel stays at EL2 as the host (WS-VZ VZ1.4).  `virt` is the
# second lane (WS-BP BP8.1): the `board_qemu_virt` image on QEMU's `virt`, at
# QEMU's default EL1 entry (HVC conduit), with `virtualization=on` (EL2, SMC;
# the kernel stays at EL2 as the host, WS-VZ VZ1.4), and with
# `virtualization=on` on a Cortex-A57, which lacks the host extensions, so the
# EL1 entry path and the drop from EL2 to EL1 keep running somewhere.
boot_board() {
    local board="$1" banner
    qemu_select_board "${board}"
    qemu_build_image "${LEAN_KERNEL}"
    qemu_cut_image
    local per_core=()
    if [[ "${LEAN_KERNEL}" -eq 1 ]]; then
        per_core=("${BOOT_LOG_LEAN_PER_CORE[@]}")
    fi
    case "${board}" in
        rpi5)
            banner="booting on Raspberry Pi 5 (BCM2712)"
            # The Raspberry Pi 5 board check is driven against the checked-in
            # `raspi5b` device tree as `virt`'s is against its own.
            board_dtb_fixture rpi5 rpi5_machine_dtb.hex
            boot_once "${LEAN_LABEL}Raspberry Pi 5, raspi5b, EL2 entry" "${QEMU_BOARD_MACHINE}" \
                "${banner}" "Entered at EL2, running at EL2" "PSCI conduit: Smc" "${per_core[@]}"
            # WS-RB RB4: the same boot files on an SD card, read by rpi5-boot as
            # the Pi 5's firmware reads one, entered through the firmware's own
            # BL31 and then through TF-A's, whose banner shows it ran.
            qemu_rpi5_card firmware
            boot_once "${LEAN_LABEL}Raspberry Pi 5 SD card, rpi5-boot, the firmware's BL31" "" \
                "${banner}" "Entered at EL2, running at EL2" "PSCI conduit: Smc" "${per_core[@]}"
            qemu_rpi5_card tf-a
            boot_once "${LEAN_LABEL}Raspberry Pi 5 SD card, rpi5-boot, TF-A's BL31" "" \
                "NOTICE:  BL31: v" "${banner}" "Entered at EL2, running at EL2" "PSCI conduit: Smc" \
                "${per_core[@]}"
            qemu_rpi5_card_done
            ;;
        virt)
            banner="booting on QEMU virt"
            # The Lean board check is driven against a checked-in `virt` device
            # tree; this QEMU is asked for its own and the two must agree, so
            # the fixture cannot drift from the machine the image boots on.
            board_dtb_fixture virt qemu_virt_dtb.hex
            boot_once "${LEAN_LABEL}virt, EL1 entry" "virt,gic-version=2" \
                "${banner}" "Entered at EL1, running at EL1" "PSCI conduit: Hvc" "${per_core[@]}"
            boot_once "${LEAN_LABEL}virt, EL2 entry" "virt,gic-version=2,virtualization=on" \
                "${banner}" "Entered at EL2, running at EL2" "PSCI conduit: Smc" "${per_core[@]}"
            # WS-VZ VZ1.4: an EL2 entry on a core without the Virtualization
            # Host Extensions (the Cortex-A57 is ARMv8.0) drops to EL1 as every
            # EL2 entry did before; this lane keeps that path running.
            QEMU_CPU=cortex-a57 boot_once "${LEAN_LABEL}virt, EL2 entry without the host extensions" \
                "virt,gic-version=2,virtualization=on" \
                "${banner}" "Entered at EL2, running at EL1" "PSCI conduit: Smc" "${per_core[@]}"
            ;;
    esac
}

LEAN_LABEL=""
if [[ "${LEAN_KERNEL}" -eq 1 ]]; then
    LEAN_LABEL="Lean kernel, "
fi
if [[ -n "${QEMU_MACHINE}" ]]; then
    # An image named by KERNEL_BIN, on the machine named by QEMU_MACHINE, once,
    # for the board QEMU_BOARD names.
    qemu_require_tools
    qemu_build_image "${LEAN_KERNEL}"
    qemu_cut_image
    boot_once "the image on ${QEMU_MACHINE}" "${QEMU_MACHINE}"
else
    # Both boards' tools first, then each board in order; a HAL-only image
    # named by KERNEL_BIN boots on its own board alone (`qemu_gate_boards`).
    qemu_gate_boards "${LEAN_KERNEL}"
    for board in "${QEMU_GATE_BOARDS[@]}"; do
        boot_board "${board}"
    done
fi

# ── Summary ────────────────────────────────────────────────────────────────
if [[ "${BOOT_PASS}" = true ]]; then
    log_section "META" "PASS: QEMU boot"
else
    log_section "META" "FAIL: QEMU boot"
fi

finalize_report
