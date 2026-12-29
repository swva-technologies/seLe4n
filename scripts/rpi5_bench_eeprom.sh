#!/usr/bin/env bash
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
#
# WS-BP BP8.6: point the Raspberry Pi 5's bootloader at the bench's TFTP
# server (`scripts/rpi5_bench.sh`).  Run ON THE BOARD, under Raspberry Pi OS
# (it needs `rpi-eeprom-config`):
#
#   scripts/rpi5_bench_eeprom.sh plan  --server IP   # the change, as a diff (the default)
#   scripts/rpi5_bench_eeprom.sh apply --server IP   # schedule it for the next reboot
#   scripts/rpi5_bench_eeprom.sh undo                # schedule the saved original back
#
# IP is the bench computer's address (`scripts/rpi5_bench_host_setup.sh plan`
# prints it).  The change keeps every other setting and adds network boot
# FIRST, ahead of the boot order the board has now:
#
#   BOOT_ORDER       the current order with network (2) moved to the front,
#                    read right to left: 0xf41 becomes 0xf412
#   TFTP_IP          IP, so no DHCP server needs to name the bench
#   TFTP_PREFIX=1    fetch from the directory TFTP_PREFIX_STR names ...
#   TFTP_PREFIX_STR  ... sele4n/, the bench's directory under /var/lib/tftpboot
#   BOOT_UART=1      the bootloader logs on the debug UART, so a run that never
#                    reaches the kernel shows where the boot stopped
#
# While the bench has nothing staged the board's bootloader finds no
# config.txt there and falls through to the SD card, so the card boots as it
# does today; it is never written.  If the bench computer is off, the network
# attempt times out first (TFTP_FILE_TIMEOUT, 30 s by default) and then the
# card boots.  `apply` keeps the original configuration in
# ~/.local/state/sele4n/eeprom-before-bench.conf, once, and `undo` restores it.
# `rpi-eeprom-config --apply` stages the change; the bootloader writes it to
# the EEPROM at the next reboot.

set -euo pipefail

MODE="plan"
SERVER=""
TFTP_PREFIX_STR="sele4n/"
STATE_DIR="${XDG_STATE_HOME:-${HOME}/.local/state}/sele4n"
ORIGINAL="${STATE_DIR}/eeprom-before-bench.conf"

die() { echo "rpi5_bench_eeprom.sh: $*" >&2; exit 1; }

if [[ $# -gt 0 && "$1" != --* ]]; then
    MODE="$1"
    shift
fi
while [[ $# -gt 0 ]]; do
    case "$1" in
        --server) SERVER="${2:-}"; shift 2 ;;
        *) die "unknown argument $1 (see the header of this script)" ;;
    esac
done
case "${MODE}" in plan|apply|undo) ;; *) die "the mode is plan, apply or undo" ;; esac

model=$(tr -d '\0' < /proc/device-tree/model 2>/dev/null || true)
[[ "${model}" == "Raspberry Pi 5"* ]] || die "this is not a Raspberry Pi 5 (${model:-no device-tree model}); run it on the board"
command -v rpi-eeprom-config > /dev/null || die "rpi-eeprom-config is missing (Raspberry Pi OS: sudo apt install rpi-eeprom)"

work=$(mktemp -d)
trap 'rm -rf "${work}"' EXIT
rpi-eeprom-config > "${work}/current.conf"

if [[ "${MODE}" == undo ]]; then
    [[ -f "${ORIGINAL}" ]] || die "no saved original at ${ORIGINAL}; nothing to undo"
    diff -u --label "now" --label "the original" "${work}/current.conf" "${ORIGINAL}" || true
    sudo rpi-eeprom-config --apply "${ORIGINAL}"
    echo "The original bootloader configuration is staged; it takes effect at the next reboot."
    exit 0
fi

[[ "${SERVER}" =~ ^[0-9]+\.[0-9]+\.[0-9]+\.[0-9]+$ ]] || die "--server takes the bench computer's IPv4 address"

# The new configuration: the current one with the five settings replaced (or
# added), each once.  A file with a conditional section other than [all] is
# refused rather than guessed at.
if grep -Eq '^\[' "${work}/current.conf" && grep -E '^\[' "${work}/current.conf" | grep -vqx '\[all\]'; then
    die "the current configuration has conditional sections; edit it by hand (sudo rpi-eeprom-config --edit)"
fi
order=$(sed -n 's/^BOOT_ORDER=//p' "${work}/current.conf" | tail -n 1)
order="${order:-0xf41}"
[[ "${order}" =~ ^0x[0-9a-fA-F]{1,8}$ ]] || die "BOOT_ORDER=${order} is not a hex boot order"
digits="${order#0x}"
digits="${digits//2/}"
new_order="0x${digits}2"
(( ${#new_order} <= 10 )) || die "BOOT_ORDER would exceed eight modes: ${new_order}"
grep -Ev '^(BOOT_ORDER|TFTP_IP|TFTP_PREFIX|TFTP_PREFIX_STR|BOOT_UART)=' "${work}/current.conf" > "${work}/new.conf" || true
{
    echo "BOOT_ORDER=${new_order}"
    echo "TFTP_IP=${SERVER}"
    echo "TFTP_PREFIX=1"
    echo "TFTP_PREFIX_STR=${TFTP_PREFIX_STR}"
    echo "BOOT_UART=1"
} >> "${work}/new.conf"

if diff -q "${work}/current.conf" "${work}/new.conf" > /dev/null; then
    echo "The bootloader already fetches from ${SERVER}; nothing to change."
    exit 0
fi
echo "Bootloader configuration, now -> with the bench (network first, from ${SERVER}):"
diff -u --label "now" --label "with the bench" "${work}/current.conf" "${work}/new.conf" || true
if [[ "${MODE}" == plan ]]; then
    echo
    echo "Run again with apply to stage it (it takes effect at the next reboot)."
    exit 0
fi
mkdir -p "${STATE_DIR}"
if [[ ! -f "${ORIGINAL}" ]]; then
    cp "${work}/current.conf" "${ORIGINAL}"
    echo "Saved the original configuration in ${ORIGINAL}."
fi
sudo rpi-eeprom-config --apply "${work}/new.conf"
echo "Staged.  Reboot the board (sudo reboot) to write it; undo restores the original the same way."
