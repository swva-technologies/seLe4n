#!/usr/bin/env bash
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
#
# WS-BP BP8.6: prepare the computer beside the Raspberry Pi 5 to run the bench
# (`scripts/rpi5_bench.sh`).  Written for RHEL 10 and its relatives (dnf,
# systemd, firewalld, SELinux enforcing), and it leaves SELinux enforcing.
#
#   scripts/rpi5_bench_host_setup.sh plan   [OPTIONS]  # what apply would change (the default)
#   scripts/rpi5_bench_host_setup.sh apply  [OPTIONS]  # change it
#   scripts/rpi5_bench_host_setup.sh status            # check each step, and serve a probe file
#   scripts/rpi5_bench_host_setup.sh undo              # reverse what apply changed, and only that
#
# Options (apply needs the first two the first time; later runs read them back):
#   --pi-address IP       the board's fixed address on the home network
#   --plug-address IP     the Shelly plug's fixed address
#   --serial-device PATH  the USB serial adapter (default: the one /dev/serial/by-id/ lists)
#
# The steps, each skipped when already in place:
#   1. the tftp-server package and its socket, which serves /var/lib/tftpboot
#   2. a firewalld zone, sele4n-bench, holding only the board's address and the
#      tftp service: the server is reachable from the board and from nothing else
#   3. /var/lib/tftpboot/sele4n owned by this user, with the TFTP label, so a run
#      stages files without sudo
#   4. this user in the dialout group, for the serial adapter
#   5. the bench's settings file (mode 600, outside the repository)
# Steps 1-4 need sudo, and each sudo command is printed before it runs.  apply
# records what it changed in ~/.local/state/sele4n/rpi5-bench-host.changes,
# and undo reverses exactly those changes, newest first.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BENCH="${SCRIPT_DIR}/rpi5_bench.sh"
SETTINGS="$("${BENCH}" config-path)"
STATE_DIR="${XDG_STATE_HOME:-${HOME}/.local/state}/sele4n"
CHANGES="${STATE_DIR}/rpi5-bench-host.changes"
TFTP_ROOT="/var/lib/tftpboot"
TFTP_DIR="${TFTP_ROOT}/sele4n"
ZONE="sele4n-bench"
USER_NAME="$(id -un)"
GROUP_NAME="$(id -gn)"

die() { echo "rpi5_bench_host_setup.sh: $*" >&2; exit 1; }
say() { echo "$*"; }

MODE="plan"
PI_ADDRESS=""
PLUG_ADDRESS=""
SERIAL_DEVICE=""
if [[ $# -gt 0 && "$1" != --* ]]; then
    MODE="$1"
    shift
fi
while [[ $# -gt 0 ]]; do
    case "$1" in
        --pi-address) PI_ADDRESS="${2:-}"; shift 2 ;;
        --plug-address) PLUG_ADDRESS="${2:-}"; shift 2 ;;
        --serial-device) SERIAL_DEVICE="${2:-}"; shift 2 ;;
        *) die "unknown argument $1 (see the header of this script)" ;;
    esac
done
case "${MODE}" in plan|apply|status|undo) ;; *) die "the mode is plan, apply, status or undo" ;; esac

is_ipv4() {
    local IFS=. part
    # shellcheck disable=SC2206
    local parts=($1)
    [[ "$1" =~ ^[0-9]+\.[0-9]+\.[0-9]+\.[0-9]+$ && ${#parts[@]} -eq 4 ]] || return 1
    for part in "${parts[@]}"; do (( part <= 255 )) || return 1; done
}

# setting KEY: KEY's value in the settings file, if the file holds one.
setting() {
    [[ -f "${SETTINGS}" ]] || return 0
    sed -n "s/^$1=//p" "${SETTINGS}" | tail -n 1
}

[[ -n "${PI_ADDRESS}" ]] || PI_ADDRESS="$(setting PI_ADDRESS)"
[[ -n "${PLUG_ADDRESS}" ]] || PLUG_ADDRESS="$(setting PLUG_ADDRESS)"
[[ -n "${SERIAL_DEVICE}" ]] || SERIAL_DEVICE="$(setting SERIAL_DEVICE)"
if [[ -z "${SERIAL_DEVICE}" ]]; then
    shopt -s nullglob
    adapters=(/dev/serial/by-id/*)
    shopt -u nullglob
    if [[ ${#adapters[@]} -eq 1 ]]; then
        SERIAL_DEVICE="${adapters[0]}"
    fi
fi

# ── The host ───────────────────────────────────────────────────────────────
require_host() {
    local tool
    for tool in dnf rpm systemctl ip; do
        command -v "${tool}" > /dev/null \
            || die "this computer has no ${tool}; the script is written for RHEL 10 and its relatives"
    done
}
firewalld_running() { command -v firewall-cmd > /dev/null && systemctl is-active --quiet firewalld; }
selinux_enabled() { command -v selinuxenabled > /dev/null && selinuxenabled; }

# run_sudo COMMAND...: print the command, then run it under sudo (or print it
# only, in plan mode).
run_sudo() {
    printf '    sudo'; printf ' %q' "$@"; printf '\n'
    if [[ "${MODE}" == apply || "${MODE}" == undo ]]; then
        sudo -- "$@"
    fi
}

# record CHANGE: apply made CHANGE, so undo may reverse it.  A plan records nothing.
record() {
    [[ "${MODE}" == apply ]] || return 0
    mkdir -p "${STATE_DIR}"
    echo "$1" >> "${CHANGES}"
}

# fw ARGS...: a firewalld query.  Reading the permanent configuration may need
# privilege; apply and undo ask through sudo, plan and status try without.
fw() {
    if [[ "${MODE}" == apply || "${MODE}" == undo ]]; then
        sudo -- firewall-cmd "$@"
    else
        firewall-cmd "$@"
    fi
}

# ── The steps ──────────────────────────────────────────────────────────────
# Each step's `*_done` answers whether it is in place; `*_apply` changes it and
# records the change; `*_undo` reverses a recorded change.

package_done() { rpm -q tftp-server > /dev/null 2>&1; }
package_apply() { run_sudo dnf install -y tftp-server && record package; }
package_undo() { run_sudo dnf remove -y tftp-server; }

socket_done() { systemctl is-enabled --quiet tftp.socket 2>/dev/null && systemctl is-active --quiet tftp.socket; }
socket_apply() { run_sudo systemctl enable --now tftp.socket && record socket; }
socket_undo() { run_sudo systemctl disable --now tftp.socket; }

# A zone bound to the board's address alone: traffic from the board lands in
# it, and it admits only TFTP (whose firewalld service brings the conntrack
# helper TFTP's data transfers need).  Replies to connections this computer
# opens, such as SSH to the board running Linux, are allowed in any zone.
zone_done() {
    firewalld_running || return 0
    local info
    info=$(fw --permanent --info-zone="${ZONE}" 2>/dev/null) || return 1
    grep -Eq "^  sources: ${PI_ADDRESS//./\\.}(/32)?$" <<< "${info}" \
        && grep -Eq "^  services: tftp$" <<< "${info}"
}
# Undo deletes the zone, so setup changes only a zone it created: one this
# computer already had under that name is reported and left alone.  Its own
# zone is brought back to the board's address and TFTP alone (the board's
# address may have changed since).
zone_apply() {
    local created=0 info item
    if fw --permanent --get-zones 2>/dev/null | tr ' ' '\n' | grep -qx "${ZONE}"; then
        grep -qx zone "${CHANGES}" 2>/dev/null \
            || die "this computer already has a firewalld zone ${ZONE} that this setup did not create; see it with \`sudo firewall-cmd --permanent --info-zone=${ZONE}\`, remove or rename it, and run again"
        info=$(fw --permanent --info-zone="${ZONE}")
        local -a items
        read -r -a items <<< "$(sed -n 's/^  sources: //p' <<< "${info}")"
        for item in "${items[@]}"; do
            [[ "${item}" == "${PI_ADDRESS}/32" || "${item}" == "${PI_ADDRESS}" ]] \
                || run_sudo firewall-cmd --permanent --zone="${ZONE}" --remove-source="${item}"
        done
        read -r -a items <<< "$(sed -n 's/^  services: //p' <<< "${info}")"
        for item in "${items[@]}"; do
            [[ "${item}" == tftp ]] || run_sudo firewall-cmd --permanent --zone="${ZONE}" --remove-service="${item}"
        done
    else
        run_sudo firewall-cmd --permanent --new-zone="${ZONE}"
        created=1
    fi
    run_sudo firewall-cmd --permanent --zone="${ZONE}" --add-source="${PI_ADDRESS}/32"
    run_sudo firewall-cmd --permanent --zone="${ZONE}" --add-service=tftp
    run_sudo firewall-cmd --reload
    if (( created == 1 )); then record zone; fi
}
# An undo function runs on the left of `||`, where errexit is off, so each one
# chains its commands with `&&`: a failed step fails the change and keeps it.
zone_undo() {
    run_sudo firewall-cmd --permanent --delete-zone="${ZONE}" \
        && run_sudo firewall-cmd --reload
}

dir_done() {
    [[ -d "${TFTP_DIR}" && -O "${TFTP_DIR}" && -w "${TFTP_DIR}" ]] || return 1
    # The TFTP server reads as another user (`nobody`), so others must be able
    # to list and enter the directory.
    [[ -n "$(find "${TFTP_DIR}" -maxdepth 0 -perm -o=rx)" ]] || return 1
    if selinux_enabled; then
        stat -c %C "${TFTP_DIR}" | grep -q ':tftpdir_t:' || return 1
    fi
}
# A directory apply created is the bench's, and undo removes the bench's files
# from it and then the directory.  A directory that was already there is only
# corrected, so apply records what it was (`dirmeta OWNER GROUP MODE [LABEL]`)
# and undo puts that back and removes nothing.
dir_apply() {
    local before=""
    if [[ -d "${TFTP_DIR}" ]]; then
        before="dirmeta $(stat -c '%u %g %a' "${TFTP_DIR}")"
        if selinux_enabled; then before="${before} $(stat -c %C "${TFTP_DIR}")"; fi
    fi
    run_sudo install -d -o "${USER_NAME}" -g "${GROUP_NAME}" -m 0755 "${TFTP_DIR}"
    if selinux_enabled; then
        run_sudo restorecon -v "${TFTP_DIR}"
    fi
    record "${before:-dir}"
}
dir_undo() {
    # Only the bench's own files, then the directory if that empties it.
    run_sudo rm -f "${TFTP_DIR}/config.txt" "${TFTP_DIR}/kernel8.img" "${TFTP_DIR}/bcm2712-rpi-5-b.dtb" \
        && if [[ -d "${TFTP_DIR}" ]]; then
            run_sudo rmdir --ignore-fail-on-non-empty "${TFTP_DIR}"
        fi
}
# dirmeta_undo OWNER GROUP MODE [LABEL]: the directory's metadata as it was.
dirmeta_undo() {
    [[ "$1" =~ ^[[:digit:]]+$ && "$2" =~ ^[[:digit:]]+$ && "$3" =~ ^[0-7]{3,4}$ ]] || return 1
    [[ -d "${TFTP_DIR}" ]] || return 0
    run_sudo chown "$1:$2" "${TFTP_DIR}" \
        && run_sudo chmod "$3" "${TFTP_DIR}" \
        && if [[ -n "${4:-}" ]]; then run_sudo chcon -- "$4" "${TFTP_DIR}"; fi
}

dialout_done() { id -nG "${USER_NAME}" | tr ' ' '\n' | grep -qx dialout; }
dialout_apply() { run_sudo usermod -aG dialout "${USER_NAME}" && record dialout; }
dialout_undo() { run_sudo gpasswd -d "${USER_NAME}" dialout; }

settings_done() {
    [[ -f "${SETTINGS}" ]] && [[ "$(setting PI_ADDRESS)" == "${PI_ADDRESS}" ]] \
        && [[ "$(setting PLUG_ADDRESS)" == "${PLUG_ADDRESS}" ]] \
        && [[ "$(setting SERIAL_DEVICE)" == "${SERIAL_DEVICE}" ]] \
        && [[ "$(setting TFTP_DIR)" == "${TFTP_DIR}" ]]
}
settings_apply() {
    say "    write ${SETTINGS} (mode 600)"
    [[ "${MODE}" == apply ]] || return 0
    local password created=0
    password="$(setting PLUG_PASSWORD)"
    [[ -f "${SETTINGS}" ]] || created=1
    mkdir -p "$(dirname "${SETTINGS}")"
    (
        umask 077
        {
            echo "# The Raspberry Pi 5 bench's settings (scripts/rpi5_bench.sh)."
            echo "# Written by scripts/rpi5_bench_host_setup.sh; edit freely."
            echo "PI_ADDRESS=${PI_ADDRESS}"
            echo "PLUG_ADDRESS=${PLUG_ADDRESS}"
            echo "SERIAL_DEVICE=${SERIAL_DEVICE}"
            echo "TFTP_DIR=${TFTP_DIR}"
            echo "# The plug's password, if you turned its authentication on:"
            echo "PLUG_PASSWORD=${password}"
        } > "${SETTINGS}.partial"
    )
    mv -f "${SETTINGS}.partial" "${SETTINGS}"
    if [[ "${created}" -eq 1 ]]; then
        record settings
    fi
}
settings_undo() {
    say "    remove ${SETTINGS}"
    if [[ "${MODE}" == undo ]]; then rm -f "${SETTINGS}"; fi
}

STEPS=(package socket zone dir dialout settings)
describe() {
    case "$1" in
        package) echo "the tftp-server package" ;;
        socket) echo "tftp.socket enabled and running (serves ${TFTP_ROOT})" ;;
        zone) if firewalld_running; then echo "firewalld zone ${ZONE}: source ${PI_ADDRESS}/32, service tftp"
              else echo "firewalld is not running, so there is nothing to open"; fi ;;
        dir) echo "${TFTP_DIR} owned by ${USER_NAME}$(selinux_enabled && echo ', labelled tftpdir_t')" ;;
        dialout) echo "${USER_NAME} in the dialout group (the serial adapter)" ;;
        settings) echo "the bench's settings in ${SETTINGS}" ;;
    esac
}

# ── Modes ──────────────────────────────────────────────────────────────────
host_address() {
    ip -o route get "${PI_ADDRESS}" 2>/dev/null | sed -n 's/.* src \([0-9.]*\).*/\1/p'
}

check_inputs() {
    [[ -n "${PI_ADDRESS}" ]] || die "--pi-address is needed the first time (the board's fixed address)"
    is_ipv4 "${PI_ADDRESS}" || die "--pi-address ${PI_ADDRESS} is not an IPv4 address"
    [[ -n "${PLUG_ADDRESS}" ]] || die "--plug-address is needed the first time (the Shelly plug's fixed address)"
    [[ "${PLUG_ADDRESS}" =~ ^[[:alnum:].-]+(:[[:digit:]]+)?$ ]] || die "--plug-address ${PLUG_ADDRESS} is not a host or host:port"
    if [[ -z "${SERIAL_DEVICE}" ]]; then
        say "note: no serial adapter found under /dev/serial/by-id/; plug it in and run again,"
        say "      or name it with --serial-device"
    elif [[ ! -e "${SERIAL_DEVICE}" ]]; then
        say "note: ${SERIAL_DEVICE} is not present now; the bench needs it when it runs"
    fi
}

plan_or_apply() {
    require_host
    check_inputs
    local step pending=0
    say "Raspberry Pi 5 bench, this computer: ${MODE}"
    say "  board ${PI_ADDRESS}, plug ${PLUG_ADDRESS}, serial ${SERIAL_DEVICE:-(none yet)}"
    if selinux_enabled; then say "  SELinux: $(getenforce 2>/dev/null || echo enabled) (left as it is)"; fi
    for step in "${STEPS[@]}"; do
        if "${step}_done"; then
            say "  [in place] $(describe "${step}")"
        else
            pending=$((pending + 1))
            say "  [to do]    $(describe "${step}")"
            "${step}_apply"
        fi
    done
    local server
    server="$(host_address)"
    say ""
    if [[ "${MODE}" == plan ]]; then
        if (( pending == 0 )); then say "Nothing to change."; else say "Run again with apply to make these ${pending} change(s)."; fi
    else
        say "Done.  If the dialout step ran, log out and back in before the first run."
    fi
    if [[ -n "${server}" ]]; then
        say "The board's bootloader should fetch from this computer, ${server}: on the board, run"
        say "  scripts/rpi5_bench_eeprom.sh plan --server ${server}"
    else
        say "No route to ${PI_ADDRESS} now, so this computer's address toward the board is unknown."
    fi
}

status() {
    require_host
    local step ok=1
    for step in "${STEPS[@]}"; do
        if "${step}_done"; then say "  ok       $(describe "${step}")"; else say "  missing  $(describe "${step}")"; ok=0; fi
    done
    if [[ -d "${TFTP_DIR}" && -w "${TFTP_DIR}" ]] && curl -V | grep -q '^Protocols:.* tftp'; then
        local token probe="${TFTP_DIR}/.probe"
        token="probe-$(date +%s)-$$"
        echo "${token}" > "${probe}.partial" && mv -f "${probe}.partial" "${probe}"
        if [[ "$(curl --silent --max-time 5 "tftp://127.0.0.1/sele4n/.probe" 2>/dev/null)" == "${token}" ]]; then
            say "  ok       the TFTP server serves ${TFTP_DIR} (probe file read back)"
        else
            say "  FAILED   the TFTP server did not serve a probe file from ${TFTP_DIR}"
            ok=0
        fi
        rm -f "${probe}"
    fi
    if [[ -f "${SETTINGS}" ]]; then
        if "${BENCH}" power status > /dev/null 2>&1; then
            say "  ok       the plug answers ($("${BENCH}" power status))"
        else
            say "  FAILED   the plug at $(setting PLUG_ADDRESS) does not answer"
            ok=0
        fi
    fi
    (( ok == 1 ))
}

undo() {
    require_host
    if [[ ! -s "${CHANGES}" ]]; then
        say "Nothing to undo: ${CHANGES} records no change."
        return 0
    fi
    say "Reversing what apply changed, newest first:"
    local change name args kept=()
    while IFS= read -r change; do
        read -r name args <<< "${change}"
        case "${name}" in
            package|socket|zone|dir|dialout|settings) [[ -z "${args}" ]] || die "${CHANGES} has a malformed line: ${change}"
                say "  $(describe "${name}")" ;;
            dirmeta) say "  $(describe dir) (put back as it was)" ;;
            *) die "${CHANGES} names an unknown change ${change}" ;;
        esac
        # shellcheck disable=SC2086 # dirmeta's fields are words by design
        "${name}_undo" ${args} || { say "    could not reverse this; left as it is"; kept=("${change}" "${kept[@]}"); }
    done < <(tac "${CHANGES}")
    if (( ${#kept[@]} > 0 )); then
        # Keep only what is still to reverse, in apply's order.
        printf '%s\n' "${kept[@]}" > "${CHANGES}.partial" && mv -f "${CHANGES}.partial" "${CHANGES}"
        die "${#kept[@]} change(s) were not reversed; ${CHANGES} keeps them, so undo can be run again"
    fi
    rm -f "${CHANGES}"
    say "Done."
}

case "${MODE}" in
    plan|apply) plan_or_apply ;;
    status) status ;;
    undo) undo ;;
esac
