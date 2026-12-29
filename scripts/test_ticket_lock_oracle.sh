#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
#
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
#
# The ticket-lock oracle: the deployed Rust `TicketLock` (the kernel-entry
# lock) against the Lean `TicketLockState`, over the same traces.
#
#   * `lake exe ticket_lock_oracle` folds the specification over a trace.
#   * `rust/target/release/ticket_lock_oracle` drives the real lock over it
#     and reads every state back out of the lock's two counters.
#
# Both print one line per state, the initial one included, and the whole
# outputs must be equal.  The traces: fixed shapes (contention, FIFO order,
# skipped misuse), the same shapes across the 2^64 counter wraparound, and
# pseudo-random traces from two starting points.  One planted trace breaks
# the caller contract on the Rust side only (`force-release` by a waiter);
# its outputs MUST differ, so a harness that compares nothing cannot pass.

set -euo pipefail

REPO_ROOT="$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)"
cd "$REPO_ROOT"

NUM_RANDOM="${TICKET_LOCK_ORACLE_TRACES:-400}"

if [ -f "$HOME/.elan/env" ]; then
    # shellcheck disable=SC1091
    source "$HOME/.elan/env"
fi
for tool in lake cargo; do
    if ! command -v "$tool" >/dev/null 2>&1; then
        echo "ticket-lock oracle: SKIP (NOT RUN) — $tool not in PATH"
        exit "${SELE4N_SKIP_EXIT:-77}"
    fi
done

lake build ticket_lock_oracle 2>&1 | tail -1
# From rust/, so rustup applies rust/rust-toolchain.toml (a --manifest-path
# build from the root uses the default toolchain instead).
(cd "$REPO_ROOT/rust" && cargo build -p sele4n-hal --bin ticket_lock_oracle \
    --features host_tools --release 2>&1 | tail -1)
LEAN_ORACLE="$REPO_ROOT/.lake/build/bin/ticket_lock_oracle"
RUST_ORACLE="$REPO_ROOT/rust/target/release/ticket_lock_oracle"
for bin in "$LEAN_ORACLE" "$RUST_ORACLE"; do
    if [ ! -x "$bin" ]; then
        echo "ticket-lock oracle: FAIL — $bin was not built"
        exit 1
    fi
done

# The last start below wraps both counters within the first few acquires.
WRAP_START=18446744073709551613

# Fixed shapes, one per line, ops separated by `;`.
FIXED_SHAPES=(
    ""
    "acquire 0"
    "acquire 0;release 0"
    "acquire 0;acquire 1;acquire 2;acquire 3"
    "acquire 0;acquire 1;acquire 2;acquire 3;release 0;release 1;release 2;release 3"
    "acquire 2;acquire 0;acquire 3;release 2;release 0;release 3"
    "acquire 0;acquire 1;release 1;release 0;release 1"
    "acquire 0;acquire 0;release 0;release 0"
    "release 1"
    "acquire 0;acquire 1;release 0;acquire 0;release 1;release 0"
    "acquire 3;acquire 2;acquire 1;release 3;acquire 3;release 2;release 1;release 3"
)

traces_file="$(mktemp -t ticket-lock-traces.XXXXXX)"
mismatch_log="$(mktemp -t ticket-lock-mismatches.XXXXXX)"
trap 'rm -f "$traces_file" "$mismatch_log"' EXIT

{
    for shape in "${FIXED_SHAPES[@]}"; do
        echo "$shape"
        echo "start $WRAP_START;$shape"
    done
    # Pseudo-random traces: one LCG step per op, the op from the high bits
    # and the core from the middle bits, so neither decides the other.
    for ((n = 0; n < NUM_RANDOM; n++)); do
        seed=$(( (n * 2654435761) % 2147483648 ))
        len=$(( n % 24 + 1 ))
        trace=""
        if (( n % 2 == 1 )); then
            trace="start $WRAP_START"
        fi
        for ((i = 0; i < len; i++)); do
            seed=$(( (seed * 1103515245 + 12345) % 2147483648 ))
            if (( (seed >> 16) % 2 == 0 )); then op=acquire; else op=release; fi
            core=$(( (seed >> 8) % 4 ))
            trace="${trace:+$trace;}$op $core"
        done
        echo "$trace"
    done
} > "$traces_file"

run_pair() {
    local trace="$1" lean_rc=0 rust_rc=0
    lean_out=$(tr ';' '\n' <<< "$trace" | "$LEAN_ORACLE" 2>&1) || lean_rc=$?
    rust_out=$(tr ';' '\n' <<< "$trace" | "$RUST_ORACLE" 2>&1) || rust_rc=$?
    [ "$lean_rc" -eq 0 ] && [ "$rust_rc" -eq 0 ] && [ "$lean_out" = "$rust_out" ]
}

total=0
while IFS= read -r trace; do
    total=$((total + 1))
    if ! run_pair "$trace"; then
        {
            echo "MISMATCH on trace: $trace"
            echo "  lean:"; printf '    %s\n' "$lean_out"
            echo "  rust:"; printf '    %s\n' "$rust_out"
        } >> "$mismatch_log"
    fi
done < "$traces_file"

if [ -s "$mismatch_log" ]; then
    echo "ticket-lock oracle: FAIL — the Rust lock and the Lean specification disagree:"
    head -60 "$mismatch_log"
    exit 1
fi

# The planted trace: a waiter releases the lock it does not hold.  The
# specification makes that a no-op; the real lock advances `serving` past
# the holder, so the Rust oracle must report its words inconsistent.
planted="acquire 0;acquire 1;force-release 1"
if run_pair "$planted"; then
    echo "ticket-lock oracle: FAIL — the planted trace '$planted' compared equal;"
    echo "ticket-lock oracle:        the harness is not comparing the two outputs."
    exit 1
fi

echo "ticket-lock oracle: PASS — $total traces agree (half of them across the"
echo "ticket-lock oracle:        counter wraparound); the planted trace diverged"
