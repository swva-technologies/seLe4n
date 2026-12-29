#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
#
# Exhaustive-interleaving gate for the remote stall (WS-ZA ZA6.11).
#
# `remote_stall.rs`'s loom module models an initiator's stall under the
# kernel-entry lock and its save wait outside it, against the target's
# exception entry, locked entry and exit gate.  Two models are unbounded
# (one initiator; two initiators against each other); the three-core ring
# is bounded at three preemptions, stated where it applies.  Each checks
# that no schedule deadlocks or times out and that an initiator's wait ends
# only after the target saved the thread.
#
# What makes this real:
#
#   * `remote_stall.rs` selects `loom::sync::atomic` under `--cfg loom`
#     (and `core::sync::atomic` otherwise), so the model runs over the
#     deployed protocol rather than a copy of it.
#   * `loom` is a `[target.'cfg(loom)'.dependencies]` entry, so no
#     ordinary build (host, test, clippy, or the bare-metal cross build)
#     resolves it at all.
#
# The filter is deliberate: under `--cfg loom` the crate's *other*
# thread tests would drive loom atomics from real `std` threads, which
# loom rejects.  Only the `loom_model` module runs.

set -euo pipefail

REPO_ROOT="$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)"
cd "$REPO_ROOT/rust"

# A gate that cannot run reports NOT RUN (`SELE4N_SKIP_EXIT`, recorded by
# `run_gate_check`), never PASS; invoked directly by a CI job, the status
# fails the job, which is the right answer to a runner without cargo.
if ! command -v cargo >/dev/null 2>&1; then
    echo "loom: SKIP (NOT RUN) — cargo not in PATH"
    exit "${SELE4N_SKIP_EXIT:-77}"
fi

# loom explores every interleaving when `LOOM_MAX_PREEMPTIONS` is unset.
# A caller may set it for a quick local pass, and that pass is not the
# gate: say so when quoting it.
if [ -n "${LOOM_MAX_PREEMPTIONS:-}" ]; then
    echo "loom: WARNING — LOOM_MAX_PREEMPTIONS=${LOOM_MAX_PREEMPTIONS} bounds the"
    echo "loom:           exploration; this is a quick pass, not the exhaustive gate."
fi

echo "loom: exploring the remote stall's save wait (remote_stall)..."
RUSTFLAGS="--cfg loom" \
    cargo test -p sele4n-hal --lib remote_stall::loom_model -- --test-threads=1

echo "loom: PASS — the remote stall's initiators never deadlock and"
echo "loom:        return only after the target saved the thread."
