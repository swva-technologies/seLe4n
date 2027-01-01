#!/usr/bin/env python3
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
"""WS-PF PF1: each operation's instruction count, held to a ceiling that only falls.

The allocation exerciser's driver (`heap-allocations-per-syscall`,
`rust/sele4n-hal/src/smp_exercisers.rs`) reads the cycle counter on either side
of each `dispatch_svc` call, with interrupts masked, and prints it on the
trip's routed line as `instructions=<n>`, less the cycles it spent waiting
on other PEs (the kernel-entry lock, a remote core leaving user mode or
saving, a shootdown's acknowledgements), which it prints beside it as
`waited=<n>` and this check reports without holding.  The emulator's plugin
counts each PE's own instructions (with rpi5_machine's fix to QEMU's vCPU index,
its patch 0060).  What is left varies only where PEs contend for one atomic
word, whose exclusive-store retries cost a few instructions each, and where a
call has to wait at all: the untimed steps into and out of a wait cost about
50 instructions.  Across emulated timings a held reading moves by at most 61.
A reading up to `NOISE_ABOVE` over its ceiling therefore passes; the ceiling
itself still only falls.

`tests/fixtures/operation_cost_budget.json` names one measured round trip for
each operation (by the driver's scenario name) and its ceiling, per board, and
the median of every steady-state round trip.  This check fails when:

- a reading is more than `NOISE_ABOVE` above its ceiling (a slower operation);
- a reading is more than 1% and 20 instructions below its ceiling (a gain the
  file has not locked in: run with `--update`, which only lowers);
- a named scenario was not measured, or a routed line carries no count;
- with `--base REV`, a ceiling is higher than at REV and its entry carries no
  `raised` reason (raising a ceiling is a deliberate, explained edit), or an
  entry at REV is gone and the board's `removed` list gives no reason for it
  (entries are matched by their `operation` name, which therefore stays fixed);
- two entries share one `operation` name.

A restarted retype's reading is the sum over every call of its round trip.

seL4's figures for the same operations, measured with sel4bench on the same
emulator under the same counter (the file's `sel4` block), print beside them.
They are user to user and include exception entry and exit; seLe4n's do not
until the test root task runs (WS-SX SX84).

Usage:
  check_operation_cost.py --log LOG --board BOARD [--budget FILE] [--base REV] [--update]
"""
from __future__ import annotations

import argparse
import json
import re
import statistics
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
BUDGET = REPO / "tests" / "fixtures" / "operation_cost_budget.json"
BUDGET_REL = "tests/fixtures/operation_cost_budget.json"
ROUTED = re.compile(
    r"\[smp-test\] heap-allocations-per-syscall: (?P<name>\S+): core \d+(?P<first> \(first call\))?: "
    r"routed op=(?P<op>\d+) x7=\S+ x1=\S+ answered \S+(?: instructions=(?P<n>\d+)(?: waited=(?P<w>\d+))?)?$"
)
SLACK_FRACTION = 0.01
SLACK_MIN = 20
# Contended exclusive stores and the untimed steps into a wait move a reading
# between runs (at most 61 seen across -icount shift=0, 1 and 2); a regression
# is larger.
NOISE_ABOVE = 64


def readings(log: Path) -> tuple[dict[str, int], dict[str, int], dict[str, int], list[str]]:
    """Steady-state count per scenario (its largest), its operation, its
    largest wait on other PEs, and faults."""
    counts: dict[str, int] = {}
    ops: dict[str, int] = {}
    waits: dict[str, int] = {}
    faults: list[str] = []
    for number, line in enumerate(log.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
        m = ROUTED.search(line)
        if not m:
            continue
        if m.group("n") is None or int(m.group("n")) == 0:
            faults.append(f"line {number}: routed line carries no instruction count: {line.strip()!r}")
            continue
        if m.group("first"):
            continue
        name = m.group("name")
        counts[name] = max(counts.get(name, 0), int(m.group("n")))
        ops[name] = int(m.group("op"))
        if m.group("w") is not None:
            waits[name] = max(waits.get(name, 0), int(m.group("w")))
    return counts, ops, waits, faults


def base_budget(rev: str) -> dict:
    """The budget file as REV has it; a REV that cannot be read fails the check."""
    result = subprocess.run(["git", "show", f"{rev}:{BUDGET_REL}"], cwd=REPO,
                            capture_output=True, text=True)
    if result.returncode != 0:
        if "exists on disk, but not in" in result.stderr or "does not exist in" in result.stderr:
            return {"boards": {}}
        raise SystemExit(f"check_operation_cost: cannot read {BUDGET_REL} at {rev}: {result.stderr.strip()}")
    return json.loads(result.stdout)


def entries(board: dict) -> list[dict]:
    """The board's ceilings: each operation's, then the median's."""
    return list(board["operations"]) + [board["median"]]


def check(args: argparse.Namespace) -> int:
    budget = json.loads(args.budget.read_text(encoding="utf-8"))
    counts, _ops, waits, failures = readings(args.log)
    if not counts:
        failures.append("no steady-state routed line was measured")
    board = budget["boards"].get(args.board)
    if board is None:
        failures.append(f"the budget has no board {args.board!r}")
        board = {"operations": [], "median": {"operation": "median", "ceiling": 0}}
    median = int(statistics.median(counts.values())) if counts else 0
    sel4 = budget["sel4"]["figures"]
    rows = []
    for entry in entries(board):
        scenario = entry.get("scenario")
        reading = median if scenario is None else counts.get(scenario)
        ceiling = entry["ceiling"]
        if reading is None:
            failures.append(f"{entry['operation']}: scenario {scenario!r} was not measured")
            continue
        if reading > ceiling + NOISE_ABOVE:
            failures.append(f"{entry['operation']} ({scenario or 'all round trips'}): {reading} is above its ceiling {ceiling}")
        elif ceiling - reading > max(SLACK_MIN, int(ceiling * SLACK_FRACTION)):
            if args.update:
                entry["ceiling"] = reading
            else:
                failures.append(f"{entry['operation']} ({scenario or 'all round trips'}): {reading} is below its ceiling {ceiling}: lower it (--update)")
        waited = "" if scenario is None else waits.get(scenario, "")
        rows.append((entry["operation"], reading, ceiling, sel4.get(entry.get("sel4", ""), None), waited))
    names = [e["operation"] for e in entries(board)]
    for name in sorted({n for n in names if names.count(n) > 1}):
        failures.append(f"{name}: two entries share this operation name")
    if args.base:
        base_board = base_budget(args.base)["boards"].get(args.board)
        old = {} if base_board is None else {e["operation"]: e["ceiling"] for e in entries(base_board)}
        removed = {r["operation"] for r in board.get("removed", []) if str(r.get("reason", "")).strip()}
        # An entry is the same entry under the same name: a renamed or deleted
        # one drops its ceiling, so it needs a reason in the board's 'removed'.
        for name in sorted(set(old) - set(names) - removed):
            failures.append(f"{name}: in the budget at {args.base} but not here, with no reason in 'removed'")
        for entry in entries(board):
            before = old.get(entry["operation"])
            if before is not None and entry["ceiling"] > before and not str(entry.get("raised", "")).strip():
                failures.append(f"{entry['operation']}: ceiling raised {before} -> {entry['ceiling']} with no 'raised' reason")
    print(f"WS-PF PF1 operation cost on {args.board} ({len(counts)} round trips measured)")
    print(f"  {'operation':<44} {'seLe4n':>9} {'ceiling':>9} {'seL4':>6} {'ratio':>6} {'waited':>9}")
    for name, reading, ceiling, theirs, waited in rows:
        ratio = f"{reading / theirs:.0f}x" if theirs else ""
        print(f"  {name:<44} {reading:>9} {ceiling:>9} {theirs or '':>6} {ratio:>6} {waited:>9}")
    if waits:
        total = sum(waits.values())
        busiest = max(waits, key=lambda n: waits[n])
        print(f"  waits on other PEs, left out of the readings: {total} cycles over "
              f"{sum(1 for w in waits.values() if w)} round trips; longest {waits[busiest]} ({busiest})")
    if args.update and not failures:
        args.budget.write_text(json.dumps(budget, indent=1) + "\n", encoding="utf-8")
        print(f"  ceilings lowered where the readings allow: {args.budget}")
    for failure in failures:
        print(f"  FAIL: {failure}")
    return 1 if failures else 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--log", type=Path, required=True)
    parser.add_argument("--board", required=True)
    parser.add_argument("--budget", type=Path, default=BUDGET)
    parser.add_argument("--base")
    parser.add_argument("--update", action="store_true")
    return check(parser.parse_args())


if __name__ == "__main__":
    sys.exit(main())
