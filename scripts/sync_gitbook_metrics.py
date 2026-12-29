#!/usr/bin/env python3
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
"""Push `docs/codebase_map.json` metrics into the GitBook chapters that quote them.

`sync_readme_from_codebase_map.sh` drives `README.md` and
`docs/spec/SELE4N_SPEC.md`.  The GitBook chapters below quote the same
figures, and a figure nobody can regenerate is drift by construction, so this
script rewrites them from the map (WS-RR RR7.35).  The translated READMEs
quote no figures: they point at the root README's current-state table.

Each row is a list of pieces, and both the locating regex and the replacement
are derived from it, so the two cannot disagree.  Every literal is matched
verbatim: rewording a chapter stops its row matching and the script names the
row.  A row that matches zero times, or more than once, is an error and never
a silent skip -- a scanner's default branch is a decision, and the fail-closed
direction for a rewriter is to refuse input it cannot read.  The script
rewrites numerals and the `as of vX.Y.Z` measurement stamps, nothing else.

Usage:
    scripts/sync_gitbook_metrics.py            # write through
    scripts/sync_gitbook_metrics.py --check    # verify only, exit 1 on drift
    scripts/sync_gitbook_metrics.py --self-test

Exit codes:
    0  in sync (or successfully rewritten)
    1  --check: drift detected
    2  setup error: a row did not match or was ambiguous
"""

from __future__ import annotations

import argparse
import io
import json
import re
import subprocess
import sys
import tempfile
from contextlib import redirect_stderr, redirect_stdout
from dataclasses import dataclass, field
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent

METRIC_KEYS = (
    "prod_loc",
    "prod_files",
    "test_loc",
    "test_files",
    "proved",
    "fixture_lines",
)


# ──────────────────────────────────────────────────────────────────────
# Row slots.  A row is an ordered list of these; both the locating regex
# and the replacement text are derived from the same list, so the two
# cannot disagree about what the row looks like.
# ──────────────────────────────────────────────────────────────────────


@dataclass
class Lit:
    """Literal text, matched verbatim and re-emitted unchanged."""

    text: str


@dataclass
class Num:
    """A metric numeral, formatted with the target's thousands separator."""

    key: str


@dataclass
class Ver:
    """An `as of` measurement stamp, rewritten to `readme_sync.version`."""


Piece = Lit | Num | Ver


@dataclass
class Row:
    name: str
    pieces: list


@dataclass
class Target:
    path: str
    sep: str
    rows: list = field(default_factory=list)


# ── The GitBook surfaces ──────────────────────────────────────────────
# English nouns are literals here, matching `sync_readme_from_codebase_map.sh`:
# one behaviour for English rather than two.  The `as of vX.Y.Z` stamps are
# rewritten, so a chapter states when its figures were measured and is right
# about it -- an unmaintained stamp beside a maintained figure is worse than
# no stamp.
TARGETS: list[Target] = [
    Target("docs/gitbook/01-project-overview.md", ",", [
        Row("current state", [
            Lit("Current state (as of v"), Ver(), Lit("): "), Num("prod_loc"),
            Lit(" lines of production Lean across "), Num("prod_files"),
            Lit(" files, "), Num("test_loc"), Lit(" lines across "),
            Num("test_files"), Lit(" Lean test suites,\n"), Num("proved"),
            Lit(" theorem/lemma declarations, zero unsound constructs."),
        ]),
    ]),
    Target("docs/gitbook/07-testing-and-ci.md", ",", [
        Row("fixture line count", [
            Lit("all trace output lines ("), Num("fixture_lines"),
            Lit(" fixture lines at v"), Ver(), Lit(")"),
        ]),
    ]),
    Target("docs/gitbook/17-project-usage-value.md", ",", [
        Row("production LoC bullet", [
            Lit("- **"), Num("prod_loc"),
            Lit(" lines** of production Lean code across "), Num("prod_files"),
            Lit(" files (as of\n  v"), Ver(), Lit(";"),
        ]),
        Row("proved bullet", [
            Lit("- **"), Num("proved"),
            Lit(" theorem/lemma declarations** with zero sorry/axiom."),
        ]),
    ]),
    # `docs/gitbook/README.md` is generated from this manifest by
    # `generate_doc_navigation.py`, so the manifest is the target and the
    # chapter follows; writing the chapter directly would be overwritten on
    # the next navigation regeneration.
    Target("docs/gitbook/navigation_manifest.json", ",", [
        Row("codebase metrics bullet", [
            Lit("**Codebase metrics:** "), Num("prod_loc"),
            Lit(" production LoC across "), Num("prod_files"),
            Lit(" Lean files, "), Num("test_loc"), Lit(" test LoC across "),
            Num("test_files"), Lit(" suites, "), Num("proved"),
            Lit(" proved declarations, zero "),
        ]),
    ]),
]


# ──────────────────────────────────────────────────────────────────────
# Derivation of the regex and the replacement from one piece list.
# ──────────────────────────────────────────────────────────────────────


def numeral_pattern(sep: str) -> str:
    """Digits grouped by this target's own thousands separator.

    Built from `sep` rather than from a permissive character class so the
    slot cannot swallow a following literal that begins with a digit or a
    separator: `[0-9]+(?:,[0-9]{3})*` stops at `286` in `286 ملفًا` and at
    `286,841` in `286,841 عبر`, where `[0-9,]+` would not.
    """
    if not sep:
        return r"[0-9]+"
    return r"[0-9]+(?:" + re.escape(sep) + r"[0-9]{3})*"


VERSION_PATTERN = r"[0-9]+\.[0-9]+\.[0-9]+"


def row_regex(row: Row, sep: str) -> re.Pattern:
    parts: list[str] = []
    for i, piece in enumerate(row.pieces):
        if isinstance(piece, Lit):
            parts.append(re.escape(piece.text))
        elif isinstance(piece, Num):
            parts.append(f"(?P<s{i}>{numeral_pattern(sep)})")
        elif isinstance(piece, Ver):
            parts.append(f"(?P<s{i}>{VERSION_PATTERN})")
        else:  # pragma: no cover - guarded by the dataclass union
            raise AssertionError(f"unknown piece: {piece!r}")
    return re.compile("".join(parts))


def format_number(value: int, sep: str) -> str:
    grouped = f"{value:,}"
    return grouped if sep == "," else grouped.replace(",", sep)


class RowError(Exception):
    """A row could not be read or rendered; the caller exits 2."""


def render_row(row: Row, target: Target, values: dict, version: str) -> str:
    out: list[str] = []
    for piece in row.pieces:
        if isinstance(piece, Lit):
            out.append(piece.text)
        elif isinstance(piece, Num):
            out.append(format_number(values[piece.key], target.sep))
        elif isinstance(piece, Ver):
            out.append(version)
    return "".join(out)


def rewrite_text(text: str, target: Target, values: dict, version: str) -> str:
    """Apply every row of `target` to `text`, or raise `RowError`.

    A row that matches zero times or more than once is an error, never a
    skip: this script produces *rewrites*, and a rewrite it silently
    declines to make is a figure that stays stale while the run reports
    success.
    """
    for row in target.rows:
        pattern = row_regex(row, target.sep)
        matches = list(pattern.finditer(text))
        if not matches:
            raise RowError(
                f"{target.path}: row '{row.name}' did not match: the "
                f"prose around the figures was reworded; update the row in "
                f"scripts/sync_gitbook_metrics.py."
            )
        if len(matches) > 1:
            raise RowError(
                f"{target.path}: row '{row.name}' matched {len(matches)} times, "
                f"so which occurrence to rewrite is ambiguous; make the row's "
                f"literals specific enough to match exactly one."
            )
        replacement = render_row(row, target, values, version)
        start, end = matches[0].span()
        text = text[:start] + replacement + text[end:]
    return text


def count_lines(path: Path) -> int:
    with path.open("rb") as handle:
        return sum(1 for _ in handle)


def load_metrics(root: Path, map_path: Path) -> tuple[dict, str]:
    """The five `readme_sync` figures plus the trace-fixture line count.

    The fixture count is read from the fixture rather than from
    `readme_sync` because it is a different question with a different
    source: `readme_sync` is derived from the Lean declaration surface and
    knows nothing about `tests/fixtures/`.  Adding it to the map would put
    one answer in two places.
    """
    sync = json.loads(map_path.read_text(encoding="utf-8"))["readme_sync"]
    fixture = root / "tests/fixtures/main_trace_smoke.expected"
    values = {
        "prod_loc": sync["production_loc"],
        "prod_files": sync["production_files"],
        "test_loc": sync["test_loc"],
        "test_files": sync["test_files"],
        "proved": sync["proved_theorem_lemma_decls"],
        "fixture_lines": count_lines(fixture) if fixture.is_file() else 0,
    }
    for key in METRIC_KEYS:
        if not isinstance(values[key], int):
            raise RowError(f"metric {key} is not an integer: {values[key]!r}")
    version = str(sync["version"])
    return values, version


def run(root: Path, check_only: bool, map_path: Path) -> int:
    values, version = load_metrics(root, map_path)
    drift = 0
    for target in TARGETS:
        path = root / target.path
        if not path.is_file():
            raise RowError(f"{target.path}: target file not found")
        original = path.read_text(encoding="utf-8")
        updated = rewrite_text(original, target, values, version)
        if updated == original:
            continue
        if check_only:
            print(f"DRIFT in {target.path}", file=sys.stderr)
            drift = 1
        else:
            path.write_text(updated, encoding="utf-8")
            print(f"  {target.path}: updated")
    if check_only:
        if drift:
            print(
                "FAIL: GitBook metric drift. Run "
                "./scripts/sync_gitbook_metrics.py to rewrite.",
                file=sys.stderr,
            )
            return 1
        print(
            f"PASS: {len(TARGETS)} GitBook surfaces match "
            "docs/codebase_map.json (readme_sync)."
        )
    return 0


# ──────────────────────────────────────────────────────────────────────
# Witnesses.  Each mutation keeps the numerals and breaks the relation the
# row checks: a reworded literal, a second occurrence, a numeral slot asked
# to stop before a following digit, a version with two components.
# ──────────────────────────────────────────────────────────────────────


def _base_values(**overrides) -> dict:
    values = {
        "prod_loc": 339431, "prod_files": 317, "test_loc": 70565,
        "test_files": 70, "proved": 11287, "fixture_lines": 233,
    }
    values.update(overrides)
    return values


def _expect_row_error(fn, needle: str, name: str, failures: list) -> None:
    try:
        fn()
    except RowError as exc:
        if needle not in str(exc):
            failures.append(f"{name}: RowError raised but did not mention {needle!r}: {exc}")
        return
    failures.append(f"{name}: expected RowError, none raised")


def _proved_target(path: str = "x.md") -> Target:
    return Target(path, ",", [Row("proved", [
        Lit("- **"), Num("proved"), Lit(" theorem/lemma declarations**"),
    ])])


def self_test() -> int:
    failures: list[str] = []
    proved = _proved_target()
    stale = "- **9,601 theorem/lemma declarations**"

    # 1. A stale figure is rewritten.
    got = rewrite_text(stale, proved, _base_values(), "0.34.85")
    if got != "- **11,287 theorem/lemma declarations**":
        failures.append(f"rewrite: got {got!r}")

    # 2. Token preserving: the figure is there, the literal around it is not.
    _expect_row_error(
        lambda: rewrite_text("- **9,601 theorem/lemma decls**", proved,
                             _base_values(), "0.34.85"),
        "did not match", "reworded literal", failures)

    # 3. A missing row is an error, not a skip.
    _expect_row_error(
        lambda: rewrite_text("nothing here", proved, _base_values(), "0.34.85"),
        "did not match", "absent row", failures)

    # 4. Two occurrences: which one to rewrite is undecidable, so refuse.
    _expect_row_error(
        lambda: rewrite_text(stale + "\n" + stale, proved, _base_values(), "0.34.85"),
        "matched 2 times", "ambiguous row", failures)

    # 5. The numeral slot must stop at its own group boundary.  With a
    #    permissive `[0-9,]+` the first slot swallows `1,234 x 56` up to
    #    the space and the row still matches -- with the numbers in the
    #    wrong slots.
    two = Target("z.md", ",", [Row("pair", [
        Num("prod_loc"), Lit(" x "), Num("prod_files"),
    ])])
    got = rewrite_text("1,234 x 56", two, _base_values(), "0.34.85")
    if got != "339,431 x 317":
        failures.append(f"numeral grouping: got {got!r}")

    # 6. A version stamp is rewritten, and a two-component version is not
    #    a version stamp.
    ver = Target("v.md", ",", [Row("stamp", [Lit("as of v"), Ver(), Lit(";")])])
    got = rewrite_text("as of v0.33.101;", ver, _base_values(), "0.34.85")
    if got != "as of v0.34.85;":
        failures.append(f"version stamp: got {got!r}")
    _expect_row_error(
        lambda: rewrite_text("as of v0.33;", ver, _base_values(), "0.34.85"),
        "did not match", "two-component version", failures)

    # 7. Rewriting is a fixpoint, so `--check` cannot oscillate.
    once = rewrite_text(stale, proved, _base_values(), "0.34.85")
    if rewrite_text(once, proved, _base_values(), "0.34.85") != once:
        failures.append("not idempotent")

    # 8. End to end over a temporary tree: --check reports drift, the
    #    write fixes it, and the second --check passes.
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "docs").mkdir()
        (root / "docs/codebase_map.json").write_text(json.dumps({"readme_sync": {
            "version": "0.34.85", "production_loc": 339431, "production_files": 317,
            "test_loc": 70565, "test_files": 70, "proved_theorem_lemma_decls": 11287,
        }}), encoding="utf-8")
        path = root / "docs/stale.md"
        path.write_text(stale + "\n", encoding="utf-8")
        saved = list(TARGETS)
        sink = io.StringIO()
        try:
            TARGETS[:] = [_proved_target("docs/stale.md")]
            with redirect_stdout(sink), redirect_stderr(sink):
                fixture_map = root / "docs/codebase_map.json"
                drifted = run(root, check_only=True, map_path=fixture_map)
                wrote = run(root, check_only=False, map_path=fixture_map)
                settled = run(root, check_only=True, map_path=fixture_map)
            if drifted != 1:
                failures.append("end to end: --check did not report drift")
            if wrote != 0:
                failures.append("end to end: write returned nonzero")
            if settled != 0:
                failures.append("end to end: --check still reports drift after write")
            if "11,287" not in path.read_text(encoding="utf-8"):
                failures.append("end to end: file not rewritten")
        finally:
            TARGETS[:] = saved

    for failure in failures:
        print(f"SELF-TEST FAIL: {failure}", file=sys.stderr)
    if failures:
        return 1
    print("PASS: sync_gitbook_metrics self-test (8 rewrite witnesses).")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true",
                        help="verify only; exit 1 on drift")
    parser.add_argument("--self-test", action="store_true",
                        help="run the witness suite and exit")
    parser.add_argument("--map", type=Path, default=None,
                        help="a map generated from this tree (default: generate one now)")
    args = parser.parse_args()
    if args.self_test:
        return self_test()
    try:
        if args.map is not None:
            return run(REPO_ROOT, check_only=args.check, map_path=args.map)
        # The map is generated, never committed, and an ignored copy left by an
        # earlier run describes whatever tree was checked out then: unless one
        # is named, generate it from the live tree.
        with tempfile.TemporaryDirectory(prefix="codebase-map-") as tmp:
            fresh = Path(tmp) / "codebase_map.json"
            subprocess.run([sys.executable, str(REPO_ROOT / "scripts/generate_codebase_map.py"),
                            "--pretty", "--output", str(fresh)], cwd=REPO_ROOT, check=True)
            return run(REPO_ROOT, check_only=args.check, map_path=fresh)
    except RowError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
