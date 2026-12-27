#!/usr/bin/env python3
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
"""Hold the physical-write ledger's tags equal on both sides of the FFI.

The Lean kernel writes each ledger entry's tag from `PhysicalWrite.tag`
(`SeLe4n/Kernel/Architecture/PhysicalWrite.lean`); the HAL decodes it against
the `PHYSICAL_WRITE_*` constants in `rust/sele4n-hal/src/user_translation.rs`.
A constructor `.fooBar` pairs with `PHYSICAL_WRITE_FOO_BAR`.  The check fails
when a constructor has no constant, a constant has no constructor, the two
disagree on a value, or either table cannot be read (fail closed): every arm
of the Lean match and every constant must parse.

Both sources are read through the repository's code views, so a comment can
neither satisfy nor break the check.

Exits 0 when the tables agree, 1 otherwise.  `--self-test` runs the parser on
fixtures, including a disagreement it must report.
"""

from __future__ import annotations

import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lean_code_view  # noqa: E402  (path set up immediately above)
import rust_code_view  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_FILE = "SeLe4n/Kernel/Architecture/PhysicalWrite.lean"
RUST_FILE = "rust/sele4n-hal/src/user_translation.rs"

LEAN_HEADER = re.compile(r"^@\[inline\] def tag : PhysicalWrite → UInt64\s*$")
LEAN_ARM = re.compile(r"^  \| \.([a-z][A-Za-z0-9]*)(?: _)* => ([0-9]+)\s*$")
RUST_CONST = re.compile(r"^pub const PHYSICAL_WRITE_([A-Z0-9_]+): u64 = ([0-9]+);\s*$")


def snake_upper(name: str) -> str:
    """`storeTableDescriptor` -> `STORE_TABLE_DESCRIPTOR`."""
    return re.sub(r"(?<!^)(?=[A-Z])", "_", name).upper()


def lean_tags(view: str) -> dict[str, int]:
    """The arms of `PhysicalWrite.tag`, keyed by the constant name each pairs with."""
    lines = view.splitlines()
    starts = [i for i, line in enumerate(lines) if LEAN_HEADER.match(line)]
    if len(starts) != 1:
        raise ValueError(f"expected one `def tag : PhysicalWrite → UInt64`, found {len(starts)}")
    out: dict[str, int] = {}
    for line in lines[starts[0] + 1:]:
        if not line.strip():
            break
        m = LEAN_ARM.match(line)
        if m is None:
            raise ValueError(f"unreadable arm of `PhysicalWrite.tag`: {line!r}")
        key = snake_upper(m.group(1))
        if key in out:
            raise ValueError(f"constructor {m.group(1)} listed twice")
        out[key] = int(m.group(2))
    if not out:
        raise ValueError("`PhysicalWrite.tag` has no arms")
    return out


def rust_tags(view: str) -> dict[str, int]:
    """The HAL's `PHYSICAL_WRITE_*` constants."""
    out: dict[str, int] = {}
    for line in view.splitlines():
        if "PHYSICAL_WRITE_" not in line or not line.startswith("pub const"):
            continue
        m = RUST_CONST.match(line)
        if m is None:
            raise ValueError(f"unreadable constant: {line!r}")
        if m.group(1) in out:
            raise ValueError(f"constant PHYSICAL_WRITE_{m.group(1)} declared twice")
        out[m.group(1)] = int(m.group(2))
    if not out:
        raise ValueError("no `PHYSICAL_WRITE_*` constants")
    return out


def compare(lean: dict[str, int], rust: dict[str, int]) -> list[str]:
    problems = []
    for key in sorted(set(lean) | set(rust)):
        if key not in rust:
            problems.append(f"Lean tag {key} = {lean[key]} has no PHYSICAL_WRITE_{key} in the HAL")
        elif key not in lean:
            problems.append(f"HAL constant PHYSICAL_WRITE_{key} = {rust[key]} names no Lean constructor")
        elif lean[key] != rust[key]:
            problems.append(f"{key}: Lean writes {lean[key]}, the HAL decodes {rust[key]}")
    return problems


def self_test() -> int:
    lean_src = (
        "/-- doc `| .bogus => 9` -/\n"
        "@[inline] def tag : PhysicalWrite → UInt64\n"
        "  | .zeroPage _ => 0\n"
        "  | .storeTableDescriptor _ _ => 4\n"
        "\n"
    )
    rust_src = (
        "/// `pub const PHYSICAL_WRITE_BOGUS: u64 = 9;`\n"
        "pub const PHYSICAL_WRITE_ZERO_PAGE: u64 = 0;\n"
        "pub const PHYSICAL_WRITE_STORE_TABLE_DESCRIPTOR: u64 = 4;\n"
    )
    lean = lean_tags(lean_code_view.strip(lean_src))
    rust = rust_tags(rust_code_view.code(rust_src))
    ok = compare(lean, rust) == []
    ok &= bool(compare(lean, dict(rust, STORE_TABLE_DESCRIPTOR=5)))
    ok &= bool(compare(dict(lean, UNIFY_PAGE=6), rust))
    try:
        lean_tags(lean_code_view.strip(lean_src.replace("=> 4", "=> four")))
        ok = False
    except ValueError:
        pass
    print("physical-write tags self-test: " + ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


def main(argv: list[str]) -> int:
    if argv == ["--self-test"]:
        return self_test()
    try:
        with open(os.path.join(ROOT, LEAN_FILE), encoding="utf-8") as f:
            lean = lean_tags(lean_code_view.strip(f.read()))
        with open(os.path.join(ROOT, RUST_FILE), encoding="utf-8") as f:
            rust = rust_tags(rust_code_view.code(f.read()))
    except ValueError as e:
        print(f"physical-write tags: FAIL: {e}")
        return 1
    problems = compare(lean, rust)
    for p in problems:
        print(f"physical-write tags: FAIL: {p}")
    if problems:
        return 1
    print(f"physical-write tags: {len(lean)} tags agree between Lean and the HAL: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
