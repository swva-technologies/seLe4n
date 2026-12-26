#!/usr/bin/env python3
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
"""That the linked kernel image carries none of the Lean kernel's compiled
code outside its roots' call graph (D69, D70; WS-KI KI1).

`scripts/check_compiled_reach.py --symbols FILE` writes, for every compiled IR
declaration of the kernel image's modules, the C symbols it defines (its
function or constant variable, and its `_init_` initializer), the declaration,
the Lean constant it was compiled from and its class: `reached` from the
kernel image's roots, or outside them (`inline`, `derived`, `compileTime`, `eliminator`, `extern`,
`enumDecoder`, `class2`, `unreached`); and each module's initializer (`initializer`).  This script
reads the linked ELF's own symbol table with `llvm-nm` (the real tool, never a
parse of the image by hand), maps every defined symbol back through that file,
and fails on any constant whose outside-graph declaration survives the
`--gc-sections` link.  Until WS-KI KI1 the module initializers kept every
constant of every module, and the survivors were a shrink-only pin
(`scripts/kernel_image_survivors.json`, 980 constants per board at its
retirement); since the image initializes only the constants its code reads,
there are none, and the pin is gone.

It also asks the image whether every symbol the Rust side needs resolves: the
linked image may leave no symbol undefined, weak references included
(`llvm-nm --undefined-only`, the linker's own record of every reference no
object defined), and it reports how many of the `extern "C"` symbols the HAL
declares and its assembly does not define (`check_kernel_entry_exports.py`'s
derivation) the image defines, refusing an image that defines none.

`--source FILE` also has the gate write the Lean source compiled into the
image there (`tests/CompiledReachGate.lean --source`), from the same run, for
`kernel_image_report.py` to publish with the image's size.

Exits 77 (NOT RUN) when `llvm-nm` is missing, so an absent tool is not a pass.
"""
from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
OUTSIDE = ("inline", "derived", "compileTime", "eliminator", "extern", "enumDecoder", "class2", "unreached")
SKIP_EXIT = 77
sys.path.insert(0, str(REPO / "scripts"))


def llvm_nm() -> str | None:
    """The toolchain-pinned `llvm-nm`, the one every image gate reads with."""
    from check_fp_simd_free_objects import Unreadable, rust_llvm_tool
    try:
        return rust_llvm_tool("llvm-nm")
    except Unreadable:
        return None


def defined_symbols(nm: str, elf: Path) -> set[str]:
    """Every symbol the image defines (`llvm-nm --defined-only`)."""
    out = subprocess.run([nm, "--defined-only", "--format=just-symbols", str(elf)],
                         check=True, capture_output=True, text=True).stdout
    return {line.strip() for line in out.splitlines() if line.strip()}


def read_map(path: Path) -> dict[str, tuple[str, str, str]]:
    """symbol -> (declaration, constant, class); a malformed row is refused."""
    out: dict[str, tuple[str, str, str]] = {}
    for n, line in enumerate(path.read_text().splitlines(), 1):
        if not line:
            continue
        cells = line.split("\t")
        if len(cells) != 4 or cells[3] not in OUTSIDE + ("reached", "initializer", "classTwoRoot"):
            raise SystemExit(f"{path}:{n}: not a symbol row: {line!r}")
        out[cells[0]] = (cells[1], cells[2], cells[3])
    if not out:
        raise SystemExit(f"{path}: no symbol rows (a failed derivation is not an empty one)")
    return out


def survivors(defined: set[str], smap: dict[str, tuple[str, str, str]]) -> dict[str, str]:
    """constant -> class, for each outside-graph declaration a defined symbol
    belongs to (one constant may have several; the first class seen is kept,
    sorted for determinism)."""
    out: dict[str, str] = {}
    for sym in sorted(defined):
        row = smap.get(sym)
        if row and row[2] in OUTSIDE:
            out.setdefault(row[1], row[2])
    return out


def refusals(found: dict[str, str], platform: str) -> list[str]:
    """One failure per surviving constant: the image may carry none."""
    return [f"{platform}: survives in the linked image outside the roots' call graph: {c} ({found[c]})"
            for c in sorted(found)]


def rust_needs(defined: set[str], undefined: set[str]) -> tuple[list[str], int, int]:
    """The failures, the HAL's `extern "C"` declarations no HAL assembly
    defines, and how many of them the image defines."""
    import check_kernel_entry_exports as kee
    asm, _ = kee.hal_asm_providers()
    need = kee.hal_extern_declarations() - asm
    errs = [f"the linked image leaves `{s}` undefined" for s in sorted(undefined)]
    if not need:
        errs.append("no HAL extern declaration derived (a failed derivation is not an empty one)")
    have = len(need & defined)
    if need and not have:
        errs.append("the linked image defines none of the symbols the HAL declares")
    return errs, len(need), have


def self_test() -> int:
    smap = {"a": ("A", "A", "unreached"), "_init_a": ("A", "A", "unreached"),
            "b": ("B", "Bc", "derived"), "c": ("C", "C", "reached"),
            "t": ("T._auto_1", "T._auto_1", "compileTime"),
            "f": ("F._boxed", "F", "extern")}
    cases = [
        (survivors({"a", "c"}, smap) == {"A": "unreached"}, "a reached symbol is no survivor"),
        (survivors({"b"}, smap) == {"Bc": "derived"}, "a survivor is keyed by its constant"),
        (refusals({"A": "unreached"}, "p") != [], "a survivor fails"),
        (refusals(survivors({"t"}, smap), "p") != [], "compile-time code in the image fails"),
        (refusals(survivors({"f"}, smap), "p") != [], "a foreign-function adapter in the image fails"),
        (refusals(survivors({"_init_a"}, smap), "p") != [], "a survivor kept by its initializer alone fails"),
        (refusals(survivors({"c"}, smap), "p") == [], "an image of reached symbols passes"),
        (rust_needs({"lean_kernel_main"}, {"lean_handle_fault"})[0] != [], "an undefined reference fails"),
        (rust_needs(set(), set())[0] != [], "an image defining no HAL-declared symbol fails"),
        (rust_needs({"lean_kernel_main"}, set())[0] == [], "a resolved image passes"),
    ]
    bad = [w for ok, w in cases if not ok]
    for w in bad:
        print(f"self-test FAIL: {w}")
    print(f"kernel-image survivors self-test: {len(cases)} cases, {len(cases) - len(bad)} correct.")
    return 1 if bad else 0


def main(argv: list[str]) -> int:
    if argv[:1] == ["--self-test"]:
        return self_test()
    source: list[str] = []
    if len(argv) == 5 and argv[3] == "--source":
        source, argv = ["--source", str(Path(argv[4]).resolve())], argv[:3]
    if len(argv) != 3 or argv[0] != "--platform":
        print("usage: check_kernel_image_survivors.py --platform rpi5|virt ELF [--source FILE]",
              file=sys.stderr)
        return 2
    platform, elf = argv[1], Path(argv[2])
    nm = llvm_nm()
    if nm is None:
        print("check_kernel_image_survivors: llvm-nm not found (NOT RUN)", file=sys.stderr)
        return SKIP_EXIT
    import check_compiled_reach
    with tempfile.TemporaryDirectory() as tmp:
        sym = Path(tmp) / "symbols.tsv"
        rc = check_compiled_reach.main(["--symbols", str(sym), *source])
        if rc != 0:
            print("check_kernel_image_survivors: the compiled-reach gate failed", file=sys.stderr)
            return 1
        smap = read_map(sym)
    defined = defined_symbols(nm, elf)
    found = survivors(defined, smap)
    errs = refusals(found, platform)
    from check_kernel_image import undefined_symbols
    missing, needed, have = rust_needs(defined, set(undefined_symbols(elf)))
    errs += missing
    lean_syms = sum(1 for s in defined if s in smap)
    print(f"{platform}: {len(defined)} symbols defined, {lean_syms} of them the Lean kernel's; "
          f"{len(found)} constants outside its roots' call graph survive; "
          f"{have} of the {needed} symbols the HAL declares are defined, and nothing is left undefined"
          if not missing else f"{platform}: {len(missing)} link failures")
    for e in errs:
        print(f"FAIL: {e}", file=sys.stderr)
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
