#!/usr/bin/env python3
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
"""Run the compiled-reach gate (`tests/CompiledReachGate.lean`, D69/D70) with
its class-(2) roots derived from `lakefile.toml`.

Class (2) is every `lean_exe` root module (`--exe`) and every module of every
`lean_lib` other than the kernel's own `SeLe4n` (`--lib`): the library's
`roots`, or its name, and each module its `globs` name, a `.+`/`.*` glob
expanded over the source tree the way Lake expands it.  The file is read with
`tomllib`, never parsed by hand; a lakefile with no `lean_exe` or no other
`lean_lib` is refused, because a derivation that found nothing decided
nothing.  Every root module is built first, so the gate reads current
`.olean`s.  Remaining arguments (`--print`, `--symbols FILE`) pass through.

**What the Rust side needs is never excluded.**  The gate's symbol map gives
each kernel-image IR declaration's C symbols and class, each image module's
initializer and the class-(2) libraries' own roots.  Every `extern "C"` the
HAL declares that its own assembly does not define
(`check_kernel_entry_exports.py`'s derivation, from the Rust and assembly
sources) is then required to be a symbol of a declaration the kernel image's
roots reach, or a class-(2) library's own root (an exerciser or probe image's
entry, linked from its own archive); anything else fails, so an export the HAL
names cannot leave the kernel image's roots unnoticed.  A module initializer
fails too: the image initializes only the constants its code reads (WS-KI
KI1), so a HAL call into one would bring every constant of every module back.  The functions the archive builder writes itself
(each library root's constant initializer and closed-term forcing function)
are no Lean declaration and are not asked about.  An `@[extern]` declaration the Rust or C side
implements is reached where a reached body calls it (the call graph keeps
every callee).
"""
import os
import subprocess
import sys
import tempfile

import tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PINS = "scripts/compiled_reach_pins.json"
KERNEL_LIB = "SeLe4n"


def expand_glob(glob):
    """A Lake module glob: `M` names M, `M.+` every proper submodule of M,
    `M.*` M and every submodule."""
    if glob.endswith((".+", ".*")):
        base = glob[:-2]
        out = [base] if glob.endswith(".*") else []
        top = os.path.join(ROOT, *base.split("."))
        for dirpath, _, files in os.walk(top):
            for f in sorted(files):
                if f.endswith(".lean"):
                    rel = os.path.relpath(os.path.join(dirpath, f[:-5]), ROOT)
                    out.append(".".join(rel.split(os.sep)))
        return sorted(out)
    return [glob]


def derive(lake):
    exes = [e.get("root", e["name"]) for e in lake.get("lean_exe", [])]
    libs = []
    for lib in lake.get("lean_lib", []):
        if lib["name"] == KERNEL_LIB:
            continue
        mods = list(lib.get("roots", [lib["name"]]))
        for g in lib.get("globs", []):
            mods += expand_glob(g)
        libs += mods
    if not exes:
        raise SystemExit("check_compiled_reach: lakefile.toml declares no lean_exe")
    if not libs:
        raise SystemExit("check_compiled_reach: lakefile.toml declares no lean_lib besides SeLe4n")
    if not any(lib["name"] == KERNEL_LIB for lib in lake.get("lean_lib", [])):
        raise SystemExit("check_compiled_reach: lakefile.toml declares no SeLe4n lean_lib")
    return list(dict.fromkeys(exes)), list(dict.fromkeys(libs))


def rust_needs_failures(symbols_file):
    """The HAL's `extern "C"` declarations its assembly does not define, each
    held to the gate's symbol map; the failures and the count checked."""
    sys.path.insert(0, os.path.join(ROOT, "scripts"))
    import check_kernel_entry_exports as kee
    asm, _ = kee.hal_asm_providers()
    # The archive builder writes the constant initializers and the closed-term
    # forcing functions itself: they are no Lean declaration, so no
    # kernel-image class can hold them.
    need = sorted(kee.hal_extern_declarations() - asm - kee.builder_written_symbols())
    if not need:
        return ["no HAL extern declaration derived (a failed derivation is not an empty one)"], 0
    cls = {}
    with open(symbols_file) as f:
        for line in f:
            cells = line.rstrip("\n").split("\t")
            if len(cells) == 4:
                cls.setdefault(cells[0], cells[3])
    ok = {"reached", "classTwoRoot"}
    out = []
    for s in need:
        k = cls.get(s)
        if k is None:
            out.append(f"the HAL declares `{s}`, which no kernel-image declaration or class-(2) root defines")
        elif k not in ok:
            out.append(f"the HAL declares `{s}`, a kernel-image declaration its roots do not reach ({k})")
    return out, len(need)


def main(argv):
    with open(os.path.join(ROOT, "lakefile.toml"), "rb") as f:
        exes, libs = derive(tomllib.load(f))
    build = ["lake", "build", "compiled_reach_gate"] + [m + ":olean" for m in exes + libs]
    subprocess.run(build, cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    with tempfile.TemporaryDirectory() as tmp:
        symbols = os.path.join(tmp, "symbols.tsv")
        if "--symbols" in argv:
            symbols = os.path.abspath(argv[argv.index("--symbols") + 1])
            argv = [a for i, a in enumerate(argv) if a != "--symbols" and (i == 0 or argv[i - 1] != "--symbols")]
        # What each test executable's code names before optimisation, read in
        # that executable's own environment (no one environment can import
        # them all: each declares `main`).  A failed read fails the gate.
        exe_named = os.path.join(tmp, "exe_named.txt")
        with open(exe_named, "w") as out:
            for m in exes:
                r = subprocess.run(["lake", "env", ".lake/build/bin/compiled_reach_gate", "--exe-named", m],
                                   cwd=ROOT, check=False, capture_output=True, text=True)
                if r.returncode != 0 or not r.stdout.strip():
                    print(f"FAIL: {m}: test-executable names not read ({r.stderr.strip()})", file=sys.stderr)
                    return 1
                out.write(r.stdout)
        # What each primitives-header function emits, read from the header by
        # the TLBI gate's reader, for the compiled-code routing rule.
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        from check_tlbi_broadcast_discipline import header_function_kinds
        kinds, kind_problems = header_function_kinds(ROOT)
        for p in kind_problems:
            print(f"FAIL: {p}", file=sys.stderr)
        if kind_problems:
            return 1
        header_kinds = os.path.join(tmp, "header_kinds.txt")
        with open(header_kinds, "w") as out:
            out.writelines(f"{fn} {k}\n" for fn, k in sorted(kinds.items()))
        gate = ["lake", "env", ".lake/build/bin/compiled_reach_gate",
                "--exe", *exes, "--lib", *libs, "--pins", PINS, *argv, "--symbols", symbols,
                "--exe-named-file", exe_named, "--tlbi-header-kinds", header_kinds]
        rc = subprocess.run(gate, cwd=ROOT, check=False).returncode
        failures, needed = rust_needs_failures(symbols)
    for f in failures:
        print(f"FAIL: {f}", file=sys.stderr)
    if not failures:
        print(f"compiled-reach gate: the {needed} symbols the HAL needs from the Lean kernel are its roots, reached from them, or class-(2) roots")
    return 1 if failures else rc


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
