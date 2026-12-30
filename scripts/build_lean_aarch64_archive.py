#!/usr/bin/env python3
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
"""Build `libsele4n.a`: the kernel's Lean object code for the bare-metal target.

WS-BP BP1.  The archive holds the C Lean emits for exactly the modules the
production root `SeLe4n` imports -- its own package modules and the `Init` /
`Std` modules they reach -- compiled freestanding for
`aarch64-unknown-none` with the soft-float ABI the HAL is built with.  It is
what `rust/sele4n-hal/src/boot.rs` asserts is linked; BP2 supplies the
runtime and the libc surface it leaves unresolved, and BP5 links the image.

Every set the build depends on is derived, and each derivation is checked
against an independent answer before anything is compiled:

  * **The closure is the elaborator's.**  A probe imports `SeLe4n` and prints
    `Environment.header.moduleNames`.  Its package half must equal Lake's own
    `SeLe4n:modules` query, it may contain nothing outside `SeLe4n` / `Init` /
    `Std` (the elaborator, `Lean.*`, must not reach the image), and it must be
    disjoint from `scripts/staged_module_allowlist.txt` and `SeLe4n.Testing.*`.
  * **Package C is Lake's `c` facet**, built for exactly those modules, and
    **stdlib C is regenerated** from the toolchain's own sources by the
    toolchain's own `lean -c` -- the toolchain ships `libInit.a` / `libStd.a`
    for the host but no C.  Each generated file's `// Module:` header must name
    the module it was generated for.
  * **The allocator is a relation, not a flag.**  `lean.h`'s inline allocation
    paths are selected by the toolchain's `<lean/config.h>`, which must select
    `LEAN_MIMALLOC` and nothing this build has not classified.  `lean.h` then
    includes `<lean/mimalloc.h>`, and the kernel's copy
    (`rust/sele4n-hal/lean_include/lean/mimalloc.h`, the only file in that
    directory) stands in for mimalloc's: its `MI_SMALL_SIZE_MAX` must equal
    `lean.h`'s `LEAN_MAX_SMALL_OBJECT_SIZE`, so every small object goes to
    `lean_alloc_small_object_core`.  The archive must then reference
    `lean_alloc_small_object_core` and `mi_free` and no other `mi_*` symbol --
    which is what shows the stand-in was the header actually read.
  * **The compile is the toolchain's clang** (the compiler `leanc` uses),
    `-ffreestanding -nostdlibinc`, `-mgeneral-regs-only -mabi=aapcs-soft`
    (Rust's `aarch64-unknown-none-softfloat`: `+v8a,+strict-align,-neon`,
    static relocation), `-Werror`.  `-mabi=aapcs-soft` is not decoration:
    without it clang 19 refuses a `double` parameter under
    `-mgeneral-regs-only`, and with it a `double` travels in general registers
    exactly as a soft-float Rust caller passes it.
  * **The archive is checked, not trusted.**  Every object defines exactly one
    module initializer; the initializers defined are exactly one per closure
    module and every initializer referenced is defined; no symbol is defined
    twice; each regenerated stdlib module defines exactly the global symbols
    the toolchain's own object for that module defines; and
    `scripts/check_fp_simd_free_objects.py` finds no FP/SIMD register operand.

Output (under `.lake/build/aarch64-unknown-none-softfloat/`):

  libsele4n.a              the archive, members sorted, deterministic headers
  libsele4n.unresolved     the symbols it references and does not define --
                           BP2.2's input, derived here rather than guessed
  libsele4n.roots.ld       `EXTERN(...)`: the library initializer and every
                           production `@[export]`, the roots of the reachable
                           link below and of the kernel image's link (BP5.2),
                           which reads this same file
  stdlib-c/<githash>/      the regenerated stdlib C, cached per toolchain
  obj/                     the objects, each keyed on its C's content and
                           all on the toolchain, flags and shim headers
  libsele4n.provenance     what this archive was built from: the git tree
                           of the whole working tree (`tree_digest`, no
                           list of inputs), and the SHA-256 of the archive
                           and roots script themselves.  Written
                           only when every check passed; `--check-fresh`
                           recomputes both and refuses on any
                           difference, so an image linked from it is the tree
                           it claims to be

    build_lean_aarch64_archive.py [--jobs N]
    build_lean_aarch64_archive.py --self-test
    build_lean_aarch64_archive.py --check-fresh
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import inspect
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parent
REPO = SCRIPTS.parent
sys.path.insert(0, str(SCRIPTS))

import check_fp_simd_free_objects as fp_gate  # noqa: E402
import check_kernel_entry_exports as entry_gate  # noqa: E402

ROOT_MODULE = "SeLe4n"
# WS-ZA ZA5.13: the allocation exerciser's library root, outside `ROOT_MODULE`'s
# closure, and the Lake library that names it.  Its modules beyond the kernel's
# closure are a second archive with their own roots, which only the exerciser
# image links, so the shipped images carry none of it.
EXERCISER_ROOT_MODULE = "SeLe4n.Platform.Exerciser"
EXERCISER_LIBRARY = "SeLe4nExerciser"
PACKAGE_PREFIX = "SeLe4n"
STDLIB_PREFIXES = ("Init", "Std")
TESTING_PREFIX = "SeLe4n.Testing"
OUT_DIR = REPO / ".lake/build/aarch64-unknown-none-softfloat"
ARCHIVE = OUT_DIR / "libsele4n.a"
UNRESOLVED_REPORT = OUT_DIR / "libsele4n.unresolved"
# WS-BP BP5.2: the link's roots, as the linker script both links read.
ROOTS_SCRIPT = OUT_DIR / "libsele4n.roots.ld"
EXERCISER_ARCHIVE = OUT_DIR / "libsele4n_exerciser.a"
EXERCISER_ROOTS_SCRIPT = OUT_DIR / "libsele4n_exerciser.roots.ld"
PROVENANCE = OUT_DIR / "libsele4n.provenance"
HAL_BUILD_SCRIPT = REPO / "rust/sele4n-hal/build.rs"
SHIM_INCLUDE = REPO / "rust/sele4n-hal/lean_include"
PRIMITIVES_HEADER = REPO / "SeLe4n/Kernel/Architecture/aarch64_primitives.h"
STAGED_ALLOWLIST = SCRIPTS / "staged_module_allowlist.txt"
INITIALIZER = re.compile(r"^initialize_\w+$")

# The toolchain's `config.h` macros this build has classified.  A macro the
# toolchain adds and this table does not name stops the build: an
# unclassified configuration switch is one the shim silently drops.
CONFIG_KNOWN = frozenset({"LEAN_MIMALLOC", "LEAN_IS_STAGE0"})
# The allocator configuration the kernel's `lean/mimalloc.h` serves.
CONFIG_ALLOCATOR = "LEAN_MIMALLOC"
# The one file the kernel puts ahead of the toolchain's include path.
SHIM_FILES = frozenset({"lean/mimalloc.h"})
# The macros the kernel's `lean/mimalloc.h` defines, and the `lean.h` macro
# each must equal.
SHIM_MACROS = {"MI_SMALL_SIZE_MAX": "LEAN_MAX_SMALL_OBJECT_SIZE"}
ALLOCATOR_ENTRY = "lean_alloc_small_object_core"
# What `lean.h` calls under `LEAN_MIMALLOC` once every small object is below
# `MI_SMALL_SIZE_MAX`.  The toolchain's host runtime defines both over
# mimalloc; in the image the HAL's heap defines them, so whichever of these
# the archive calls is the heap's to provide.
ALLOCATOR_API = frozenset({"lean_alloc_small_object_core", "mi_free"})
RUST_TARGET = "aarch64-unknown-none-softfloat"

# Who provides each unresolved symbol, in the order a symbol is attributed.
# Every class is DERIVED from the provider's own object code or declarations,
# and a symbol no class accounts for stops the build.
PROVIDERS = (
    ("allocator", "the small-object calls lean.h makes under LEAN_MIMALLOC -- the HAL's lean_heap defines them (BP2.1)"),
    ("hal", "declared @[extern] by a production kernel module -- the HAL's object code defines it"),
    ("runtime", "defined by the kernel's own Lean runtime -- the sele4n-lean-runtime crate the HAL links (BP2.2, VZ1.1)"),
    ("compiler-builtins", f"defined by Rust's compiler_builtins for {RUST_TARGET} (linked at BP5)"),
    ("unreachable", "an upstream runtime function, stdlib @[extern] or library call lean.h's inline code "
                    "lowers to, which the kernel's runtime does not define; "
                    "the reachable link proves no initializer or kernel entry names it"),
)
# The one upstream runtime entry the kernel's runtime defines that upstream's
# runtime does not: libm's `pow` / `powf`, which `Float.pow` is.  The kernel's
# definitions are fail-closed and strong, and override compiler_builtins' weak
# ones by the linker's own rule.
LIBM_OVERRIDES = frozenset({"pow", "powf"})
MIMALLOC_SYMBOL = re.compile(r"^_?mi_")

# Closed terms built on first use (Lean 4.37).  The generator gives each one a
# file-static cell, a file-static once token and an `_init_` function, and
# reads it through `lean_<kind>_once(&cell, &token, _init_cell)`.  The kernel
# runtime's `lean_*_once_cold` builds a cell only while the boot forces them;
# after that it halts.  So the builder compiles every module with one force
# function per cell appended (`lean_force_once__<cell>`), finds the cells whose
# initializer the gc link from the kernel's roots keeps -- the cells some
# reachable code reads (`live_cells`) -- and the root module's object adds one
# function forcing exactly those, which the boot calls after the library
# initializer and before any kernel entry.  A cell no reachable code reads is
# never built: forcing every declared cell would run standard-library code the
# kernel never calls (a `Task`, a process API) at boot, and make the runtime
# provide it.
ONCE_TOKEN = re.compile(r"^static lean_once_cell_t (\w+)_once = LEAN_ONCE_CELL_INITIALIZER;$", re.MULTILINE)
ONCE_KINDS = {"lean_object*": "obj", "uint8_t": "uint8", "uint16_t": "uint16", "uint32_t": "uint32",
              "uint64_t": "uint64", "size_t": "usize", "float": "float32", "double": "float"}
ONCE_CALL = re.compile(r"\blean_(\w+)_once\((.*?)\)")
MODULE_INITIALIZER = re.compile(r"^LEAN_EXPORT lean_object\* (initialize_\w+)\(uint8_t builtin\) \{$",
                                re.MULTILINE)
# The functions the root modules' objects define, which force every live cell
# of their archive.  The HAL calls them (`lean_entry.rs`).
FORCE_ALL = {"SeLe4n": "lean_force_once_cells",
             "SeLe4n.Platform.Exerciser": "lean_force_once_cells_exerciser"}
FORCE_CELL_PREFIX = "lean_force_once__"

# WS-KI KI1: the boot initializes only the constants kernel code reads.
# Lean's module initializers assign every top-level constant of every module
# -- autoParam syntax, instances, values the compiler already inlined -- and
# reference each one, so a link rooted at an initializer keeps all of them.
# The image calls no module initializer.  The builder reads each generated
# initializer into its imports and its per-constant groups (`module_init_plan`;
# three shapes, anything else refused), appends one function per constant that
# runs its group verbatim (`lean_init_const__<global>`), finds the constants
# some reachable code reads (`settle_initialization`: a global whose section the
# `--gc-sections` link from the kernel's roots keeps), and the root module's
# object adds one function per image running exactly those, in the order Lean's
# initializers would (`init_order`).  The HAL calls it in place of the root's
# initializer (`lean_entry.rs`).
INIT_ALL = {"SeLe4n": "lean_initialize_live_constants",
            "SeLe4n.Platform.Exerciser": "lean_initialize_live_constants_exerciser"}
INIT_CONST_PREFIX = "lean_init_const__"
PHASE_INITIALIZER = re.compile(r"^LEAN_EXPORT lean_object\* ((?:runtime_|meta_)?initialize_\w+)"
                               r"\(uint8_t builtin\) \{\n(.*?)\n\}$", re.MULTILINE | re.DOTALL)
INIT_SKELETON = frozenset({
    "lean_object * res;",
    "return lean_io_result_mk_ok(lean_box(0));",
    "lean_initialize_runtime_module();",
})
INIT_GUARD = re.compile(r"^if \(_G_(?:runtime_|meta_)?initialized\) return lean_io_result_mk_ok\(lean_box\(0\)\);$")
INIT_GUARD_SET = re.compile(r"^_G_(?:runtime_|meta_)?initialized = true;$")
INIT_CALL = re.compile(r"^res = ((?:runtime_|meta_)?initialize_\w+)\(builtin\);$")
INIT_TAIL_CALL = re.compile(r"^return (initialize_\w+)\(builtin\);$")
INIT_CONST = re.compile(r"^(\w+) = _init_\1\(\);$")
INIT_IO_CALL = re.compile(r"^res = (\w+)\(\);$")
INIT_IO_ERROR = "if (lean_io_result_is_error(res)) return res;"
GC_REMOVED = re.compile(r"^removing unused section .*\((?P<member>[^()]+)\.o\):\((?P<section>[^()]+)\)$",
                        re.MULTILINE)

# Diagnostics Lean's C generator produces by construction, each with the only
# shape an instance may have.  Every other diagnostic fails the compile
# (`-Werror`), and an instance of one of these that does not match its shape
# fails the census, so "understood" is checked per instance, not asserted.
#
#   unused-but-set-variable -- an IR temporary `x_N` whose value is discarded.
#     Dropping it skips no reference-count decrement only if it holds no heap
#     object, and `check_dropped_values` proves that per instance from clang's
#     AST and Lean's IR (`classify_dropped`).  The generator's own file header
#     disables this diagnostic for GCC; its clang branch predates clang's
#     implementation of it.
#   unused-variable -- `res` in the initializer of a module with no imports
#     (`Init.Prelude`): declared for the per-import checks there are none of,
#     and never assigned, which the same check proves.
GENERATOR_DIAGNOSTICS = {
    "unused-but-set-variable": re.compile(r"^variable 'v_\w+_\d+_' set but not used$"),
    "unused-variable": re.compile(r"^unused variable 'res'$"),
}
# Lean 4.37: a closed term the generator can lay out statically is a `static
# const` object plus a pointer alias to it; an alias the module's code never
# reads is an unused variable.  It holds the address of a static persistent
# object, so nothing is dropped.  An `unused-variable` warning is this shape
# only when the source line it names is exactly the alias declaration of the
# variable it names (`static_alias_instance`), and it is counted on its own.
STATIC_ALIAS = "static-alias"
STATIC_ALIAS_LINE = re.compile(r"^static const lean_object\* (\w+) = \(const lean_object\*\)&\1_value;$")
DIAGNOSTIC_COUNTS = (*GENERATOR_DIAGNOSTICS, STATIC_ALIAS)
CLANG_SUMMARY = re.compile(r"^\d+ warnings? generated\.$")
DIAGNOSED_NAME = re.compile(r"'(?P<name>[^']+)'")

# What a dropped value may be, by `classify_dropped`.  The C types are clang's
# own spelling (`desugaredQualType`, else `qualType`); the IR types are
# `IRType`'s `toString`.  A value of an `UNBOXED_IR` type is a scalar or a
# tagged pointer (`lean_box`), which owes no reference count: `tagged` is a
# boxed scalar, `void` and `◾` the erased unit and irrelevant value
# (`lean_box(0)`).  `obj` and `tobj` are refused: such a value may be a heap
# object, and dropping it leaks a reference.
SCALAR_C_TYPES = frozenset({
    "_Bool", "char", "signed char", "unsigned char", "short", "unsigned short",
    "int", "unsigned int", "long", "unsigned long", "long long",
    "unsigned long long", "float", "double",
})
OBJECT_C_TYPES = frozenset({"lean_object *", "struct lean_object *"})
UNBOXED_IR = frozenset({"u8", "u16", "u32", "u64", "usize", "float", "float32",
                        "tagged", "void", "◾"})
DROPPED_CLASSES = ("scalar", "boxed", "unboxed-call", "unboxed-apply", "borrowed", "unset")
# lean.h functions that return a reference they did not increment.  lean.h's
# own result type is no evidence (`lean_array_fget_borrowed` is declared
# `lean_obj_res`), so each is admitted only while the toolchain's lean.h
# defines it inline with a body that calls nothing but another candidate or a
# field accessor (`borrowed_results`).  `lean_array_get_borrowed` is not one:
# its out-of-bounds path returns the owned result of a panic.
BORROWED_RESULT_CANDIDATES = ("lean_array_fget_borrowed", "lean_array_get_core", "lean_ctor_get")
BORROWED_BODY_CALLS = frozenset({"assert", "lean_unbox", "lean_array_size", "lean_to_array",
                                 "lean_ctor_num_objs", "lean_ctor_obj_cptr", "lean_is_ctor", "lean_to_ctor"})
DIAGNOSTIC = re.compile(r"^(?P<loc>\S+?:\d+:\d+): (?P<sev>warning|error): (?P<msg>.*?) \[(?P<flags>-W[^\]]*)\]$")


# The probe the closure is read from, as a named template with one sentinel
# (the tree's canonical probe spelling: probe text reaches Lean through a
# template and `.replace` over literals).  `loadExts := false`: the question is
# which modules are imported, not what their extensions contain.
CLOSURE_PROBE_TEMPLATE = """import Lean
open Lean

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `@ROOT@ }] {} (loadExts := false)
  for m in env.header.moduleNames do
    IO.println m
  return 0
"""


class Refused(Exception):
    """A condition the build refuses to continue past."""


def run(argv: list[str], **kw) -> subprocess.CompletedProcess:
    result = subprocess.run(argv, capture_output=True, text=True, **kw)
    if result.returncode != 0:
        raise Refused(f"`{' '.join(argv[:4])} …` exited {result.returncode}:\n"
                      f"{(result.stderr or result.stdout).strip()[-2000:]}")
    return result


# ---------------------------------------------------------------------------
# Toolchain
# ---------------------------------------------------------------------------

def toolchain() -> dict[str, str]:
    """The pinned Lean toolchain: prefix, version, githash, clang, llvm-ar."""
    pinned = (REPO / "lean-toolchain").read_text().strip()
    wanted = re.search(r"v(\d+\.\d+\.\d+\S*)$", pinned)
    if not wanted:
        raise Refused(f"lean-toolchain names no version: {pinned!r}")
    version = run(["lean", "--version"], cwd=REPO).stdout
    if f"version {wanted.group(1)}," not in version:
        raise Refused(f"`lean` is not the pinned {pinned}: {version.strip()}")
    prefix = Path(run(["lean", "--print-prefix"], cwd=REPO).stdout.strip())
    githash = run(["lean", "--githash"], cwd=REPO).stdout.strip()
    tools = {"clang": prefix / "bin/clang", "llvm-ar": prefix / "bin/llvm-ar"}
    for name, path in tools.items():
        if not path.is_file():
            raise Refused(f"the toolchain ships no {name} at {path}")
    return {"prefix": str(prefix), "githash": githash, "version": wanted.group(1),
            "clang": str(tools["clang"]), "llvm-ar": str(tools["llvm-ar"])}


def compile_flags(tc: dict[str, str]) -> list[str]:
    prefix = Path(tc["prefix"])
    return [
        "--target=aarch64-unknown-none-elf", "-march=armv8-a",
        "-mgeneral-regs-only", "-mabi=aapcs-soft", "-mstrict-align",
        "-mno-outline-atomics", "-fno-pic",
        "-ffreestanding", "-nostdlibinc",
        "-isystem", str(prefix / "include/clang"),
        "-I", str(SHIM_INCLUDE),
        "-isystem", str(prefix / "include"),
        # The bodies of the kernel's AArch64 primitives, which the generated C
        # names in `@[extern c inline]` expressions; `lakefile.toml` forces
        # the same header into host builds.
        "-include", str(PRIMITIVES_HEADER),
        "-O3", "-DNDEBUG", "-fwrapv", "-fvisibility=hidden",
        "-ffunction-sections", "-fdata-sections",
        # Each global in a section of its own (WS-KI KI1).  AArch64's global
        # merge otherwise packs a file's globals into one `.L_MergedGlobals`
        # section, which one read keeps whole: the gc link could then neither
        # drop an unread constant's global nor tell `settle_initialization`
        # which constants code reads.
        "-mno-global-merge",
        "-Wall", "-Wextra", "-Werror",
        # One line per diagnostic, so the census reads every line of stderr
        # rather than guessing which lines are source excerpts.
        "-fno-caret-diagnostics",
        # The two shapes the generator emits by construction are warnings, not
        # errors, and `GENERATOR_DIAGNOSTICS` then classifies every instance:
        # anything else is still an error, and an instance of these two that is
        # not the generator's shape is refused by the census.
        *(f"-Wno-error={d}" for d in GENERATOR_DIAGNOSTICS),
    ]


# ---------------------------------------------------------------------------
# The closure
# ---------------------------------------------------------------------------

def elaborator_closure(root: str = ROOT_MODULE) -> list[str]:
    closure_probe = CLOSURE_PROBE_TEMPLATE.replace("@ROOT@", root)
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "closure_probe.lean"
        probe.write_text(closure_probe)
        out = run(["lake", "env", "lean", "--run", str(probe)], cwd=REPO).stdout
    return [line.strip() for line in out.splitlines() if line.strip()]


def lake_modules(library: str = ROOT_MODULE) -> list[str]:
    out = run(["lake", "query", f"{library}:modules"], cwd=REPO).stdout
    return [line.strip() for line in out.splitlines() if line.strip()]


def staged_modules() -> set[str]:
    staged = set()
    for line in STAGED_ALLOWLIST.read_text().splitlines():
        entry = line.split("#", 1)[0].strip()
        if entry:
            staged.add(entry)
    if not staged:
        raise Refused(f"{STAGED_ALLOWLIST} lists no module: a partition over nothing decides nothing")
    return staged


def module_family(module: str, prefixes: tuple[str, ...]) -> str | None:
    for prefix in prefixes:
        if module == prefix or module.startswith(prefix + "."):
            return prefix
    return None


def classify_closure(closure: list[str], lake: list[str],
                     staged: set[str]) -> tuple[list[str], list[str]]:
    """(package modules, stdlib modules), or `Refused` naming every violation."""
    problems: list[str] = []
    if len(set(closure)) != len(closure):
        problems.append("the elaborator reported a module twice")
    if ROOT_MODULE not in closure:
        problems.append(f"the closure does not contain its root {ROOT_MODULE}")
    package, stdlib, foreign = [], [], []
    for module in closure:
        family = module_family(module, (PACKAGE_PREFIX,) + STDLIB_PREFIXES)
        if family == PACKAGE_PREFIX:
            package.append(module)
        elif family is not None:
            stdlib.append(module)
        else:
            foreign.append(module)
    if foreign:
        problems.append("modules outside SeLe4n/Init/Std reach the image: "
                        + ", ".join(sorted(foreign)[:12]))
    if set(package) != set(lake):
        only_elab = sorted(set(package) - set(lake))
        only_lake = sorted(set(lake) - set(package))
        problems.append(f"the elaborator and Lake disagree about the package closure: "
                        f"elaborator-only {only_elab[:8]}, Lake-only {only_lake[:8]}")
    leaked = sorted(set(package) & staged)
    if leaked:
        problems.append(f"staged modules reach the image: {leaked[:8]}")
    testing = sorted(m for m in package if module_family(m, (TESTING_PREFIX,)))
    if testing:
        problems.append(f"testing modules reach the image: {testing[:8]}")
    if problems:
        raise Refused("; ".join(problems))
    return sorted(package), sorted(stdlib)


# ---------------------------------------------------------------------------
# C sources
# ---------------------------------------------------------------------------

MODULE_HEADER = re.compile(r"^// Module: (\S+)$", re.MULTILINE)


def header_module(text: str) -> str | None:
    match = MODULE_HEADER.search(text[:4096])
    return match.group(1) if match else None


def package_c(module: str) -> Path:
    return REPO / ".lake/build/ir" / (module.replace(".", "/") + ".c")


def stdlib_c(module: str, tc: dict[str, str]) -> Path:
    return OUT_DIR / "stdlib-c" / tc["githash"] / f"{module}.c"


def build_package_c(package: list[str]) -> None:
    """Lake's own `c` facet, for exactly the closure's package modules."""
    run(["lake", "build", *[f"+{m}:c" for m in package]], cwd=REPO)


def generate_one_stdlib_c(module: str, tc: dict[str, str]) -> None:
    target = stdlib_c(module, tc)
    if target.is_file():
        return
    source = Path(tc["prefix"]) / "src/lean" / (module.replace(".", "/") + ".lean")
    if not source.is_file():
        raise Refused(f"the toolchain ships no source for {module} at {source}")
    target.parent.mkdir(parents=True, exist_ok=True)
    partial = target.with_suffix(".c.partial")
    run([str(Path(tc["prefix"]) / "bin/lean"), "-R", str(Path(tc["prefix"]) / "src/lean"),
         "-c", str(partial), str(source)], cwd=REPO)
    partial.replace(target)


def parallel(fn, items, jobs: int) -> None:
    errors: list[str] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = {pool.submit(fn, item): item for item in items}
        for future in concurrent.futures.as_completed(futures):
            try:
                future.result()
            except Refused as exc:
                errors.append(f"{futures[future]}: {exc}")
    if errors:
        raise Refused(f"{len(errors)} failure(s):\n" + "\n".join(sorted(errors)[:20]))


# ---------------------------------------------------------------------------
# The allocator configuration
# ---------------------------------------------------------------------------

def config_items(text: str) -> tuple[dict[str, str], list[str]]:
    """(`#define` NAME -> value, `#include` targets) of a config header."""
    code = re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)
    code = re.sub(r"//[^\n]*", "", code)
    defines: dict[str, str] = {}
    includes: list[str] = []
    for line in code.splitlines():
        line = line.strip()
        define = re.match(r"#\s*define\s+(\w+)(?:\s+(.*))?$", line)
        include = re.match(r"#\s*include\s+[<\"]([^>\"]+)[>\"]$", line)
        if define:
            if define.group(1) in defines:
                raise Refused(f"{define.group(1)} is defined twice")
            defines[define.group(1)] = (define.group(2) or "").strip()
        elif include:
            includes.append(include.group(1))
        elif line and not re.match(r"#\s*pragma\s+once$", line):
            raise Refused(f"unrecognised configuration line: {line!r}")
    return defines, includes


def check_config(toolchain_text: str) -> None:
    """The toolchain's `config.h` selects the allocator the kernel's stand-in serves."""
    tc_defs, _ = config_items(toolchain_text)
    unclassified = sorted(set(tc_defs) - CONFIG_KNOWN)
    if unclassified:
        raise Refused(f"the toolchain's config.h defines unclassified macros {unclassified}")
    missing = sorted(CONFIG_KNOWN - set(tc_defs))
    if missing:
        raise Refused(f"the toolchain's config.h no longer defines {missing}: reclassify")
    if tc_defs[CONFIG_ALLOCATOR] != "":
        raise Refused(f"the toolchain's config.h defines {CONFIG_ALLOCATOR} as "
                      f"{tc_defs[CONFIG_ALLOCATOR]!r}, not empty")


def check_shim(shim_files: set[str], lean_h_text: str, shim_text: str) -> None:
    """The kernel's include directory holds only the `mimalloc.h` stand-in, and
    its macros equal the `lean.h` macros they must."""
    if shim_files != SHIM_FILES:
        raise Refused(f"the kernel's include directory holds {sorted(shim_files)}, "
                      f"expected {sorted(SHIM_FILES)}")
    code = re.sub(r"/\*.*?\*/", "", shim_text, flags=re.DOTALL)
    code = re.sub(r"//[^\n]*", "", code)
    defines = dict(re.findall(r"^\s*#\s*define\s+(\w+)[ \t]+(\S+)[ \t]*$", code, flags=re.MULTILINE))
    if set(defines) != set(SHIM_MACROS):
        raise Refused(f"the kernel's mimalloc.h defines {sorted(defines)}, expected {sorted(SHIM_MACROS)}")
    for macro, partner in SHIM_MACROS.items():
        found = re.findall(rf"^\s*#\s*define\s+{partner}[ \t]+(\S+)[ \t]*$", lean_h_text, flags=re.MULTILINE)
        if len(found) != 1:
            raise Refused(f"lean.h defines {partner} {len(found)} times")
        if defines[macro] != found[0]:
            raise Refused(f"the kernel's {macro} is {defines[macro]}, lean.h's {partner} {found[0]}")


# ---------------------------------------------------------------------------
# Compilation and archiving
# ---------------------------------------------------------------------------

def once_cells(text: str) -> list[tuple[str, str]]:
    """(kind, cell) for every once cell a generated C file declares, in order.

    Refuses a token without its cell or `_init_` function, a cell of a type
    with no `lean_*_once`, a token declared any other way, and a once call
    whose arguments are not one declared cell's `(&cell, &token, _init_cell)`:
    a site the builder cannot read is a cell the boot would not force."""
    cells: list[tuple[str, str]] = []
    for name in ONCE_TOKEN.findall(text):
        decl = re.findall(rf"^static (.+?) ?{name};$", text, flags=re.MULTILINE)
        if len(decl) != 1:
            raise Refused(f"once cell {name} is declared {len(decl)} times")
        ctype = decl[0].replace(" *", "*").strip()
        if ctype not in ONCE_KINDS:
            raise Refused(f"once cell {name} has type {ctype!r}, which no lean_*_once reads")
        if not re.search(rf"^static {re.escape(decl[0])} ?_init_{name}\(void\)\{{$", text, flags=re.MULTILINE):
            raise Refused(f"once cell {name} has no _init_{name}")
        cells.append((ONCE_KINDS[ctype], name))
    if text.count("lean_once_cell_t") != len(cells):
        raise Refused(f"{text.count('lean_once_cell_t')} lean_once_cell_t mentions for "
                      f"{len(cells)} once cells the builder can read")
    known = dict((name, kind) for kind, name in cells)
    for kind, args in ONCE_CALL.findall(text):
        if kind.endswith("_cold"):
            raise Refused(f"generated code calls lean_{kind} directly")
        parts = [a.strip() for a in args.split(",")]
        name = parts[0][1:] if parts and parts[0].startswith("&") else None
        if (len(parts) != 3 or name not in known or known[name] != kind
                or parts[1] != f"&{name}_once" or parts[2] != f"_init_{name}"):
            raise Refused(f"once site lean_{kind}_once({args}) names no declared cell")
    return cells


def module_initializer(text: str) -> str:
    found = MODULE_INITIALIZER.findall(text)
    if len(found) != 1:
        raise Refused(f"{len(found)} module initializer definitions")
    return found[0]


class ConstInit(tuple):
    """One constant's initialization, as the generator wrote it: the global it
    assigns, its statement lines verbatim, and whether it is an `[init]`
    action, which returns an `IO` result."""
    __slots__ = ()

    def __new__(cls, global_: str, lines: tuple[str, ...], io: bool):
        return super().__new__(cls, (global_, tuple(lines), io))

    @property
    def global_(self) -> str:
        return self[0]

    @property
    def lines(self) -> tuple[str, ...]:
        return self[1]

    @property
    def io(self) -> bool:
        return self[2]


def init_body(name: str, lines: list[str], own: set[str]) -> tuple[list[str], list[ConstInit]]:
    """(initializers called, constant groups) of one generated initializer
    body, or `Refused` naming the first line of no known shape.  `own` is the
    module's own phase initializers, which are not imports."""
    calls: list[str] = []
    groups: list[ConstInit] = []
    i = 0
    while i < len(lines):
        line = lines[i]
        if line in INIT_SKELETON or INIT_GUARD.match(line) or INIT_GUARD_SET.match(line):
            i += 1
            continue
        tail = INIT_TAIL_CALL.match(line)
        if tail and tail.group(1) == name:
            i += 1
            continue
        call = INIT_CALL.match(line)
        if call:
            if lines[i + 1:i + 3] != [INIT_IO_ERROR, "lean_dec_ref(res);"]:
                raise Refused(f"{name}: the call {line!r} is not followed by its result check")
            if call.group(1) not in own:
                calls.append(call.group(1))
            i += 3
            continue
        const = INIT_CONST.match(line)
        if const:
            g = const.group(1)
            n = 2 if lines[i + 1:i + 2] == [f"lean_mark_persistent({g});"] else 1
            groups.append(ConstInit(g, tuple(lines[i:i + n]), False))
            i += n
            continue
        action = INIT_IO_CALL.match(line)
        if action:
            got = re.fullmatch(r"(\w+) = lean_io_result_get_value\(res\);", lines[i + 2]) if i + 2 < len(lines) else None
            if lines[i + 1:i + 2] != [INIT_IO_ERROR] or got is None:
                raise Refused(f"{name}: the action {line!r} is not the generator's `[init]` shape")
            g = got.group(1)
            n = 3 + (lines[i + 3:i + 4] == [f"lean_mark_persistent({g});"])
            if lines[i + n:i + n + 1] != ["lean_dec_ref(res);"]:
                raise Refused(f"{name}: the action assigning {g} does not release its result")
            groups.append(ConstInit(g, tuple(lines[i:i + n + 1]), True))
            i += n + 1
            continue
        raise Refused(f"{name}: an initializer line of no known shape: {line!r}")
    return calls, groups


def module_init_plan(text: str) -> tuple[list[str], list[ConstInit]]:
    """The initializers a module's initializer calls before its own work, in
    order, and its constant groups in the order it runs them: its own body,
    then (module system) its runtime phase and its compile-time phase, which
    the legacy initializer calls in that order.  An initializer function the
    builder cannot place, a phase calling across phases, or a global assigned
    twice is refused."""
    legacy = module_initializer(text)
    fns = dict(PHASE_INITIALIZER.findall(text))
    phases = [f"runtime_{legacy}", f"meta_{legacy}"]
    stray = sorted(set(fns) - {legacy, *phases})
    if legacy not in fns or stray:
        raise Refused(f"{legacy}: initializer functions the builder cannot place: {stray or [legacy]}")
    own = {p for p in phases if p in fns}
    imports, groups = init_body(legacy, fns[legacy].split("\n"), own)
    if any(c.startswith(("runtime_", "meta_")) for c in imports):
        raise Refused(f"{legacy}: calls another module's phase initializer")
    for phase in phases:
        if phase not in fns:
            continue
        calls, more = init_body(phase, fns[phase].split("\n"), set())
        # A phase calls its imports' phase initializers (a `meta import`'s
        # runtime phase from the compile-time one); each import's whole
        # initializer has run by then, from the legacy initializer's calls.
        bare = [c.split("_", 1)[1] if c.startswith(("runtime_", "meta_")) else None for c in calls]
        if any(b is None or b not in imports for b in bare):
            raise Refused(f"{phase}: calls an initializer the module's own initializer has not run")
        groups += more
    seen = [g.global_ for g in groups]
    if len(set(seen)) != len(seen):
        raise Refused(f"{legacy}: a global is initialized twice")
    return imports, groups


def init_const_name(global_: str) -> str:
    """The function that runs one constant's initialization."""
    return INIT_CONST_PREFIX + global_


def init_order(root: str, plans: dict[str, tuple[list[str], list[ConstInit]]],
               owner: dict[str, str]) -> list[tuple[str, ConstInit]]:
    """(module, group) for every constant `root`'s initializer would run, in
    the order it would run them: each import's first (depth first, in the
    order the generated initializer calls them, each module once), then the
    module's own.  `owner` maps an initializer to its module; an import no
    module of `plans` owns is refused."""
    out: list[tuple[str, ConstInit]] = []
    done: set[str] = set()

    def visit(module: str) -> None:
        stack = [(module, iter(plans[module][0]))]
        done.add(module)
        while stack:
            current, calls = stack[-1]
            nxt = next(calls, None)
            if nxt is None:
                stack.pop()
                out.extend((current, g) for g in plans[current][1])
                continue
            imported = owner.get(nxt)
            if imported is None or imported not in plans:
                raise Refused(f"{current} imports {nxt}, which no compiled module defines")
            if imported not in done:
                done.add(imported)
                stack.append((imported, iter(plans[imported][0])))

    visit(root)
    return out


def force_cell_name(cell: str) -> str:
    """The function that forces one once cell.  Cell names are the
    generator's mangled declaration names, so they are unique across the
    archive; the archive's duplicate-definition check holds that."""
    return FORCE_CELL_PREFIX + cell


def init_wrapper_lines(group: ConstInit) -> list[str]:
    """One constant's initialization function: its generator lines verbatim.
    An `[init]` action's returns its `IO` result, as the initializer did."""
    name = init_const_name(group.global_)
    if group.io:
        return ([f"LEAN_EXPORT lean_object* {name}(void) {{", "lean_object * res;", *group.lines,
                 "return lean_io_result_mk_ok(lean_box(0));", "}"])
    return [f"LEAN_EXPORT void {name}(void) {{", *group.lines, "}"]


def init_aggregate_lines(symbol: str, inits: list[tuple[str, bool]]) -> list[str]:
    """The image's initializer: each live constant's function in order, an
    `[init]` action's result checked and released as the generated
    initializer checks and releases it, the first error returned."""
    out = [f"{'lean_object*' if io else 'void'} {fn}(void);" for fn, io in inits]
    out.append(f"LEAN_EXPORT lean_object* {symbol}(void) {{")
    if any(io for _, io in inits):
        out.append("lean_object * res;")
    for fn, io in inits:
        out += [f"res = {fn}();", INIT_IO_ERROR, "lean_dec_ref(res);"] if io else [f"{fn}();"]
    return out + ["return lean_io_result_mk_ok(lean_box(0));", "}"]


def force_wrapper(source: Path, text: str, wrapper: Path,
                  aggregate: tuple[str, list[str]] | None = None,
                  init_aggregate: tuple[str, list[tuple[str, bool]]] | None = None) -> str:
    """The C compiled for a module: its generated file verbatim, under a `#line`
    that keeps every diagnostic at its place in that file, then one function
    per once cell that reads it, one function per constant its initializer
    assigns, then -- in a root module -- the function that calls the force
    functions of the live cells and the one that initializes the live
    constants."""
    body = text if text.endswith("\n") else text + "\n"
    tail = [f"LEAN_EXPORT void {force_cell_name(name)}(void) {{ "
            f"(void)lean_{kind}_once(&{name}, &{name}_once, _init_{name}); }}"
            for kind, name in once_cells(text)]
    for group in module_init_plan(text)[1]:
        tail += init_wrapper_lines(group)
    if aggregate is not None:
        symbol, forces = aggregate
        tail += [f"void {f}(void);" for f in forces]
        tail += [f"LEAN_EXPORT void {symbol}(void) {{"] + [f"    {f}();" for f in forces] + ["}"]
    if init_aggregate is not None:
        tail += init_aggregate_lines(*init_aggregate)
    head = f'#line 1 "{source}"\n'
    resume = f'#line {head.count(chr(10)) + body.count(chr(10)) + 2} "{wrapper}"\n'
    return head + body + resume + "\n".join(tail) + "\n"


def settle_initialization(cells: list[tuple[str, str]], order: list[tuple[str, ConstInit]],
                          links: list[tuple[list[str], Path]], root_module: str, root_source: Path,
                          tc: dict[str, str], flags: list[str], modules: list[str], archive: Path,
                          already: set[tuple[str, str]] = frozenset()) -> list[tuple[str, str]]:
    """Find the live constants and the live cells over `links` -- (reader
    roots, archive) pairs, the first root of the first naming the entry --
    then recompile `root_module` with the function initializing the live
    constants in `order` (`INIT_ALL`) and the function forcing the live cells
    not in `already` (`FORCE_ALL`), and rebuild `archive` with it.  Returns the
    live cells.

    A constant is live when some code the roots reach reads its global, and
    the code its own initialization runs is then reached too, so the roots
    grow by each live constant's function until the set stops growing: a
    constant read only by another constant's initialization is live exactly
    when that one is."""
    live: list[tuple[str, ConstInit]] = []
    with tempfile.TemporaryDirectory() as tmp:
        while True:
            scripts = []
            for i, (roots, _) in enumerate(links):
                extra = [init_const_name(g.global_) for _, g in live] if i == 0 else []
                script = Path(tmp) / f"roots{i}.ld"
                script.write_text(render_roots_script(roots + extra))
                scripts.append(script)
            report = gc_report(scripts, [a for _, a in links], links[0][0][0])
            now = live_constants_from_gc_report(order, {g.global_ for _, g in live}, report)
            if now == live:
                break
            live = now
    cells_live = live_from_gc_report(cells, report)
    forced = [force_cell_name(cell) for module, cell in cells_live if (module, cell) not in already]
    inits = [(init_const_name(g.global_), g.io) for _, g in live]
    compile_one((root_module, root_source), tc, flags,
                {root_module: ((FORCE_ALL[root_module], forced), (INIT_ALL[root_module], inits))})
    build_archive(modules, tc, archive)
    return cells_live


def cells_of(sources: list[tuple[str, Path]]) -> list[tuple[str, str]]:
    """(module, cell) for every once cell of every module in `sources`, in
    their order and each module's declaration order."""
    return [(module, name) for module, path in sources for _, name in once_cells(path.read_text())]


def gc_report(roots_scripts: list[Path], archives: list[Path], entry: str) -> str:
    """The `--print-gc-sections` report of the reachable link: every member
    of every archive loaded (`--whole-archive`), so the report names every
    section no root reaches, whether or not a root names its member."""
    lld = fp_gate.rust_llvm_tool("rust-lld")
    argv = [lld, "-flavor", "gnu", "--gc-sections", "--print-gc-sections", "-e", entry,
            "--unresolved-symbols=ignore-all", "-o", os.devnull, "--whole-archive",
            *[str(p) for pair in zip(roots_scripts, archives) for p in pair]]
    return run(argv).stdout


def live_constants_from_gc_report(order: list[tuple[str, ConstInit]], rooted: set[str],
                                  report: str) -> list[tuple[str, ConstInit]]:
    """The constants of `order` whose global the link kept, in `order`.

    Every constant whose function is not among the roots (`rooted`) must have
    that function reported removed -- which proves this reading of the report
    sees that member -- and a global not reported removed is live: a misread
    report can only initialize a constant more, never leave a read one unset."""
    removed = {(m.group("member"), m.group("section")) for m in GC_REMOVED.finditer(report)}
    unseen = [f"{module}: {g.global_}" for module, g in order
              if g.global_ not in rooted and (module, f".text.{init_const_name(g.global_)}") not in removed]
    if unseen:
        raise Refused(f"the gc link kept or never reported {len(unseen)} constant function(s), "
                      f"so its report cannot be read: {unseen[:4]}")
    return [(module, g) for module, g in order
            if (module, f".bss.{g.global_}") not in removed and (module, f".data.{g.global_}") not in removed]


def live_from_gc_report(cells: list[tuple[str, str]], report: str) -> list[tuple[str, str]]:
    """The cells some code the roots reach reads: those whose `_init_`
    function's section the `--gc-sections` link keeps.

    The link is the reachable link's, without any force function among its
    roots, so a cell is kept only through a reader.  Every cell's own force
    function must be reported removed -- which proves this reading of the
    linker's report sees that module's sections -- and a cell whose
    initializer is not reported removed is live: a misread report can only
    force a cell more, never leave a read cell unbuilt."""
    removed = {(m.group("member"), m.group("section")) for m in GC_REMOVED.finditer(report)}
    unseen = [f"{module}: {cell}" for module, cell in cells
              if (module, f".text.{force_cell_name(cell)}") not in removed]
    if unseen:
        raise Refused(f"the gc link kept or never reported {len(unseen)} cell force function(s), "
                      f"so its report cannot be read: {unseen[:4]}")
    return [(module, cell) for module, cell in cells if (module, f".text._init_{cell}") not in removed]


def object_path(module: str) -> Path:
    return OUT_DIR / "obj" / f"{module}.o"


def diagnostics_path(module: str) -> Path:
    return OUT_DIR / "obj" / f"{module}.diag"


_SOURCE_LINES: dict[str, list[str]] = {}


def static_alias_instance(match: re.Match) -> bool:
    """Whether a parsed diagnostic is an unused static-closed-term alias: an
    `unused-variable` warning whose location's source line declares exactly
    the alias of the variable the message names."""
    if match.group("sev") != "warning" or match.group("flags").split(",")[-1] != "-Wunused-variable":
        return False
    name = DIAGNOSED_NAME.search(match.group("msg"))
    path, row, _ = match.group("loc").rsplit(":", 2)
    if path not in _SOURCE_LINES:
        try:
            _SOURCE_LINES[path] = Path(path).read_text().splitlines()
        except OSError:
            return False
    lines = _SOURCE_LINES[path]
    k = int(row) - 1
    alias = STATIC_ALIAS_LINE.match(lines[k]) if 0 <= k < len(lines) else None
    return bool(name and alias and alias.group(1) == name.group("name"))


def classify_diagnostics(stderr: str) -> tuple[dict[str, int], list[str]]:
    """(count per generator diagnostic, lines that are anything else).

    Every non-empty line must be a classified diagnostic or clang's closing
    count; a line that is neither -- a `note:`, an unparsed diagnostic, a
    `fatal error:` -- is unexplained, which is the fail-closed reading."""
    counts = {name: 0 for name in DIAGNOSTIC_COUNTS}
    unexplained: list[str] = []
    for line in stderr.splitlines():
        if not line.strip() or CLANG_SUMMARY.match(line):
            continue
        match = DIAGNOSTIC.match(line)
        if not match:
            unexplained.append(line)
            continue
        if static_alias_instance(match):
            counts[STATIC_ALIAS] += 1
            continue
        flag = match.group("flags").split(",")[-1].removeprefix("-W")
        shape = GENERATOR_DIAGNOSTICS.get(flag)
        if match.group("sev") == "warning" and shape and shape.match(match.group("msg")):
            counts[flag] += 1
        else:
            unexplained.append(line)
    return counts, unexplained


def prepare_objects(stamp: str) -> None:
    """Objects built under other flags or another toolchain are discarded."""
    obj = OUT_DIR / "obj"
    stamp_file = OUT_DIR / "obj.stamp"
    if not stamp_file.is_file() or stamp_file.read_text() != stamp:
        shutil.rmtree(obj, ignore_errors=True)
    obj.mkdir(parents=True, exist_ok=True)
    stamp_file.write_text(stamp)


def compile_one(item: tuple[str, Path], tc: dict[str, str], flags: list[str],
                aggregates: dict[str, tuple[tuple[str, list[str]], tuple[str, list[tuple[str, bool]]]]]
                | None = None) -> None:
    module, source = item
    text = source.read_text()
    named = header_module(text)
    if named != module:
        raise Refused(f"{source} is the C of {named!r}, not of {module}")
    target, diag = object_path(module), diagnostics_path(module)
    wrapper_path = target.with_suffix(".force.c")
    force, init = (aggregates or {}).get(module, (None, None))
    wrapper = force_wrapper(source.resolve(), text, wrapper_path.resolve(), force, init)
    digest = hashlib.sha256(wrapper.encode())
    digest.update(b"\0")
    digest.update(text.encode())
    key = digest.hexdigest()
    key_file = target.with_suffix(".o.key")
    if (target.is_file() and diag.is_file() and key_file.is_file()
            and key_file.read_text() == key):
        return
    wrapper_path.write_text(wrapper)
    partial = target.with_suffix(".o.partial")
    result = run([tc["clang"], *flags, "-c", str(wrapper_path), "-o", str(partial)])
    _, unexplained = classify_diagnostics(result.stderr)
    if unexplained:
        raise Refused("diagnostics outside the generator's shapes:\n"
                      + "\n".join(unexplained[:10]))
    diag.write_text(result.stderr)
    partial.replace(target)
    key_file.write_text(key)


def diagnostic_census(modules: list[str]) -> dict[str, int]:
    """Re-read every object's recorded diagnostics, so an up-to-date object
    that was not recompiled this run is still counted and still classified."""
    total = {name: 0 for name in DIAGNOSTIC_COUNTS}
    for module in modules:
        counts, unexplained = classify_diagnostics(diagnostics_path(module).read_text())
        if unexplained:
            raise Refused(f"{module}: unexplained diagnostics {unexplained[:3]}")
        for name, n in counts.items():
            total[name] += n
    return total


# The IR facts `check_dropped_values` reads, from the compiled IR the
# environment carries (`declMapExt`, its module entries and its `.ir` entries:
# the code the C generator emitted the archive's C from).  Each C function is
# found by the generator's own naming (an `@[export]` name, else the mangled
# name under its package prefix), and each `@[extern]` declaration by its C
# name.  Input lines `ret<TAB>symbol` ask for the result type of the function
# or extern compiled to `symbol`; `ap<TAB>symbol<TAB>N` for the types of the
# closure applications of N arguments (`lean_apply_N`, `m` past 16) the IR of
# the function compiled to `symbol` binds, comma-separated (empty for none).  An answer that cannot be found is
# `?`, which the check refuses.
DROPPED_IR_PROBE_TEMPLATE = """import Lean
open Lean IR

partial def apTypes (arity : String) : FnBody → Array IRType
  | .vdecl _ ty (.ap _ ys) b =>
    (if arity == (if ys.size > 16 then "m" else toString ys.size) then #[ty] else #[]) ++ apTypes arity b
  | .jdecl _ _ v b => apTypes arity v ++ apTypes arity b
  | .case _ _ _ cs => cs.foldl (fun a c => a ++ apTypes arity c.body) #[]
  | b => if b.isTerminal then #[] else apTypes arity b.body

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (#[@ROOTS@].map ({ module := · })) {}
  let mut fns : Std.HashMap String FnBody := {}
  let mut rets : Std.HashMap String IRType := {}
  for i in [0:env.header.moduleNames.size] do
    for d in declMapExt.getModuleEntries env i ++ declMapExt.getModuleIREntries env i do
      match d with
      | .fdecl _ _ _ body _ =>
        let stem := match getExportNameFor? env d.name with
          | some (.str .anonymous s) => s
          | _ => d.name.mangle (mkPackageSymbolPrefix (env.getModulePackageByIdx? i))
        fns := fns.insert stem body
        rets := rets.insert stem d.resultType
      | .extern .. =>
        if let some c := getExternNameFor env `c d.name then
          unless fns.contains c do rets := rets.insert c d.resultType
  for line in ← IO.FS.lines args[0]! do
    match line.splitOn "\\t" with
    | ["ap", sym, n] =>
      let tys := match fns.get? sym with
        | some body => some (",".intercalate ((apTypes n body).map toString).toList)
        | none => none
      IO.println s!"ap\t{sym}\t{n}\t{tys.getD "?"}"
    | ["ret", sym] => IO.println s!"ret\\t{sym}\\t{((rets.get? sym).map toString).getD "?"}"
    | _ => IO.eprintln s!"unreadable request: {line}"; return 1
  return 0
"""


def dropped_ir_facts(requests: list[str], roots: list[str]) -> dict[tuple, str]:
    """Answer `DROPPED_IR_PROBE_TEMPLATE`'s requests: `("ret", symbol)` ->
    result type, `("ap", symbol, N)` -> comma-separated types; `?` where none
    is found."""
    if not requests:
        return {}
    probe_text = DROPPED_IR_PROBE_TEMPLATE.replace(
        "@ROOTS@", ", ".join(f"`{r}" for r in roots))
    with tempfile.TemporaryDirectory() as tmp:
        probe, asked = Path(tmp) / "dropped_ir_probe.lean", Path(tmp) / "requests.txt"
        probe.write_text(probe_text)
        asked.write_text("\n".join(sorted(set(requests))) + "\n")
        out = run(["lake", "env", "lean", "--run", str(probe), str(asked)], cwd=REPO).stdout
    facts = {}
    for line in out.splitlines():
        parts = line.split("\t")
        facts[tuple(parts[:-1])] = parts[-1]
    return facts


def _strip_casts(node: dict) -> dict:
    while node.get("kind") in ("ImplicitCastExpr", "ParenExpr", "CStyleCastExpr") and node.get("inner"):
        node = node["inner"][0]
    return node


def _assigned_value(rhs: dict) -> tuple[str, str, str | None]:
    """What one assignment stores: `("call", callee, None)`, `("var", name,
    declaration id)`, or `("other", kind, None)`, which no class admits."""
    rhs = _strip_casts(rhs)
    if rhs.get("kind") == "CallExpr" and rhs.get("inner"):
        callee = _strip_casts(rhs["inner"][0])
        if callee.get("kind") == "DeclRefExpr":
            return ("call", callee.get("referencedDecl", {}).get("name", ""), None)
    if rhs.get("kind") == "DeclRefExpr":
        ref = rhs.get("referencedDecl", {})
        return ("var", ref.get("name", ""), ref.get("id"))
    return ("other", str(rhs.get("kind")), None)


def _walk(node, fn):
    if isinstance(node, dict):
        fn(node)
        for child in node.get("inner", ()):
            _walk(child, fn)


def function_facts(function: dict, wanted: dict[int, str]) -> list[dict]:
    """The wanted variables (by the byte offset of their declaration) that one
    of clang's `FunctionDecl` nodes declares: each one's C type and every value
    assigned to it.

    A join point's parameter is a local the jumps to it assign from other
    locals, so an assignment of one local to another is followed to the
    values that local was assigned in turn, through any chain of copies: what
    is recorded is the set of sources a value can come from.  A copy of a
    parameter, or of a local never assigned, stays `("var", name)`, which no
    class admits; a copy of a file-scope variable is `("global", name)`.
    `applies` counts the function's closure applications by arity, which the
    IR's `ap` bindings must match one for one."""
    found: dict[str, dict] = {}
    local_assigns: dict[str, list[tuple[str, str, str | None]]] = {}
    params: set[str] = set()
    applies: dict[str, int] = {}

    def visit(node: dict) -> None:
        loc = node.get("loc", {})
        if (node.get("kind") == "VarDecl" and loc.get("offset") in wanted
                and wanted[loc["offset"]] == node.get("name")
                and "includedFrom" not in loc and "spellingLoc" not in loc):
            ty = node.get("type", {})
            found[node["id"]] = {"function": function.get("name"), "name": node["name"],
                                 "offset": loc["offset"], "assigns": [],
                                 "ctype": ty.get("desugaredQualType", ty.get("qualType"))}

    _walk(function, visit)

    def assign(node: dict) -> None:
        if node.get("kind") == "ParmVarDecl":
            params.add(node.get("id"))
        if node.get("kind") == "CallExpr" and node.get("inner"):
            callee = _strip_casts(node["inner"][0])
            arity = re.fullmatch(r"lean_apply_(\d+|m)", callee.get("referencedDecl", {}).get("name", ""))
            if callee.get("kind") == "DeclRefExpr" and arity:
                applies[arity.group(1)] = applies.get(arity.group(1), 0) + 1
        if node.get("kind") == "VarDecl":
            local_assigns.setdefault(node["id"], [])
            if node.get("inner"):
                local_assigns[node["id"]].append(_assigned_value(node["inner"][0]))
        if node.get("kind") == "BinaryOperator" and node.get("opcode") == "=" and len(node.get("inner", [])) == 2:
            lhs = _strip_casts(node["inner"][0])
            target = lhs.get("referencedDecl", {}).get("id") if lhs.get("kind") == "DeclRefExpr" else None
            if target is not None:
                local_assigns.setdefault(target, []).append(_assigned_value(node["inner"][1]))

    def sources(decl: str) -> list[tuple[str, str]]:
        out: list[tuple[str, str]] = []
        seen, todo = {decl}, list(local_assigns.get(decl, ()))
        while todo:
            kind, name, ref = todo.pop(0)
            if kind == "var" and local_assigns.get(ref):
                if ref not in seen:
                    seen.add(ref)
                    todo += local_assigns[ref]
                continue
            if kind == "var" and ref is not None and ref not in local_assigns and ref not in params:
                kind = "global"
            if (kind, name) not in out:
                out.append((kind, name))
        return out

    if found:
        _walk(function, assign)
        for decl, fact in found.items():
            fact["assigns"] = sources(decl)
            fact["applies"] = applies
    return list(found.values())


def dropped_c_facts(source: Path, tc: dict[str, str], flags: list[str],
                    wanted: dict[int, str]) -> list[dict]:
    """Clang's AST (`-ast-dump=json`, the compile's own flags) for the wanted
    variable declarations of one C file, by byte offset.

    The dump of a large module runs to hundreds of megabytes, so it is read as
    a stream: each element of the translation unit's top-level `inner` array is
    one pretty-printed JSON value between a `    {` line and a `    }` line,
    and only an element that names a wanted variable is handed to `json`."""
    names = {f'"name": "{n}",' for n in wanted.values()} | {f'"name": "{n}"' for n in wanted.values()}
    # The compile proper goes through the module's force wrapper, which calls
    # every lazy cell's initializer; the generated text alone leaves the
    # initializer of a cell nothing reads (a closed term a later pass made
    # dead) unused, which is no fact about any dropped value.
    proc = subprocess.Popen([tc["clang"], *flags, "-Wno-unused-function", "-fsyntax-only",
                             "-Xclang", "-ast-dump=json", str(source)], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                            text=True)
    facts: list[dict] = []
    chunk: list[str] | None = None
    hit = False
    assert proc.stdout is not None
    for line in proc.stdout:
        if chunk is None:
            if line == "    {\n":
                chunk, hit = [line], False
            continue
        chunk.append(line)
        if not hit and line.strip() in names:
            hit = True
        if line in ("    }\n", "    },\n"):
            if hit:
                node = json.loads("".join(chunk).rstrip().rstrip(","))
                if node.get("kind") == "FunctionDecl":
                    facts += function_facts(node, wanted)
            chunk = None
    if proc.wait() != 0:
        raise Refused(f"clang could not dump the AST of {source}")
    return facts


def line_offsets(data: bytes) -> list[int]:
    """The byte offset at which each line of `data` starts, 1-based by index."""
    starts = [0, 0]
    for i, b in enumerate(data):
        if b == 0x0A:
            starts.append(i + 1)
    return starts


def dropped_instances(stderr: str, source: Path) -> dict[int, tuple[str, str]]:
    """Each generator diagnostic of one compile, by the byte offset of the
    variable it names: `offset -> (diagnostic, name)`."""
    starts = line_offsets(source.read_bytes())
    out = {}
    for line in stderr.splitlines():
        match = DIAGNOSTIC.match(line)
        if not match or static_alias_instance(match):
            continue
        path, row, col = match.group("loc").rsplit(":", 2)
        name = DIAGNOSED_NAME.search(match.group("msg"))
        if Path(path).resolve() != source.resolve() or not name:
            raise Refused(f"{source}: a generator diagnostic it cannot place: {line}")
        out[starts[int(row)] + int(col) - 1] = (
            match.group("flags").split(",")[-1].removeprefix("-W"), name.group("name"))
    return out


def classify_dropped(diagnostic: str, fact: dict, ir_ret, ir_ap=lambda arity: None,
                     borrowed: frozenset[str] = frozenset()) -> str | None:
    """The class of one dropped value, or `None` (refused).

    * `scalar`: its C type is a C scalar.
    * `boxed`: a `lean_object*` only ever assigned `lean_box(...)`.
    * `borrowed`: a `lean_object*` every source of which is `lean_box(...)`,
      a call to a function in `borrowed` (a reference returned without an
      increment) or a file-scope variable read without one: the value owns
      no reference, so dropping it leaks none.
    * `unboxed-call`: as `borrowed`, where a source is also a call to a
      function whose IR result type (`ir_ret(callee)`) is in `UNBOXED_IR`.
    * `unboxed-apply`: as `unboxed-call`, where a source is also a closure
      application `lean_apply_N`, and `ir_ap(N)` -- the IR types of the
      function's `ap` bindings of N arguments -- lists as many bindings as the
      C function has `lean_apply_N` calls, every one in `UNBOXED_IR`.
    * `unset`: the `unused-variable` diagnostic's variable, never assigned.

    Anything else -- an unknown C type, a callee the IR does not know or that
    returns an object, a closure application the IR does not type unboxed, a
    copy of a parameter, an assignment of any other form -- is refused: such a
    value may hold a heap object, and dropping it leaks a reference.  Lean 4.37
    emits C from the compiler's impure LCNF, whose bodies the environment does
    not keep, so a variable's own type is no evidence here: each value is
    judged by its sources (`function_facts` follows copies between locals)."""
    ctype, assigns = fact["ctype"], [tuple(a) for a in fact["assigns"]]
    if diagnostic == "unused-variable":
        return "unset" if ctype in OBJECT_C_TYPES and not assigns else None
    if diagnostic != "unused-but-set-variable" or not assigns:
        return None
    if ctype in SCALAR_C_TYPES:
        return "scalar"
    if ctype not in OBJECT_C_TYPES:
        return None
    if all(a == ("call", "lean_box") for a in assigns):
        return "boxed"
    rank = {"borrowed": 0, "unboxed-call": 1, "unboxed-apply": 2}
    cls = "borrowed"
    for kind, name in assigns:
        if (kind, name) == ("call", "lean_box") or kind == "global" or (kind == "call" and name in borrowed):
            continue
        arity = re.fullmatch(r"lean_apply_(\d+|m)", name) if kind == "call" else None
        if arity:
            types = ir_ap(arity.group(1))
            if (types is None or len(types) != fact.get("applies", {}).get(arity.group(1))
                    or not all(t in UNBOXED_IR for t in types)):
                return None
            cls = "unboxed-apply"
            continue
        if kind == "call" and ir_ret(name) in UNBOXED_IR:
            cls = max(cls, "unboxed-call", key=rank.__getitem__)
            continue
        return None
    return cls


def borrowed_results(lean_h: str) -> frozenset[str]:
    """`BORROWED_RESULT_CANDIDATES`, each confirmed against the toolchain's
    lean.h: defined `static inline` once, with a body that calls only another
    candidate or a field accessor (`BORROWED_BODY_CALLS`), so nothing in it
    can take a reference.  Refuses a candidate lean.h does not define that
    way."""
    out = set()
    for name in BORROWED_RESULT_CANDIDATES:
        defs = re.findall(rf"^static inline [^;{{]*\b{name}\([^)]*\)\s*\{{(.*?)^\}}", lean_h,
                          flags=re.MULTILINE | re.DOTALL)
        calls = set(re.findall(r"\b(\w+)\s*\(", defs[0])) if len(defs) == 1 else {None}
        if not calls <= BORROWED_BODY_CALLS | set(BORROWED_RESULT_CANDIDATES):
            raise Refused(f"lean.h does not define {name} as a borrowed read")
        out.add(name)
    return frozenset(out)


# The facts are cached under the object's key and the code that reads them: a
# change to how the AST is read must not reuse facts read the old way.
DROPPED_FACTS_READER = hashlib.sha256("".join(
    inspect.getsource(f) for f in (_strip_casts, _assigned_value, _walk, function_facts, dropped_c_facts)
).encode()).hexdigest()


def check_dropped_values(modules: list[str], sources: dict[str, Path], tc: dict[str, str],
                         flags: list[str], roots: list[str]) -> dict[str, int]:
    """Every generator diagnostic's variable, classified by `classify_dropped`
    from clang's AST of its C and the IR it was generated from; refuses the
    build on any instance it cannot place in a class.  Returns the count per
    class.  The AST facts are cached beside each object, under its key."""
    per_module: dict[str, list[dict]] = {}
    for module in modules:
        diag = diagnostics_path(module).read_text()
        source = sources[module]
        instances = dropped_instances(diag, source)
        if not instances:
            continue
        cache = object_path(module).with_suffix(".dropped")
        key = object_path(module).with_suffix(".o.key").read_text() + DROPPED_FACTS_READER
        cached = json.loads(cache.read_text()) if cache.is_file() else None
        if cached and cached.get("key") == key:
            # JSON gives the assignment pairs back as lists; the classes
            # compare tuples.
            facts = [dict(f, assigns=[tuple(a) for a in f["assigns"]]) for f in cached["facts"]]
        else:
            facts = dropped_c_facts(source, tc, flags, {o: n for o, (_, n) in instances.items()})
            cache.write_text(json.dumps({"key": key, "facts": facts}))
        by_offset = {f["offset"]: f for f in facts}
        missing = sorted(set(instances) - set(by_offset))
        if missing or len(facts) != len(instances):
            raise Refused(f"{module}: clang's AST places {len(facts)} of {len(instances)} dropped values")
        for f in facts:
            f["diagnostic"] = instances[f["offset"]][0]
        per_module[module] = facts
    requests = []
    for facts in per_module.values():
        for f in facts:
            requests += [f"ap\t{f['function']}\t{m.group(1)}" for k, n in f["assigns"]
                         if k == "call" and (m := re.fullmatch(r"lean_apply_(\d+|m)", n))]
            requests += [f"ret\t{n}" for k, n in f["assigns"] if k == "call"]
    ir = dropped_ir_facts(requests, roots)
    borrowed = borrowed_results((Path(tc["prefix"]) / "include/lean/lean.h").read_text())
    counts = {c: 0 for c in DROPPED_CLASSES}
    refused = []
    for module, facts in per_module.items():
        for f in facts:
            def ap(arity: str, fn: str = f["function"]) -> list[str] | None:
                got = ir.get(("ap", fn, arity), "?")
                return None if got == "?" else [t for t in got.split(",") if t]
            cls = classify_dropped(f["diagnostic"], f, lambda n: ir.get(("ret", n), "?"), ap, borrowed)
            if cls is None:
                refused.append(f"{module}: {f['function']}: {f['name']} ({f['ctype']}, "
                               f"assigned {f['assigns']})")
            else:
                counts[cls] += 1
    if refused:
        raise Refused("dropped values that may hold a heap object (a leaked reference):\n"
                      + "\n".join(refused[:20]))
    return counts


def build_archive(modules: list[str], tc: dict[str, str], archive: Path = ARCHIVE) -> None:
    archive.unlink(missing_ok=True)
    partial = archive.with_suffix(".a.partial")
    partial.unlink(missing_ok=True)
    run([tc["llvm-ar"], "crsD", str(partial), *[str(object_path(m)) for m in sorted(modules)]])
    partial.replace(archive)


# ---------------------------------------------------------------------------
# Symbol checks
# ---------------------------------------------------------------------------

Symbols = dict[str, tuple[set[str], set[str]]]  # unit -> (defined, undefined)


def parse_nm(output: str, source: str) -> Symbols:
    """`llvm-nm -g -P` output, one unit per archive **member instance**.

    An archive may hold two members with one name -- the toolchain's
    `libInit.a` has `Init/Grind.o` and `Init/Data/String/Grind.o`, both
    `Grind.o` -- so a unit is keyed by its header's position, never by its
    name alone: keyed by name, the two merge into one object defining two
    initializers.  Output with no member header is the single object
    `source`."""
    units: Symbols = {}
    current: str | None = None
    ordinal = 0
    for line in output.splitlines():
        if not line.strip():
            continue
        if line.endswith(":") and " " not in line:
            ordinal += 1
            current = f"{source}[{line[:-1]}]#{ordinal}"
            units[current] = (set(), set())
            continue
        fields = line.split()
        if len(fields) < 2:
            raise Refused(f"unreadable llvm-nm line: {line!r}")
        if current is None:
            current = source
            units[current] = (set(), set())
        name, kind = fields[0], fields[1]
        defined, undefined = units[current]
        (undefined if kind in ("U", "w", "v") else defined).add(name)
    return units


def nm(path: Path) -> Symbols:
    tool = fp_gate.rust_llvm_tool("llvm-nm")
    return parse_nm(run([tool, "-g", "-P", str(path)]).stdout, str(path))


def member_module(unit: str) -> str:
    """The module a unit of *our* archive holds: its members are named
    `<module>.o`, so the name is the module."""
    return unit.rpartition("[")[2].partition("]")[0].removesuffix(".o")


def unit_initializers(units: Symbols) -> dict[str, str]:
    """initializer -> unit, refusing a unit that does not define exactly one."""
    owner: dict[str, str] = {}
    for unit, (defined, _) in units.items():
        inits = sorted(s for s in defined if INITIALIZER.match(s))
        if len(inits) != 1:
            raise Refused(f"{unit} defines {len(inits)} module initializers {inits[:4]}, not one")
        owner[inits[0]] = unit
    return owner


def check_archive_symbols(units: Symbols, module_count: int) -> set[str]:
    """The archive-level relations; returns the unresolved symbol set."""
    problems: list[str] = []
    owner = unit_initializers(units)
    if len(owner) != module_count or len(units) != module_count:
        problems.append(f"{len(units)} objects define {len(owner)} initializers "
                        f"for a closure of {module_count} modules")
    defined_all: dict[str, str] = {}
    for unit, (defined, _) in units.items():
        for sym in defined:
            if sym in defined_all:
                problems.append(f"{sym} is defined by both {defined_all[sym]} and {unit}")
            defined_all[sym] = unit
    undefined_all = set().union(*(u for _, u in units.values())) if units else set()
    unresolved = undefined_all - defined_all.keys()
    missing_inits = sorted(s for s in unresolved if INITIALIZER.match(s))
    if missing_inits:
        problems.append(f"module initializers referenced and not defined: {missing_inits[:8]}")
    if ALLOCATOR_ENTRY not in unresolved:
        problems.append(f"the archive does not call {ALLOCATOR_ENTRY}: the small allocator "
                        "was not the configuration the objects were compiled against")
    mimalloc = sorted(s for s in undefined_all | defined_all.keys()
                      if MIMALLOC_SYMBOL.match(s) and s not in ALLOCATOR_API)
    if mimalloc:
        problems.append(f"mimalloc symbols in the archive: {mimalloc[:8]}")
    defined_api = sorted(ALLOCATOR_API & defined_all.keys())
    if defined_api:
        problems.append(f"the archive defines the heap's own calls {defined_api}")
    if problems:
        raise Refused("; ".join(problems[:12]))
    return unresolved


def check_stdlib_fidelity(ours: Symbols, host: Symbols, stdlib: set[str],
                          forces: dict[str, set[str]] | None = None) -> None:
    """Each regenerated stdlib module defines exactly what the toolchain's object
    does, and the force function of each of its once cells.

    `stdlib` is the set of initializers the closure's stdlib modules own; each
    is matched to the toolchain's host object defining the same initializer.
    `forces` maps an initializer to its module's cell force functions."""
    forces = forces or {}
    host_owner = unit_initializers(host)
    our_owner = unit_initializers(ours)
    problems: list[str] = []
    for init in sorted(stdlib):
        if init not in host_owner:
            problems.append(f"{init}: the toolchain's libraries define no such module")
            continue
        mine = set(ours[our_owner[init]][0])
        missing = sorted(forces.get(init, set()) - mine)
        if missing:
            problems.append(f"{init}: no {missing[:4]}")
        mine -= forces.get(init, set())
        theirs = host[host_owner[init]][0]
        if mine != theirs:
            problems.append(f"{init}: +{sorted(mine - theirs)[:4]} -{sorted(theirs - mine)[:4]}")
    if problems:
        raise Refused(f"{len(problems)} regenerated stdlib module(s) differ from the "
                      "toolchain's own objects:\n  " + "\n  ".join(problems[:20]))


def classify_unresolved(unresolved: set[str], kernel_runtime: set[str], upstream_runtime: set[str],
                        builtins: Symbols, builtins_weak: set[str], hal: set[str],
                        stdlib_externs: set[str],
                        header_calls: frozenset[str] = frozenset()) -> dict[str, list[str]]:
    """Attribute each unresolved symbol to its provider, or `Refused`.

    `kernel_runtime` is the Lean runtime crate's global functions; `builtins` compiler_builtins'
    symbols with their binding; `header_calls` the library calls lean.h's
    inline code lowers to (`header_libcalls`), which no provider defines and
    so must be unreachable like any other upstream function.  Three duplicates are refused, because at the
    image link whichever definition the linker prefers would silently decide
    the behaviour: a kernel `@[extern]` a runtime also defines, and a kernel
    runtime function compiler_builtins defines strongly.  (A weak builtin is
    overridden by the linker's own rule, and `LIBM_OVERRIDES` names the ones
    the kernel overrides on purpose.)"""
    builtins_defined = set().union(*(d for d, _ in builtins.values())) if builtins else set()
    shadowed = sorted(hal & (upstream_runtime | builtins_defined | ALLOCATOR_API))
    if shadowed:
        raise Refused(f"kernel @[extern] symbols another provider also defines: {shadowed[:8]}")
    classes: dict[str, list[str]] = {name: [] for name, _ in PROVIDERS}
    unattributed: list[str] = []
    for sym in sorted(unresolved):
        if sym in ALLOCATOR_API:
            classes["allocator"].append(sym)
        elif sym in hal:
            classes["hal"].append(sym)
        elif sym in kernel_runtime:
            classes["runtime"].append(sym)
        elif sym in builtins_defined:
            classes["compiler-builtins"].append(sym)
        elif sym in upstream_runtime or sym in stdlib_externs or sym in header_calls:
            classes["unreachable"].append(sym)
        else:
            unattributed.append(sym)
    if unattributed:
        raise Refused(f"{len(unattributed)} unresolved symbol(s) no provider accounts for: "
                      f"{unattributed[:12]}")
    overridden = set(classes["runtime"]) & builtins_defined
    duplicate = sorted(overridden - (LIBM_OVERRIDES & builtins_weak))
    if duplicate:
        raise Refused(f"kernel runtime functions compiler_builtins also defines: {duplicate[:8]} "
                      f"(only a weak {sorted(LIBM_OVERRIDES)} is overridden, on purpose)")
    return classes


def weak_definitions(output: str) -> set[str]:
    """The symbols `llvm-nm -g -P` output defines with a weak binding."""
    return {f[0] for f in (l.split() for l in output.splitlines())
            if len(f) >= 2 and f[1] in ("W", "V")}


LINK_UNDEFINED = re.compile(r"undefined symbol: (\S+)")
ROOT_NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
ROOTS_HEADER = ("/* The kernel image's link roots: the library initializer, then every\n"
                " * production @[export].  Generated by scripts/build_lean_aarch64_archive.py;\n"
                " * read by its reachable link and by the kernel image's link (build.rs). */\n")


def render_roots_script(roots: list[str]) -> str:
    """The roots as a linker script: `EXTERN` makes each one a root of a
    `--gc-sections` link, which is what `--undefined` does on the command line,
    so the lane's reachable link and the image link (which `build.rs` cannot
    hand a derived list to) read one artefact rather than two spellings."""
    bad = [r for r in roots if not ROOT_NAME.match(r)]
    if not roots or bad or len(set(roots)) != len(roots):
        raise Refused(f"link roots must be distinct C identifiers, got {roots[:8]}")
    return ROOTS_HEADER + "EXTERN(\n" + "".join(f"    {r}\n" for r in roots) + ")\n"


def parse_roots_script(text: str) -> list[str]:
    """The roots `render_roots_script` wrote, refused unless the text is
    exactly that shape: a file the image link reads and this parse cannot is a
    root set nobody checked."""
    body = re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)
    match = re.fullmatch(r"\s*EXTERN\(\s*([^()]*?)\s*\)\s*", body)
    if match is None:
        raise Refused("the roots script is not one `EXTERN(...)` command")
    roots = match.group(1).split()
    if not roots or any(not ROOT_NAME.match(r) for r in roots) or len(set(roots)) != len(roots):
        raise Refused(f"the roots script names no roots, a non-identifier or a repeat: {roots[:8]}")
    return roots


BUILD_RS_CONST = re.compile(r'^const (LEAN_(?:EXERCISER_)?ARCHIVE(?:_DIR|_ROOTS)?): &str = "([^"]*)";$',
                            re.MULTILINE)


def check_image_link_paths(build_rs: str) -> None:
    """`build.rs` names the archive and the roots script the image links by
    three constants; they must be this builder's own output paths, or the
    image links a file nothing here writes."""
    found = dict(BUILD_RS_CONST.findall(build_rs))
    want = {"LEAN_ARCHIVE_DIR": str(OUT_DIR.relative_to(REPO)), "LEAN_ARCHIVE": ARCHIVE.name,
            "LEAN_ARCHIVE_ROOTS": ROOTS_SCRIPT.name,
            "LEAN_EXERCISER_ARCHIVE": EXERCISER_ARCHIVE.name,
            "LEAN_EXERCISER_ARCHIVE_ROOTS": EXERCISER_ROOTS_SCRIPT.name}
    if found != want:
        raise Refused(f"build.rs links {found}, the builder writes {want}")


def reachable_unresolved(roots: list[str], extra: list[tuple[Path, list[str], Path]] = ()) -> set[str]:
    """The symbols the image link must resolve: a `--gc-sections` link of the
    archive rooted at the library initializer and every kernel `@[export]`,
    with every undefined reference reported rather than fatal.

    This is the derivation the runtime's surface comes from.  The whole
    archive references far more -- a standard-library function the kernel
    never reaches still names its runtime primitive -- and the image link
    (BP5.2) drops those sections by the same rule, from the same roots: both
    read `ROOTS_SCRIPT`, which this function writes and then links.

    `extra` adds further (roots script, roots, archive) triples to the same
    link, each script written here: the exerciser image's link is the kernel's
    plus the exerciser archive under its own roots (WS-ZA ZA5.13)."""
    ROOTS_SCRIPT.write_text(render_roots_script(roots))
    inputs = [str(ROOTS_SCRIPT), str(ARCHIVE)]
    for script, more_roots, archive in extra:
        script.write_text(render_roots_script(more_roots))
        inputs += [str(script), str(archive)]
    lld = fp_gate.rust_llvm_tool("rust-lld")
    argv = [lld, "-flavor", "gnu", "--gc-sections", "-e", roots[0],
            "--unresolved-symbols=report-all", "--error-limit=0", "-o", os.devnull, *inputs]
    proc = subprocess.run(argv, capture_output=True, text=True)
    found = set(LINK_UNDEFINED.findall(proc.stderr))
    other = [l for l in proc.stderr.splitlines()
             if "error:" in l and "undefined symbol" not in l]
    if other:
        raise Refused(f"the reachable link failed for a reason other than an undefined symbol: {other[:4]}")
    # The v0.36.2 audit: the exit status is read.  `--unresolved-symbols=report-all`
    # makes every undefined symbol an error, so a link that exits nonzero and
    # reports none — a linker that could not start, a crash, an archive it
    # could not read — is not "everything resolved", which is what an empty
    # set would have said to `check_reachable_provided`, silently.
    if proc.returncode != 0 and not found:
        raise Refused(f"the reachable link exited {proc.returncode} reporting no undefined "
                      f"symbol and no other error:\n{proc.stderr[-2000:]}")
    if proc.returncode == 0 and found:
        raise Refused("the reachable link exited 0 while reporting undefined symbols; "
                      "the linker's error reporting and its status disagree")
    return found


RUNTIME_ENVIRONMENT = REPO / "rust/sele4n-lean-runtime/src/io.rs"
GITHASH_CONSTANT = re.compile(r'^pub const LEAN_GITHASH: &str = "([0-9a-f]+)";$', re.MULTILINE)


def exerciser_modules(closure: list[str], staged: set[str]) -> list[str]:
    """WS-ZA ZA5.13: the exerciser library's modules beyond the kernel's
    closure, or `Refused` naming every violation.  The exerciser's root must be
    outside the kernel's closure (else the shipped images carry it), what it
    adds must be package modules Lake's exerciser library names (a stdlib or
    foreign module would be a closure the kernel's checks never saw), and none
    may be staged or testing."""
    problems: list[str] = []
    if EXERCISER_ROOT_MODULE in closure:
        problems.append(f"{EXERCISER_ROOT_MODULE} is in {ROOT_MODULE}'s closure, so the "
                        "shipped images carry the exerciser")
    kernel = set(closure)
    extra = [m for m in elaborator_closure(EXERCISER_ROOT_MODULE) if m not in kernel]
    package = sorted(m for m in extra if module_family(m, (PACKAGE_PREFIX,)))
    other = sorted(set(extra) - set(package))
    if other:
        problems.append(f"the exerciser reaches modules outside the package that the kernel's "
                        f"closure lacks: {other[:8]}")
    if EXERCISER_ROOT_MODULE not in package:
        problems.append(f"the exerciser's closure beyond the kernel's lacks its root "
                        f"{EXERCISER_ROOT_MODULE}")
    lake = set(lake_modules(EXERCISER_LIBRARY))
    if set(package) != lake:
        problems.append(f"the elaborator and Lake disagree about the exerciser library: "
                        f"elaborator-only {sorted(set(package) - lake)[:8]}, "
                        f"Lake-only {sorted(lake - set(package))[:8]}")
    leaked = sorted(set(package) & staged)
    if leaked:
        problems.append(f"staged modules reach the exerciser image: {leaked[:8]}")
    testing = sorted(m for m in package if module_family(m, (TESTING_PREFIX,)))
    if testing:
        problems.append(f"testing modules reach the exerciser image: {testing[:8]}")
    if problems:
        raise Refused("; ".join(problems))
    return package


def check_exerciser_symbols(units: Symbols, ex_units: Symbols, module_count: int) -> None:
    """WS-ZA ZA5.13: the exerciser archive defines one initializer per module it
    holds, no symbol the kernel's archive (or another of its own members)
    defines, and every initializer it references is defined by one of the two."""
    problems: list[str] = []
    owner = unit_initializers(ex_units)
    if len(owner) != module_count or len(ex_units) != module_count:
        problems.append(f"{len(ex_units)} exerciser objects define {len(owner)} initializers "
                        f"for {module_count} modules")
    kernel_defined = set().union(*(d for d, _ in units.values()))
    seen: dict[str, str] = {}
    for unit, (defined, _) in ex_units.items():
        for sym in defined:
            if sym in kernel_defined:
                problems.append(f"{sym} is defined by both the kernel's archive and {unit}")
            if sym in seen:
                problems.append(f"{sym} is defined by both {seen[sym]} and {unit}")
            seen[sym] = unit
    referenced = set().union(*(u for _, u in ex_units.values())) if ex_units else set()
    missing = sorted(s for s in referenced
                     if INITIALIZER.match(s) and s not in kernel_defined and s not in seen)
    if missing:
        problems.append(f"module initializers the exerciser references and neither archive "
                        f"defines: {missing[:8]}")
    if problems:
        raise Refused("; ".join(problems[:12]))


def check_runtime_githash(source: str, githash: str) -> None:
    """`Lean.githash` on the kernel is the runtime's `LEAN_GITHASH`, which must
    be the toolchain's own `lean --githash`: a toolchain bump that forgets the
    constant is refused here rather than reported by a string nobody reads."""
    found = GITHASH_CONSTANT.findall(source)
    if found != [githash]:
        raise Refused(f"the kernel runtime's LEAN_GITHASH is {found}, the toolchain's is {githash}")


def check_reachable_provided(reachable: set[str], classes: dict[str, list[str]]) -> None:
    """Every symbol the reachable link needs has a provider the image links."""
    unreachable = set(classes["unreachable"])
    needed = sorted(reachable & unreachable)
    if needed:
        raise Refused(f"{len(needed)} symbol(s) the initializer or a kernel entry reaches that no "
                      f"provider defines -- the kernel runtime must: {needed}")
    stray = sorted(reachable - set().union(*map(set, classes.values())))
    if stray:
        raise Refused(f"the reachable link names symbols the archive-level census did not: {stray[:8]}")


def defined_symbols(path: Path) -> set[str]:
    return set().union(*(d for d, _ in nm(path).values()))


LEAN_H_INLINE = re.compile(r"^static inline [^;(]*?\b(lean_\w+)\(", re.MULTILINE)


def header_libcalls(tc: dict[str, str], flags: list[str]) -> set[str]:
    """Every symbol outside lean.h's own `lean_*` namespace that lean.h's
    inline code calls once compiled at the archive's flags.

    Under soft-float the compiler lowers some builtins lean.h uses to library
    calls -- `__builtin_elementwise_maximumnum` becomes C23's `fmaximum_num`
    -- which no runtime defines: they are named by the header, not by any
    library.  Derived by compiling one translation unit that takes the address
    of every `static inline lean_*` function lean.h defines, so the compiler
    emits each body, and reading the object's undefined symbols."""
    with tempfile.TemporaryDirectory() as tmp:
        unit, obj = Path(tmp) / "lean_h_inlines.c", Path(tmp) / "lean_h_inlines.o"
        # The definitions the preprocessor keeps at these flags, not every
        # spelling in the file (some sit under a configuration `#if`).
        unit.write_text("#include <lean/lean.h>\n")
        expanded = run([tc["clang"], *flags, "-E", "-P", str(unit)]).stdout
        names = sorted(set(LEAN_H_INLINE.findall(expanded)))
        if not names:
            raise Refused("lean.h defines no static inline functions the builder can read")
        unit.write_text("#include <lean/lean.h>\nvoid * const lean_h_inlines[] = {\n"
                        + "".join(f"  (void *)&{n},\n" for n in names) + "};\n")
        # Emitting every body emits the runtime-sized allocators too, whose
        # `mi_malloc` call the kernel's stand-in refuses by design (no
        # generated module makes one).  This unit reads the stand-in with that
        # refusal removed, and the allocator's names are dropped below.
        shim = Path(tmp) / "include"
        (shim / "lean").mkdir(parents=True)
        (shim / "lean/mimalloc.h").write_text(
            re.sub(r"\s*__attribute__\(\(error\([^)]*\)\)\)", "",
                   (SHIM_INCLUDE / "lean/mimalloc.h").read_text()))
        probe_flags = [str(shim) if f == str(SHIM_INCLUDE) else f for f in flags]
        if probe_flags == flags:
            raise Refused("the archive's flags do not name the kernel's include directory")
        run([tc["clang"], *probe_flags, "-Wno-error", "-c", str(unit), "-o", str(obj)])
        undefined = set().union(*(u for _, u in nm(obj).values()))
    return {s for s in undefined
            if not s.startswith("lean_") and not MIMALLOC_SYMBOL.match(s) and s not in ALLOCATOR_API}


def rust_target_builtins() -> Path:
    sysroot = Path(run(["rustc", "--print", "sysroot"], cwd=REPO / "rust").stdout.strip())
    found = sorted((sysroot / "lib/rustlib" / RUST_TARGET / "lib").glob("libcompiler_builtins-*.rlib"))
    if len(found) != 1:
        raise Refused(f"expected one compiler_builtins rlib for {RUST_TARGET}, found {len(found)} "
                      f"(install the target: rust/rust-toolchain.toml lists it)")
    return found[0]


#: The crates whose object code provides the archive's symbols, by cargo target
#: name: the HAL (the allocator and the kernel's `@[extern]`s) and the Lean
#: runtime it links (WS-VZ VZ1.1 made it a crate of its own).
HAL_CRATE = "sele4n_hal"
RUNTIME_CRATE = "sele4n_lean_runtime"


def kernel_rlibs() -> dict[str, Path]:
    """The HAL and its Lean runtime built for the target, release, with their
    hardware exports: each rlib path cargo's own `compiler-artifact` message
    names, never a glob over `target/`, so a stale rlib from another profile or
    target cannot answer.  One rlib per crate, or `Refused`."""
    out = run(["cargo", "build", "--release", "--target", RUST_TARGET, "-p", "sele4n-hal",
               "--features", "hw_target", "--message-format=json-render-diagnostics"],
              cwd=REPO / "rust").stdout
    rlibs: dict[str, list[str]] = {HAL_CRATE: [], RUNTIME_CRATE: []}
    for line in out.splitlines():
        try:
            msg = json.loads(line)
        except json.JSONDecodeError:
            continue
        name = msg.get("target", {}).get("name")
        if msg.get("reason") == "compiler-artifact" and name in rlibs:
            rlibs[name] += [f for f in msg.get("filenames", []) if f.endswith(".rlib")]
    for name, found in rlibs.items():
        if len(found) != 1:
            raise Refused(f"expected one {name} rlib for {RUST_TARGET}, cargo reported {found}")
    return {name: Path(found[0]) for name, found in rlibs.items()}


def global_text(output: str) -> set[str]:
    """The global TEXT symbols in `llvm-nm -g -P` output: functions.  A data
    object under a function's name would satisfy a call at the link and send
    it into data, so only `T` counts as a provider."""
    names = set()
    for line in output.splitlines():
        fields = line.split()
        if len(fields) >= 2 and not line.endswith(":") and fields[1] == "T":
            names.add(fields[0])
    return names


def check_hal_providers(classes: dict[str, list[str]], hal_text: set[str],
                        runtime_text: set[str]) -> None:
    """The `allocator` and `hal` classes name the HAL as provider, and the
    `runtime` class the Lean runtime crate; hold each to that crate's object
    code.  Every symbol in the HAL's classes, and the whole small-object API
    whether or not this archive calls each member, must be a global function
    of the HAL's rlib, and every `runtime` symbol one of the runtime's."""
    wanted = set(classes["allocator"]) | set(classes["hal"]) | ALLOCATOR_API
    missing = sorted(wanted - hal_text)
    if missing:
        raise Refused(f"{len(missing)} symbol(s) attributed to the HAL that its object code does "
                      f"not define as a function: {missing[:12]}")
    missing = sorted(set(classes["runtime"]) - runtime_text)
    if missing:
        raise Refused(f"{len(missing)} symbol(s) attributed to the Lean runtime that its object "
                      f"code does not define as a function: {missing[:12]}")


def extern_symbols(paths: list[Path]) -> set[str]:
    symbols: set[str] = set()
    for path in paths:
        symbols |= entry_gate.lean_extern_symbols_in(path.read_text())
    return symbols


def write_unresolved_report(classes: dict[str, list[str]]) -> None:
    lines = [
        "# The symbols libsele4n.a references and does not define, by provider.",
        "# Generated by scripts/build_lean_aarch64_archive.py.",
    ]
    for name, meaning in PROVIDERS:
        lines.append(f"\n# {name}: {meaning} ({len(classes[name])})")
        lines.extend(classes[name])
    UNRESOLVED_REPORT.write_text("\n".join(lines) + "\n")


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------

def file_digest(path: Path) -> str | None:
    """SHA-256 of a file's bytes, or `None` when it does not exist."""
    if not path.is_file():
        return None
    return hashlib.sha256(path.read_bytes()).hexdigest()


def header_digests() -> dict[str, str | None]:
    """The digest of every header the compile reads besides the toolchain's
    (`SHIM_INCLUDE`, and the forced `PRIMITIVES_HEADER`): with the toolchain,
    the compiler and the flags, what an object depends on besides its own C
    (`object_cache_stamp`)."""
    headers = [h for h in sorted(SHIM_INCLUDE.rglob("*")) if h.is_file()] + [PRIMITIVES_HEADER]
    return {str(h.relative_to(REPO)): file_digest(h) for h in headers}


def tree_digest() -> str | None:
    """The identity of the working tree: `git write-tree` over a scratch copy
    of the index after `git add -A`, so every tracked file and every untracked
    file git does not ignore is named at its current content.  Nothing is
    listed: whatever the build reads in the tree, a change to it changes this.
    `None` when git cannot answer (no checkout), which no record matches."""
    git = ["git", "-C", str(REPO)]
    located = subprocess.run([*git, "rev-parse", "--git-path", "index"],
                             capture_output=True, text=True)
    if located.returncode != 0:
        return None
    index = Path(located.stdout.strip())
    index = index if index.is_absolute() else REPO / index
    with tempfile.TemporaryDirectory() as scratch:
        scratch_index = Path(scratch) / "index"
        if index.is_file():
            shutil.copyfile(index, scratch_index)
        env = {**os.environ, "GIT_INDEX_FILE": str(scratch_index)}
        if subprocess.run([*git, "add", "-A", "--", "."], env=env,
                          capture_output=True).returncode != 0:
            return None
        tree = subprocess.run([*git, "write-tree"], env=env, capture_output=True, text=True)
    return tree.stdout.strip() if tree.returncode == 0 and tree.stdout.strip() else None


def object_cache_stamp(tc: dict[str, str], flags: list[str],
                       headers: dict[str, str | None]) -> str:
    """What every object in the cache was compiled under: the toolchain, the
    compiler, the flags and `header_digests`.  Each object is further keyed on
    its own C (`compile_one`)."""
    return hashlib.sha256("\n".join([tc["githash"], tc["clang"], *flags,
                                      json.dumps(headers, sort_keys=True)]).encode()).hexdigest()


def provenance_record(tree: str | None) -> dict:
    """The tree the archive was built from and the outputs it is.  The tree is
    passed in: `build` reads it before it compiles anything, so a file edited
    while the build runs is recorded as it was, not as it is when the build
    ends."""
    outputs = [ARCHIVE, ROOTS_SCRIPT, EXERCISER_ARCHIVE, EXERCISER_ROOTS_SCRIPT]
    return {"tree": tree,
            "outputs": {str(out.relative_to(REPO)): file_digest(out) for out in outputs}}


def stale_files(then: object, now: object, section: str) -> list[str]:
    """Every file of one recorded section whose digest differs now, and every
    file the current reading has that the record lacks (a header added beside
    the shim); a section unrecorded or unread counts as different."""
    if not isinstance(then, dict) or not then or not isinstance(now, dict):
        return [f"<{section} unrecorded>"]
    return ([path for path, digest in sorted(then.items())
             if digest is None or now.get(path) != digest]
            + [f"{path} (new)" for path in sorted(set(now) - set(then))])


def stale_entries(recorded: dict, current: dict) -> list[str]:
    """Why a build record does not describe the current tree and outputs: a
    different (or unrecorded) tree, and `stale_files` over the outputs."""
    tree = recorded.get("tree")
    differs = [] if isinstance(tree, str) and tree and tree == current.get("tree") else ["<working tree>"]
    return differs + stale_files(recorded.get("outputs"), current.get("outputs"), "outputs")


def archive_staleness() -> str | None:
    """Why the archive pair is not this tree's build, or `None` when its
    record names the current tree and outputs.  The one answer to "was this
    archive built from this tree?": `check_fresh` reports it, and the entry
    export gate decides its cross side on it."""
    if not PROVENANCE.is_file():
        return (f"{PROVENANCE.relative_to(REPO)} is absent: the archive predates "
                "provenance or its build failed")
    try:
        recorded = json.loads(PROVENANCE.read_text())
    except json.JSONDecodeError as exc:
        return f"{PROVENANCE.relative_to(REPO)} is unreadable ({exc})"
    stale = stale_entries(recorded if isinstance(recorded, dict) else {},
                          provenance_record(tree_digest()))
    if stale:
        return (f"{ARCHIVE.relative_to(REPO)} is stale: {len(stale)} difference(s) "
                f"from its build record (first: {', '.join(stale[:5])})")
    return None


def check_fresh() -> int:
    """Refuse an archive whose recorded inputs or outputs have changed."""
    stale = archive_staleness()
    if stale is not None:
        print(f"FAIL: {stale}; run scripts/test_lean_aarch64_archive.sh")
        return 1
    print(f"OK: {ARCHIVE.relative_to(REPO)} was built from the current tree")
    return 0


def build(jobs: int) -> int:
    PROVENANCE.unlink(missing_ok=True)
    tc = toolchain()
    fixture_failures = toolchain_fixture_failures(tc)
    if fixture_failures:
        raise Refused("the dropped-value check failed on its fixture: " + "; ".join(fixture_failures))
    print(f"[1/8] toolchain {tc['version']} ({tc['githash'][:12]}); dropped-value fixture refused and classified")
    closure = elaborator_closure()
    package, stdlib = classify_closure(closure, lake_modules(), staged_modules())
    print(f"[2/8] closure: {len(package)} package + {len(stdlib)} stdlib modules "
          f"(elaborator and Lake agree; no staged, testing or Lean.* module)")
    tree = tree_digest()
    if tree is None:
        print("FAIL: git cannot name the working tree, so no build record can describe it")
        return 1
    check_config((Path(tc["prefix"]) / "include/lean/config.h").read_text())
    check_shim({h.relative_to(SHIM_INCLUDE).as_posix() for h in SHIM_INCLUDE.rglob("*") if h.is_file()},
               (Path(tc["prefix"]) / "include/lean/lean.h").read_text(),
               (SHIM_INCLUDE / "lean/mimalloc.h").read_text())
    print("[3/8] allocator configuration: toolchain config.h (LEAN_MIMALLOC), the kernel's mimalloc.h stand-in")
    build_package_c(package)
    parallel(lambda m: generate_one_stdlib_c(m, tc), stdlib, jobs)
    print(f"[4/8] C: Lake `c` facet for the package, regenerated stdlib C cached under {tc['githash'][:12]}")
    flags = compile_flags(tc)
    prepare_objects(object_cache_stamp(tc, flags, header_digests()))
    sources = [(m, package_c(m)) for m in package] + [(m, stdlib_c(m, tc)) for m in stdlib]
    exports = sorted(set().union(*(entry_gate.lean_exports_in((REPO / (m.replace(".", "/") + ".lean")).read_text())
                                   for m in package)))
    reader_roots = exports
    parallel(lambda item: compile_one(item, tc, flags), sources, jobs)
    build_archive(package + stdlib, tc)
    cells = cells_of(sources)
    plans = {m: module_init_plan(path.read_text()) for m, path in sources}
    owner = {module_initializer(path.read_text()): m for m, path in sources}
    order = init_order(ROOT_MODULE, plans, owner)
    if {m for m, _ in order} - set(package + stdlib) or not order:
        raise Refused("the initialization order names no constant, or one outside the closure")
    live = settle_initialization(cells, order, [(reader_roots, ARCHIVE)], ROOT_MODULE, package_c(ROOT_MODULE),
                                 tc, flags, package + stdlib, ARCHIVE)
    census = diagnostic_census(package + stdlib)
    dropped = check_dropped_values(package + stdlib, dict(sources), tc, flags, [ROOT_MODULE])
    print(f"[5/8] compiled {len(sources)} modules and archived {ARCHIVE.relative_to(REPO)}; "
          "diagnostics: " + ", ".join(f"{n} {name} (generator shape)" for name, n in census.items())
          + ", nothing else; dropped values, none a heap object: "
          + ", ".join(f"{n} {c}" for c, n in dropped.items()))
    units = nm(ARCHIVE)
    unresolved = check_archive_symbols(units, len(closure))
    host = {}
    for lib in ("libInit.a", "libStd.a"):
        host.update(nm(Path(tc["prefix"]) / "lib/lean" / lib))
    stdlib_inits = {init for init, unit in unit_initializers(units).items()
                    if module_family(member_module(unit), STDLIB_PREFIXES)}
    if len(stdlib_inits) != len(stdlib):
        raise Refused(f"{len(stdlib_inits)} stdlib initializers for {len(stdlib)} stdlib modules")
    appended: dict[str, set[str]] = {}
    for module, path in sources:
        text = path.read_text()
        appended[module_initializer(text)] = ({force_cell_name(c) for _, c in once_cells(text)}
                                              | {init_const_name(g.global_) for g in plans[module][1]})
    check_stdlib_fidelity(units, host, stdlib_inits, appended)
    prefix = Path(tc["prefix"])
    rlibs = kernel_rlibs()
    hal_text = global_text(run([fp_gate.rust_llvm_tool("llvm-nm"), "-g", "-P", str(rlibs[HAL_CRATE])]).stdout)
    runtime_text = global_text(
        run([fp_gate.rust_llvm_tool("llvm-nm"), "-g", "-P", str(rlibs[RUNTIME_CRATE])]).stdout)
    builtins_path = rust_target_builtins()
    nm_tool = fp_gate.rust_llvm_tool("llvm-nm")
    classes = classify_unresolved(
        unresolved,
        kernel_runtime=runtime_text,
        upstream_runtime=defined_symbols(prefix / "lib/lean/libleanrt.a"),
        builtins=nm(builtins_path),
        builtins_weak=weak_definitions(run([nm_tool, "-g", "-P", str(builtins_path)]).stdout),
        hal=extern_symbols([REPO / (m.replace(".", "/") + ".lean") for m in package]),
        stdlib_externs=extern_symbols(
            [prefix / "src/lean" / (m.replace(".", "/") + ".lean") for m in stdlib]),
        header_calls=frozenset(header_libcalls(tc, flags)),
    )
    write_unresolved_report(classes)
    print(f"[6/8] symbols: one initializer per module, all resolved, no duplicate definition, "
          f"small allocator; {len(stdlib)} stdlib modules match the toolchain's objects; "
          f"{len(unresolved)} unresolved, every one attributed ("
          + ", ".join(f"{len(v)} {k}" for k, v in classes.items())
          + f") -> {UNRESOLVED_REPORT.relative_to(REPO)}")
    check_hal_providers(classes, hal_text, runtime_text)
    check_image_link_paths(HAL_BUILD_SCRIPT.read_text())
    initializer = unit_initializers({u: d for u, d in units.items()
                                     if member_module(u) == ROOT_MODULE})
    if sorted(initializer) != [module_initializer(package_c(ROOT_MODULE).read_text())]:
        raise Refused(f"the root object's initializer {sorted(initializer)} is not its C's")
    roots = [INIT_ALL[ROOT_MODULE], FORCE_ALL[ROOT_MODULE]] + exports
    reachable = reachable_unresolved(roots)
    check_reachable_provided(reachable, classes)
    # WS-ZA ZA5.13: the exerciser's archive and roots, linked by its image alone.
    ex_package = exerciser_modules(closure, staged_modules())
    build_package_c(ex_package)
    ex_sources = [(m, package_c(m)) for m in ex_package]
    parallel(lambda item: compile_one(item, tc, flags), ex_sources, jobs)
    build_archive(ex_package, tc, EXERCISER_ARCHIVE)
    ex_exports = sorted(set().union(*(entry_gate.lean_exports_in((REPO / (m.replace(".", "/") + ".lean")).read_text())
                                      for m in ex_package)))
    ex_reader_roots = ex_exports
    plans.update({m: module_init_plan(path.read_text()) for m, path in ex_sources})
    owner.update({module_initializer(path.read_text()): m for m, path in ex_sources})
    ex_order = init_order(EXERCISER_ROOT_MODULE, plans, owner)
    ex_live = settle_initialization(cells + cells_of(ex_sources), ex_order,
                                    [(reader_roots, ARCHIVE), (ex_reader_roots, EXERCISER_ARCHIVE)],
                                    EXERCISER_ROOT_MODULE, package_c(EXERCISER_ROOT_MODULE), tc, flags,
                                    ex_package, EXERCISER_ARCHIVE, already=set(live))
    diagnostic_census(ex_package)
    check_dropped_values(ex_package, {m: package_c(m) for m in ex_package}, tc, flags,
                         [ROOT_MODULE, EXERCISER_ROOT_MODULE])
    ex_units = nm(EXERCISER_ARCHIVE)
    check_exerciser_symbols(units, ex_units, len(ex_package))
    ex_initializer = unit_initializers({u: d for u, d in ex_units.items()
                                        if member_module(u) == EXERCISER_ROOT_MODULE})
    if sorted(ex_initializer) != [module_initializer(package_c(EXERCISER_ROOT_MODULE).read_text())]:
        raise Refused(f"the exerciser root object's initializer {sorted(ex_initializer)} is not its C's")
    ex_roots = [INIT_ALL[EXERCISER_ROOT_MODULE], FORCE_ALL[EXERCISER_ROOT_MODULE]] + ex_exports
    ex_reachable = reachable_unresolved(roots, [(EXERCISER_ROOTS_SCRIPT, ex_roots, EXERCISER_ARCHIVE)])
    check_reachable_provided(ex_reachable, classes)
    print(f"      exerciser: {len(ex_package)} module(s) beyond the kernel's closure "
          f"-> {EXERCISER_ARCHIVE.relative_to(REPO)}, no symbol shared with the kernel's archive; "
          f"its image's link adds its constant initializer, its force function and {len(ex_roots) - 2} export(s) and needs {len(ex_reachable)} "
          f"symbol(s), every one provided; roots -> {EXERCISER_ROOTS_SCRIPT.relative_to(REPO)}")
    check_runtime_githash(RUNTIME_ENVIRONMENT.read_text(), tc["githash"])
    print(f"[7/8] providers: the HAL's {RUST_TARGET} object code defines every allocator and hal "
          f"symbol ({len(classes['allocator'])} + {len(classes['hal'])}) and the Lean runtime's every "
          f"runtime symbol ({len(classes['runtime'])}); the link rooted at the live-constant initializer, the force function and {len(roots) - 2} "
          f"kernel export(s) needs {len(reachable)} symbol(s), every one provided; "
          f"the runtime's githash is the toolchain's; roots -> {ROOTS_SCRIPT.relative_to(REPO)}, "
          f"the file the kernel image links")
    status = fp_gate.check([ARCHIVE, EXERCISER_ARCHIVE], fp_gate.default_objdump())
    print("[8/8] FP/SIMD register operands: " + ("none" if status == 0 else "FOUND"))
    if status != 0:
        return status
    if tree_digest() != tree:
        print("FAIL: the working tree changed while the archive was built; "
              "no provenance record written, so the archive is stale")
        return 1
    PROVENANCE.write_text(json.dumps(provenance_record(tree), indent=1, sort_keys=True) + "\n")
    print(f"provenance -> {PROVENANCE.relative_to(REPO)}")
    return 0


# ---------------------------------------------------------------------------
# Self-test
# ---------------------------------------------------------------------------

_TC_CONFIG = "#pragma once\n#include <lean/version.h>\n\n#define LEAN_MIMALLOC\n\n\n#define LEAN_IS_STAGE0 0\n"
_SHIM_MIMALLOC = "/* c */\n#pragma once\n#include <stddef.h>\n#define MI_SMALL_SIZE_MAX 4096\nvoid mi_free(void * p);\n"
_LEAN_H = "#define LEAN_OBJECT_SIZE_DELTA 8\n#define LEAN_MAX_SMALL_OBJECT_SIZE 4096\n"


def _refused(fn, *args, **kwargs) -> bool:
    try:
        fn(*args, **kwargs)
    except Refused:
        return True
    return False


def _units(**objs: tuple[list[str], list[str]]) -> Symbols:
    return {f"lib.a[{name}.o]": (set(d), set(u)) for name, (d, u) in objs.items()}


def toolchain_fixture_failures(tc: dict[str, str]) -> list[str]:
    """The dropped-value check through the real tools, before any module compiles.

    The toolchain's clang, with the archive's own flags, on a fixture whose
    dropped `v___x_2_` holds the owned result of `l_owned`: it must be refused,
    and the same diagnostic over a scalar classified.  A join point's
    parameter `v___y_6_`, copied from locals, is classified by what those
    locals hold, and refused when one copy is of the function's parameter;
    `v___y_7_`, a copy of a global, owns no reference.  A build whose tools no longer
    let the check see that difference is refused."""
    failures: list[str] = []

    def expect(label: str, ok: bool) -> None:
        if not ok:
            failures.append(label)

    rets = {"l_flag": "u8", "l_unit": "void", "l_owned": "obj", "l_maybe": "tobj"}.get
    flags = compile_flags(tc)
    fixture = """#include <lean/lean.h>
lean_object* l_owned(lean_object*);
uint8_t l_flag(lean_object*);
extern lean_object* l_glob;
LEAN_EXPORT lean_object* l_f(lean_object* x_1) {
{
@DECL@ v___x_2_; uint8_t v___x_3_; lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___y_6_; lean_object* v___y_7_;
v___x_2_ = @CALL@(x_1);
v___x_3_ = l_flag(x_1);
v___x_4_ = lean_box(0);
v___x_5_ = lean_box(1);
if (lean_is_scalar(x_1)) { v___y_6_ = v___x_5_; } else { v___y_6_ = @COPY@; }
v___y_7_ = l_glob;
return x_1;
}
}
"""

    def fixture_classes(decl: str, call: str, copy: str = "v___x_5_") -> dict[str, str | None]:
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "fixture.c"
            source.write_text(fixture.replace("@DECL@", decl).replace("@CALL@", call).replace("@COPY@", copy))
            result = run([tc["clang"], *flags, "-c", str(source), "-o", str(Path(tmp) / "fixture.o")])
            counts, unexplained = classify_diagnostics(result.stderr)
            if unexplained or counts["unused-but-set-variable"] != 5:
                return {"diagnostics": f"{counts} {unexplained}"}
            instances = dropped_instances(result.stderr, source)
            facts = dropped_c_facts(source, tc, flags, {o: n for o, (_, n) in instances.items()})
            return {f["name"]: classify_dropped(instances[f["offset"]][0], f, rets)
                    for f in facts}

    got = fixture_classes("lean_object*", "l_owned")
    expect(f"fixture: an owned call's dropped result refused, its siblings classified ({got})",
           got == {"v___x_2_": None, "v___x_3_": "scalar", "v___x_4_": "boxed", "v___y_6_": "boxed",
                   "v___y_7_": "borrowed"})
    # The relation broken, the message kept: the same `variable 'v___x_2_' set but
    # not used`, once over a scalar the call returns and once over the heap
    # object.
    got = fixture_classes("uint8_t", "l_flag")
    expect(f"fixture: the same diagnostic over a scalar is classified ({got})",
           got == {"v___x_2_": "scalar", "v___x_3_": "scalar", "v___x_4_": "boxed", "v___y_6_": "boxed",
                   "v___y_7_": "borrowed"})
    # A copy of the parameter, whose value the function does not know.
    got = fixture_classes("uint8_t", "l_flag", "x_1")
    expect(f"fixture: a join-point parameter copied from the function's parameter is refused ({got})",
           got == {"v___x_2_": "scalar", "v___x_3_": "scalar", "v___x_4_": "boxed", "v___y_6_": None,
                   "v___y_7_": "borrowed"})
    return failures


def self_test() -> int:
    failures: list[str] = []
    checks = 0

    def expect(label: str, ok: bool) -> None:
        nonlocal checks
        checks += 1
        if not ok:
            failures.append(label)

    lake = ["SeLe4n", "SeLe4n.A"]
    good = ["Init.Prelude", "Std.Data.HashMap", "SeLe4n", "SeLe4n.A"]
    expect("a clean closure classifies",
           classify_closure(good, lake, {"SeLe4n.S"}) == (["SeLe4n", "SeLe4n.A"],
                                                         ["Init.Prelude", "Std.Data.HashMap"]))
    for label, closure, lake_mods in [
        ("the elaborator in the image", good + ["Lean.Elab"], lake),
        ("a package module Lake does not list", good + ["SeLe4n.B"], lake),
        ("a Lake module the elaborator does not reach", good, lake + ["SeLe4n.B"]),
        ("a staged module", good + ["SeLe4n.S"], lake + ["SeLe4n.S"]),
        ("a testing module", good + ["SeLe4n.Testing.X"], lake + ["SeLe4n.Testing.X"]),
        ("a module reported twice", good + ["Init.Prelude"], lake),
        ("no root", good[:2] + ["SeLe4n.A"], ["SeLe4n.A"]),
        ("a prefix that only resembles the package", good + ["SeLe4nX.A"], lake),
    ]:
        expect(f"closure refused: {label}", _refused(classify_closure, closure, lake_mods, {"SeLe4n.S"}))

    # WS-ZA ZA5.13: the exerciser archive beside the kernel's -- each case keeps
    # every symbol and breaks one relation.
    kernel_units: Symbols = {"K.c.o": ({"initialize_seLe4n_K", "l_k"}, set())}
    ex_good: Symbols = {"E.c.o": ({"initialize_seLe4n_E", "l_e"}, {"initialize_seLe4n_K", "l_k"})}
    expect("an exerciser archive beside the kernel's",
           not _refused(check_exerciser_symbols, kernel_units, ex_good, 1))
    for label, ex_units, count in [
        ("an exerciser symbol the kernel also defines",
         {"E.c.o": ({"initialize_seLe4n_E", "l_k"}, set())}, 1),
        ("an exerciser initializer referenced and defined nowhere",
         {"E.c.o": ({"initialize_seLe4n_E", "l_e"}, {"initialize_seLe4n_X"})}, 1),
        ("an exerciser module without its object", ex_good, 2),
        ("two exerciser objects defining one symbol",
         {"E.c.o": ({"initialize_seLe4n_E", "l_e"}, set()),
          "F.c.o": ({"initialize_seLe4n_F", "l_e"}, set())}, 2),
    ]:
        expect(f"exerciser archive refused: {label}",
               _refused(check_exerciser_symbols, kernel_units, ex_units, count))

    expect("the toolchain configuration is classified", not _refused(check_config, _TC_CONFIG))
    for label, tc_text in [
        ("toolchain adds an unclassified macro", _TC_CONFIG + "#define LEAN_NEW 1\n"),
        ("toolchain drops a classified macro", _TC_CONFIG.replace("#define LEAN_IS_STAGE0 0\n", "")),
        ("toolchain drops mimalloc", _TC_CONFIG.replace("#define LEAN_MIMALLOC\n", "")),
        ("toolchain gives mimalloc a value", _TC_CONFIG.replace("#define LEAN_MIMALLOC\n", "#define LEAN_MIMALLOC 0\n")),
        ("toolchain carries a conditional", _TC_CONFIG + "#ifdef X\n#endif\n"),
        ("a macro defined twice", _TC_CONFIG + "#define LEAN_IS_STAGE0 0\n"),
    ]:
        expect(f"config refused: {label}", _refused(check_config, tc_text))
    expect("the stand-in relation holds", not _refused(check_shim, set(SHIM_FILES), _LEAN_H, _SHIM_MIMALLOC))
    for label, files, lean_h, shim in [
        ("a config.h shim beside it", set(SHIM_FILES) | {"lean/config.h"}, _LEAN_H, _SHIM_MIMALLOC),
        ("no stand-in", set(), _LEAN_H, _SHIM_MIMALLOC),
        ("mimalloc's own small limit", set(SHIM_FILES), _LEAN_H, _SHIM_MIMALLOC.replace("4096", "1024")),
        ("lean.h's limit moves", set(SHIM_FILES), _LEAN_H.replace("4096", "8192"), _SHIM_MIMALLOC),
        ("an extra macro", set(SHIM_FILES), _LEAN_H, _SHIM_MIMALLOC + "#define MI_X 1\n"),
        ("the limit commented out", set(SHIM_FILES), _LEAN_H,
         _SHIM_MIMALLOC.replace("#define MI_SMALL_SIZE_MAX 4096", "// #define MI_SMALL_SIZE_MAX 4096")),
    ]:
        expect(f"stand-in refused: {label}", _refused(check_shim, files, lean_h, shim))
    expect("a define hidden in a comment is not a define",
           config_items("/* #define LEAN_MIMALLOC */\n// #define X\n")[0] == {})

    expect("module header read", header_module("// Lean compiler output\n// Module: Init.Core\n") == "Init.Core")
    expect("no header, no module", header_module("#include <lean/lean.h>\n") is None)

    parsed = parse_nm("A.o:\ninitialize_A T 0 10\nlean_alloc_small_object_core U 0 0\n\n"
                      "B.o:\ninitialize_B T 0 4\ninitialize_A U 0 0\n", "lib.a")
    expect("nm parsed per member", parsed == {"lib.a[A.o]#1": ({"initialize_A"}, {"lean_alloc_small_object_core"}),
                                              "lib.a[B.o]#2": ({"initialize_B"}, {"initialize_A"})})
    same_name = parse_nm("Grind.o:\ninitialize_Init_Grind T 0 1\n\n"
                         "Grind.o:\ninitialize_Init_Data_String_Grind T 0 1\n", "libInit.a")
    expect("two members with one name stay two units",
           len(same_name) == 2 and len(unit_initializers(same_name)) == 2)
    expect("a lone object is its own unit",
           parse_nm("initialize_A T 0 1\n", "A.o") == {"A.o": ({"initialize_A"}, set())})
    expect("an unreadable nm line refused", _refused(parse_nm, "garbage\n", "x"))
    expect("our member names are modules", member_module("lib.a[Init.Data.List.Basic.o]#3") == "Init.Data.List.Basic")

    base = dict(A=(["initialize_A", "f"], ["lean_alloc_small_object_core", "mi_free"]),
                B=(["initialize_B"], ["initialize_A", "f"]))
    expect("a sound archive passes, unresolved derived",
           check_archive_symbols(_units(**base), 2) == {"lean_alloc_small_object_core", "mi_free"})
    for label, units, count in [
        ("a missing module", _units(**base), 3),
        ("an initializer referenced and not defined",
         _units(A=base["A"], B=(["initialize_B"], ["initialize_C"])), 2),
        ("an object with no initializer", _units(A=base["A"], B=(["g"], [])), 2),
        ("an object with two initializers", _units(A=base["A"], B=(["initialize_B", "initialize_C"], [])), 2),
        ("a symbol defined twice", _units(A=base["A"], B=(["initialize_B", "f"], [])), 2),
        ("no small-allocator call", _units(A=(["initialize_A"], []), B=(["initialize_B"], [])), 2),
        ("a mimalloc reference", _units(A=base["A"], B=(["initialize_B"], ["mi_malloc"])), 2),
        ("the heap's call defined in the archive", _units(A=base["A"], B=(["initialize_B", "mi_free"], [])), 2),
    ]:
        expect(f"archive refused: {label}", _refused(check_archive_symbols, units, count))

    ours = _units(I=(["initialize_I", "l_x", "lean_force_once__c0"], []),
                  S=(["initialize_S", "l_y"], []))
    forces = {"initialize_I": {"lean_force_once__c0"}, "initialize_S": set()}
    host = {"libInit.a[I.o]": ({"initialize_I", "l_x"}, set()),
            "libStd.a[S.o]": ({"initialize_S", "l_y"}, set()),
            "libStd.a[T.o]": ({"initialize_T"}, set())}
    gc = ("removing unused section x/libk.a(M.o):(.text.lean_force_once__a)\n"
          "removing unused section x/libk.a(M.o):(.text.lean_force_once__b)\n"
          "removing unused section x/libk.a(M.o):(.text._init_b)\n")
    expect("a cell whose initializer the gc link kept is live, a removed one is not",
           live_from_gc_report([("M", "a"), ("M", "b")], gc) == [("M", "a")])
    expect("a cell whose force function the report never names refused",
           _refused(live_from_gc_report, [("M", "a"), ("N", "a")], gc))
    expect("a cell of another member is not read off this member's removal",
           _refused(live_from_gc_report, [("M", "a"), ("M2", "b")], gc))
    init_m = ("LEAN_EXPORT lean_object* initialize_M(uint8_t builtin) {\n"
              "lean_object * res;\n"
              "if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));\n"
              "_G_initialized = true;\n"
              "lean_initialize_runtime_module();\n"
              "res = initialize_A(builtin);\n"
              "if (lean_io_result_is_error(res)) return res;\n"
              "lean_dec_ref(res);\n"
              "l_x = _init_l_x();\n"
              "lean_mark_persistent(l_x);\n"
              "l_n = _init_l_n();\n"
              "res = l_initFn();\n"
              "if (lean_io_result_is_error(res)) return res;\n"
              "l_ref = lean_io_result_get_value(res);\n"
              "lean_mark_persistent(l_ref);\n"
              "lean_dec_ref(res);\n"
              "return lean_io_result_mk_ok(lean_box(0));\n"
              "}\n")
    imports, groups = module_init_plan(init_m)
    expect("an initializer reads as its imports and its constant groups, in order",
           imports == ["initialize_A"] and [(g.global_, g.io, len(g.lines)) for g in groups]
           == [("l_x", False, 2), ("l_n", False, 1), ("l_ref", True, 5)])
    for label, bad in [
        ("an unknown statement", init_m.replace("l_n = _init_l_n();", "l_n = 0;")),
        ("an action whose result is not released", init_m.replace("lean_dec_ref(res);\nreturn", "return")),
        ("a call without its result check", init_m.replace("res = initialize_A(builtin);\nif (lean_io_result_is_error(res)) return res;\n",
                                                           "res = initialize_A(builtin);\n")),
        ("a global initialized twice", init_m.replace("l_n = _init_l_n();", "l_x = _init_l_x();")),
        ("an initializer that brings up Lean's own runtime", init_m.replace("lean_initialize_runtime_module();", "lean_initialize();")),
    ]:
        expect(f"initializer refused: {label}", _refused(module_init_plan, bad))
    phased = ("LEAN_EXPORT lean_object* runtime_initialize_S(uint8_t builtin) {\n"
              "lean_object * res;\nres = runtime_initialize_A(builtin);\n"
              "if (lean_io_result_is_error(res)) return res;\nlean_dec_ref(res);\n"
              "l_r = _init_l_r();\nreturn lean_io_result_mk_ok(lean_box(0));\n}\n"
              "LEAN_EXPORT lean_object* meta_initialize_S(uint8_t builtin) {\n"
              "lean_object * res;\nl_m = _init_l_m();\nreturn lean_io_result_mk_ok(lean_box(0));\n}\n"
              "LEAN_EXPORT lean_object* initialize_S(uint8_t builtin) {\n"
              "lean_object * res;\nres = initialize_A(builtin);\n"
              "if (lean_io_result_is_error(res)) return res;\nlean_dec_ref(res);\n"
              "res = runtime_initialize_S(builtin);\n"
              "if (lean_io_result_is_error(res)) return res;\nlean_dec_ref(res);\n"
              "res = meta_initialize_S(builtin);\n"
              "if (lean_io_result_is_error(res)) return res;\nlean_dec_ref(res);\n"
              "return initialize_S(builtin);\n}\n")
    expect("a module-system initializer runs its runtime phase, then its compile-time phase",
           module_init_plan(phased) == (["initialize_A"], [ConstInit("l_r", ("l_r = _init_l_r();",), False),
                                                           ConstInit("l_m", ("l_m = _init_l_m();",), False)]))
    expect("a phase calling an initializer its module never ran refused",
           _refused(module_init_plan, phased.replace("runtime_initialize_A", "runtime_initialize_B")))
    g = lambda n: ConstInit(n, (f"{n} = _init_{n}();",), False)  # noqa: E731
    plans = {"R": (["initialize_B", "initialize_A"], [g("l_r")]), "A": ([], [g("l_a")]),
             "B": (["initialize_A"], [g("l_b")])}
    owner = {"initialize_R": "R", "initialize_A": "A", "initialize_B": "B"}
    expect("constants run imports first, depth first, each module once",
           [x.global_ for _, x in init_order("R", plans, owner)] == ["l_a", "l_b", "l_r"])
    expect("an import no compiled module defines refused",
           _refused(init_order, "R", {**plans, "B": (["initialize_C"], [])}, owner))
    order = [("M", g("l_a")), ("M", g("l_b")), ("N", g("l_c"))]
    report = ("removing unused section x/libk.a(M.o):(.text.lean_init_const__l_b)\n"
              "removing unused section x/libk.a(M.o):(.bss.l_b)\n"
              "removing unused section x/libk.a(N.o):(.text.lean_init_const__l_c)\n"
              "removing unused section x/libk.a(N.o):(.data.l_c)\n")
    expect("a constant whose global the link kept is live, its function already a root",
           [x.global_ for _, x in live_constants_from_gc_report(order, {"l_a"}, report)] == ["l_a"])
    expect("a constant whose function is neither a root nor reported removed refused",
           _refused(live_constants_from_gc_report, order, set(), report))
    expect("a global the report never names is live: a misread report initializes more",
           [x.global_ for _, x in live_constants_from_gc_report(
               order, {"l_a"}, report.replace("(M.o):(.bss.l_b)", "(M.o):(.sbss.l_b)"))] == ["l_a", "l_b"])
    wrapped = force_wrapper(Path("/s.c"), "static lean_once_cell_t l_c_once = LEAN_ONCE_CELL_INITIALIZER;\n"
                            "static lean_object* l_c;\nstatic lean_object* _init_l_c(void){\n" + init_m,
                            Path("/w.c"), ("lean_force_once_cells", ["lean_force_once__l_c"]),
                            ("lean_initialize_live_constants", [("lean_init_const__l_x", False),
                                                                ("lean_init_const__l_ref", True)]))
    expect("each cell gets its own force function, and the aggregate calls the live ones",
           "LEAN_EXPORT void lean_force_once__l_c(void) { (void)lean_obj_once(&l_c, &l_c_once, _init_l_c); }"
           in wrapped and "    lean_force_once__l_c();" in wrapped)
    expect("each constant gets its own function running the generator's lines",
           "LEAN_EXPORT void lean_init_const__l_x(void) {\nl_x = _init_l_x();\nlean_mark_persistent(l_x);\n}"
           in wrapped and "LEAN_EXPORT lean_object* lean_init_const__l_ref(void) {\nlean_object * res;\nres = l_initFn();"
           in wrapped)
    expect("the image's initializer runs the live constants and checks an action's result",
           "LEAN_EXPORT lean_object* lean_initialize_live_constants(void) {\nlean_object * res;\n"
           "lean_init_const__l_x();\nres = lean_init_const__l_ref();\n"
           "if (lean_io_result_is_error(res)) return res;\nlean_dec_ref(res);\n"
           "return lean_io_result_mk_ok(lean_box(0));\n}" in wrapped
           and "lean_init_const__l_n();" not in wrapped)
    expect("matching stdlib passes",
           not _refused(check_stdlib_fidelity, ours, host, {"initialize_I", "initialize_S"}, forces))
    expect("a stdlib module without a cell's force function refused",
           _refused(check_stdlib_fidelity, _units(I=(["initialize_I", "l_x"], []), S=(["initialize_S", "l_y"], [])),
                    host, {"initialize_I", "initialize_S"}, forces))
    expect("a force function for no cell is drift",
           _refused(check_stdlib_fidelity, ours, host, {"initialize_I", "initialize_S"},
                    {"initialize_I": set(), "initialize_S": set()}))
    drift = dict(host)
    drift["libStd.a[S.o]"] = ({"initialize_S", "l_y", "l_z"}, set())
    expect("stdlib drift refused",
           _refused(check_stdlib_fidelity, ours, drift, {"initialize_I", "initialize_S"}, forces))
    expect("a stdlib module the toolchain lacks refused",
           _refused(check_stdlib_fidelity, ours, {k: v for k, v in host.items() if "I.o" not in k},
                    {"initialize_I", "initialize_S"}, forces))

    counts, other = classify_diagnostics(
        "a.c:1:2: warning: variable 'v___x_14_' set but not used [-Wunused-but-set-variable]\n"
        "b.c:3:4: warning: unused variable 'res' [-Wunused-variable]\n"
        "2 warnings generated.\n")
    expect("the generator's two shapes are classified",
           counts == {"unused-but-set-variable": 1, "unused-variable": 1, STATIC_ALIAS: 0} and not other)
    with tempfile.TemporaryDirectory() as scratch:
        src = Path(scratch) / "m.c"
        src.write_text("static const lean_object* l_c___closed__0 = (const lean_object*)&l_c___closed__0_value;\n"
                       "static const lean_object* l_c___closed__1 = (const lean_object*)&l_c___closed__0_value;\n"
                       "static lean_object* l_c___closed__2 = (lean_object*)&l_c___closed__2_value;\n")
        alias = f"{src}:1:27: warning: unused variable 'l_c___closed__0' [-Wunused-variable]"
        counts, other = classify_diagnostics(alias + "\n")
        expect("an unused static closed-term alias is its own shape",
               counts[STATIC_ALIAS] == 1 and not other)
        expect("an alias is no dropped value", dropped_instances(alias + "\n", src) == {})
        for label, line in [
            ("an alias of another variable's object",
             f"{src}:2:27: warning: unused variable 'l_c___closed__1' [-Wunused-variable]"),
            ("a mutable alias", f"{src}:3:21: warning: unused variable 'l_c___closed__2' [-Wunused-variable]"),
            ("the message names another variable",
             f"{src}:1:27: warning: unused variable 'l_c___closed__1' [-Wunused-variable]"),
            ("the line is past the file", f"{src}:9:1: warning: unused variable 'l_c___closed__0' [-Wunused-variable]"),
            ("another flag on the alias line",
             f"{src}:1:27: warning: unused variable 'l_c___closed__0' [-Wunused-const-variable]"),
        ]:
            expect(f"static alias refused: {label}", bool(classify_diagnostics(line)[1]))
    for label, line in [
        ("a named variable set but not used",
         "a.c:1:2: warning: variable 'count' set but not used [-Wunused-but-set-variable]"),
        ("an unused variable other than the initializer's",
         "a.c:1:2: warning: unused variable 'v___x_3_' [-Wunused-variable]"),
        ("any other diagnostic", "a.c:1:2: warning: implicit conversion loses precision [-Wshorten-64-to-32]"),
        ("a generator shape reported as an error",
         "a.c:1:2: error: variable 'v___x_1_' set but not used [-Werror,-Wunused-but-set-variable]"),
        ("an unparsed diagnostic line", "fatal error: too many errors emitted"),
        ("a note", "a.c:1:2: note: declared here"),
        ("a summary that also counts errors", "1 warning and 1 error generated."),
    ]:
        expect(f"diagnostic refused: {label}", bool(classify_diagnostics(line)[1]))

    # The dropped-value check: each class, each refusal, and the relation
    # broken under an unchanged diagnostic.
    def fact(ctype, assigns, name="v___x_2_"):
        return {"function": "l_f", "name": name, "offset": 0, "ctype": ctype, "assigns": assigns}
    rets = {"l_flag": "u8", "l_unit": "void", "l_owned": "obj", "l_maybe": "tobj"}.get
    obj, bset = "lean_object *", "unused-but-set-variable"
    for label, args, want in [
        ("a C scalar", (bset, fact("unsigned char", [("call", "l_flag")]), rets), "scalar"),
        ("a lean_box", (bset, fact(obj, [("call", "lean_box")]), rets), "boxed"),
        ("a lean_box read back from the cache as a list", (bset, fact(obj, [["call", "lean_box"]]), rets), "boxed"),
        ("a call whose IR result is unit", (bset, fact(obj, [("call", "l_unit")]), rets), "unboxed-call"),
        ("a lean_box or a unit call", (bset, fact(obj, [("call", "lean_box"), ("call", "l_unit")]), rets),
         "unboxed-call"),
        ("the initializer's unassigned res", ("unused-variable", fact(obj, [], "res"), rets), "unset"),
        ("a call returning an owned object", (bset, fact(obj, [("call", "l_owned")]), rets), None),
        ("a unit call beside an owned one", (bset, fact(obj, [("call", "l_unit"), ("call", "l_owned")]), rets),
         None),
        ("a call whose IR result may be an object", (bset, fact(obj, [("call", "l_maybe")]), rets), None),
        ("a callee the IR does not know", (bset, fact(obj, [("call", "l_unknown")]), rets), None),
        ("a closure application the IR does not type", (bset, fact(obj, [("call", "lean_apply_2")]), rets), None),
        ("another variable", (bset, fact(obj, [("var", "v___x_9_")]), rets), None),
        ("another pointer type", (bset, fact("lean_ctor_object *", [("call", "lean_box")]), rets), None),
        ("an assignment of another form", (bset, fact(obj, [("other", "ConditionalOperator")]), rets), None),
        ("a set-but-unused variable never assigned", (bset, fact(obj, []), rets), None),
        ("an unused variable that is assigned", ("unused-variable", fact(obj, [("call", "lean_box")], "res"),
                                                 rets), None),
    ]:
        expect(f"dropped value: {label}", classify_dropped(*args) == want)
    # Borrowed reads, globals and closure applications, each against its
    # relation broken.
    borrowed = frozenset({"lean_array_fget_borrowed"})
    aps = {"2": ["tagged"], "3": ["tagged", "obj"]}.get
    def apfact(assigns, applies):
        return dict(fact(obj, assigns), applies=applies)
    for label, args, want in [
        ("a borrowed array read", (bset, fact(obj, [("call", "lean_array_fget_borrowed")]), rets, aps, borrowed),
         "borrowed"),
        ("a copy of a global", (bset, fact(obj, [("global", "l_g")]), rets, aps, borrowed), "borrowed"),
        ("a borrowed read beside a unit call",
         (bset, fact(obj, [("global", "l_g"), ("call", "l_unit")]), rets, aps, borrowed), "unboxed-call"),
        ("a closure application the IR types tagged, once each",
         (bset, apfact([("call", "lean_apply_2")], {"2": 1}), rets, aps, borrowed), "unboxed-apply"),
        ("a borrowed read not in the confirmed set",
         (bset, fact(obj, [("call", "lean_array_fget_borrowed")]), rets, aps, frozenset()), None),
        ("more C applications than IR bindings",
         (bset, apfact([("call", "lean_apply_2")], {"2": 2}), rets, aps, borrowed), None),
        ("an application the IR binds as an object among others",
         (bset, apfact([("call", "lean_apply_3")], {"3": 2}), rets, aps, borrowed), None),
        ("an application of an arity the IR does not bind",
         (bset, apfact([("call", "lean_apply_4")], {"4": 1}), rets, aps, borrowed), None),
        ("a global beside an owned call",
         (bset, fact(obj, [("global", "l_g"), ("call", "l_owned")]), rets, aps, borrowed), None),
    ]:
        expect(f"dropped value: {label}", classify_dropped(*args) == want)
    good_h = ("static inline b_lean_obj_res lean_array_get_core(b_lean_obj_arg o, size_t i) {\n"
              "    return lean_to_array(o)->m_data[i];\n}\n"
              "static inline lean_obj_res lean_array_fget_borrowed(b_lean_obj_arg a, b_lean_obj_arg i) {\n"
              "    return lean_array_get_core(a, lean_unbox(i));\n}\n"
              "static inline b_lean_obj_res lean_ctor_get(b_lean_obj_arg o, unsigned i) {\n"
              "    assert(i < lean_ctor_num_objs(o));\n    return lean_ctor_obj_cptr(o)[i];\n}\n")
    expect("lean.h's borrowed reads confirmed",
           not _refused(borrowed_results, good_h)
           and borrowed_results(good_h) == frozenset(BORROWED_RESULT_CANDIDATES))
    expect("a borrowed read that takes a reference refused",
           _refused(borrowed_results, good_h.replace("    return lean_to_array(o)->m_data[i];",
                                                     "    lean_inc(o);\n    return lean_to_array(o)->m_data[i];")))
    expect("a borrowed read that calls out refused",
           _refused(borrowed_results, good_h.replace("lean_array_get_core(a, lean_unbox(i))",
                                                     "lean_array_get_panic(a)")))
    expect("a borrowed read lean.h no longer defines refused",
           _refused(borrowed_results, good_h.replace("lean_ctor_get(", "lean_ctor_get_x(")))

    # The same check through the real tools runs where the tools are: at the
    # start of every archive build (`toolchain_fixture_failures`), since Tier 0
    # has no Lean toolchain.

    bi = {"cb": ({"__adddf3", "sin", "pow"}, set())}
    got = classify_unresolved({"lean_alloc_small_object_core", "lean_inc", "__adddf3", "ffi_x", "sin", "lean_io_x"},
                              kernel_runtime={"lean_inc", "ffi_x"}, upstream_runtime={"lean_inc", "lean_io_x"},
                              builtins=bi, builtins_weak={"pow"}, hal={"ffi_x"},
                              stdlib_externs={"sin", "cosh"})
    expect("each unresolved symbol goes to its first provider",
           got == {"allocator": ["lean_alloc_small_object_core"], "hal": ["ffi_x"], "runtime": ["lean_inc"],
                   "compiler-builtins": ["__adddf3", "sin"], "unreachable": ["lean_io_x"]})
    kw = dict(kernel_runtime=set(), upstream_runtime=set(), builtins={}, builtins_weak=set(),
              hal=set(), stdlib_externs=set())
    expect("an unattributed symbol refused", _refused(classify_unresolved, {"memcpy"}, **kw))
    expect("a library call lean.h lowers to is upstream, so unreachable",
           classify_unresolved({"fmaximum_num"}, **kw, header_calls=frozenset({"fmaximum_num"}))
           == {"allocator": [], "hal": [], "runtime": [], "compiler-builtins": [], "unreachable": ["fmaximum_num"]})
    expect("a library call lean.h does not make refused",
           _refused(classify_unresolved, {"fmaximum_num"}, **kw, header_calls=frozenset({"fminimum_num"})))
    expect("a HAL symbol the upstream runtime also defines refused",
           _refused(classify_unresolved, {"ffi_x"}, **{**kw, "upstream_runtime": {"ffi_x"}, "hal": {"ffi_x"}}))
    expect("a HAL symbol compiler_builtins also defines refused",
           _refused(classify_unresolved, {"ffi_x"}, **{**kw, "builtins": {"cb": ({"ffi_x"}, set())},
                                                        "hal": {"ffi_x"}}))
    pow_kw = {**kw, "kernel_runtime": {"pow"}, "builtins": {"cb": ({"pow"}, set())}}
    expect("the kernel runtime overrides a weak libm pow",
           not _refused(classify_unresolved, {"pow"}, **{**pow_kw, "builtins_weak": {"pow"}}))
    expect("a strong compiler_builtins pow is a duplicate, refused",
           _refused(classify_unresolved, {"pow"}, **pow_kw))
    expect("a kernel runtime function compiler_builtins also defines weakly is refused unless named",
           _refused(classify_unresolved, {"sin"}, **{**kw, "kernel_runtime": {"sin"},
                                                       "builtins": {"cb": ({"sin"}, set())},
                                                       "builtins_weak": {"sin"}}))
    expect("weak bindings are read", weak_definitions("pow W 0 8\nsin T 0 8\nx V 0 8\n") == {"pow", "x"})
    expect("the link's undefined-symbol report is read",
           LINK_UNDEFINED.findall("ld.lld: error: undefined symbol: lean_apply_1\n>>> referenced by x.o")
           == ["lean_apply_1"])
    good = 'pub const LEAN_GITHASH: &str = "abc123";\n'
    expect("the runtime githash matching the toolchain passes",
           not _refused(check_runtime_githash, good, "abc123"))
    expect("a stale runtime githash is refused", _refused(check_runtime_githash, good, "def456"))
    expect("a githash only mentioned in a comment is refused",
           _refused(check_runtime_githash, '// pub const LEAN_GITHASH: &str = "abc123";\n', "abc123"))
    expect("a reachable symbol no provider defines is refused",
           _refused(check_reachable_provided, {"lean_io_x"}, got))
    expect("a reachable symbol the census never saw is refused",
           _refused(check_reachable_provided, {"lean_new"}, got))
    expect("a reachable set every provider covers passes",
           not _refused(check_reachable_provided, {"lean_inc", "ffi_x", "__adddf3"}, got))

    nm_out = ("lib.rmeta:\nx.rcgu.o:\nlean_alloc_small_object_core T 0 160\nmi_free T 0 8\n"
              "ffi_x T 0 4\nffi_data D 0 8\nffi_ref U\n")
    expect("only global text symbols are providers", global_text(nm_out) ==
           {"lean_alloc_small_object_core", "mi_free", "ffi_x"})
    provided = global_text(nm_out)
    runtime = {"lean_apply_1"}
    called = {"allocator": ["lean_alloc_small_object_core"], "hal": ["ffi_x"], "runtime": ["lean_apply_1"]}
    expect("a HAL and a runtime that define their classes pass",
           not _refused(check_hal_providers, called, provided, runtime))
    for label, classes, text, rt in [
        ("a hal symbol the HAL does not define", {**called, "hal": ["ffi_x", "ffi_y"]}, provided, runtime),
        ("a hal symbol the HAL defines only as data", {**called, "hal": ["ffi_data"]}, provided, runtime),
        ("an allocator call the HAL does not define", called, provided - {"lean_alloc_small_object_core"},
         runtime),
        ("an allocator entry no object calls but the runtime will", called, provided - {"mi_free"}, runtime),
        ("a runtime symbol the runtime does not define", {**called, "runtime": ["lean_apply_2"]}, provided,
         runtime),
        ("a runtime symbol only the HAL defines", {**called, "runtime": ["ffi_x"]}, provided, runtime),
        ("a hal symbol only the runtime defines", {**called, "hal": ["lean_apply_1"]}, provided, runtime),
    ]:
        expect(f"providers refused: {label}", _refused(check_hal_providers, classes, text, rt))

    roots = ["lean_initialize_live_constants", "lean_kernel_main", "lean_per_core_timer_tick"]
    expect("the roots script round-trips", parse_roots_script(render_roots_script(roots)) == roots)
    for label, bad in [("no roots", []), ("a repeated root", roots + roots[:1]),
                       ("a root that is not a C identifier", roots + ["x) INPUT(y"])]:
        expect(f"rendering refused: {label}", _refused(render_roots_script, bad))
    rendered = render_roots_script(roots)
    for label, text in [
        ("a second linker command", rendered + "INPUT(libfake.a)\n"),
        ("no EXTERN at all", rendered.replace("EXTERN(", "(")),
        ("an empty EXTERN", ROOTS_HEADER + "EXTERN()\n"),
        ("a repeated root", rendered.replace("lean_per_core_timer_tick", "lean_kernel_main")),
    ]:
        expect(f"the roots script refused: {label}", _refused(parse_roots_script, text))
    try:
        check_image_link_paths(HAL_BUILD_SCRIPT.read_text())
        expect("build.rs links the files this builder writes", True)
    except Refused as exc:
        expect(f"build.rs links the files this builder writes ({exc})", False)
    live_rs = HAL_BUILD_SCRIPT.read_text()
    for label, text in [
        ("a moved archive directory", live_rs.replace(
            'LEAN_ARCHIVE_DIR: &str = ".lake/', 'LEAN_ARCHIVE_DIR: &str = "build/.lake/')),
        ("a renamed roots script", live_rs.replace('"libsele4n.roots.ld"', '"roots.ld"')),
        ("the constants gone", BUILD_RS_CONST.sub("", live_rs)),
    ]:
        expect(f"image link paths refused: {label}", _refused(check_image_link_paths, text))

    expect("the probe asks the elaborator for the header's module names of the root",
           "env.header.moduleNames" in CLOSURE_PROBE_TEMPLATE
           and "module := `@ROOT@" in CLOSURE_PROBE_TEMPLATE)
    expect("the compile is soft-float and freestanding",
           {"-mgeneral-regs-only", "-mabi=aapcs-soft", "-ffreestanding", "-nostdlibinc", "-Werror"}
           <= set(compile_flags({"prefix": "/t"})))

    then = {"tree": "t1", "outputs": {"libsele4n.a": "x"}}
    expect("an unchanged tree is fresh", stale_entries(then, json.loads(json.dumps(then))) == [])
    expect("the record holds the tree read before the build, not the tree's now",
           provenance_record("before")["tree"] == "before")
    expect("a changed tree is stale", stale_entries(then, {**then, "tree": "t2"}) == ["<working tree>"])
    expect("a tree git cannot name is never fresh",
           stale_entries({**then, "tree": None}, {**then, "tree": None}) != [])
    expect("a rebuilt archive is stale against the old record", stale_entries(
        then, {**then, "outputs": {"libsele4n.a": "y"}}) == ["libsele4n.a"])
    expect("an empty record is never fresh", stale_entries({}, then) != [])
    expect("a record of an absent output is never fresh", stale_entries(
        {"tree": "t", "outputs": {"libsele4n.a": None}},
        {"tree": "t", "outputs": {"libsele4n.a": None}}) != [])
    stamp_tc = {"githash": "g", "clang": "c"}
    expect("the object cache is keyed on the headers",
           object_cache_stamp(stamp_tc, ["-O2"], {"h.h": "a"})
           != object_cache_stamp(stamp_tc, ["-O2"], {"h.h": "b"}))
    expect("every shim header keys the object cache",
           all(str(h.relative_to(REPO)) in header_digests()
               for h in SHIM_INCLUDE.rglob("*") if h.is_file()))
    expect("the forced primitives header keys the object cache",
           str(PRIMITIVES_HEADER.relative_to(REPO)) in header_digests())
    live_tree = tree_digest()
    expect("git names this working tree", isinstance(live_tree, str) and len(live_tree) >= 40)
    expect("the tree's name is stable", tree_digest() == live_tree)

    for failure in failures:
        print(f"FAIL self-test: {failure}")
    if failures:
        return 1
    print(f"build_lean_aarch64_archive self-test: {checks} cases passed")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--check-fresh", action="store_true",
                        help="refuse unless the archive was built from the current tree")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    args = parser.parse_args()
    if args.self_test:
        return self_test()
    if args.check_fresh:
        return check_fresh()
    try:
        return build(max(1, args.jobs))
    except (Refused, fp_gate.Unreadable) as exc:
        print(f"FAIL: {exc}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
