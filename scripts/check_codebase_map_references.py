#!/usr/bin/env python3
"""Every `called` entry of the code map resolves a name as Lean's elaborator did.

`docs/codebase_map.json` is generated from source text (`lean_declarations.py`),
because Tier 0 regenerates it before anything is built.  Text can stand in for
Lean's name resolution only where it decides the same answer, and two of the
reader's old resolutions did not: a dot shorthand (`.of_eq`) matched to the one
declaration of that leaf under a type the caller's text mentions, where Lean
resolves it by the expected type; and a private name declared in two modules
written as one full name.  WS-SX SX57 (D77) made the reader leave a name
unresolved where the text does not decide it, and write a private target under
Lean's own name for it, `_private.<Module>.0.<full name>`.

This gate holds the reader to the elaborator, occurrence by occurrence.
Lean's server index (the `.ilean` file `lake build` writes beside each
module's `.olean`) records each identifier the elaborator resolved: where it
starts and the constant (or local) it resolved to.  The reader reports where
each of its references starts (`references(..., sites)`); at every such place
where the index records a resolution, the reader's name must be that constant,
read through the map's convention that a constructor, a field or a constant
generated from one (`Foo.mk.inj`) stands for its type.  A place where the index
records a local, or another constant, is a disagreement.

A place where the index records nothing is text the elaborator did not run
(an alternative of `first` after one that succeeded) and the gate reports how
many such sites there are rather than judging them: the name there is resolved
by the same rule as everywhere else, and nothing records what Lean would have
answered.

The converse is not asked: the map is text, so it does not see what
elaboration adds (instances found by unification, the simp set, `deriving`
output), and a name the reader leaves unresolved is absent by design.

The gate builds every module it reads first (`lake build <module>:olean`,
which writes the `.ilean` too), since the default targets leave some out;
`--no-build` skips that for a tree already built.

Fail closed: a module with no `.ilean` (the tree is not built), an `.ilean` of
a version this reader does not know, a committed map that is not the reader's
output, or a run that matched no site fails.

`--self-test` compiles two planted modules with `lean` and checks the reader
and this comparison on them: a pair of same-named private theorems, which must
stay two targets, and a dot shorthand `.of_eq` with two candidate types, which
the text must leave unresolved; then it breaks each relation (the twins
swapped, the shorthand given the other candidate) and requires the comparison
to fail.

Usage:
    scripts/check_codebase_map_references.py [--no-build] [--map FILE] [--limit N]
    scripts/check_codebase_map_references.py --self-test
"""
from __future__ import annotations

import argparse
import json
import re
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(Path(__file__).resolve().parent))

import generate_codebase_map as gcm  # noqa: E402

ILEAN_VERSIONS = {6}
TYPE_KINDS = {"structure", "inductive", "class"}
# Constants Lean generates from a declaration, by their last component; a
# reference to one is read as a reference to the declaration it comes from.
GENERATED = {"inj", "injEq", "sizeOf_spec", "noConfusion", "noConfusionType", "rec", "recOn",
             "casesOn", "below", "brecOn", "binductionOn", "ibelow", "ctorIdx", "eq_def",
             "induct", "mk", "ext", "ext_iff", "elim"}


# Equation lemmas `f.eq_1`, `f.eq_2`, … that `simp [f]`/`rw [f]` elaborate to.
EQN = re.compile(r"eq_\d+|eq_unfold")


def lean_name(module: str, full: str, private: bool) -> str:
    """The constant Lean names a declaration by."""
    return f"_private.{module}.0.{full}" if private else full


def code_point_column(line: str, units: int) -> int:
    """The code point column of UTF-16 column `units` on `line`: the index
    records LSP positions, which count UTF-16 code units, while the reader
    counts code points, and the two part at the first character outside the
    Basic Multilingual Plane."""
    seen = 0
    for i, ch in enumerate(line):
        if seen >= units:
            return i
        seen += 2 if ord(ch) > 0xFFFF else 1
    return len(line) + (units - seen)


def read_index(path: Path, text: str) -> dict[tuple[int, int], set[str]]:
    """What the elaborator resolved at each place in the module whose source
    is `text`: 1-based line, 0-based code point column -> constants (`#local`
    for a local variable)."""
    lines = text.split("\n")
    data = json.loads(path.read_text())
    if data.get("version") not in ILEAN_VERSIONS:
        raise SystemExit(f"{path}: .ilean version {data.get('version')!r} is not one this gate reads")
    at: dict[tuple[int, int], set[str]] = {}
    items = data["references"]
    for ident, info in zip(items[0::2], items[1::2]):
        if not isinstance(ident, list) or not ident:
            continue
        target = ident[2] if ident[0] == 0 else "#local"
        places = list(info.get("usages", ()))
        if info.get("definition"):
            places.append(info["definition"])
        for r in places:
            line = lines[r[0]] if r[0] < len(lines) else ""
            at.setdefault((r[0] + 1, code_point_column(line, r[1])), set()).add(target)
    return at


def readings(name: str, kinds: dict[str, str]) -> set[str]:
    """The names the map may record a reference to constant `name` under.

    A constant the map lists (`kinds` has it) is recorded under its own name
    only.  One it does not list, a constructor, a field or a constant the
    elaborator generates, is recorded as the declaration it belongs to."""
    out = {name}
    work = [name]
    while work:
        n = work.pop()
        if n in kinds:
            continue               # a listed declaration: its own name, nothing else
        if n.startswith("_private."):
            # `_private.<Module>.0.T.mk`: a private constructor of a public
            # type is recorded as the type.
            prefix, base = n.split(".0.", 1) if ".0." in n else ("", n)
            if "." in base:
                parent, last = base.rsplit(".", 1)
                private_parent = f"{prefix}.0.{parent}"
                if kinds.get(private_parent) in TYPE_KINDS and private_parent not in out:
                    out.add(private_parent)      # a member of a private type
                    work.append(private_parent)
                elif (kinds.get(parent) in TYPE_KINDS or last in GENERATED) and parent not in out:
                    out.add(parent)              # a private member of a public type
                    work.append(parent)
            continue
        if "." not in n:
            continue
        parent, last = n.rsplit(".", 1)
        if (kinds.get(parent) in TYPE_KINDS or last in GENERATED or EQN.fullmatch(last)) \
                and parent not in out:
            out.add(parent)
            work.append(parent)
    return out


def compare(by_module: dict, build: Path, kinds: dict[str, str], texts: dict[str, str],
            called: dict | None = None) -> dict:
    """Hold the reader's sites (`build_declarations(..., sites=True)`) to the
    `.ilean` files under `build`.  `kinds` maps Lean's name of each declaration
    to its kind and `texts` each module's source; `called`, when given, is a map's recorded `called` per
    `(module, full name, line)`, which must be what the sites produce."""
    out = {"missing": [], "stale": [], "bad": [], "matched": 0, "unelaborated": 0}
    for module, decls in by_module.items():
        path = build.joinpath(*module.split(".")).with_suffix(".ilean")
        if not path.is_file():
            out["missing"].append(module)
            continue
        at = read_index(path, texts[module])
        for full, private, line, sites in decls:
            if called is not None:
                recorded = called.get((module, full, line))
                own = {full, lean_name(module, full, private), "sorryAx"}
                if recorded is None or {n for _, _, n in sites} - own != recorded - own:
                    out["stale"].append(f"{module}:{line} {full}")
            for sl, sc, n in sites:
                resolved = at.get((sl, sc))
                if not resolved:
                    out["unelaborated"] += 1
                    continue
                if any(n in readings(r, kinds) for r in resolved):
                    out["matched"] += 1
                    continue
                out["bad"].append(f"{module}:{sl}:{sc} in {lean_name(module, full, private)}: "
                                  f"map {n}, Lean {', '.join(sorted(resolved))}")
    return out


def kinds_of(modules: list[dict]) -> dict[str, str]:
    """Lean's name of each declaration of a map's `modules` -> its kind."""
    return {lean_name(m["module"], d["full_name"], bool(d.get("private"))): d["kind"]
            for m in modules for d in m["declarations"] if d.get("full_name")}


FIXTURES = {
    "Fix.A": """namespace Fix

private theorem twin : True := trivial

theorem useA : True := twin

structure X where
  n : Nat

structure Y where
  n : Nat

def X.of_eq (n : Nat) : X := ⟨n⟩

def Y.of_eq (n : Nat) : Y := ⟨n⟩

end Fix
""",
    "Fix.B": """import Fix.A

namespace Fix

private theorem twin : True := trivial

theorem useB : True := twin

def pickX : X := .of_eq 1

def pickY : Y := Y.of_eq 2

def readX (h : X) : Nat := h.n

def shadow (x : X) : Nat := (fun (x : Y) => x.n) ⟨1⟩ + x.n

def alias : Nat :=
  let X := Y
  let x : X := ⟨1⟩
  x.n

def 𝒜 : Nat := 2

def wide : Nat := 𝒜 + 𝒜.succ

def _root_.Prod.n (p : X × X) : Nat := p.1.n

def pair (x : X × X) : Nat := x.n

def leaf : Nat := 0

namespace Inner

mutual
def caller : Nat := leaf
def leaf : Nat := 1
end

end Inner

end Fix
""",
}


def self_test() -> int:
    """Plant the two cases the reader once got wrong, then break each."""
    lean = shutil.which("lean")
    if lean is None:
        print("FAIL: self-test needs `lean` on PATH (source ~/.elan/env)")
        return 1
    failures: list[str] = []
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for module, text in FIXTURES.items():
            src = root.joinpath(*module.split(".")).with_suffix(".lean")
            out = root / "out" / src.relative_to(root)
            src.parent.mkdir(parents=True, exist_ok=True)
            out.parent.mkdir(parents=True, exist_ok=True)
            src.write_text(text, encoding="utf-8")
            done = subprocess.run(
                [lean, "-R", str(root), "-o", str(out.with_suffix(".olean")),
                 "-i", str(out.with_suffix(".ilean")), str(src)],
                cwd=root, env={**os.environ, "LEAN_PATH": str(root / "out")},
                capture_output=True, text=True)
            if done.returncode != 0:
                print(f"FAIL: planted module {module} does not compile:\n{done.stdout}{done.stderr}")
                return 1
        build = root / "out"
        by_module = gcm.build_declarations(dict(FIXTURES), sites=True)
        kinds = {lean_name(m, d.full_name, d.private): d.kind
                 for m, decls in gcm.build_declarations(dict(FIXTURES)).items()
                 for d in decls if d.full_name}
        site_names = {(m, full): {n for _, _, n in sites}
                      for m, decls in by_module.items() for full, _, _, sites in decls}

        def expect(ok: bool, what: str) -> None:
            if not ok:
                failures.append(what)

        r = compare(by_module, build, kinds, FIXTURES)
        expect(not r["missing"] and not r["bad"] and r["matched"] >= 4,
               f"the planted modules disagree with their index: {r}")
        expect("_private.Fix.A.0.Fix.twin" in site_names[("Fix.A", "Fix.useA")],
               "useA's private twin is not written under Lean's name for it")
        expect("_private.Fix.B.0.Fix.twin" in site_names[("Fix.B", "Fix.useB")],
               "useB's private twin is not written under Lean's name for it")
        expect(not any("of_eq" in n for n in site_names[("Fix.B", "Fix.pickX")]),
               "the dot shorthand `.of_eq` was resolved without its expected type")
        expect("Fix.Y.of_eq" in site_names[("Fix.B", "Fix.pickY")],
               "the qualified `Y.of_eq` was not resolved")
        expect("Fix.X" in site_names[("Fix.B", "Fix.readX")],
               "the field `h.n` of a binder stated as `X` was not resolved")

        shadow_sites = [site for m, decls in by_module.items() if m == "Fix.B"
                        for full, _, _, sites in decls if full == "Fix.shadow" for site in sites]
        expect(not any(col > 40 for _, col, _ in shadow_sites),
               "a field access on a shadowed binder was resolved by a type it may not have")
        alias_sites = [site for m, decls in by_module.items() if m == "Fix.B"
                       for full, _, _, sites in decls if full == "Fix.alias" for site in sites]
        expect(not any(n == "Fix.X" for _, _, n in alias_sites),
               "a type written as a local alias was resolved to the global type it shadows")
        def names_in(full: str) -> set[str]:
            return {n for m, decls in by_module.items() if m == "Fix.B"
                    for f, _, _, sites in decls if f == full for _, _, n in sites}

        expect(not any(col > 20 for m, decls in by_module.items() if m == "Fix.B"
                       for f, _, _, sites in decls if f == "Fix.pair" for _, col, _ in sites),
               "a field of a product-typed binder was resolved against the product's first factor")
        expect("Fix.Inner.leaf" in names_in("Fix.Inner.caller")
               and "Fix.leaf" not in names_in("Fix.Inner.caller"),
               "a mutual peer declared later was not in scope from an earlier one")
        wide = [(ln, col) for m, decls in by_module.items() if m == "Fix.B"
                for full, _, _, sites in decls if full == "Fix.wide" for ln, col, _ in sites]
        index = read_index(build / "Fix" / "B.ilean", FIXTURES["Fix.B"])
        expect(len(wide) >= 2 and all(site in index for site in wide),
               "a reference after a character outside the BMP missed its index entry")

        def planted(module: str, full: str, edit) -> dict:
            return {m: [(f, p, ln, edit(sites) if (m, f) == (module, full) else sites)
                        for f, p, ln, sites in decls]
                    for m, decls in by_module.items()}

        # Break the relations: each must now fail.
        swapped = planted("Fix.B", "Fix.useB", lambda sites: [
            (ln, col, "_private.Fix.A.0.Fix.twin" if n.endswith(".twin") else n)
            for ln, col, n in sites])
        expect(bool(compare(swapped, build, kinds, FIXTURES)["bad"]),
               "a private twin written under the other module's name passed")
        guessed = planted("Fix.B", "Fix.pickX", lambda sites: sites + [(9, 17, "Fix.Y.of_eq")])
        expect(bool(compare(guessed, build, kinds, FIXTURES)["bad"]),
               "`.of_eq` resolved to the wrong candidate passed")
        right = planted("Fix.B", "Fix.pickX", lambda sites: sites + [(9, 17, "Fix.X.of_eq")])
        expect(not compare(right, build, kinds, FIXTURES)["bad"],
               "`.of_eq` resolved to Lean's own candidate failed")
        as_type = planted("Fix.B", "Fix.pickY", lambda sites: [
            (ln, col, "Fix.Y" if n == "Fix.Y.of_eq" else n) for ln, col, n in sites])
        expect(bool(compare(as_type, build, kinds, FIXTURES)["bad"]),
               "a listed definition in a type's namespace recorded as the type passed")
        shadowed = planted("Fix.B", "Fix.shadow", lambda sites: sites + [(15, 57, "Fix.Y")])
        expect(bool(compare(shadowed, build, kinds, FIXTURES)["bad"]),
               "the outer binder's field recorded as the shadowing binder's type passed")
        aliased = planted("Fix.B", "Fix.alias", lambda sites: sites + [(20, 4, "Fix.X")])
        expect(bool(compare(aliased, build, kinds, FIXTURES)["bad"]),
               "a field of a local type alias recorded as the global type passed")
        product = planted("Fix.B", "Fix.pair", lambda sites: sites + [(28, 32, "Fix.X")])
        expect(bool(compare(product, build, kinds, FIXTURES)["bad"]),
               "a product's field recorded as its first factor passed")
        outer = planted("Fix.B", "Fix.Inner.caller", lambda sites: [
            (ln, col, "Fix.leaf" if n == "Fix.Inner.leaf" else n) for ln, col, n in sites])
        expect(bool(compare(outer, build, kinds, FIXTURES)["bad"]),
               "a mutual peer's reference recorded as the outer declaration passed")
    for f in failures:
        print(f"FAIL: {f}")
    if not failures:
        print("OK: self-test (every planted case resolved as Lean does, and each broken relation caught)")
    return 1 if failures else 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--build", default=str(ROOT / ".lake" / "build" / "lib" / "lean"))
    ap.add_argument("--map", default=None,
                    help="a map to check (default: one generated from the live tree)")
    ap.add_argument("--limit", type=int, default=40, help="disagreements to print")
    ap.add_argument("--no-build", action="store_true", help="read the tree as built")
    ap.add_argument("--self-test", action="store_true", help="check the gate on planted modules")
    args = ap.parse_args()
    if args.self_test:
        return self_test()

    paths = gcm.lean_files()
    sources = {gcm.module_name(p): p.read_text(encoding="utf-8") for p in paths}
    if not args.no_build:
        subprocess.run(["lake", "build", *(m + ":olean" for m in sources)], cwd=ROOT, check=True,
                       stdout=subprocess.DEVNULL)
    by_module = gcm.build_declarations(sources, jobs=os.cpu_count() or 1, sites=True)

    # The map must be what these sites produce: the gate checks the reader, and
    # the map is its output.  It is generated, never committed, so unless a map
    # is named, generate one from the live tree now: an ignored copy left by an
    # earlier run describes whatever tree was checked out then.
    tmp = None
    if args.map is None:
        tmp = tempfile.TemporaryDirectory(prefix="codebase-map-")
        args.map = str(Path(tmp.name) / "codebase_map.json")
        subprocess.run([sys.executable, str(ROOT / "scripts/generate_codebase_map.py"), "--pretty",
                        "--output", args.map], cwd=ROOT, check=True)
    committed = json.loads(Path(args.map).read_text(encoding="utf-8"))
    called = {(m["module"], d["full_name"], d["line"]): set(d["called"])
              for m in committed["modules"] for d in m["declarations"] if d.get("full_name")}
    r = compare(by_module, Path(args.build), kinds_of(committed["modules"]), sources, called)

    status = 0
    if r["missing"]:
        print(f"FAIL: {len(r['missing'])} modules have no .ilean under {args.build} "
              f"(build the tree first), e.g. {r['missing'][:5]}")
        status = 1
    if r["stale"]:
        print(f"FAIL: {args.map} is not the reader's output for {len(r['stale'])} declarations "
              f"(regenerate it), e.g. {r['stale'][:5]}")
        status = 1
    if r["bad"]:
        print(f"FAIL: {len(r['bad'])} reference sites name what Lean did not resolve there:")
        for b in r["bad"][:args.limit]:
            print(f"  {b}")
        status = 1
    if r["matched"] == 0:
        print("FAIL: no reference site was matched against the index")
        status = 1
    if status == 0:
        print(f"OK: {r['matched']} reference sites resolve as Lean resolved them; "
              f"{r['unelaborated']} sites are in text the elaborator did not run")
    return status


if __name__ == "__main__":
    sys.exit(main())
