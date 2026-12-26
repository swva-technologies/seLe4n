#!/usr/bin/env python3
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
"""The kernel image's size and section map, published with the run (WS-BP BP5.4).

`check_kernel_image.py` decides whether the image is the program `link.ld`
describes and `rpi5_boot_files.py` whether the boot files are cut from it.
Neither says how big anything is, so a change that doubles `.text` or pushes
the image towards the kernel's reserved extent passes both and is found on the
board.  This report makes those numbers part of every run:

  * the size of `kernel8.img` -- the file the firmware loads -- read from the
    **file**, and required to equal the image's loaded extent
    `[_start, __image_load_end)`, so the figure published is the figure of what
    ships rather than a sum that could disagree with it;
  * the loaded section bytes and the alignment padding between them, which is
    the flat image less the sections;
  * the `NOLOAD` bytes (`.bss`, both stack regions, the Lean heap, the
    device-tree window), which the firmware never writes but the kernel owns;
  * how much of the kernel's reserved extent `[0, KERNEL_RESERVED_END)` the
    image uses, up to `__dtb_window_end`, the last thing `link.ld` places;
  * the section map: every allocated section, in address order, with its
    extent, its size and whether it is text, loaded data or `NOLOAD`;
  * the commit the image was built at: `HEAD`, refused unless the archive
    builder's freshness check (`archive_staleness`) says the archive is this
    working tree's build and its recorded tree is `HEAD`'s own tree;
  * the Lean source compiled into the image (`lean_compiled_source`), which
    the compiled-reach gate writes (`check_kernel_image_survivors.py
    --source`, `SeLe4n/Testing/CompiledSourceListing.lean`): the roots its
    reachability starts from, how many IR declarations they reach and how
    many of those lie outside the seLe4n package, and every production
    source declaration they reach, once, as its module and the 1-based,
    inclusive lines Lean recorded for it.  An entry marked `inlined` (counted
    in `inlined_declarations`) is a definition no reached IR declaration folds
    to, listed because the compiler inlined its body into reached code: the
    before-optimisation derivation can also name a definition whose inlined
    copy the optimiser dropped, so those entries may run slightly high, and a
    consumer wanting only surviving compiled code drops them.  Each entry is checked against the
    tree: a module outside production Lean (`SeLe4n.*` less
    `SeLe4n.Testing.*`), a file that does not exist, a range that is empty or
    runs past the file's end, or a declaration listed twice is refused, so a
    line count over the ranges counts real source.

It writes Markdown to stdout and, when `GITHUB_STEP_SUMMARY` names a file (a
GitHub Actions run), **appends** the same Markdown there, and it writes the
numbers as JSON beside the boot files (`kernel-image-report.json`) so the run's
artifact carries them.  An input it cannot read, a missing symbol, or a
`kernel8.img` that is not the loaded extent is refused: a report built on a
number it could not establish would be a guess published as a measurement.

    kernel_image_report.py <sele4n-kernel ELF> <boot-files dir> <compiled-source JSON>
    kernel_image_report.py --self-test
"""

from __future__ import annotations

import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from dataclasses import replace
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "scripts"))

from check_fp_simd_free_objects import Unreadable  # noqa: E402
from check_kernel_image import _IMAGE, _TABLE, Image, read_image  # noqa: E402
from check_link_script import symbols  # noqa: E402

KERNEL_NAME = "kernel8.img"
REPORT_NAME = "kernel-image-report.json"
NEEDED = ("_start", "__image_load_end", "__dtb_window_end", "KERNEL_RESERVED_END")


class ReportRefused(Exception):
    """A number the report publishes could not be established."""


_SHA = re.compile(r"[0-9a-f]{40}")
_SOURCE_KEYS = ("roots", "reached_ir_declarations", "stdlib_reached_declarations",
                "inlined_declarations", "declarations")
_DECL_KEYS = ("name", "module", "start_line", "end_line", "inlined")


def _git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", *args], cwd=repo, check=True,
                          capture_output=True, text=True).stdout.strip()


def commit_for(sha: str, built_tree: object, head_tree: str) -> str:
    """The commit an image is published as: `HEAD`, and only when the tree the
    archive was built from (its provenance record) is `HEAD`'s own tree, so an
    image built from uncommitted changes or from another checkout is refused
    rather than labelled with a commit it was not built at."""
    if not _SHA.fullmatch(sha):
        raise ReportRefused(f"`git rev-parse HEAD` answered {sha!r}, not a 40-hex commit")
    if built_tree != head_tree:
        raise ReportRefused(f"the archive was built from tree {built_tree!r}, not {sha}'s tree "
                            f"{head_tree}: the image is not that commit's build")
    return sha


def built_commit(repo: Path) -> str:
    """The commit the image's archive was built at.  The archive builder's own
    freshness answer (`archive_staleness`) first decides that the archive is
    this working tree's build; its record's tree must then be `HEAD`'s."""
    import build_lean_aarch64_archive as archive_builder  # noqa: PLC0415

    stale = archive_builder.archive_staleness()
    if stale is not None:
        raise ReportRefused(f"the archive the image links is not this tree's build: {stale}")
    record = json.loads(archive_builder.PROVENANCE.read_text())
    return commit_for(_git(repo, "rev-parse", "HEAD"), record.get("tree"),
                      _git(repo, "rev-parse", "HEAD^{tree}"))


def _count(src: dict, key: str) -> int:
    v = src[key]
    if type(v) is not int or v < 0:
        raise ReportRefused(f"lean_compiled_source.{key} is {v!r}, not a count")
    return v


def compiled_source(src: object, repo: Path) -> dict:
    """The compiled-source listing, checked against the tree at `repo`, or
    `ReportRefused` naming the first entry that does not hold."""
    if not isinstance(src, dict) or sorted(src) != sorted(_SOURCE_KEYS):
        raise ReportRefused(f"the compiled-source listing carries keys "
                            f"{sorted(src) if isinstance(src, dict) else src!r}, not {list(_SOURCE_KEYS)}")
    roots = src["roots"]
    if not isinstance(roots, list) or not roots or not all(isinstance(r, str) and r for r in roots):
        raise ReportRefused("the compiled-source listing names no roots")
    reached, outside = _count(src, "reached_ir_declarations"), _count(src, "stdlib_reached_declarations")
    if outside > reached:
        raise ReportRefused(f"{outside} reached declarations outside the package, of {reached} reached")
    decls = src["declarations"]
    if not isinstance(decls, list) or not decls:
        raise ReportRefused("the compiled-source listing lists no declarations")
    lines: dict[str, int] = {}
    seen: set[tuple[str, str]] = set()
    for d in decls:
        if not isinstance(d, dict) or sorted(d) != sorted(_DECL_KEYS):
            raise ReportRefused(f"declaration entry {d!r} does not carry exactly {list(_DECL_KEYS)}")
        name, module, start, end, inlined = (d[k] for k in _DECL_KEYS)
        if type(inlined) is not bool:
            raise ReportRefused(f"{name} ({module}) carries inlined = {inlined!r}, not a boolean")
        if not isinstance(name, str) or not name or not isinstance(module, str):
            raise ReportRefused(f"declaration entry {d!r} names no declaration or module")
        if type(start) is not int or type(end) is not int:
            raise ReportRefused(f"{name} ({module}) has no source range")
        parts = module.split(".")
        if parts[0] != "SeLe4n" or parts[:2] == ["SeLe4n", "Testing"] or not all(parts):
            raise ReportRefused(f"{name} is listed in {module}, outside production Lean")
        if (module, name) in seen:
            raise ReportRefused(f"{name} ({module}) is listed twice")
        seen.add((module, name))
        if module not in lines:
            path = repo.joinpath(*parts).with_suffix(".lean")
            if not path.is_file():
                raise ReportRefused(f"{name} is listed in {module}, which has no file {path.relative_to(repo)}")
            lines[module] = len(path.read_text(encoding="utf-8").splitlines())
        if not 1 <= start <= end <= lines[module]:
            raise ReportRefused(f"{name} ({module}) spans lines {start}-{end}, outside its file's "
                                f"1-{lines[module]}")
    inlined_count = _count(src, "inlined_declarations")
    if inlined_count != sum(1 for d in decls if d["inlined"]):
        raise ReportRefused(f"inlined_declarations is {inlined_count}, but "
                            f"{sum(1 for d in decls if d['inlined'])} entries are marked inlined")
    return {"roots": roots, "reached_ir_declarations": reached,
            "stdlib_reached_declarations": outside, "inlined_declarations": inlined_count,
            "declarations": decls}


def _mib(n: int) -> str:
    return f"{n / (1 << 20):.2f} MiB"


def _kind(section) -> str:
    if section.nobits:
        return "NOLOAD"
    return "text" if section.executable else "loaded data"


def measure(image: Image, table: dict[str, int], flat_size: int) -> dict:
    """The report's numbers, or `ReportRefused` naming the one it could not
    establish."""
    missing = [n for n in NEEDED if n not in table]
    if missing:
        raise ReportRefused(f"the image defines no {', '.join(missing)}")
    start, load_end = table["_start"], table["__image_load_end"]
    if flat_size != load_end - start:
        raise ReportRefused(f"{KERNEL_NAME} is {flat_size:#x} bytes, but the image's loaded "
                            f"extent [_start, __image_load_end) is {load_end - start:#x}: the "
                            f"file is not the image, so its size is not the image's")
    if not image.sections:
        raise ReportRefused("the image has no allocated section")
    loaded = sum(s.size for s in image.sections if not s.nobits)
    noload = sum(s.size for s in image.sections if s.nobits)
    text = sum(s.size for s in image.sections if s.executable and not s.nobits)
    if loaded > flat_size:
        raise ReportRefused(f"the loaded sections carry {loaded:#x} bytes, more than the "
                            f"{flat_size:#x} of {KERNEL_NAME}")
    reserved_end, placed_end = table["KERNEL_RESERVED_END"], table["__dtb_window_end"]
    return {
        "entry": image.entry,
        "flat_bytes": flat_size,
        "loaded_section_bytes": loaded,
        "padding_bytes": flat_size - loaded,
        "text_bytes": text,
        "noload_bytes": noload,
        "reserved_extent_end": reserved_end,
        "placed_end": placed_end,
        "sections": [{"name": s.name, "start": s.addr, "end": s.addr + s.size,
                      "size": s.size, "kind": _kind(s)} for s in image.sections],
    }


def render(m: dict) -> str:
    src = m["lean_compiled_source"]
    modules = len({d["module"] for d in src["declarations"]})
    used = m["placed_end"]
    total = m["reserved_extent_end"]
    rows = [
        "### Kernel image (`sele4n-kernel`)",
        "",
        "| | bytes | |",
        "|---|---:|---|",
        f"| `{KERNEL_NAME}` (the loaded extent `[_start, __image_load_end)`) | "
        f"{m['flat_bytes']:#x} | {_mib(m['flat_bytes'])} |",
        f"| loaded section bytes | {m['loaded_section_bytes']:#x} | "
        f"{_mib(m['loaded_section_bytes'])} |",
        f"| of which text | {m['text_bytes']:#x} | {_mib(m['text_bytes'])} |",
        f"| alignment padding in `{KERNEL_NAME}` | {m['padding_bytes']:#x} | |",
        f"| `NOLOAD` (`.bss`, stacks, Lean heap, device-tree window) | "
        f"{m['noload_bytes']:#x} | {_mib(m['noload_bytes'])} |",
        f"| reserved extent used, to `__dtb_window_end` | {used:#x} of {total:#x} | "
        f"{100 * used / total:.1f}% |",
        "",
        f"Entered at `{m['entry']:#x}`.  Built at `{m['commit']}`.",
        "",
        f"Lean compiled into the image: {len(src['declarations'])} source declarations of "
        f"{modules} production modules, reached from {len(src['roots'])} roots "
        f"({src['reached_ir_declarations']} IR declarations reached, "
        f"{src['stdlib_reached_declarations']} of them outside the seLe4n package); "
        f"{src['inlined_declarations']} of the declarations are listed only because their "
        f"bodies were inlined into reached code, a count that can run slightly high.",
        "",
        "| section | start | end | size | kind |",
        "|---|---:|---:|---:|---|",
    ]
    rows += [f"| `{s['name']}` | {s['start']:#x} | {s['end']:#x} | {s['size']:#x} | {s['kind']} |"
             for s in m["sections"]]
    return "\n".join(rows) + "\n"


def publish(m: dict, out: Path, summary: str | None) -> str:
    text = render(m)
    (out / REPORT_NAME).write_text(json.dumps(m, indent=2) + "\n")
    if summary:
        with open(summary, "a", encoding="utf-8") as f:
            f.write(text + "\n")
    return text


def self_test() -> int:
    """Each refusal case keeps every input present and breaks one relation."""
    table = dict(_TABLE)
    flat = table["__image_load_end"] - table["_start"]
    failures = 0

    def expect(label: str, ok: bool) -> None:
        nonlocal failures
        print(f"  {'ok  ' if ok else 'FAIL'} {label}")
        failures += 0 if ok else 1

    good = measure(_IMAGE, table, flat)
    sha = "0123456789abcdef0123456789abcdef01234567"
    tmp_repo = Path(tempfile.mkdtemp())
    (tmp_repo / "SeLe4n" / "Kernel").mkdir(parents=True)
    (tmp_repo / "SeLe4n" / "Kernel" / "Entry.lean").write_text("".join(f"line {i}\n" for i in range(1, 11)))
    (tmp_repo / "SeLe4n" / "Testing").mkdir()
    (tmp_repo / "SeLe4n" / "Testing" / "Probe.lean").write_text("x\n" * 10)

    def decl(name="SeLe4n.entry", module="SeLe4n.Kernel.Entry", start=2, end=5,
             inlined=False) -> dict:
        return {"name": name, "module": module, "start_line": start, "end_line": end,
                "inlined": inlined}

    def listing(decls=None, **over) -> dict:
        src = {"roots": ["SeLe4n.entry"], "reached_ir_declarations": 40,
               "stdlib_reached_declarations": 30, "inlined_declarations": 1,
               "declarations": [decl(), decl("SeLe4n.helper", start=6, end=10, inlined=True)]
               if decls is None else decls}
        src.update(over)
        return src

    checked = compiled_source(listing(), tmp_repo)
    expect("a listing whose ranges lie inside their files is published as given",
           checked == listing())
    good = {"commit": sha, **good, "lean_compiled_source": checked}
    tree = "89abcdef0123456789abcdef0123456789abcdef"
    expect("an archive built from HEAD's tree is published as HEAD",
           commit_for(sha, tree, tree) == sha)
    expect("the loaded bytes are the loaded sections' sum",
           good["loaded_section_bytes"] == sum(s.size for s in _IMAGE.sections if not s.nobits))
    expect("the padding is the flat image less the sections",
           good["padding_bytes"] == flat - good["loaded_section_bytes"])
    expect("text is the executable loaded sections",
           good["text_bytes"] == sum(s.size for s in _IMAGE.sections
                                     if s.executable and not s.nobits))
    expect("every allocated section is in the map, in address order",
           [s["name"] for s in good["sections"]] == [s.name for s in _IMAGE.sections])
    text = render(good)
    expect("the Markdown names every section and the flat size",
           all(f"`{s.name}`" in text for s in _IMAGE.sections) and f"{flat:#x}" in text)
    expect("the Markdown names the commit and the compiled-source counts",
           sha in text and "2 source declarations of 1 production modules" in text)

    refusals = [
        ("a kernel8.img one page short of the loaded extent",
         lambda: measure(_IMAGE, table, flat - 0x1000), "is not the image"),
        ("a kernel8.img carrying one NOLOAD page",
         lambda: measure(_IMAGE, table, flat + 0x1000), "is not the image"),
        ("an image with no device-tree window",
         lambda: measure(_IMAGE, {k: v for k, v in table.items() if k != "__dtb_window_end"},
                         flat), "__dtb_window_end"),
        ("an image with no allocated section",
         lambda: measure(replace(_IMAGE, sections=()), table, flat), "no allocated section"),
    ]
    source_refusals = [
        ("a declaration with no range", listing([decl(start=None)]), "has no source range"),
        ("a range past the end of its file", listing([decl(end=11)]), "outside its file"),
        ("a range that ends before it starts", listing([decl(start=5, end=4)]), "outside its file"),
        ("a range starting at line 0", listing([decl(start=0)]), "outside its file"),
        ("a module with no file", listing([decl(module="SeLe4n.Kernel.Gone")]), "which has no file"),
        ("a testing-framework module", listing([decl(module="SeLe4n.Testing.Probe")]),
         "outside production Lean"),
        ("a module outside the package", listing([decl(module="Std.Data")]), "outside production Lean"),
        ("a declaration listed twice", listing([decl(), decl(start=6, end=7, inlined=True)]),
         "listed twice"),
        ("an inlined count that disagrees with the entries", listing(inlined_declarations=2),
         "entries are marked inlined"),
        ("an inlined mark that is not a boolean", listing([decl(inlined="yes")]), "not a boolean"),
        ("an empty listing", listing([]), "lists no declarations"),
        ("a listing with no roots", listing(roots=[]), "names no roots"),
        ("more outside the package than reached", listing(stdlib_reached_declarations=41),
         "outside the package, of 40"),
        ("an entry with an extra key", listing([{**decl(), "file": "x"}]), "does not carry exactly"),
        ("a listing with a missing key", {k: v for k, v in listing().items() if k != "roots"}, "carries keys"),
    ]
    refusals += [(label, (lambda src=src: compiled_source(src, tmp_repo)), fragment)
                 for label, src, fragment in source_refusals]
    refusals += [
        ("an archive built from another tree", lambda: commit_for(sha, tree[::-1], tree),
         "is not that commit's build"),
        ("an archive with no recorded tree", lambda: commit_for(sha, None, tree),
         "is not that commit's build"),
        ("a commit that is not 40 hex digits", lambda: commit_for(sha[:39], tree, tree),
         "not a 40-hex commit"),
    ]
    for label, run, fragment in refusals:
        try:
            run()
            expect(f"refuses {label}", False)
        except ReportRefused as e:
            expect(f"refuses {label}", fragment in str(e))

    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        summary = out / "summary.md"
        summary.write_text("earlier step\n")
        publish(good, out, str(summary))
        publish(good, out, str(summary))
        written = summary.read_text()
        expect("the step summary is appended to, never overwritten",
               written.startswith("earlier step\n") and written.count("### Kernel image") == 2)
        written_json = json.loads((out / REPORT_NAME).read_text())
        expect("the JSON carries the published numbers, the commit and the listing",
               written_json["flat_bytes"] == flat and written_json["commit"] == sha
               and written_json["lean_compiled_source"] == checked)
    shutil.rmtree(tmp_repo)
    print(f"kernel_image_report self-test: {'PASS' if failures == 0 else 'FAIL'}")
    return 0 if failures == 0 else 1


def main(argv: list[str]) -> int:
    if argv[1:] == ["--self-test"]:
        return self_test()
    if len(argv) != 4 or argv[1].startswith("-"):
        print(__doc__.rsplit("\n\n", 1)[-1].strip(), file=sys.stderr)
        return 2
    elf, out, source = Path(argv[1]), Path(argv[2]), Path(argv[3])
    try:
        sizes = measure(read_image(elf), symbols(elf), (out / KERNEL_NAME).stat().st_size)
        listing = compiled_source(json.loads(source.read_text(encoding="utf-8")), REPO)
        m = {"commit": built_commit(REPO), **sizes, "lean_compiled_source": listing}
        text = publish(m, out, os.environ.get("GITHUB_STEP_SUMMARY") or None)
    except (ReportRefused, Unreadable, subprocess.CalledProcessError, OSError,
            struct.error, ValueError) as e:
        print(f"kernel_image_report: FAIL — {e}", file=sys.stderr)
        return 1
    print(text, end="")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
