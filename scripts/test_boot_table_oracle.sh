#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
#
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
#
# The boot-table oracle: the Rust boot-table builder against the Lean
# specification the Lean-linked image fills its tables from
# (`BootTranslation.bootTableWord`), word for word, on both boards.
#
#   * `rust/.../boot_table_oracle` builds the tables with the Rust builder for
#     each layout and prints every nonzero word, after a line naming the board
#     it was built for (the Raspberry Pi 5, and QEMU `virt` with
#     `board_qemu_virt`).
#   * `lake exe boot_table_oracle` holds every entry of every table to the
#     specification at that board: each listed word equal, every other entry
#     zero.
#
# The layouts: fixed ones (the smallest image, an image filling the reserved
# extent, boundaries on and off 2 MiB blocks), pseudo-random well-formed ones,
# and the layout of every linked kernel ELF the caller names in
# SELE4N_BOOT_TABLE_ELFS (space separated; each read with `nm`).  Every layout
# runs twice: with the full device window (the debug build, which keeps the
# console) and with the console's page left out (the release build's hole,
# the board line's last word).  One planted
# run alters a single word of the Rust output, and one drops a word; both MUST
# fail, so a harness that compares nothing cannot pass.

set -euo pipefail

REPO_ROOT="$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)"
cd "$REPO_ROOT"

NUM_RANDOM="${BOOT_TABLE_ORACLE_LAYOUTS:-200}"

if [ -f "$HOME/.elan/env" ]; then
    # shellcheck disable=SC1091
    source "$HOME/.elan/env"
fi
for tool in lake cargo; do
    if ! command -v "$tool" >/dev/null 2>&1; then
        echo "boot-table oracle: SKIP (NOT RUN) — $tool not in PATH"
        exit "${SELE4N_SKIP_EXIT:-77}"
    fi
done

lake build boot_table_oracle 2>&1 | tail -1
LEAN_ORACLE="$REPO_ROOT/.lake/build/bin/boot_table_oracle"
[ -x "$LEAN_ORACLE" ] || { echo "boot-table oracle: FAIL — $LEAN_ORACLE was not built"; exit 1; }

work="$(mktemp -d -t boot-table-oracle.XXXXXX)"
trap 'rm -rf "$work"' EXIT

# One Rust oracle per board, each in its own target directory so neither
# build replaces the other's binary.
declare -A RUST_ORACLE
for board in rpi5 qemu_virt; do
    features="host_tools"
    [ "$board" = qemu_virt ] && features="host_tools,board_qemu_virt"
    target_dir="$REPO_ROOT/rust/target/boot-table-oracle-$board"
    # From rust/, so rustup applies rust/rust-toolchain.toml.
    (cd "$REPO_ROOT/rust" && cargo build -p sele4n-hal --bin boot_table_oracle \
        --features "$features" --release --target-dir "$target_dir" 2>&1 | tail -1)
    RUST_ORACLE[$board]="$target_dir/release/boot_table_oracle"
    [ -x "${RUST_ORACLE[$board]}" ] || { echo "boot-table oracle: FAIL — no $board oracle"; exit 1; }
done

hex() { printf '0x%x' "$1"; }

# The layouts for one board, from the board line its oracle prints.
layouts_for() {
    local board_line ram_base reserved_end origin
    board_line="$(: | "${RUST_ORACLE[$1]}" | head -1)"
    read -r _ ram_base reserved_end origin _ <<< "$board_line"
    ram_base=$((ram_base)); reserved_end=$((reserved_end)); origin=$((origin))
    local stride=$((0x20000)) page=$((0x1000))
    # Fixed shapes: text, read-only data, boot guard, secondary bottom, tables.
    local t=$origin
    echo "layout $(hex $t) $(hex $((t + page))) $(hex $((t + page))) $(hex $((t + 2 * page))) $(hex $((t + 3 * page))) $(hex $((reserved_end - 0x20000)))"
    echo "layout $(hex $t) $(hex $((ram_base + 0x200000))) $(hex $((ram_base + 0x400000))) $(hex $((ram_base + 0x600000))) $(hex $((ram_base + 0x800000))) $(hex $((ram_base + 0x1000000)))"
    echo "layout $(hex $t) $(hex $((ram_base + 0x1a3000))) $(hex $((ram_base + 0x1f7000))) $(hex $((ram_base + 0x5f0000))) $(hex $((ram_base + 0x600000))) $(hex $((ram_base + 0xa00000)))"
    echo "layout $(hex $t) $(hex $((reserved_end - 0x400000))) $(hex $((reserved_end - 0x300000))) $(hex $((reserved_end - 0x100000))) $(hex $((reserved_end - 4 * stride))) $(hex $((ram_base + 0x100000)))"
    # Pseudo-random well-formed layouts inside the reserved extent.
    local n seed text ro guard bottom tables
    for ((n = 0; n < NUM_RANDOM; n++)); do
        seed=$(( (n * 2654435761 + 97) % 2147483648 ))
        seed=$(( (seed * 1103515245 + 12345) % 2147483648 )); text=$(( origin + (seed % 0x400) * page ))
        seed=$(( (seed * 1103515245 + 12345) % 2147483648 )); ro=$(( text + (1 + seed % 0x600) * page ))
        seed=$(( (seed * 1103515245 + 12345) % 2147483648 )); local rodata=$(( ro + (seed % 0x300) * page ))
        seed=$(( (seed * 1103515245 + 12345) % 2147483648 )); guard=$(( rodata + (seed % 0x400) * page ))
        seed=$(( (seed * 1103515245 + 12345) % 2147483648 )); bottom=$(( guard + page + (seed % 0x200) * page ))
        seed=$(( (seed * 1103515245 + 12345) % 2147483648 )); tables=$(( ram_base + (seed % 0x8000) * page ))
        (( bottom + 3 * stride <= reserved_end )) || continue
        echo "layout $(hex $text) $(hex $ro) $(hex $rodata) $(hex $guard) $(hex $bottom) $(hex $tables)"
    done
}

# The layout a linked kernel ELF carries, read off its own symbols.
elf_layout() {
    local elf="$1" syms
    syms="$(nm "$elf")"
    sym() { awk -v s="$1" '$3 == s { print "0x" $1 }' <<< "$syms"; }
    local s te re g b tb
    s="$(sym _start)"; te="$(sym __text_end)"; re="$(sym __rodata_end)"
    g="$(sym __stack_guard)"; b="$(sym __smp_secondary_stacks_bottom)"
    if [ -z "$s" ] || [ -z "$te" ] || [ -z "$re" ] || [ -z "$g" ] || [ -z "$b" ]; then
        echo "boot-table oracle: FAIL — $elf lacks a layout symbol" >&2
        return 1
    fi
    # The Lean-linked image holds no secondary stacks (its cores' stacks are
    # in the per-core range the boot sets up) and builds its tables from the
    # Lean specification alone: there is no Rust builder to compare.
    if [ "$b" = "$(sym __smp_secondary_stack_top)" ]; then
        echo "boot-table oracle: $elf holds no secondary stacks (the Lean-linked image); skipped" >&2
        return 0
    fi
    tb="$(awk '$3 ~ /BOOT_TABLES/ { print "0x" $1; exit }' <<< "$syms")"
    printf 'layout %s %s %s %s %s %s\n' "$(hex "$s")" "$(hex "$te")" "$(hex "$re")" "$(hex "$g")" "$(hex "$b")" "$(hex "${tb:-$s}")"
}

total=0
for board in rpi5 qemu_virt; do
    layouts_for "$board" > "$work/$board.layouts"
done
for elf in ${SELE4N_BOOT_TABLE_ELFS:-}; do
    # The board is where the image links: `virt`'s RAM, and so its image,
    # starts at 1 GiB; the Raspberry Pi 5's at 0.
    start="$(nm "$elf" | awk '$3 == "_start" { print "0x" $1 }')"
    board=rpi5
    if (( ${start:-0} >= 0x40000000 )); then board=qemu_virt; fi
    elf_layout "$elf" >> "$work/$board.layouts"
done
for board in rpi5 qemu_virt; do
    console="$(: | "${RUST_ORACLE[$board]}" | head -1 | awk '{ print $NF }')"
    awk -v c="$console" '{ print $0 " 0x0"; print $0 " " c }' "$work/$board.layouts" \
        > "$work/$board.holed"
    "${RUST_ORACLE[$board]}" < "$work/$board.holed" > "$work/$board.rust"
    if ! "$LEAN_ORACLE" < "$work/$board.rust" > "$work/$board.verdict"; then
        echo "boot-table oracle: FAIL on $board — the Rust builder and the Lean specification disagree:"
        grep -v '^agree' "$work/$board.verdict" | head -40
        exit 1
    fi
    total=$((total + $(grep -c '^agree  layout' "$work/$board.verdict")))
    grep -q '^agree  timer lines' "$work/$board.verdict" || {
        echo "boot-table oracle: FAIL on $board — the timer lines were not compared"
        exit 1
    }
done

# The planted runs: one word altered, one word dropped, an unended layout, a
# wrong timer line.
# Each MUST fail.
first_word="$(grep -m1 -n '^word ' "$work/rpi5.rust" | cut -d: -f1)"
awk -v n="$first_word" 'NR == n { $4 = $4 "0" } { print }' \
    "$work/rpi5.rust" > "$work/planted-altered"
sed "${first_word}d" "$work/rpi5.rust" > "$work/planted-dropped"
# The first layout altered and left open: its `end` removed, so a correct
# layout follows an incorrect one that was never compared.
first_end="$(grep -m1 -n '^end ' "$work/planted-altered" | cut -d: -f1)"
sed "${first_end}d" "$work/planted-altered" > "$work/planted-unended"
# WS-VZ VZ1.6: the HAL's timer line at EL2 swapped for the EL1 one.
sed 's/^timer 2 26$/timer 2 30/' "$work/rpi5.rust" > "$work/planted-timer"
cmp -s "$work/rpi5.rust" "$work/planted-timer" && {
    echo "boot-table oracle: FAIL — the planted timer line changed nothing"; exit 1; }
for planted in planted-altered planted-dropped planted-unended planted-timer; do
    if "$LEAN_ORACLE" < "$work/$planted" > /dev/null; then
        echo "boot-table oracle: FAIL — the $planted output compared equal;"
        echo "boot-table oracle:        the harness is not comparing the two builders."
        exit 1
    fi
done

echo "boot-table oracle: PASS — $total layouts agree word for word across both boards;"
echo "boot-table oracle:        and the HAL's timer line agrees at every level field;"
echo "boot-table oracle:        an altered word, a dropped word, an unended layout and a"
echo "boot-table oracle:        wrong timer line were all caught"
