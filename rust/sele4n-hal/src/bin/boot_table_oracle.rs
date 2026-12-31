// SPDX-License-Identifier: GPL-3.0-or-later
//! Rust half of the boot-table oracle: builds the boot translation tables with
//! the Rust builder (`mmu::rust_boot_tables_for`) for each layout read on
//! stdin and prints every nonzero word.  `tests/BootTableOracle.lean` reads
//! the output and holds it, entry by entry, to the Lean specification the
//! Lean-linked image fills its tables from
//! (`SeLe4n.Kernel.Architecture.BootTranslation.bootTableWord`);
//! `scripts/test_boot_table_oracle.sh` runs it for both boards.
//!
//! The first output line names the board the oracle was built for, so the
//! Lean half needs no board of its own:
//!
//! `board <ram_base> <reserved_end> <image_origin> <device_base> <device_top>
//! <secondary_stride> <secondary_count> <tables> <console>`
//!
//! `console` is the board's console page, the hole a release build leaves.
//!
//! Each input line is a layout, blank lines ignored, every value hexadecimal:
//!
//! `layout <text_start> <text_end> <rodata_end> <boot_guard>
//! <secondary_bottom> <tables_base> <hole>`
//!
//! `hole` is the console page the release build leaves out of the kernel
//! window, or 0 for the debug build's full window (`mmu::CONSOLE_HOLE`).
//!
//! For each, the oracle echoes the line, prints `word <table> <entry>
//! <value>` for every nonzero entry in table order, and ends with `end
//! <count>`.  A line it cannot read is an error.

use std::io::Read;

use sele4n_hal::mmu::{
    rust_boot_tables_for, stack_guards_for, ImageLayout, BOOT_TABLE_COUNT, DEVICE_WINDOW_BASE,
    DEVICE_WINDOW_TOP, IMAGE_ORIGIN, KERNEL_RESERVED_BASE, KERNEL_RESERVED_END,
    SECONDARY_STACK_STRIDE, STACK_GUARD_COUNT,
};

/// Entries in one translation table.
const TABLE_ENTRIES: usize = 512;

fn hex(s: &str) -> Option<u64> {
    u64::from_str_radix(s.strip_prefix("0x")?, 16).ok()
}

fn main() {
    let mut input = String::new();
    if std::io::stdin().read_to_string(&mut input).is_err() {
        eprintln!("boot-table oracle: stdin is not text");
        std::process::exit(2);
    }
    println!(
        "board {:#x} {:#x} {:#x} {:#x} {:#x} {:#x} {:#x} {:#x} {:#x}",
        KERNEL_RESERVED_BASE,
        KERNEL_RESERVED_END,
        IMAGE_ORIGIN,
        DEVICE_WINDOW_BASE,
        DEVICE_WINDOW_TOP,
        SECONDARY_STACK_STRIDE,
        STACK_GUARD_COUNT - 1,
        BOOT_TABLE_COUNT,
        (sele4n_hal::board::BOARD.uart_base as u64) & !0xFFF
    );
    // WS-VZ VZ1.6: the HAL's copy of the timer's interrupt line, at every
    // value of the CurrentEL level field; the Lean half holds each to the
    // export the kernel image calls (`timerInterruptLineOfField`).
    for field in 0..4u64 {
        println!(
            "timer {field} {}",
            sele4n_hal::gic::timer_interrupt_line_without_lean(field)
        );
    }
    for line in input.lines().map(str::trim).filter(|l| !l.is_empty()) {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let values: Option<Vec<u64>> = fields.iter().skip(1).map(|f| hex(f)).collect();
        let (Some("layout"), Some(v)) = (fields.first().copied(), values) else {
            eprintln!("boot-table oracle: unreadable line `{line}`");
            std::process::exit(2);
        };
        let [text_start, text_end, rodata_end, boot_guard, secondary_bottom, tables_base, hole] =
            v[..]
        else {
            eprintln!("boot-table oracle: a layout carries seven values: `{line}`");
            std::process::exit(2);
        };
        let layout = ImageLayout {
            text_start,
            text_end,
            rodata_end,
            stack_guards: stack_guards_for(boot_guard, secondary_bottom),
        };
        let tables = rust_boot_tables_for(&layout, tables_base, hole);
        println!("{line}");
        let mut count = 0usize;
        for table in 0..BOOT_TABLE_COUNT {
            for entry in 0..TABLE_ENTRIES {
                let word = tables.word(table, entry);
                if word != 0 {
                    println!("word {table} {entry} {word:#x}");
                    count += 1;
                }
            }
        }
        println!("end {count}");
    }
}
