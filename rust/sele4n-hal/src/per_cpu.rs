// SPDX-License-Identifier: GPL-3.0-or-later
//! **WS-SM SM1.B**: each core's identity and `TPIDR_EL1`.
//!
//! ARMv8-A reserves `TPIDR_EL1` as the kernel's per-core scratch register
//! (Arm ARM D17.2.139).  Every core holds there the address of its own
//! [`crate::core_block::CoreBlock`], whose first member is the
//! [`PerCpuData`] below, so a per-core lookup at any kernel entry is one
//! `mrs`.
//!
//! - **Boot core**: `boot.rs::rust_boot_main` checks [`check_per_cpu_invariants`]
//!   and writes [`per_cpu_slot_addr`]`(0)` (the static `CORE0`) into
//!   `TPIDR_EL1` in Phase 1, before anything can take an exception.
//! - **Every other core**: PSCI `CPU_ON` hands `boot.S::secondary_entry` its
//!   block's address as the context; the stub checks it against the range
//!   (`core_block::CORE_RANGE`) and the block's own record of its address,
//!   then takes its stack tops from the block and writes `TPIDR_EL1` before
//!   any Rust runs.

use core::sync::atomic::{AtomicU64, Ordering};

/// **WS-SM SM1.B.1**: a core's identity and the words its entry stub reads,
/// one cache line, at offset 0 of its block.
///
/// `boot.S::secondary_entry` and `trap.S::set_fault_stack` read the words at
/// the offsets [`BLOCK_SELF_OFFSET`], [`STACK_TOP_OFFSET`] and
/// [`FAULT_TOP_OFFSET`], which the assertions below hold to the layout.
#[repr(C, align(64))]
pub struct PerCpuData {
    /// The core's index, `0..core_count`, written once when its block is
    /// made and never again.
    pub core_id: u64,
    /// The block's own address (`0` for the boot core, which no stub
    /// enters): the entry stub refuses a context whose block does not name
    /// itself.
    block_self: AtomicU64,
    /// The top of the core's kernel stack (`0` for the boot core, whose stack
    /// `_start` takes from the link script).
    stack_top: AtomicU64,
    /// The top of the core's fault stack: the stack a synchronous exception
    /// at the kernel's level halts on (`trap.S::set_fault_stack`).
    fault_top: AtomicU64,
    _reserved: [u64; 4],
}

/// Where `boot.S` reads [`PerCpuData`]'s block address.
pub const BLOCK_SELF_OFFSET: usize = 8;
/// Where `boot.S` reads the kernel stack top.
pub const STACK_TOP_OFFSET: usize = 16;
/// Where `boot.S` and `trap.S` read the fault stack top.
pub const FAULT_TOP_OFFSET: usize = 24;

const _: () = assert!(core::mem::size_of::<PerCpuData>() == 64);
const _: () = assert!(core::mem::align_of::<PerCpuData>() == 64);
const _: () = assert!(core::mem::offset_of!(PerCpuData, core_id) == 0);
const _: () = assert!(core::mem::offset_of!(PerCpuData, block_self) == BLOCK_SELF_OFFSET);
const _: () = assert!(core::mem::offset_of!(PerCpuData, stack_top) == STACK_TOP_OFFSET);
const _: () = assert!(core::mem::offset_of!(PerCpuData, fault_top) == FAULT_TOP_OFFSET);
const _: () = assert!(core::mem::offset_of!(crate::core_block::CoreBlock, per_cpu) == 0);

impl PerCpuData {
    /// Core `core_id`'s identity, its entry words not yet written.
    #[inline]
    #[must_use]
    pub const fn new(core_id: u64) -> Self {
        Self {
            core_id,
            block_self: AtomicU64::new(0),
            stack_top: AtomicU64::new(0),
            fault_top: AtomicU64::new(0),
            _reserved: [0; 4],
        }
    }

    /// Write the words the entry stubs read.  The boot writes them before it
    /// starts the core (or, for the boot core's fault stack, in Phase 1); the
    /// stub reads them after `CPU_ON`, which orders the two.
    pub fn set_entry_words(&self, block_self: u64, stack_top: u64, fault_top: u64) {
        self.block_self.store(block_self, Ordering::Relaxed);
        self.stack_top.store(stack_top, Ordering::Relaxed);
        self.fault_top.store(fault_top, Ordering::Relaxed);
    }

    /// The block address, kernel stack top and fault stack top the entry
    /// stubs read.
    #[must_use]
    pub fn entry_words(&self) -> (u64, u64, u64) {
        (
            self.block_self.load(Ordering::Relaxed),
            self.stack_top.load(Ordering::Relaxed),
            self.fault_top.load(Ordering::Relaxed),
        )
    }
}

/// **WS-SM SM1.B.2**: core `core`'s block address, the value its
/// `TPIDR_EL1` holds.  Panics past the cores.
#[inline]
#[must_use]
pub fn per_cpu_slot_addr(core: usize) -> usize {
    match crate::core_block::block(core) {
        Some(block) => core::ptr::from_ref(block) as usize,
        None => panic!("per_cpu_slot_addr: core out of range"),
    }
}

/// **WS-SM SM1.B.3**: this core's [`PerCpuData`], through `TPIDR_EL1`.
///
/// Every core writes `TPIDR_EL1` before it runs any code that reaches here
/// (the boot core in Phase 1, every other core in its entry stub), with the
/// address of its block, which lives for the life of the kernel.
#[inline(always)]
#[must_use]
pub fn current_per_cpu() -> &'static PerCpuData {
    #[cfg(target_arch = "aarch64")]
    {
        let tpidr: u64;
        // SAFETY: `mrs TPIDR_EL1` reads a register the kernel's level may
        // read, touches no memory and changes no flag.
        unsafe {
            core::arch::asm!(
                "mrs {}, tpidr_el1",
                out(reg) tpidr,
                options(nomem, nostack, preserves_flags)
            );
        }
        // SAFETY: `TPIDR_EL1` holds this core's block address (module
        // docstring): a `'static` block whose first member is its
        // `PerCpuData`, whose `core_id` is written once before the core
        // runs and never again.
        unsafe { &*(tpidr as *const PerCpuData) }
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        &crate::core_block::CORE0.per_cpu
    }
}

/// This core's index, through `TPIDR_EL1`.
#[inline(always)]
#[must_use]
pub fn current_core_id_from_tpidr() -> u64 {
    current_per_cpu().core_id
}

/// **WS-SM SM1.B.6**: every block below the core count names its core.
pub fn check_per_cpu_invariants() {
    for core in 0..crate::core_block::core_count() {
        if let Some(block) = crate::core_block::block(core) {
            assert!(
                block.per_cpu.core_id == core as u64,
                "per-core block {} names core {}",
                core,
                block.per_cpu.core_id
            );
        }
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;

    #[test]
    fn every_block_names_its_core() {
        check_per_cpu_invariants();
        for core in 0..crate::core_block::FIXED_CORES {
            assert_eq!(
                crate::core_block::block(core).map(|b| b.per_cpu.core_id),
                Some(core as u64)
            );
        }
    }

    #[test]
    fn slot_addresses_are_distinct_blocks() {
        let addrs: std::vec::Vec<usize> = (0..crate::core_block::FIXED_CORES)
            .map(per_cpu_slot_addr)
            .collect();
        for (i, a) in addrs.iter().enumerate() {
            assert_eq!(a % 64, 0);
            assert!(addrs[i + 1..].iter().all(|b| b != a));
        }
    }

    #[test]
    fn entry_words_round_trip() {
        let p = PerCpuData::new(7);
        p.set_entry_words(0x1000, 0x2000, 0x3000);
        assert_eq!(p.entry_words(), (0x1000, 0x2000, 0x3000));
        assert_eq!(p.core_id, 7);
    }

    #[test]
    fn host_reads_the_boot_core() {
        assert_eq!(current_core_id_from_tpidr(), 0);
    }
}
