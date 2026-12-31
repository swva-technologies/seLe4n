// SPDX-License-Identifier: GPL-3.0-or-later
//! **Each core's block**: every piece of state the HAL keeps per core, in one
//! place, sized once at boot for the cores the boot starts.
//!
//! The boot core's block is the static [`CORE0`].  The Lean-linked image
//! (`hw_target` on the bare-metal target) starts whatever cores the Lean
//! kernel picks from the device tree, so it keeps no array sized for a core
//! count: [`crate::smp`] asks the Lean kernel where the range of slots goes
//! (`SeLe4n.Kernel.Architecture.PerCoreLayout`), sets it up, and each started
//! core's block is the last part of its slot.  Every other build (the HAL-only
//! image, host tests) runs four cores whose blocks are the static
//! [`FIXED_BLOCKS`].
//!
//! A per-core table is a [`PerCore`]: a field of the block, read for any core
//! through [`block`].  The testable forms throughout the HAL take
//! `&impl CoreTable<T>`, so a test hands them a plain array and the kernel its
//! block field, and the code between is the same.

use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use crate::per_cpu::PerCpuData;

/// **Every piece of state the HAL keeps per core.**  The first member is the
/// core's [`PerCpuData`], so the block's address is the address `TPIDR_EL1`
/// holds and `current_per_cpu` reads it unchanged.
#[repr(C, align(64))]
pub struct CoreBlock {
    /// The core's identity and the words its entry stub reads.
    pub per_cpu: PerCpuData,
    /// `smp`: the bring-up handshake and readiness flags.
    pub smp: crate::smp::CoreState,
    /// `per_cpu_stats`: the core's counters.
    pub stats: crate::per_cpu_stats::PerCpuStats,
    /// `shootdown`: the core's acknowledgment slot and online flag.
    pub shootdown: crate::shootdown::CoreState,
    /// `kernel_entry`: the core's entry-site and cell counts.
    pub kernel_entry: crate::kernel_entry::CoreState,
    /// `fp_context`: the core's FP/SIMD staging buffers.
    pub fp: crate::fp_context::CoreState,
    /// `trap`: the core's in-flight frame, context objects and restore.
    pub trap: crate::trap::CoreState,
    /// `user_translation`: the core's entry-word buffer.
    pub entry_words: crate::user_translation::CoreState,
    /// `svc_dispatch`: the core's return-frame mailbox.
    pub return_frame: crate::svc_dispatch::CoreState,
    /// `remote_stall`: the core's stall flags and save sequence words.
    #[cfg(not(loom))]
    pub stall: crate::remote_stall::CoreState,
    /// `region`: the range the core's allocations go to.
    pub region: crate::region::CoreState,
    /// `record_table`: the place and cursor the core's records go to.
    pub record: crate::record_table::CoreState,
    /// `lean_heap`: the core's allocation counters.
    pub heap: crate::lean_heap::CoreState,
    /// `ffi`: the thread the core runs.
    pub ffi: crate::ffi::CoreState,
    /// `lean_ready`: the core's runtime handshake flags.
    pub lean_ready: crate::lean_ready::CoreState,
}

impl CoreBlock {
    /// Core `core`'s block as boot first sees it.
    #[must_use]
    pub const fn new(core: u64) -> Self {
        Self {
            per_cpu: PerCpuData::new(core),
            smp: crate::smp::CoreState::new(core == 0),
            stats: crate::per_cpu_stats::PerCpuStats::zero(),
            shootdown: crate::shootdown::CoreState::quiescent_at_boot(),
            kernel_entry: crate::kernel_entry::CoreState::new(),
            fp: crate::fp_context::CoreState::new(),
            trap: crate::trap::CoreState::new(),
            entry_words: crate::user_translation::CoreState::new(),
            return_frame: crate::svc_dispatch::CoreState::new(),
            #[cfg(not(loom))]
            stall: crate::remote_stall::CoreState::new(),
            region: crate::region::CoreState::new(),
            record: crate::record_table::CoreState::new(),
            heap: crate::lean_heap::CoreState::new(),
            ffi: crate::ffi::CoreState::new(),
            lean_ready: crate::lean_ready::CoreState::new(),
        }
    }
}

/// The boot core's block.  `#[no_mangle]` so the image's monitor readers
/// (`scripts/test_qemu_release_console.sh`) find it by name.
#[no_mangle]
pub static CORE0: CoreBlock = CoreBlock::new(0);

/// Whether this build runs the cores the Lean kernel picks, in a range set
/// up at boot, rather than the four fixed blocks.
pub const STARTED_FROM_LEAN: bool = cfg!(all(feature = "hw_target", target_os = "none"));

/// The cores a build without the Lean kernel runs: the boot core and the
/// three [`FIXED_BLOCKS`].
pub const FIXED_CORES: usize = 4;

/// The usable bytes of a secondary core's stack, above its unmapped guard
/// page: `PerCoreLayout`'s stack part, and the HAL-only image's 128 KiB
/// `.smp_stacks` slot less its guard.  The range's set-up checks the Lean
/// layout agrees.
pub const CORE_STACK_BYTES: usize = 0x2_0000 - crate::mmu::STACK_GUARD_SIZE as usize;

/// The secondary cores' blocks in a build that runs [`FIXED_CORES`] cores.
#[cfg(not(all(feature = "hw_target", target_os = "none")))]
pub static FIXED_BLOCKS: [CoreBlock; FIXED_CORES - 1] =
    [CoreBlock::new(1), CoreBlock::new(2), CoreBlock::new(3)];

/// The cores whose blocks exist: 1 until the range is set up, then the
/// count the boot started (or [`FIXED_CORES`] in a fixed build).  Published
/// with `Release` once every block below it is written, so a reader that sees
/// a count sees the blocks.
static CORE_COUNT: AtomicUsize = AtomicUsize::new(if STARTED_FROM_LEAN { 1 } else { FIXED_CORES });

/// The translation words a secondary programs before it turns translation
/// on: the boot core's (`mmu::secondary_translation_words`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TranslationWords {
    /// `TTBR0`: the boot L1 table.
    pub ttbr0: u64,
    /// `TCR`.
    pub tcr: u64,
    /// `MAIR`.
    pub mair: u64,
    /// `SCTLR`: the full bitmap, translation and caches on.
    pub sctlr: u64,
}

/// **Everything a starting secondary reads with its caches off**, besides
/// its own block's entry words ([`PerCpuData`]): `[base, base + bytes)`, the
/// first block and the stride, for the entry stub's check of the block it is
/// handed, and the translation it turns on.  One cache line, so one clean
/// makes it visible ([`make_visible_to_starting_cores`]).  `boot.S` reads it
/// at these offsets, and the build script refuses any other word read before
/// translation is on (`scan_boot_s_secondary_reads_only_cleaned_words`).
#[repr(C, align(64))]
pub struct RangeRecord {
    /// The range's first byte (`0`: no range).
    pub base: AtomicUsize,
    /// The range's length.
    pub bytes: AtomicUsize,
    /// Core 1's block.
    pub first: AtomicUsize,
    /// The distance between consecutive cores' blocks.
    pub stride: AtomicUsize,
    /// `TTBR0` (offset 32).
    pub ttbr0: AtomicU64,
    /// `TCR` (offset 40).
    pub tcr: AtomicU64,
    /// `MAIR` (offset 48).
    pub mair: AtomicU64,
    /// `SCTLR` (offset 56).
    pub sctlr: AtomicU64,
}

const _: () = assert!(core::mem::size_of::<RangeRecord>() == 64);
const _: () = assert!(core::mem::offset_of!(RangeRecord, ttbr0) == 32);
const _: () = assert!(core::mem::offset_of!(RangeRecord, sctlr) == 56);

/// Where a block's counters sit, in the image for the release console gate
/// (`scripts/test_qemu_release_console.sh`), which reads them through the
/// QEMU monitor at the block's address plus this.
#[no_mangle]
#[used]
pub static CORE_BLOCK_STATS_OFFSET: usize = core::mem::offset_of!(CoreBlock, stats);

/// The range record, read by `boot.S::secondary_entry` to check the block
/// address it is handed.
#[no_mangle]
pub static CORE_RANGE: RangeRecord = RangeRecord {
    base: AtomicUsize::new(0),
    bytes: AtomicUsize::new(0),
    first: AtomicUsize::new(0),
    stride: AtomicUsize::new(0),
    ttbr0: AtomicU64::new(0),
    tcr: AtomicU64::new(0),
    mair: AtomicU64::new(0),
    sctlr: AtomicU64::new(0),
};

/// How many cores have a block.
#[inline]
#[must_use]
pub fn core_count() -> usize {
    CORE_COUNT.load(Ordering::Acquire)
}

/// Core `core`'s block, or `None` past [`core_count`].
#[inline]
#[must_use]
pub fn block(core: usize) -> Option<&'static CoreBlock> {
    if core == 0 {
        return Some(&CORE0);
    }
    if core >= core_count() {
        return None;
    }
    #[cfg(not(all(feature = "hw_target", target_os = "none")))]
    {
        FIXED_BLOCKS.get(core - 1)
    }
    #[cfg(all(feature = "hw_target", target_os = "none"))]
    {
        let address = CORE_RANGE.first.load(Ordering::Relaxed)
            + (core - 1) * CORE_RANGE.stride.load(Ordering::Relaxed);
        // SAFETY: `core < core_count()`, whose `Acquire` pairs with the
        // `Release` in `publish_range`, which follows the write of every block
        // below the count (`install_block`); each block lies in the range,
        // which is mapped kernel memory for the life of the kernel and never
        // given to an untyped.
        Some(unsafe { &*(address as *const CoreBlock) })
    }
}

/// The core whose block is at `address`, or `None` for an address that is
/// no block of a core with one.
#[must_use]
pub fn core_of_block(address: usize) -> Option<usize> {
    (0..core_count()).find(|&c| block(c).is_some_and(|b| b as *const CoreBlock as usize == address))
}

/// **The entry words of the blocks the image holds**: the boot core's (its
/// stack and fault stack are the image's), and in a fixed build the three
/// secondaries' (`.smp_stacks` and `.fault_stacks`), with the range record
/// over [`FIXED_BLOCKS`] so `boot.S::secondary_entry` accepts exactly them.
/// Called once, by the boot core, in Phase 1, before the MMU is on and before
/// any other core exists; a secondary reads them with its caches off, so
/// [`make_visible_to_starting_cores`] cleans them before the first CPU_ON.
#[cfg(target_arch = "aarch64")]
pub fn set_up_image_blocks() {
    extern "C" {
        static __stack_top: u8;
        static __fault_stacks_bottom: u8;
        #[cfg(not(all(feature = "hw_target", target_os = "none")))]
        static __smp_secondary_stack_top: u8;
    }
    let fault_bottom = &raw const __fault_stacks_bottom as u64;
    let fault = crate::mmu::FAULT_STACK_SIZE;
    CORE0.per_cpu.set_entry_words(
        &raw const CORE0 as u64,
        &raw const __stack_top as u64,
        fault_bottom + fault,
    );
    #[cfg(not(all(feature = "hw_target", target_os = "none")))]
    {
        let secondary_top = &raw const __smp_secondary_stack_top as u64;
        for (i, b) in FIXED_BLOCKS.iter().enumerate() {
            let core = i as u64 + 1;
            b.per_cpu.set_entry_words(
                b as *const CoreBlock as u64,
                secondary_top - (core - 1) * crate::mmu::SECONDARY_STACK_STRIDE,
                fault_bottom + (core + 1) * fault,
            );
        }
        CORE_RANGE
            .base
            .store(FIXED_BLOCKS.as_ptr() as usize, Ordering::Relaxed);
        CORE_RANGE
            .bytes
            .store(core::mem::size_of_val(&FIXED_BLOCKS), Ordering::Relaxed);
        CORE_RANGE
            .first
            .store(FIXED_BLOCKS.as_ptr() as usize, Ordering::Relaxed);
        CORE_RANGE
            .stride
            .store(core::mem::size_of::<CoreBlock>(), Ordering::Relaxed);
    }
}

/// **Make visible what the starting secondaries read with their caches off**,
/// called by the boot core once, after the blocks of cores `1..cores` are
/// written and before the first CPU_ON.  A core whose caches are off reads
/// memory, not the boot core's cache, and the boot core wrote these words
/// through its cache: the range record (with the translation words recorded
/// here) and each block's entry words ([`PerCpuData`]).  `boot.S` turns
/// translation on before it reads anything else or touches its stack, and
/// the build script holds it to these words, so cleaning them is all that is
/// needed: cleaned to the point of coherency, then `DSB SY`.
pub fn make_visible_to_starting_cores(cores: usize) {
    let words = crate::mmu::secondary_translation_words();
    CORE_RANGE.ttbr0.store(words.ttbr0, Ordering::Relaxed);
    CORE_RANGE.tcr.store(words.tcr, Ordering::Relaxed);
    CORE_RANGE.mair.store(words.mair, Ordering::Relaxed);
    CORE_RANGE.sctlr.store(words.sctlr, Ordering::Relaxed);
    crate::cache::clean_data_range_poc(
        &raw const CORE_RANGE as u64,
        core::mem::size_of::<RangeRecord>() as u64,
    );
    for core in 1..cores {
        if let Some(b) = block(core) {
            crate::cache::clean_data_range_poc(
                &raw const b.per_cpu as u64,
                core::mem::size_of::<PerCpuData>() as u64,
            );
        }
    }
}

/// Write core `core`'s block at `address` (the range's set-up, before the
/// core is started and before [`publish_range`] counts it), with its entry
/// words: the block's own address and its stack tops.
///
/// # Safety
///
/// `address` is a block of the range, aligned to `CoreBlock`, mapped and
/// written by no one else; nothing refers to it yet.
#[cfg(all(feature = "hw_target", target_os = "none"))]
pub unsafe fn install_block(core: u64, address: usize, stack_top: u64, fault_top: u64) {
    // SAFETY: the caller's contract: an aligned, mapped block nothing else
    // refers to.
    unsafe { core::ptr::write(address as *mut CoreBlock, CoreBlock::new(core)) };
    // SAFETY: just written, and still referred to by nothing else.
    let block = unsafe { &*(address as *const CoreBlock) };
    block
        .per_cpu
        .set_entry_words(address as u64, stack_top, fault_top);
    // SAFETY: the block is referred to by nothing else yet.
    unsafe { block.entry_words.install_header() };
}

/// Publish the range: from here every core below `count` has a block.
#[cfg(all(feature = "hw_target", target_os = "none"))]
pub fn publish_range(base: usize, bytes: usize, first_block: usize, stride: usize, count: usize) {
    CORE_RANGE.first.store(first_block, Ordering::Relaxed);
    CORE_RANGE.stride.store(stride, Ordering::Relaxed);
    CORE_RANGE.base.store(base, Ordering::Relaxed);
    CORE_RANGE.bytes.store(bytes, Ordering::Relaxed);
    CORE_COUNT.store(count, Ordering::Release);
}

/// **A per-core table**: one `T` for each core, read by index.
pub trait CoreTable<T> {
    /// Core `core`'s entry, or `None` past the cores.
    fn get(&self, core: usize) -> Option<&T>;
    /// How many cores the table covers.
    fn len(&self) -> usize;
    /// Whether the table covers no core.
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl<T, const N: usize> CoreTable<T> for [T; N] {
    #[inline]
    fn get(&self, core: usize) -> Option<&T> {
        <[T]>::get(self, core)
    }
    #[inline]
    fn len(&self) -> usize {
        N
    }
}

impl<T> CoreTable<T> for [T] {
    #[inline]
    fn get(&self, core: usize) -> Option<&T> {
        <[T]>::get(self, core)
    }
    #[inline]
    fn len(&self) -> usize {
        <[T]>::len(self)
    }
}

/// **A field of every core's block**, as a per-core table.
pub struct PerCore<T: 'static> {
    pick: fn(&'static CoreBlock) -> &'static T,
}

impl<T: 'static> PerCore<T> {
    /// The table of the field `pick` selects.
    #[must_use]
    pub const fn new(pick: fn(&'static CoreBlock) -> &'static T) -> Self {
        Self { pick }
    }

    /// Core `core`'s entry, or `None` past the cores.
    #[inline]
    #[must_use]
    pub fn get(&self, core: usize) -> Option<&'static T> {
        block(core).map(self.pick)
    }

    /// How many cores have a block.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        core_count()
    }

    /// Whether no core has a block (never, once boot has begun).
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Every core's entry, in core order.
    pub fn iter(&self) -> impl Iterator<Item = &'static T> + '_ {
        (0..core_count()).filter_map(move |core| block(core).map(self.pick))
    }
}

impl<T: 'static> CoreTable<T> for PerCore<T> {
    #[inline]
    fn get(&self, core: usize) -> Option<&T> {
        PerCore::get(self, core)
    }
    #[inline]
    fn len(&self) -> usize {
        PerCore::len(self)
    }
}

impl<T: 'static> core::ops::Index<usize> for PerCore<T> {
    type Output = T;
    #[inline]
    fn index(&self, core: usize) -> &T {
        match block(core) {
            Some(b) => (self.pick)(b),
            None => panic!("per-core table read past the cores"),
        }
    }
}
