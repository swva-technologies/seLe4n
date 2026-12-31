// SPDX-License-Identifier: GPL-3.0-or-later
//! **The fatal record**: where a fatal error goes when no console can say it.
//!
//! A release build gives the board's console to a program (feature
//! `kernel_console` absent; Odo's decision D35), so the kernel prints nothing,
//! and seL4's release kernel likewise halts without a word.  This kernel keeps
//! one record of the first fatal error instead, in kernel memory, and every
//! halt writes it before it parks: [`crate::cpu::fatal_halt`] and
//! [`crate::gic::halt_all`] record their caller's source location, and a path
//! that knows more (an exception's syndrome, the Lean kernel's reason, a
//! panic's location) records that first through [`record`] or [`record_at`].
//! The first core to record wins; a later one, or a core the halt SGI parks,
//! changes nothing and prints nothing.  A debug build prints its diagnostic
//! as well, as before.
//!
//! # Where it lives
//!
//! Two records, `current` and `previous`, in the linker's `.fatal_record`
//! section: `NOLOAD`, inside the kernel's reserved extent, and outside `.bss`,
//! so neither the image load nor the boot's `.bss` clear touches it.  A warm
//! reset keeps RAM, so the next boot finds the record: [`rotate_at_boot`] moves
//! a valid `current` to `previous` and clears `current` before anything can
//! fail, and a debug build prints what it moved.  A debugger, a QEMU monitor
//! (`scripts/test_qemu_release_console.sh` reads it through `xp`) or a later
//! boot reads both at the symbol `sele4n_fatal_record`.  No untyped covers the
//! reserved extent, so no program can write it.
//!
//! # Layout
//!
//! Each record is sixteen 64-bit words ([`FatalRecord`]); `magic` is written
//! last, after a barrier, so a record with the magic is whole.

use core::cell::UnsafeCell;

/// The `magic` word of a whole record: `"SELE4NFR"` in ASCII, little-endian.
pub const FATAL_RECORD_MAGIC: u64 = u64::from_le_bytes(*b"SELE4NFR");

/// What stopped the kernel.  The values are the record's `reason` word and
/// never change meaning; a new reason takes a new value.
#[repr(u64)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FatalReason {
    /// A halt site ([`crate::cpu::fatal_halt`], [`crate::gic::halt_all`]):
    /// the location is the site's.
    Halt = 1,
    /// A Rust panic: the location is the panic's.
    Panic = 2,
    /// An exception the kernel cannot return from: `words` are `ESR_EL1`,
    /// `ELR_EL1`, `FAR_EL1` and `SPSR_EL1`.
    KernelException = 3,
    /// The Lean kernel stopped (`ffi_fatal_halt_all`): `words[0]` is its
    /// reason (`SeLe4n.Platform.FFI.FatalCode`).
    LeanKernel = 4,
    /// The Lean runtime refused a contract (`lean_platform`): `words[0]` and
    /// `words[1]` are the address and length of its static reason text.
    LeanRuntime = 5,
}

/// One fatal record: sixteen words, `magic` last to be written.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FatalRecord {
    /// [`FATAL_RECORD_MAGIC`] when the record is whole, else anything.
    pub magic: u64,
    /// A [`FatalReason`] value.
    pub reason: u64,
    /// The recording core's index (`TPIDR_EL1`'s per-core block; 0 before
    /// the per-core data is installed).
    pub core: u64,
    /// The source file's address in the image that recorded it.
    pub file: u64,
    /// The source file name's length in bytes.
    pub file_len: u64,
    /// The source line.
    pub line: u64,
    /// The source column.
    pub column: u64,
    /// The reason's own words (see [`FatalReason`]).
    pub words: [u64; 4],
    /// Reserved, zero.
    pub reserved: [u64; 5],
}

impl FatalRecord {
    /// The record with every word zero: no fatal error.
    pub const EMPTY: Self = Self {
        magic: 0,
        reason: 0,
        core: 0,
        file: 0,
        file_len: 0,
        line: 0,
        column: 0,
        words: [0; 4],
        reserved: [0; 5],
    };

    /// Whether the record is whole.
    #[must_use]
    pub const fn is_valid(&self) -> bool {
        self.magic == FATAL_RECORD_MAGIC
    }
}

const _: () = assert!(core::mem::size_of::<FatalRecord>() == 128);

/// The two records and the claim word.  `claim` is 0 until a core records;
/// that core's index plus one afterwards.
#[repr(C, align(4096))]
pub struct FatalArea {
    /// This boot's record.
    pub current: FatalRecord,
    /// The record the previous boot left, moved here by [`rotate_at_boot`].
    pub previous: FatalRecord,
    /// Which core recorded this boot's fatal error, plus one; 0 for none.
    pub claim: u64,
}

/// The area, behind interior mutability: written only through this module's
/// volatile accessors, by the boot core before any other core runs
/// ([`rotate_at_boot`]) or by the one core that wins the claim.
#[repr(transparent)]
pub struct FatalAreaCell(UnsafeCell<FatalArea>);

// SAFETY: every write goes through `rotate_at_boot` (one core, before any
// other runs) or through `record_at` after winning `claim`, so no two cores
// write the area at once; a reader may see a record without its magic, which
// is what the magic-last order makes harmless.
unsafe impl Sync for FatalAreaCell {}

/// The fatal record: the symbol a debugger and the QEMU release lane read.
#[cfg_attr(target_os = "none", link_section = ".fatal_record")]
#[cfg_attr(target_os = "none", export_name = "sele4n_fatal_record")]
pub static FATAL_AREA: FatalAreaCell = FatalAreaCell(UnsafeCell::new(FatalArea {
    current: FatalRecord::EMPTY,
    previous: FatalRecord::EMPTY,
    claim: 0,
}));

/// The area's address.
fn area() -> *mut FatalArea {
    FATAL_AREA.0.get()
}

/// Read a record whole.
fn read_record(at: *const FatalRecord) -> FatalRecord {
    // SAFETY: `at` is one of the two records of `FATAL_AREA`, a live static,
    // and a volatile read of plain words is defined for any bit pattern.
    unsafe { core::ptr::read_volatile(at) }
}

/// Write a record, its magic last after a barrier.
fn write_record(at: *mut FatalRecord, record: &FatalRecord) {
    let body = FatalRecord {
        magic: 0,
        ..*record
    };
    // SAFETY: `at` is one of the two records of `FATAL_AREA`, a live static
    // whose writers this module serialises (see `FatalAreaCell`).
    unsafe {
        core::ptr::write_volatile(at, body);
        barrier();
        core::ptr::write_volatile(core::ptr::addr_of_mut!((*at).magic), record.magic);
        barrier();
    }
    clean_to_memory(at.cast::<u8>(), core::mem::size_of::<FatalRecord>());
}

/// Clean `[at, at + len)` from the data caches to the point of coherency, so
/// a reset that drops the caches, or an observer that reads memory past
/// them, still finds the record.
fn clean_to_memory(at: *const u8, len: usize) {
    #[cfg(target_arch = "aarch64")]
    {
        let mut line = (at as usize) & !63;
        let end = at as usize + len;
        while line < end {
            // SAFETY: a clean-and-invalidate by address of memory this
            // module owns (the fatal record) changes no value and has no
            // memory-safety precondition.
            unsafe {
                core::arch::asm!("dc civac, {0}", in(reg) line, options(nostack, preserves_flags))
            };
            line += 64;
        }
        barrier();
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        let _ = (at, len);
    }
}

/// Order the record's stores before what follows, for an observer on
/// another core or outside the machine.
#[inline(always)]
fn barrier() {
    #[cfg(target_arch = "aarch64")]
    // SAFETY: a data synchronization barrier has no memory-safety
    // precondition.
    unsafe {
        core::arch::asm!("dsb sy", options(nostack, preserves_flags))
    };
    #[cfg(not(target_arch = "aarch64"))]
    core::sync::atomic::fence(core::sync::atomic::Ordering::SeqCst);
}

/// **Run once, on the boot core, before anything can fail**: move a whole
/// `current` record (the previous boot's) to `previous`, then clear `current`
/// and the claim.  A `current` without the magic is no record and leaves
/// `previous` as it was.  Plain volatile accesses, no atomics: the boot core
/// runs this with translation off, where an exclusive access may never
/// succeed.  Returns the previous boot's record, if it left one.
pub fn rotate_at_boot() -> Option<FatalRecord> {
    let a = area();
    // SAFETY: `a` is `FATAL_AREA`'s, a live static; the boot core is the only
    // PE running.
    let (current, previous, claim) = unsafe {
        (
            core::ptr::addr_of_mut!((*a).current),
            core::ptr::addr_of_mut!((*a).previous),
            core::ptr::addr_of_mut!((*a).claim),
        )
    };
    let left = read_record(current);
    let moved = if left.is_valid() {
        write_record(previous, &left);
        Some(left)
    } else {
        None
    };
    write_record(current, &FatalRecord::EMPTY);
    // SAFETY: as above.
    unsafe { core::ptr::write_volatile(claim, 0) };
    barrier();
    moved
}

/// The record `previous` holds, if it is whole.
#[must_use]
pub fn previous() -> Option<FatalRecord> {
    let a = area();
    // SAFETY: `a` is `FATAL_AREA`'s, a live static.
    let r = read_record(unsafe { core::ptr::addr_of!((*a).previous) });
    r.is_valid().then_some(r)
}

/// The record `current` holds, if it is whole.
#[must_use]
pub fn current() -> Option<FatalRecord> {
    let a = area();
    // SAFETY: `a` is `FATAL_AREA`'s, a live static.
    let r = read_record(unsafe { core::ptr::addr_of!((*a).current) });
    r.is_valid().then_some(r)
}

/// Claim the record for this core: true for the first claimant of this
/// boot.  With translation on the claim is a compare-and-swap; with it off
/// (only the boot core runs then, before any secondary is released) a plain
/// read and write, since an exclusive access to Device memory may never
/// succeed.
fn claim(core: u64) -> bool {
    let a = area();
    // SAFETY: `a` is `FATAL_AREA`'s, a live static; `claim` is a naturally
    // aligned word.
    let word = unsafe { core::ptr::addr_of_mut!((*a).claim) };
    if translation_on() {
        // SAFETY: `word` is a live, aligned `u64` that is only ever accessed
        // atomically or, before any secondary runs, by the boot core alone.
        let atomic = unsafe { core::sync::atomic::AtomicU64::from_ptr(word) };
        atomic
            .compare_exchange(
                0,
                core + 1,
                core::sync::atomic::Ordering::AcqRel,
                core::sync::atomic::Ordering::Acquire,
            )
            .is_ok()
    } else {
        // SAFETY: as above; with translation off only the boot core runs.
        unsafe {
            if core::ptr::read_volatile(word) != 0 {
                return false;
            }
            core::ptr::write_volatile(word, core + 1);
        }
        true
    }
}

/// Whether this PE translates (`SCTLR_EL1.M`); always on the host.
fn translation_on() -> bool {
    #[cfg(target_arch = "aarch64")]
    {
        crate::registers::read_sctlr_el1() & 1 != 0
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        true
    }
}

/// The executing core's index, 0 before its per-core block exists.
///
/// A fatal error can come before the boot writes `TPIDR_EL1` (a failed
/// per-core check, an early panic), so the register is never dereferenced
/// here: it is compared with the address of each `PER_CPU_DATA` slot, and a
/// value that is none of them reads as core 0.
fn core_index() -> u64 {
    #[cfg(target_arch = "aarch64")]
    {
        let tpidr: u64;
        // SAFETY: MRS TPIDR_EL1 reads a register at EL1, touches no memory
        // and changes no flags; the value is only compared, never used as a
        // pointer.
        unsafe {
            core::arch::asm!(
                "mrs {}, tpidr_el1",
                out(reg) tpidr,
                options(nomem, nostack, preserves_flags)
            );
        }
        core_index_of(tpidr)
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        0
    }
}

/// The index of the core whose block is at address `tpidr`, or 0 when
/// `tpidr` is no block's address (the register before the boot sets it).
#[cfg(any(target_arch = "aarch64", test))]
fn core_index_of(tpidr: u64) -> u64 {
    (0..crate::core_block::core_count())
        .filter_map(crate::core_block::block)
        .find(|block| core::ptr::from_ref(*block) as u64 == tpidr)
        .map_or(0, |block| block.per_cpu.core_id)
}

/// Record a fatal error at `location`, unless a core already recorded one
/// this boot.  Returns whether this call wrote the record.
pub fn record_at(
    reason: FatalReason,
    location: Option<&core::panic::Location<'_>>,
    words: [u64; 4],
) -> bool {
    // The host tests reach halts from many threads at once; only this
    // module's tests, which hold `tests::SERIAL`, write the one record.
    #[cfg(test)]
    if !tests::RECORDING.with(core::cell::Cell::get) {
        return false;
    }
    let core = core_index();
    if !claim(core) {
        return false;
    }
    let (file, file_len, line, column) = match location {
        Some(at) => (
            at.file().as_ptr() as u64,
            at.file().len() as u64,
            u64::from(at.line()),
            u64::from(at.column()),
        ),
        None => (0, 0, 0, 0),
    };
    let record = FatalRecord {
        magic: FATAL_RECORD_MAGIC,
        reason: reason as u64,
        core,
        file,
        file_len,
        line,
        column,
        words,
        reserved: [0; 5],
    };
    let a = area();
    // SAFETY: `a` is `FATAL_AREA`'s, a live static; this core won the claim,
    // so it is the record's only writer this boot.
    write_record(unsafe { core::ptr::addr_of_mut!((*a).current) }, &record);
    true
}

/// Record a fatal error at the caller's location ([`record_at`]).
#[track_caller]
pub fn record(reason: FatalReason, words: [u64; 4]) -> bool {
    record_at(reason, Some(core::panic::Location::caller()), words)
}

/// Print the previous boot's record, in a debug build, at boot.
#[cfg(any(test, feature = "kernel_console"))]
pub fn report_previous(record: &FatalRecord) {
    crate::kprintln!(
        "[boot] the previous boot stopped on a fatal error: reason ",
        record.reason,
        ", core ",
        record.core,
        ", line ",
        record.line,
        ", words ",
        crate::uart::HexWords(&record.words)
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    extern crate std;

    /// The tests share the one static: run them under one lock.
    static SERIAL: std::sync::Mutex<()> = std::sync::Mutex::new(());

    std::thread_local! {
        /// Whether this thread's halts write the record (`record_at`).
        pub(super) static RECORDING: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    }

    /// A slot's address names its core; anything else, the reset value
    /// included, reads as core 0 and is never dereferenced.
    #[test]
    fn core_index_of_reads_only_slot_addresses() {
        let blocks = || (0..crate::core_block::core_count()).filter_map(crate::core_block::block);
        for block in blocks() {
            assert_eq!(
                core_index_of(core::ptr::from_ref(block) as u64),
                block.per_cpu.core_id
            );
        }
        assert_eq!(core_index_of(0), 0);
        assert_eq!(core_index_of(0xdead_beef_0000_0001), 0);
        let last = blocks().next_back().expect("at least one block");
        assert_eq!(core_index_of(core::ptr::from_ref(last) as u64 + 8), 0);
    }

    /// Hold the lock and record on this thread.
    fn serial() -> std::sync::MutexGuard<'static, ()> {
        let g = SERIAL
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        RECORDING.with(|r| r.set(true));
        g
    }

    #[test]
    fn the_first_record_wins_and_the_next_boot_keeps_it() {
        let _g = serial();
        let _ = rotate_at_boot();
        assert!(current().is_none());
        let recorded_at = u64::from(line!()) + 1;
        assert!(record(FatalReason::LeanKernel, [7, 0, 0, 0]));
        assert!(
            !record(FatalReason::Panic, [0; 4]),
            "a second record must lose"
        );
        let first = current().expect("the first record is whole");
        assert_eq!(first.reason, FatalReason::LeanKernel as u64);
        assert_eq!(first.words, [7, 0, 0, 0]);
        assert_eq!(first.line, recorded_at);
        // The next boot moves it to `previous` and clears `current`.
        assert_eq!(rotate_at_boot(), Some(first));
        assert!(current().is_none());
        assert_eq!(previous(), Some(first));
        // A boot that finds no whole record keeps `previous`.
        assert_eq!(rotate_at_boot(), None);
        assert_eq!(previous(), Some(first));
    }

    #[test]
    fn a_record_without_its_magic_is_no_record() {
        let _g = serial();
        let _ = rotate_at_boot();
        let a = area();
        let torn = FatalRecord {
            reason: 1,
            ..FatalRecord::EMPTY
        };
        // SAFETY: the test holds `SERIAL`, so nothing else touches the area.
        unsafe { core::ptr::write_volatile(core::ptr::addr_of_mut!((*a).current), torn) };
        assert!(current().is_none());
        let before = previous();
        assert_eq!(rotate_at_boot(), None);
        assert_eq!(previous(), before);
    }
}
