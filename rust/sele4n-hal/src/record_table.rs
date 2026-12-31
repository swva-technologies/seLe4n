// SPDX-License-Identifier: GPL-3.0-or-later
//! **The record table** (WS-UC UC10, decision D1 as amended): the
//! boot-reserved place of every frame's and child untyped's object record.
//!
//! A frame and a child untyped are memory handed out as memory, so their
//! records cannot live in the range the carve hands out: seL4 charges an
//! untyped exactly the frame's or the child's bytes, and a 4 KiB untyped
//! still becomes one 4 KiB frame.  The boot reserves one table from physical
//! RAM instead, as it reserves the region map ([`crate::region`]): one
//! **place** of [`PLACE_BYTES`] bytes for each object id below the kernel's
//! object limit (`SeLe4n.Model.maxObjects`), followed by one state word of
//! [`STATE_BYTES`] bytes per place.  The Lean boot lays it out
//! (`Platform.Boot.RecordTableReservation`) and [`register_table`] checks
//! the layout.  No untyped covers the table and every thread-memory decode
//! refuses it ([`crate::region::thread_ram_covered`]), so it is kernel-only.
//!
//! **An id's place is fixed by the id.**  The carve that creates an id builds
//! its record there ([`sele4n_build_object_record`]): this core's allocations
//! go to the place, bumped in 8-byte cells, while the Lean builder runs
//! ([`enter_place`]).  Nothing else ever allocates in the table.
//!
//! **The state word** of a place is two bitmaps of one bit per 8-byte cell:
//! the low byte marks where a cell starts (and where the last one ends, when
//! that is inside the place), the high byte which cells are live.  A free
//! clears the cell's live bit with one atomic update, which also refuses a
//! double free, and takes no lock.  A cell's size is the distance to the next
//! start bit, or to the end of the place.
//!
//! **The backstop.**  A place is begun again only when its id is created
//! again, and the kernel returns an id to its pool only when the object that
//! held it is retired (`SeLe4n.Kernel.windowObjId_recordPlace_fresh`).  Beginning a place whose live bits are not all clear halts
//! ([`RecordFault::LivePlace`]): a record that outlived its object can never
//! be overwritten by its id's next record.  The proofs make the id fresh;
//! the live bits catch a cell the runtime still holds.

#[cfg(test)]
mod tests;

use core::sync::atomic::{AtomicU16, AtomicUsize, Ordering};

use crate::region::CELL_ALIGN;

/// The bytes of one place: the most a frame's or a child untyped's record
/// takes (`Platform.Boot.recordPlaceBytes`, which the Lean build checks each
/// record's cells against: `SeLe4n.Testing.RecordPlaceFit`).
pub const PLACE_BYTES: usize = 64;

/// The cells of one place, one bit of each state byte apiece.
pub const PLACE_CELLS: usize = PLACE_BYTES / CELL_ALIGN;

/// The bytes of one place's state word (`Platform.Boot.recordStateBytes`).
pub const STATE_BYTES: usize = core::mem::size_of::<u16>();

const _: () = assert!(
    PLACE_CELLS == 8,
    "a state byte holds one bit per cell of a place"
);
const _: () = assert!(PLACE_BYTES.is_multiple_of(CELL_ALIGN));

/// The bytes a table of `places` places takes, rounded up to whole pages: the
/// places, then their state words.  `None` on overflow.
#[must_use]
pub const fn table_bytes(places: usize) -> Option<usize> {
    let Some(per) = PLACE_BYTES.checked_add(STATE_BYTES) else {
        return None;
    };
    match places.checked_mul(per) {
        Some(raw) => raw.checked_next_multiple_of(crate::lean_heap::PAGE_SIZE),
        None => None,
    }
}

/// Why a record table request was refused.  On the image every one halts the
/// system; the host tests read them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordFault {
    /// No table is registered, or the id has no place in it.
    NoPlace {
        /// The id asked for.
        id: u64,
    },
    /// The address is in no place, or is not the start of a cell.
    NotCell,
    /// The cell was freed already.
    NotLive,
    /// The backstop: a place about to be begun again still holds live cells.
    LivePlace {
        /// The place's id.
        id: u64,
        /// Its live bits.
        live: u8,
    },
    /// A bump would pass the place's end.
    PlaceFull {
        /// The place's id.
        id: u64,
        /// The cursor before the bump.
        cursor: usize,
        /// The bytes asked for.
        size: usize,
    },
    /// An alignment beyond [`CELL_ALIGN`] was asked for.
    Alignment,
    /// The core already holds a place.
    ContextBusy,
    /// A table is registered already.
    AlreadyRegistered,
    /// The table is empty, not page aligned, or overflows the address space.
    Misaligned,
    /// The table meets RAM the region map covers or a region map reservation.
    Overlap,
    /// The table is not RAM the boot map covers.
    Unmapped,
    /// The boot laid the table out with a place or state-word size other than
    /// [`PLACE_BYTES`] and [`STATE_BYTES`].
    SizeMismatch {
        /// The boot's place size.
        place: usize,
        /// The boot's state-word size.
        state: usize,
    },
}

impl crate::uart::ConsoleWrite for RecordFault {
    fn write_to(&self, uart: &crate::uart::Uart) {
        use crate::uart::hex;
        let name: &str = match *self {
            Self::NoPlace { id } => {
                crate::kwrite!(uart, "NoPlace { id: ", id, " }");
                return;
            }
            Self::NotCell => "NotCell",
            Self::NotLive => "NotLive",
            Self::LivePlace { id, live } => {
                crate::kwrite!(uart, "LivePlace { id: ", id, ", live: ", hex(live), " }");
                return;
            }
            Self::PlaceFull { id, cursor, size } => {
                crate::kwrite!(
                    uart,
                    "PlaceFull { id: ",
                    id,
                    ", cursor: ",
                    cursor,
                    ", size: ",
                    size,
                    " }"
                );
                return;
            }
            Self::Alignment => "Alignment",
            Self::ContextBusy => "ContextBusy",
            Self::AlreadyRegistered => "AlreadyRegistered",
            Self::Misaligned => "Misaligned",
            Self::Overlap => "Overlap",
            Self::Unmapped => "Unmapped",
            Self::SizeMismatch { place, state } => {
                crate::kwrite!(
                    uart,
                    "SizeMismatch { place: ",
                    place,
                    ", state: ",
                    state,
                    " }"
                );
                return;
            }
        };
        uart.puts(name.as_bytes());
    }
}

/// A record table over its places and state words: the registered kernel
/// table ([`kernel_table`]) or a test's.
#[derive(Clone, Copy)]
pub struct Table<'a> {
    base: usize,
    states: &'a [AtomicU16],
}

impl<'a> Table<'a> {
    /// The table of `states.len()` places from `base`.
    ///
    /// # Safety
    ///
    /// `[base, base + states.len() * PLACE_BYTES)` must be memory the caller
    /// may hand out as cells for as long as the table lives, which nothing
    /// else names, and `states` the places' state words.
    #[must_use]
    pub const unsafe fn new(base: usize, states: &'a [AtomicU16]) -> Self {
        Self { base, states }
    }

    /// The places the table holds.
    #[must_use]
    pub fn places(&self) -> usize {
        self.states.len()
    }

    /// Whether `addr` lies in one of the table's places.
    #[must_use]
    pub fn holds(&self, addr: usize) -> bool {
        addr.wrapping_sub(self.base) < self.places() * PLACE_BYTES
    }

    /// The first byte of `id`'s place.
    ///
    /// # Errors
    ///
    /// `NoPlace` when the table has no place for `id`.
    pub fn place_of(&self, id: u64) -> Result<usize, RecordFault> {
        usize::try_from(id)
            .ok()
            .filter(|&i| i < self.places())
            .map(|i| self.base + i * PLACE_BYTES)
            .ok_or(RecordFault::NoPlace { id })
    }

    /// The id and cell number of the cell starting at `addr`.
    fn cell_at(&self, addr: usize) -> Result<(usize, u32), RecordFault> {
        if !self.holds(addr) {
            return Err(RecordFault::NotCell);
        }
        let off = addr - self.base;
        if !off.is_multiple_of(CELL_ALIGN) {
            return Err(RecordFault::NotCell);
        }
        Ok((off / PLACE_BYTES, ((off % PLACE_BYTES) / CELL_ALIGN) as u32))
    }

    /// Begins `id`'s place: refuses one whose live bits are not all clear
    /// (the backstop), and otherwise clears its start bits.
    ///
    /// # Errors
    ///
    /// `NoPlace` for an id outside the table, `LivePlace` for a place still
    /// holding a live cell; nothing is changed by either.
    pub fn begin(&self, id: u64) -> Result<usize, RecordFault> {
        let place = self.place_of(id)?;
        let state = &self.states[(place - self.base) / PLACE_BYTES];
        state
            .fetch_update(Ordering::AcqRel, Ordering::Acquire, |s| {
                (s >> 8 == 0).then_some(0)
            })
            .map_err(|s| RecordFault::LivePlace {
                id,
                live: (s >> 8) as u8,
            })?;
        Ok(place)
    }

    /// Bumps a cell of `size` bytes (rounded up to [`CELL_ALIGN`]) at
    /// `cursor` in the place at `place`, marking it started and live, and
    /// marking where it ends when that is inside the place.  Returns the
    /// cell and the new cursor.
    ///
    /// # Errors
    ///
    /// `PlaceFull` when the cell would pass the place's end; `NotCell` when
    /// `place` is not a place.  A refused request changes nothing.
    pub fn bump(
        &self,
        place: usize,
        cursor: usize,
        size: usize,
    ) -> Result<(usize, usize), RecordFault> {
        if !self.holds(place) || !(place - self.base).is_multiple_of(PLACE_BYTES) {
            return Err(RecordFault::NotCell);
        }
        let index = (place - self.base) / PLACE_BYTES;
        let size = size.max(1).next_multiple_of(CELL_ALIGN);
        let end = cursor.checked_add(size).filter(|&e| e <= PLACE_BYTES);
        let Some(end) = end else {
            return Err(RecordFault::PlaceFull {
                id: index as u64,
                cursor,
                size,
            });
        };
        let cell = (cursor / CELL_ALIGN) as u32;
        let mut bits: u16 = (1 << cell) | (1 << (8 + cell));
        if end < PLACE_BYTES {
            bits |= 1 << (end / CELL_ALIGN);
        }
        self.states[index].fetch_or(bits, Ordering::AcqRel);
        Ok((place + cursor, end))
    }

    /// Frees the cell at `addr`: clears its live bit.
    ///
    /// # Errors
    ///
    /// `NotCell` when no cell starts at `addr`, `NotLive` when it was freed
    /// already; nothing is changed by either.
    pub fn free(&self, addr: usize) -> Result<(), RecordFault> {
        let (index, cell) = self.cell_at(addr)?;
        let start: u16 = 1 << cell;
        let live: u16 = 1 << (8 + cell);
        self.states[index]
            .fetch_update(Ordering::AcqRel, Ordering::Acquire, |s| {
                (s & start != 0 && s & live != 0).then_some(s & !live)
            })
            .map(|_| ())
            .map_err(|s| {
                if s & start == 0 {
                    RecordFault::NotCell
                } else {
                    RecordFault::NotLive
                }
            })
    }

    /// The bytes of the live cell at `addr`: to the next start bit, or to the
    /// place's end.
    ///
    /// # Errors
    ///
    /// As [`Table::free`].
    pub fn cell_size(&self, addr: usize) -> Result<usize, RecordFault> {
        let (index, cell) = self.cell_at(addr)?;
        let s = self.states[index].load(Ordering::Acquire);
        if s & (1 << cell) == 0 {
            return Err(RecordFault::NotCell);
        }
        if s & (1 << (8 + cell)) == 0 {
            return Err(RecordFault::NotLive);
        }
        let later = (s & 0xff) >> (cell + 1);
        let cells = if later == 0 {
            PLACE_CELLS as u32 - cell
        } else {
            later.trailing_zeros() + 1
        };
        Ok(cells as usize * CELL_ALIGN)
    }

    /// The live cells of `id`'s place.
    ///
    /// # Errors
    ///
    /// `NoPlace` for an id outside the table.
    pub fn live_count(&self, id: u64) -> Result<u32, RecordFault> {
        let place = self.place_of(id)?;
        Ok(
            (self.states[(place - self.base) / PLACE_BYTES].load(Ordering::Acquire) >> 8)
                .count_ones(),
        )
    }
}

// ==========================================================================
// The kernel's table: one, reserved at boot
// ==========================================================================

/// The registered table's first byte, its places, and its reserved bytes.
/// Written once at boot, before [`PLACES`] publishes them.
static BASE: AtomicUsize = AtomicUsize::new(0);
static RESERVED: AtomicUsize = AtomicUsize::new(0);
static PLACES: AtomicUsize = AtomicUsize::new(0);

/// Per core, the place its allocations go to (`0` for none) and the cursor
/// inside it.
static PLACE: crate::core_block::PerCore<AtomicUsize> =
    crate::core_block::PerCore::new(|b| &b.record.place);
static CURSOR: crate::core_block::PerCore<AtomicUsize> =
    crate::core_block::PerCore::new(|b| &b.record.cursor);

/// **A core's record place and cursor**, a field of its block.
pub struct CoreState {
    place: AtomicUsize,
    cursor: AtomicUsize,
}

impl CoreState {
    /// No place.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            place: AtomicUsize::new(0),
            cursor: AtomicUsize::new(0),
        }
    }
}

impl Default for CoreState {
    fn default() -> Self {
        Self::new()
    }
}

/// The registered table, if any.
#[must_use]
pub fn kernel_table() -> Option<Table<'static>> {
    let places = PLACES.load(Ordering::Acquire);
    if places == 0 {
        return None;
    }
    let base = BASE.load(Ordering::Relaxed);
    let states = (base + places * PLACE_BYTES) as *const AtomicU16;
    // SAFETY: a published table's state words are `places` words that
    // `register_table` zeroed and nothing else names.
    let states = unsafe { core::slice::from_raw_parts(states, places) };
    // SAFETY: `register_table`'s contract makes the places the table's.
    Some(unsafe { Table::new(base, states) })
}

/// The registered table's reservation, `(base, reserved bytes)`, or `None`.
#[must_use]
pub fn reservation() -> Option<(usize, usize)> {
    (PLACES.load(Ordering::Acquire) != 0).then(|| {
        (
            BASE.load(Ordering::Relaxed),
            RESERVED.load(Ordering::Relaxed),
        )
    })
}

/// Whether `[base, base + len)` meets the registered table's reservation.
#[must_use]
pub fn meets_table(base: usize, len: usize) -> bool {
    reservation()
        .is_some_and(|(b, l)| len > 0 && base < b.saturating_add(l) && b < base.saturating_add(len))
}

/// The table the boot names (`Platform.FFI.reserveRecordTable`, from
/// `Platform.recordTableBaseOf` and `SeLe4n.Model.maxObjects`), checked: a
/// nonempty table at a page, whose reservation ([`table_bytes`]) lies in RAM
/// `mapped` covers and meets neither RAM the region map covers nor a region
/// map reservation (`clash`).  The layout is the Lean boot's; this only
/// refuses one that does not fit.
///
/// # Errors
///
/// `Misaligned`, `Overlap` or `Unmapped`, as the reservation fails.
pub fn table_layout(
    base: usize,
    places: usize,
    mapped: impl Fn(u64, u64) -> bool,
    clash: impl Fn(usize, usize) -> bool,
) -> Result<usize, RecordFault> {
    let reserved = table_bytes(places).ok_or(RecordFault::Misaligned)?;
    if places == 0
        || !base.is_multiple_of(crate::lean_heap::PAGE_SIZE)
        || base.checked_add(reserved).is_none()
    {
        return Err(RecordFault::Misaligned);
    }
    if clash(base, reserved) {
        return Err(RecordFault::Overlap);
    }
    if !mapped(base as u64, reserved as u64) {
        return Err(RecordFault::Unmapped);
    }
    Ok(reserved)
}

/// Reserves the kernel's record table: `places` places from `base`, checked
/// ([`table_layout`]) against the boot map and the region's registered
/// extents, its state words zeroed.  `place_bytes` and `state_bytes` are the
/// sizes the boot laid it out with, which must be this module's.  `ffi_reserve_record_table` calls it once,
/// after every RAM extension's region map is registered.
///
/// # Safety
///
/// The reservation must be RAM the kernel owns at its own address for the
/// rest of its life, which no Rust reference aliases and no untyped covers.
///
/// # Errors
///
/// `SizeMismatch` for sizes other than [`PLACE_BYTES`] and [`STATE_BYTES`],
/// `AlreadyRegistered` for a second table; [`table_layout`]'s refusals.
pub unsafe fn register_table(
    base: usize,
    places: usize,
    place_bytes: usize,
    state_bytes: usize,
) -> Result<usize, RecordFault> {
    if place_bytes != PLACE_BYTES || state_bytes != STATE_BYTES {
        return Err(RecordFault::SizeMismatch {
            place: place_bytes,
            state: state_bytes,
        });
    }
    if PLACES.load(Ordering::Acquire) != 0 {
        return Err(RecordFault::AlreadyRegistered);
    }
    let reserved = table_layout(base, places, crate::mmu::is_boot_cacheable_range, |b, l| {
        crate::region::meets_covered(b, l) || crate::region::meets_reservation(b, l)
    })?;
    // SAFETY: the caller's contract; the state words lie inside the checked
    // reservation and are written once here, before the table is published.
    unsafe {
        core::ptr::write_bytes(
            (base + places * PLACE_BYTES) as *mut u8,
            0,
            places * STATE_BYTES,
        );
    }
    BASE.store(base, Ordering::Relaxed);
    RESERVED.store(reserved, Ordering::Relaxed);
    PLACES.store(places, Ordering::Release);
    Ok(reserved)
}

/// This core's place and cursor slots.
fn this_core() -> Option<(&'static AtomicUsize, &'static AtomicUsize)> {
    let core = crate::per_cpu::current_core_id_from_tpidr() as usize;
    Some((PLACE.get(core)?, CURSOR.get(core)?))
}

/// This core's allocations going to one place, with interrupts masked.
/// Dropping it ends them and restores the mask.
#[must_use = "the place is left when the guard is dropped"]
pub struct PlaceGuard {
    place: &'static AtomicUsize,
    saved_daif: u64,
}

impl Drop for PlaceGuard {
    fn drop(&mut self) {
        self.place.store(0, Ordering::Release);
        crate::interrupts::restore_interrupts(self.saved_daif);
    }
}

/// Begins `id`'s place in the kernel's table ([`Table::begin`]: the
/// backstop) and sends this core's allocations to it until the guard is
/// dropped.
///
/// # Errors
///
/// `ContextBusy` when this core already holds a place, `NoPlace` without a
/// table or a place for `id`, `LivePlace` from the backstop.  On every error
/// the interrupt mask is as it was.
pub fn enter_place(id: u64) -> Result<PlaceGuard, RecordFault> {
    let saved_daif = crate::interrupts::disable_interrupts();
    let entered = this_core()
        .filter(|(place, _)| place.load(Ordering::Acquire) == 0)
        .ok_or(RecordFault::ContextBusy)
        .and_then(|(place, cursor)| {
            let at = kernel_table()
                .ok_or(RecordFault::NoPlace { id })?
                .begin(id)?;
            cursor.store(0, Ordering::Relaxed);
            place.store(at, Ordering::Release);
            Ok(place)
        });
    match entered {
        Ok(place) => Ok(PlaceGuard { place, saved_daif }),
        Err(fault) => {
            crate::interrupts::restore_interrupts(saved_daif);
            Err(fault)
        }
    }
}

/// The allocation entries' first question: when this core holds a place, a
/// cell of `size` bytes from it (`Some`); otherwise `None`.
#[must_use]
pub fn context_alloc(size: usize, align: usize) -> Option<Result<usize, RecordFault>> {
    let (place, cursor) = this_core()?;
    let at = place.load(Ordering::Acquire);
    if at == 0 {
        return None;
    }
    if align > CELL_ALIGN {
        return Some(Err(RecordFault::Alignment));
    }
    let Some(table) = kernel_table() else {
        return Some(Err(RecordFault::NotCell));
    };
    Some(
        table
            .bump(at, cursor.load(Ordering::Relaxed), size)
            .map(|(cell, next)| {
                cursor.store(next, Ordering::Relaxed);
                cell
            }),
    )
}

/// Whether `addr` lies in the kernel table's places: the heap's frees and
/// size queries ask this before the region's.
#[must_use]
pub fn holds(addr: usize) -> bool {
    kernel_table().is_some_and(|t| t.holds(addr))
}

/// Frees the kernel table's cell at `addr` ([`Table::free`]), with no lock.
///
/// # Errors
///
/// As [`Table::free`]; `NotCell` without a table.
pub fn kernel_free(addr: usize) -> Result<(), RecordFault> {
    kernel_table().ok_or(RecordFault::NotCell)?.free(addr)
}

/// The bytes of the kernel table's cell at `addr` ([`Table::cell_size`]).
///
/// # Errors
///
/// As [`Table::cell_size`]; `NotCell` without a table.
pub fn kernel_cell_size(addr: usize) -> Result<usize, RecordFault> {
    kernel_table().ok_or(RecordFault::NotCell)?.cell_size(addr)
}

/// The fail-closed end of a record table refusal on the image: name it and
/// halt the system.  A host build panics.
pub fn halt(fault: RecordFault) -> ! {
    crate::kprintln!("[record-table] FATAL: ", fault);
    #[cfg(target_arch = "aarch64")]
    {
        crate::gic::halt_all()
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        panic!("record table fault: {fault:?}")
    }
}

// ==========================================================================
// The extern a retype calls
// ==========================================================================

#[cfg(feature = "hw_target")]
use crate::lean_runtime::Obj;

#[cfg(feature = "hw_target")]
extern "C" {
    /// # Safety
    ///
    /// The Lean builder `SeLe4n.Kernel.carvedObjectRecord`.  It takes one
    /// reference to each object argument and returns one reference to an
    /// `Option KernelObject`.  It must run inside a kernel entry, like every
    /// Lean definition the kernel reaches.
    fn sele4n_carved_object_record(base: u64, is_device: u8, k: Obj, n: Obj) -> Obj;
}

/// `SeLe4n.Kernel.buildObjectRecord` on the image: the builder, with this
/// core's allocations sent to `child`'s place in the record table while it
/// runs ([`enter_place`]).  A refusal halts the system: the carve draws
/// `child` from an id pool below the table's size, and only after the object
/// that last held it was retired, so a refusal is a broken invariant.
///
/// Lean calls it from inside a retype, which runs inside a kernel entry, so
/// the kernel-entry lock is held and only this core runs Lean.  `base` and
/// `is_device` are the two words the builder reads, never the parent's
/// record, so nothing the builder is handed can lend it a cell outside the
/// place.  The references to `k` and `n` pass to the builder, which consumes
/// them; the result's reference passes to the caller.
///
/// # Safety
///
/// `ut`, `k` and `n` are owned references to the Lean values the builder's
/// type names (an `UntypedObject`, a `Nat`, a `Nat`), which the compiled Lean
/// call (owned arguments) supplies, and the caller holds the kernel-entry
/// lock.
#[cfg(feature = "hw_target")]
#[no_mangle]
pub unsafe extern "C" fn sele4n_build_object_record(
    child: u32,
    base: u64,
    is_device: u8,
    k: Obj,
    n: Obj,
) -> Obj {
    let child = u64::from(child);
    let guard = match enter_place(child) {
        Ok(guard) => guard,
        Err(fault) => halt(fault),
    };
    // SAFETY: forwarded from the caller: the references are owned and passed
    // on exactly once, and the entry lock makes the Lean runtime this core's.
    let built = unsafe { sele4n_carved_object_record(base, is_device, k, n) };
    drop(guard);
    #[cfg(feature = "smp_exercisers")]
    {
        let cells = kernel_table()
            .and_then(|t| t.live_count(child).ok())
            .map_or(u64::MAX, u64::from);
        let place = kernel_table()
            .and_then(|t| t.place_of(child).ok())
            .unwrap_or(0);
        crate::carve::note_built(place as u64, cells);
    }
    built
}
