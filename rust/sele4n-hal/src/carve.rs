// SPDX-License-Identifier: GPL-3.0-or-later
//! The carve's cells in the untyped's own memory (WS-UC UC9).
//!
//! `SeLe4n.Kernel.buildCarvedObject` is the one Lean extern a retype calls to
//! build a carved object of a kind whose cells live in its untyped's range
//! (TCB, endpoint, notification, CNode, reply, scheduling context, and since
//! UC10 VSpace root, page table and ASID pool).  Its
//! body is the builder `carvedRegionObject`, exported as
//! `sele4n_carved_region_object`; this module is the extern's definition on
//! the image.  It begins the object's range as this core's allocation
//! context ([`crate::region::enter_context`]), calls the builder, and ends
//! the context, so every cell the builder allocates comes from the range and
//! none from the kernel heap ([`crate::lean_heap`] routes by context, and its
//! frees by address).  The builder takes and returns Lean objects only; this
//! module reads none of them.
//!
//! A refusal to begin the range halts the system, as the heap halts on its
//! own faults: the carve's admission has already placed the range inside the
//! untyped and above its free index, so a refusal here is a broken invariant,
//! not a state a caller can recover from.
//!
//! The host executables carry their own definition of the symbol
//! (`SeLe4n.Testing.CarveRegionHost`), which calls the builder directly.

#[cfg(feature = "hw_target")]
use crate::lean_runtime::Obj;

/// The objects built in their range since the start, and the cells their ranges hold once built (each range's live
/// count read right after its build).  The heap gate holds a carve of a
/// range kind to zero heap cells and to its object's own cells here.  Test
/// images only: the entry lock serialises every build, so plain relaxed
/// counters suffice.
#[cfg(all(feature = "hw_target", feature = "smp_exercisers"))]
static BUILT: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// The cells the ranges built since the start hold ([`BUILT`]); a range
/// whose live count could not be read adds `u64::MAX`, which no pin meets.
#[cfg(all(feature = "hw_target", feature = "smp_exercisers"))]
static BUILT_CELLS: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// The region cells freed since the start: every free the heap routes to a
/// range ([`crate::lean_heap::kernel_free`]).  Test images only.
#[cfg(all(feature = "hw_target", feature = "smp_exercisers"))]
static REGION_FREES: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// Counts one region cell freed ([`REGION_FREES`]).
#[cfg(all(feature = "hw_target", feature = "smp_exercisers"))]
pub fn note_region_free() {
    REGION_FREES.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
}

/// The region cells freed since the start ([`REGION_FREES`]).
#[cfg(all(feature = "hw_target", feature = "smp_exercisers"))]
pub fn region_frees() -> u64 {
    REGION_FREES.load(core::sync::atomic::Ordering::Relaxed)
}

/// The base of the range the last build used ([`last_built_base`]).
#[cfg(all(feature = "hw_target", feature = "smp_exercisers"))]
static LAST_BUILT_BASE: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// The base of the range the last build used, `0` before the first: a
/// scenario holds a carve to the bytes it expects the object in.
#[cfg(all(feature = "hw_target", feature = "smp_exercisers"))]
pub fn last_built_base() -> u64 {
    LAST_BUILT_BASE.load(core::sync::atomic::Ordering::Relaxed)
}

/// Counts one object built in its own cells at `base`, holding `cells` once
/// built ([`BUILT`], [`BUILT_CELLS`]): a range's build here, and (WS-UC UC10)
/// a record's build in its record table place
/// ([`crate::record_table::sele4n_build_object_record`]).  `u64::MAX` cells
/// for a count that could not be read, which no pin meets.
#[cfg(all(feature = "hw_target", feature = "smp_exercisers"))]
pub fn note_built(base: u64, cells: u64) {
    use core::sync::atomic::Ordering;
    BUILT.fetch_add(1, Ordering::Relaxed);
    LAST_BUILT_BASE.store(base, Ordering::Relaxed);
    BUILT_CELLS
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |c| {
            Some(c.saturating_add(cells))
        })
        .ok();
}

/// The objects built in their range since the start, and the cells their
/// ranges held once built; a reader takes the difference of two readings.
#[cfg(all(feature = "hw_target", feature = "smp_exercisers"))]
pub fn built_totals() -> (u64, u64) {
    use core::sync::atomic::Ordering;
    (
        BUILT.load(Ordering::Relaxed),
        BUILT_CELLS.load(Ordering::Relaxed),
    )
}

#[cfg(feature = "hw_target")]
extern "C" {
    /// # Safety
    ///
    /// The Lean builder `SeLe4n.Kernel.carvedRegionObject`.  It takes one
    /// reference to each object argument and returns one reference to an
    /// `Option KernelObject`.  It must run inside a kernel entry, like every
    /// Lean definition the kernel reaches.
    fn sele4n_carved_region_object(
        child: u32,
        base: u64,
        k: Obj,
        n: Obj,
        dom: Obj,
        core: Obj,
    ) -> Obj;
}

/// `SeLe4n.Kernel.buildCarvedObject` on the image: the builder, with this
/// core's allocations sent to the `2^log2` bytes at `base` while it runs.
/// `page` is the range's declared hardware page (`regionPageW` in Lean: a
/// table's top page, `0` for every other kind): no cell is built on it, and
/// the carve's own zero of it is the one zero the backstop admits while the
/// range is live ([`crate::region::admit_page_zero`]).
///
/// Lean calls it from inside a retype, which runs inside a kernel entry, so
/// the kernel-entry lock is held and only this core runs Lean.  The
/// references to `k`, `n`, `dom` and `core` pass to the builder, which
/// consumes them; the result's reference passes to the caller.
///
/// # Safety
///
/// `k`, `n`, `dom` and `core` are owned references to the Lean values the
/// builder's type names (a `Nat`, a `Nat`, a `DomainId`, a `CoreId`), which
/// the compiled Lean call (owned arguments) supplies, and the caller holds
/// the kernel-entry lock.
#[cfg(feature = "hw_target")]
#[no_mangle]
pub unsafe extern "C" fn sele4n_build_carved_object(
    base: u64,
    log2: u8,
    child: u32,
    k: Obj,
    n: Obj,
    dom: Obj,
    core: Obj,
    page: u64,
) -> Obj {
    let guard = match crate::region::enter_context(base as usize, u32::from(log2), page as usize) {
        Ok(guard) => guard,
        Err(fault) => crate::region::halt(fault),
    };
    // SAFETY: forwarded from the caller: the references are owned and passed
    // on exactly once, and the entry lock makes the Lean runtime this core's.
    let built = unsafe { sele4n_carved_region_object(child, base, k, n, dom, core) };
    drop(guard);
    #[cfg(feature = "smp_exercisers")]
    note_built(
        base,
        crate::region::kernel_live_count(base as usize).unwrap_or(u64::MAX),
    );
    built
}
