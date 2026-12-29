// SPDX-License-Identifier: GPL-3.0-or-later
//! The carve's cells in the untyped's own memory (WS-UC UC9).
//!
//! `SeLe4n.Kernel.buildCarvedObject` is the one Lean extern a retype calls to
//! build a carved object of a kind whose cells live in its untyped's range
//! (TCB, endpoint, notification, CNode, reply, scheduling context).  Its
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

#[cfg(feature = "hw_target")]
extern "C" {
    /// # Safety
    ///
    /// The Lean builder `SeLe4n.Kernel.carvedRegionObject`.  It takes one
    /// reference to each object argument and returns one reference to an
    /// `Option KernelObject`.  It must run inside a kernel entry, like every
    /// Lean definition the kernel reaches.
    fn sele4n_carved_region_object(child: u64, k: Obj, n: Obj, dom: Obj, core: Obj) -> Obj;
}

/// `SeLe4n.Kernel.buildCarvedObject` on the image: the builder, with this
/// core's allocations sent to the `2^log2` bytes at `base` while it runs.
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
    child: u64,
    k: Obj,
    n: Obj,
    dom: Obj,
    core: Obj,
) -> Obj {
    let guard = match crate::region::enter_context(base as usize, u32::from(log2)) {
        Ok(guard) => guard,
        Err(fault) => crate::region::halt(fault),
    };
    // SAFETY: forwarded from the caller: the references are owned and passed
    // on exactly once, and the entry lock makes the Lean runtime this core's.
    let built = unsafe { sele4n_carved_region_object(child, k, n, dom, core) };
    drop(guard);
    built
}
