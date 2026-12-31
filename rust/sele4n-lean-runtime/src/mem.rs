//! Where the runtime's memory comes from: the installed [`Platform`]'s
//! allocator (`crate::platform`).  On the kernel image that is the kernel heap,
//! the one arena `lean.h`'s inline small-object paths also allocate from, so an
//! object allocated inline and freed here, or allocated here and freed inline,
//! meets the same allocator.  The crate's own host tests install a private heap
//! per test thread (`crate::test_platform`): the tests count allocations, and a
//! shared heap would let one test's objects show up in another's count.
//!
//! Every function here answers `None` / `false` rather than halting; deciding
//! that a failure is fatal belongs to the caller, which knows which Lean
//! contract the failure breaks.
//!
//! [`Platform`]: crate::Platform

/// Bytes a request is aligned to.  Every Lean object is word-aligned and nothing
/// the runtime allocates asks for more.
const ALIGN: usize = 8;

/// `size` bytes, word-aligned, or `None` when the heap cannot serve them.
pub(crate) fn alloc(size: usize) -> Option<usize> {
    crate::platform::alloc(size.max(1), ALIGN)
}

/// Returns `addr` to the heap.  `false` when `addr` is not a live allocation —
/// a lifetime error the caller must not continue past.
#[must_use]
pub(crate) fn free(addr: usize) -> bool {
    crate::platform::free(addr)
}

/// The usable size of the live allocation at `addr` — for a small object its
/// class size, which is what upstream's `lean_small_object_size` reports.
#[must_use]
pub(crate) fn usable_size(addr: usize) -> Option<usize> {
    crate::platform::usable_size(addr)
}
