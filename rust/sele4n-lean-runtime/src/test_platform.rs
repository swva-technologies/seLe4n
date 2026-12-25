//! The platform this crate's own host tests install: a private heap per test
//! thread over the host allocator, with the two counters the tests read.  It is
//! what lets the crate be tested without the HAL, the way a user program links
//! it.  A private heap per thread, because a test checks that an operation
//! allocates nothing (or exactly what it returns) and that it leaks nothing,
//! and a heap shared between test threads would mix their counts.

extern crate std;

use core::cell::RefCell;
use std::alloc::{self, Layout};
use std::collections::BTreeMap;

/// Bytes each test thread's heap serves at most: 16 MiB, enough for the
/// largest operand the tests build.  A request past it is refused, as an
/// exhausted kernel heap refuses one.
const BUDGET: usize = 16 << 20;

#[derive(Default)]
struct Heap {
    /// Every live allocation, by address, with the layout it was made with.
    live: BTreeMap<usize, Layout>,
    /// Bytes the live allocations hold.
    bytes: usize,
    /// Successful allocations so far.
    allocations: u64,
}

std::thread_local! {
    static HEAP: RefCell<Heap> = RefCell::new(Heap::default());
}

/// The test platform: the host allocator, accounted per thread.
pub struct TestPlatform;

impl crate::Platform for TestPlatform {
    fn alloc(size: usize, align: usize) -> Option<usize> {
        let layout = Layout::from_size_align(size.max(1), align)
            .ok()?
            .pad_to_align();
        HEAP.with(|h| {
            let mut h = h.borrow_mut();
            let bytes = h
                .bytes
                .checked_add(layout.size())
                .filter(|&b| b <= BUDGET)?;
            // SAFETY: `layout` has a non-zero size.
            let addr = unsafe { alloc::alloc(layout) } as usize;
            if addr == 0 {
                return None;
            }
            h.live.insert(addr, layout);
            h.bytes = bytes;
            h.allocations += 1;
            Some(addr)
        })
    }

    fn free(addr: usize) -> bool {
        HEAP.with(|h| {
            let mut h = h.borrow_mut();
            let Some(layout) = h.live.remove(&addr) else {
                return false;
            };
            h.bytes -= layout.size();
            // SAFETY: `addr` was returned by `alloc::alloc(layout)` and was
            // live until the line above removed it.
            unsafe { alloc::dealloc(addr as *mut u8, layout) };
            true
        })
    }

    fn usable_size(addr: usize) -> Option<usize> {
        HEAP.with(|h| h.borrow().live.get(&addr).map(|l| l.size()))
    }

    fn diagnostic(_prefix: &str, _message: &[u8]) {
        // The harness reports the panic `halt` raises instead.
    }

    fn halt(reason: &str) -> ! {
        panic!("lean_runtime fatal: {reason}");
    }
}

crate::lean_runtime_platform!(TestPlatform);

/// Successful allocations in this thread's heap so far, for checks that an
/// operation allocates nothing (or exactly what it returns).
pub fn allocations() -> u64 {
    HEAP.with(|h| h.borrow().allocations)
}

/// Live allocations in this thread's heap, for leak checks.
pub fn live_allocations() -> usize {
    HEAP.with(|h| h.borrow().live.len())
}
