// SPDX-License-Identifier: GPL-3.0-or-later
//! The kernel's platform for its Lean runtime (`sele4n-lean-runtime`): the
//! allocator, the diagnostic line and the halt the runtime takes from the
//! program it is linked into (VZ1.1).
//!
//! On the image every object the runtime allocates lives in the kernel heap
//! ([`crate::lean_heap`]), the one arena `lean.h`'s inline small-object paths
//! (`lean_alloc_small_object_core`, `mi_free`, also defined there) allocate
//! from, so an object allocated inline and freed by the runtime, or allocated by
//! the runtime and freed inline, meets the same allocator.  A host test build
//! gives each test thread a private heap instead: the tests count allocations
//! and exercise exhaustion, and a shared arena would let one test's objects
//! show up in another's count.

/// The kernel's platform.
pub struct KernelLeanPlatform;

impl sele4n_lean_runtime::Platform for KernelLeanPlatform {
    fn alloc(size: usize, align: usize) -> Option<usize> {
        backend::alloc(size, align)
    }

    fn free(addr: usize) -> bool {
        backend::free(addr)
    }

    fn usable_size(addr: usize) -> Option<usize> {
        backend::usable_size(addr)
    }

    /// The boot UART on the image; nothing on the host, where the test
    /// harness reports the panic `halt` raises instead.
    fn diagnostic(prefix: &str, message: &[u8]) {
        #[cfg(feature = "hw_target")]
        {
            let text = core::str::from_utf8(message).unwrap_or("<non-UTF-8 message>");
            crate::kprintln!("[lean_runtime] ", prefix, text);
        }
        #[cfg(not(feature = "hw_target"))]
        {
            let _ = (prefix, message);
        }
    }

    fn halt(reason: &str) -> ! {
        #[cfg(not(target_arch = "aarch64"))]
        {
            panic!("lean_runtime fatal: {reason}");
        }
        #[cfg(target_arch = "aarch64")]
        {
            // The v0.36.2 audit: the SYSTEM halts, as at every other boot-fatal
            // refusal (the initializer, the Phase-7 topology check, the
            // shootdown timeout).  A runtime contract violation is reached only
            // after the kernel is installed, when other PEs may be serving it;
            // parking this PE alone left them running EL0 threads until each
            // wedged on the kernel-entry lock this PE still holds and halted
            // with the lock's diagnostic rather than this one's.
            let _ = crate::fatal::record(
                crate::fatal::FatalReason::LeanRuntime,
                [reason.as_ptr() as u64, reason.len() as u64, 0, 0],
            );
            crate::gic::halt_all()
        }
    }
}

sele4n_lean_runtime::lean_runtime_platform!(KernelLeanPlatform);

#[cfg(test)]
pub use backend::allocations;

#[cfg(not(test))]
mod backend {
    use crate::lean_heap;

    pub fn alloc(size: usize, align: usize) -> Option<usize> {
        lean_heap::kernel_alloc(size, align).ok()
    }

    pub fn free(addr: usize) -> bool {
        lean_heap::kernel_free(addr).is_ok()
    }

    pub fn usable_size(addr: usize) -> Option<usize> {
        lean_heap::kernel_usable_size(addr).ok()
    }
}

#[cfg(test)]
mod backend {
    extern crate std;
    use crate::lean_heap::{Heap, PAGE_SIZE};
    use core::cell::RefCell;
    use std::boxed::Box;
    use std::vec;

    /// Pages in each test thread's private heap: 16 MiB, zero-filled lazily by
    /// the host, which is enough for the largest object the tests build.
    pub const PAGES: usize = 4096;

    std::thread_local! {
        static HEAP: RefCell<Heap<'static>> = RefCell::new(private_heap());
    }

    fn private_heap() -> Heap<'static> {
        // One page of slack so the page-aligned start fits inside the buffer.
        let bytes = vec![0u8; (PAGES + 1) * PAGE_SIZE].into_boxed_slice();
        let base = Box::leak(bytes).as_mut_ptr() as usize;
        let start = (base + PAGE_SIZE - 1) & !(PAGE_SIZE - 1);
        // SAFETY: `[start, start + PAGES * PAGE_SIZE)` lies inside a buffer that
        // was just leaked, so it is valid for the life of the program and no
        // other code names it.
        let heap = unsafe { Heap::from_arena(start, PAGES * PAGE_SIZE) };
        let heap = heap.expect("private test heap");
        // One counter, core 0's, which every allocation of the thread counts in.
        heap.counting_into(Box::leak(Box::new([crate::lean_heap::CoreState::new()])))
    }

    pub fn alloc(size: usize, align: usize) -> Option<usize> {
        HEAP.with(|h| h.borrow_mut().alloc(size, align))
    }

    pub fn free(addr: usize) -> bool {
        HEAP.with(|h| h.borrow_mut().free(addr).is_ok())
    }

    pub fn usable_size(addr: usize) -> Option<usize> {
        HEAP.with(|h| h.borrow().usable_size(addr).ok())
    }

    /// Successful allocations in this thread's heap so far, for checks that an
    /// operation allocates nothing (or exactly what it returns).
    pub fn allocations() -> u64 {
        HEAP.with(|h| h.borrow().counts(0).allocations)
    }
}
