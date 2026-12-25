//! What the program linking this runtime supplies.
//!
//! The runtime decides nothing about where memory comes from, where a
//! diagnostic goes or how a core stops: those belong to the program it is
//! linked into, which is the seLe4n kernel image (its HAL) or a user program
//! such as one of Odo's monitor cores.  The program names one type that
//! implements [`Platform`] and passes it to [`lean_runtime_platform!`](crate::lean_runtime_platform),
//! once.  The macro defines the five link-time symbols the runtime calls; a
//! program that installs no platform fails to link (the symbols are
//! undefined), and one that installs two fails to link too (they are defined
//! twice), so the choice is checked by the linker rather than at run time.
//!
//! The calls are direct calls to fixed symbols, not through a pointer set at
//! boot: there is no window in which the runtime runs with no allocator, and
//! nothing for a stray write to redirect.

/// The services the runtime takes from the program it is linked into.
///
/// Every method is an associated function: the runtime holds no handle, so the
/// implementation reaches its own state (a heap behind a lock, a UART) the way
/// the program already does.
pub trait Platform {
    /// `size` bytes (at least one) aligned to `align` (a power of two, at most
    /// a word on every request the runtime makes), or `None` when they cannot
    /// be served.  The runtime decides whether a refusal is fatal.
    fn alloc(size: usize, align: usize) -> Option<usize>;

    /// Returns the live allocation at `addr`.  `false` when `addr` is not one,
    /// a lifetime error the runtime does not continue past.
    fn free(addr: usize) -> bool;

    /// The bytes the allocator holds for the live allocation at `addr`, or
    /// `None` when `addr` is not one.  Read from the allocator's own records,
    /// never from the memory at `addr`.
    fn usable_size(addr: usize) -> Option<usize>;

    /// Writes one diagnostic line, `prefix` then `message` (UTF-8 when the
    /// Lean program's own strings are).  May write nothing.
    fn diagnostic(prefix: &str, message: &[u8]);

    /// Stops after a contract violation, an exhausted heap or a fail-closed
    /// operation, named by `reason`; [`fatal`](crate::fatal) has already
    /// written it as a diagnostic.  Never returns: the Lean program has no
    /// recovery path for any of these.
    fn halt(reason: &str) -> !;
}

/// Installs `$platform`, a type implementing [`Platform`], as the platform of
/// the runtime this program links.  Invoke it exactly once, at item level, in
/// the program (or the library standing for it) that owns the allocator.
#[macro_export]
macro_rules! lean_runtime_platform {
    ($platform:ty) => {
        /// The runtime's allocation request, answered by the installed platform.
        #[doc(hidden)]
        #[no_mangle]
        pub fn sele4n_lean_runtime_alloc(size: usize, align: usize) -> Option<usize> {
            <$platform as $crate::Platform>::alloc(size, align)
        }

        /// The runtime's free, answered by the installed platform.
        #[doc(hidden)]
        #[no_mangle]
        pub fn sele4n_lean_runtime_free(addr: usize) -> bool {
            <$platform as $crate::Platform>::free(addr)
        }

        /// The runtime's size query, answered by the installed platform.
        #[doc(hidden)]
        #[no_mangle]
        pub fn sele4n_lean_runtime_usable_size(addr: usize) -> Option<usize> {
            <$platform as $crate::Platform>::usable_size(addr)
        }

        /// The runtime's diagnostic line, written by the installed platform.
        #[doc(hidden)]
        #[no_mangle]
        pub fn sele4n_lean_runtime_diagnostic(prefix: &str, message: &[u8]) {
            <$platform as $crate::Platform>::diagnostic(prefix, message)
        }

        /// The runtime's halt, performed by the installed platform.
        #[doc(hidden)]
        #[no_mangle]
        pub fn sele4n_lean_runtime_halt(reason: &str) -> ! {
            <$platform as $crate::Platform>::halt(reason)
        }
    };
}

// The symbols `lean_runtime_platform!` defines, with the signatures it gives
// them.  Only the wrappers below call them.
extern "Rust" {
    /// [`Platform::alloc`] of the installed platform.
    ///
    /// # Safety
    ///
    /// The definition must be the one `lean_runtime_platform!` writes, with
    /// this signature; any other definition of the name breaks the call.
    fn sele4n_lean_runtime_alloc(size: usize, align: usize) -> Option<usize>;
    /// [`Platform::free`] of the installed platform.
    ///
    /// # Safety
    ///
    /// As for `sele4n_lean_runtime_alloc`.
    fn sele4n_lean_runtime_free(addr: usize) -> bool;
    /// [`Platform::usable_size`] of the installed platform.
    ///
    /// # Safety
    ///
    /// As for `sele4n_lean_runtime_alloc`.
    fn sele4n_lean_runtime_usable_size(addr: usize) -> Option<usize>;
    /// [`Platform::diagnostic`] of the installed platform.
    ///
    /// # Safety
    ///
    /// As for `sele4n_lean_runtime_alloc`.
    fn sele4n_lean_runtime_diagnostic(prefix: &str, message: &[u8]);
    /// [`Platform::halt`] of the installed platform.
    ///
    /// # Safety
    ///
    /// As for `sele4n_lean_runtime_alloc`.
    fn sele4n_lean_runtime_halt(reason: &str) -> !;
}

/// [`Platform::alloc`] of the installed platform.
pub(crate) fn alloc(size: usize, align: usize) -> Option<usize> {
    // SAFETY: the symbol is defined only by `lean_runtime_platform!`, with this
    // signature, and takes and returns plain values.
    unsafe { sele4n_lean_runtime_alloc(size, align) }
}

/// [`Platform::free`] of the installed platform.
pub(crate) fn free(addr: usize) -> bool {
    // SAFETY: as in `alloc`.
    unsafe { sele4n_lean_runtime_free(addr) }
}

/// [`Platform::usable_size`] of the installed platform.
pub(crate) fn usable_size(addr: usize) -> Option<usize> {
    // SAFETY: as in `alloc`.
    unsafe { sele4n_lean_runtime_usable_size(addr) }
}

/// [`Platform::diagnostic`] of the installed platform.
pub(crate) fn diagnostic(prefix: &str, message: &[u8]) {
    // SAFETY: as in `alloc`; the slices are borrowed for the call only.
    unsafe { sele4n_lean_runtime_diagnostic(prefix, message) }
}

/// [`Platform::halt`] of the installed platform.
pub(crate) fn halt(reason: &str) -> ! {
    // SAFETY: as in `diagnostic`.
    unsafe { sele4n_lean_runtime_halt(reason) }
}
