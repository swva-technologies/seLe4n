//! Closed terms built on first use, and the runtime module's initializer.
//!
//! Lean 4.37's code generator builds a closed term that cannot be a static
//! object on first use: each one has a file-static cell, a once token
//! (`lean_once_cell_t`) and an `_init_` function, and every read goes through
//! `lean.h`'s inline `lean_<kind>_once(&cell, &token, init)`, which calls
//! `lean_<kind>_once_cold` while the token is unset.  Upstream's cold path
//! takes the token's spin lock, builds the term, marks it persistent and sets
//! the token.
//!
//! **In the kernel every cell is built at boot, and none after.**  A cell
//! built on first use would allocate inside whichever kernel entry first reads
//! it, which the no-allocation rule forbids.  So the archive builder
//! (`scripts/build_lean_aarch64_archive.py`) appends to every module a function
//! that reads each cell the module declares, and gives the root module one that
//! calls them all; [`crate::lean_entry`] calls it after the library
//! initializer, while the boot core is still the only core running Lean, and
//! then calls [`seal`].  From then on a cold call is a cell the builder did not
//! force, and halts rather than allocate.  This restores Lean 4.28's
//! semantics, where the module initializer built every closed term.
//!
//! **Only one core runs before the seal**, so the token's lock is never
//! contended: a cold call that finds it held is an `_init_` function reading
//! its own cell, which upstream would deadlock on, and halts here.
//!
//! The runtime module's initializer, which every generated module initializer
//! now calls first, is here too: the kernel's runtime has nothing to set up.

use core::sync::atomic::{AtomicBool, AtomicI32, Ordering};

use super::{fatal, object, Obj};

/// `lean.h`'s `lean_once_cell_t`: two C `_Atomic(int)` fields.
#[repr(C)]
pub struct OnceCell {
    state: AtomicI32,
    lock: AtomicI32,
}

/// Set once the boot has forced every cell: a cold call after it halts.
static SEALED: AtomicBool = AtomicBool::new(false);

/// No cell is built after this call.  The boot calls it after forcing every
/// cell and before any other core can run Lean code.
pub fn seal() {
    SEALED.store(true, Ordering::Release);
}

/// Whether [`seal`] has run.
#[must_use]
pub fn sealed() -> bool {
    SEALED.load(Ordering::Acquire)
}

/// `lean_<kind>_once_cold` for a cell of type `T`: builds the cell with `init`
/// unless the token is already set, then applies `persist` to the value, the
/// way upstream's object form marks the term persistent.
///
/// # Safety
///
/// `loc` and `tok` must be one generated cell and its token, valid for
/// reads and writes, and `init` the cell's `_init_` function.
unsafe fn once_cold<T: Copy>(
    loc: *mut T,
    tok: *const OnceCell,
    init: unsafe extern "C" fn() -> T,
    persist: impl FnOnce(T),
) -> T {
    // SAFETY: `tok` is a live token by this function's contract.
    let tok = unsafe { &*tok };
    if tok.state.load(Ordering::Acquire) == 1 {
        // SAFETY: a set token means the cell holds its value.
        return unsafe { loc.read() };
    }
    if sealed() {
        fatal("a closed term was built after boot: the archive builder did not force its cell");
    }
    if tok.lock.swap(1, Ordering::Acquire) != 0 {
        fatal("a closed term's initializer read its own cell");
    }
    // SAFETY: `init` is the cell's generated `_init_` function, which takes no
    // argument and returns the cell's value.
    let value = unsafe { init() };
    persist(value);
    // SAFETY: `loc` is valid for writes by this function's contract.
    unsafe { loc.write(value) };
    tok.state.store(1, Ordering::Release);
    tok.lock.store(0, Ordering::Release);
    value
}

/// `lean_obj_once_cold`.
///
/// # Safety
///
/// As [`once_cold`]: one generated cell, its token and its `_init_` function.
pub unsafe fn obj_once_cold(
    loc: *mut Obj,
    tok: *const OnceCell,
    init: unsafe extern "C" fn() -> Obj,
) -> Obj {
    // SAFETY: forwarded from the caller; the value `init` returns is the
    // cell's term, which nothing will release, as `mark_persistent` requires.
    unsafe { once_cold(loc, tok, init, |o| object::mark_persistent(o)) }
}

/// A scalar cell's `lean_<kind>_once_cold`: nothing to mark persistent.
///
/// # Safety
///
/// As [`once_cold`]: one generated cell, its token and its `_init_` function.
pub unsafe fn scalar_once_cold<T: Copy>(
    loc: *mut T,
    tok: *const OnceCell,
    init: unsafe extern "C" fn() -> T,
) -> T {
    // SAFETY: forwarded from the caller.
    unsafe { once_cold(loc, tok, init, |_| ()) }
}

#[cfg(feature = "hw_target")]
mod exports {
    use super::*;

    /// `lean_initialize_runtime_module`, which every generated module
    /// initializer calls first.  Upstream sets up the runtime's own modules;
    /// the kernel's runtime has nothing to set up.  Called after the seal it
    /// is a module initializer running after boot, and halts.
    #[no_mangle]
    pub extern "C" fn lean_initialize_runtime_module() {
        if sealed() {
            fatal("a module initializer ran after boot");
        }
    }

    /// `lean_obj_once_cold`.
    ///
    /// # Safety
    ///
    /// `lean.h`'s contract: one generated cell, its token and its `_init_` function.
    #[no_mangle]
    pub unsafe extern "C" fn lean_obj_once_cold(
        loc: *mut Obj,
        tok: *const OnceCell,
        init: unsafe extern "C" fn() -> Obj,
    ) -> Obj {
        // SAFETY: forwarded from `lean.h`'s inline `lean_obj_once`.
        unsafe { obj_once_cold(loc, tok, init) }
    }

    macro_rules! scalar_once_exports {
        ($($name:ident: $t:ty),* $(,)?) => {$(
            /// A scalar `lean_<kind>_once_cold`.
            ///
            /// # Safety
            ///
            /// `lean.h`'s contract: one generated cell, its token and its `_init_` function.
            #[no_mangle]
            pub unsafe extern "C" fn $name(
                loc: *mut $t,
                tok: *const OnceCell,
                init: unsafe extern "C" fn() -> $t,
            ) -> $t {
                // SAFETY: forwarded from `lean.h`'s inline `lean_<kind>_once`.
                unsafe { scalar_once_cold(loc, tok, init) }
            }
        )*};
    }

    scalar_once_exports! {
        lean_uint8_once_cold: u8,
        lean_uint16_once_cold: u16,
        lean_uint32_once_cold: u32,
        lean_uint64_once_cold: u64,
        lean_usize_once_cold: usize,
        lean_float_once_cold: f64,
        lean_float32_once_cold: f32,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    static mut CALLS: u32 = 0;

    /// The test cells' initializer: counts its calls and answers 7.
    ///
    /// # Safety
    ///
    /// Call it from one thread at a time: it bumps an unsynchronised counter.
    unsafe extern "C" fn init_seven() -> u64 {
        // SAFETY: the tests run this module's cases on one thread.
        unsafe { CALLS += 1 };
        7
    }

    #[test]
    fn a_cell_is_built_once_and_read_after() {
        let tok = OnceCell {
            state: AtomicI32::new(0),
            lock: AtomicI32::new(0),
        };
        let mut cell = 0u64;
        // SAFETY: a local cell, its token and an initializer of its type.
        let first = unsafe { scalar_once_cold(&mut cell, &tok, init_seven) };
        // SAFETY: as above.
        let second = unsafe { scalar_once_cold(&mut cell, &tok, init_seven) };
        assert_eq!((first, second, cell), (7, 7, 7));
        assert_eq!(tok.state.load(Ordering::Relaxed), 1);
        assert_eq!(tok.lock.load(Ordering::Relaxed), 0);
        // SAFETY: read after the calls, on this thread.
        assert_eq!(unsafe { CALLS }, 1, "the initializer ran once");
    }
}
