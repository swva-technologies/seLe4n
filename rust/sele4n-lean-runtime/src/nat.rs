//! Arbitrary-precision `Nat`: the big-number paths the kernel's Lean reaches.
//!
//! A `Nat` at most `MAX_SMALL_NAT` is a boxed scalar; `lean.h` computes on
//! those inline and calls here only when an operand is big or a result may be.
//! A big `Nat` is an [`MpzObject`] whose sign is always clear, and every result
//! below keeps the representation canonical: a big `Nat` exceeds
//! `MAX_SMALL_NAT`, so equal values have equal representations and the
//! comparisons below may answer from the representation alone, as upstream
//! does.
//!
//! `Int` and the `Nat` operations no Lean image reaches (`xor`, `gcd`, `log2`,
//! `succ`, exact division) are not here: an image that called one would fail
//! to link, and the archive builder refuses a runtime export no image needs.
//! Upstream computes with GMP; the shared conformance fixture checks each
//! operation here against the upstream runtime.
//!
//! The magnitude algorithms are in [`limbs`], over plain slices and free of
//! `unsafe`; this module is only their object-level glue.

use super::{
    boxed, fatal, is_scalar, mem, object, set_st_header, tag, unbox, MpzObject, Obj, MAX_SMALL_NAT,
    MPZ_BYTES, TAG_MPZ,
};
use core::cmp::Ordering;

pub mod limbs;

#[cfg(test)]
extern crate std;

// ==========================================================================
// Views of operands
// ==========================================================================

/// An operand's value: its magnitude, borrowed from a big object or held in
/// `store` for a scalar.  A `Nat` has no sign, and [`nat_val`] refuses a
/// number object that carries one.
struct Val<'a> {
    mag: &'a [u64],
}

/// The sign and limbs of a big number.
///
/// # Safety
///
/// `o` must be a live number object, unchanged for `'a`.
pub(super) unsafe fn mpz_parts<'a>(o: Obj) -> (bool, &'a [u64]) {
    // SAFETY: `o` is a live number object by this function's contract, whose
    // `size` limbs follow its fixed part.
    unsafe {
        let m = &*o.cast::<MpzObject>();
        let base = o.cast::<u8>().add(MPZ_BYTES).cast::<u64>();
        (m.neg != 0, core::slice::from_raw_parts(base, m.size))
    }
}

/// Refuses a non-scalar operand that is not a number object.
///
/// # Safety
///
/// `o` must be a scalar or a live heap object.
unsafe fn check_mpz(o: Obj) {
    // SAFETY: `o` is a live heap object once it is not a scalar.
    if is_scalar(o) || unsafe { tag(o) } != TAG_MPZ {
        fatal("big number operand is not a number object");
    }
}

/// A `Nat` operand.
///
/// # Safety
///
/// `o` must be a `Nat`: a scalar, or a live number object unchanged while
/// the view is used.
unsafe fn nat_val(o: Obj, store: &mut [u64; 1]) -> Val<'_> {
    if is_scalar(o) {
        store[0] = unbox(o) as u64;
        let len = usize::from(store[0] != 0);
        Val { mag: &store[..len] }
    } else {
        // SAFETY: `o` is a scalar or a live number object by this function's
        // contract, and not a scalar here.
        let (neg, mag) = unsafe {
            check_mpz(o);
            mpz_parts(o)
        };
        if neg {
            fatal("a Nat operand carries a sign");
        }
        Val { mag }
    }
}

// ==========================================================================
// Results
// ==========================================================================

/// Limbs a [`Building`] or [`Scratch`] keeps on the stack before it falls back
/// to the kernel heap.  The kernel's own arithmetic stays far below this (a
/// capability address, `2 ^ 64`, a guard), so a result that ends up a scalar,
/// or a scratch buffer, costs no allocation; a result that must be big costs
/// exactly one, its object.
const INLINE_LIMBS: usize = 8;

/// A big-number result under construction: `cap` zeroed limbs, on the stack
/// when they fit, else already in the object that will hold them.
struct Building {
    inline: [u64; INLINE_LIMBS],
    /// The object, when `cap` exceeds [`INLINE_LIMBS`]; null otherwise.
    o: Obj,
    cap: usize,
}

impl Building {
    fn new(cap: usize) -> Self {
        let cap = cap.max(1);
        if cap <= INLINE_LIMBS {
            return Self {
                inline: [0; INLINE_LIMBS],
                o: core::ptr::null_mut(),
                cap,
            };
        }
        let mut b = Self {
            inline: [0; INLINE_LIMBS],
            o: alloc_mpz(cap),
            cap,
        };
        b.limbs().fill(0);
        b
    }

    fn limbs(&mut self) -> &mut [u64] {
        if self.o.is_null() {
            return &mut self.inline[..self.cap];
        }
        // SAFETY: `o` holds `cap` limbs after its fixed part and this builder
        // is its only owner.
        unsafe { mpz_limbs_mut(self.o, self.cap) }
    }

    /// The non-negative object holding the first `len` limbs, always big.
    fn object(mut self, len: usize) -> Obj {
        let len = limbs::normalized_len(&self.limbs()[..len]);
        if len == 0 {
            fatal("big number result is zero where one is required");
        }
        if self.o.is_null() {
            let o = alloc_mpz(len);
            // SAFETY: `o` is a fresh number object of `len` limbs.
            unsafe { mpz_limbs_mut(o, len) }.copy_from_slice(&self.inline[..len]);
            self.o = o;
        }
        // SAFETY: this builder owns `o`.
        unsafe {
            let m = &mut *self.o.cast::<MpzObject>();
            m.size = len;
            m.neg = 0;
        }
        self.o
    }

    /// The canonical `Nat` for the first `len` limbs: boxed when it fits.
    fn nat(mut self, len: usize) -> Obj {
        let len = limbs::normalized_len(&self.limbs()[..len]);
        let v = self.limbs().first().copied().unwrap_or(0);
        if len == 0 || (len == 1 && v <= MAX_SMALL_NAT as u64) {
            self.discard();
            return boxed(if len == 0 { 0 } else { v as usize });
        }
        self.object(len)
    }

    fn discard(self) {
        if !self.o.is_null() {
            // SAFETY: the object was never handed out.
            unsafe { object::free_object(self.o) };
        }
    }
}

/// `cap` limbs of a fresh number object, header written, limbs unset.
fn alloc_mpz(cap: usize) -> Obj {
    let bytes = cap
        .checked_mul(8)
        .and_then(|b| b.checked_add(MPZ_BYTES))
        .unwrap_or_else(|| object::internal_panic_out_of_memory());
    let o = object::alloc_object(bytes);
    // SAFETY: `o` is a fresh allocation of `bytes` bytes.
    unsafe {
        set_st_header(o, TAG_MPZ, 0);
        let m = &mut *o.cast::<MpzObject>();
        m.size = cap;
        m.neg = 0;
    }
    o
}

/// The `cap` limbs after a number object's fixed part.
///
/// # Safety
///
/// `o` must be a number object allocated with at least `cap` limbs, and the
/// caller its only user for the slice's lifetime.
unsafe fn mpz_limbs_mut<'a>(o: Obj, cap: usize) -> &'a mut [u64] {
    // SAFETY: forwarded from the caller.
    unsafe {
        let base = o.cast::<u8>().add(MPZ_BYTES).cast::<u64>();
        core::slice::from_raw_parts_mut(base, cap)
    }
}

/// Zeroed scratch limbs: on the stack up to twice [`INLINE_LIMBS`] (what
/// `limbs::pow` asks for a result the builder keeps inline), else from the
/// kernel heap and freed on drop.
pub(super) struct Scratch {
    inline: [u64; 2 * INLINE_LIMBS],
    /// The heap allocation, or 0 when the limbs are inline.
    addr: usize,
    len: usize,
}

impl Scratch {
    pub(super) fn new(len: usize) -> Self {
        let len = len.max(1);
        if len <= 2 * INLINE_LIMBS {
            return Self {
                inline: [0; 2 * INLINE_LIMBS],
                addr: 0,
                len,
            };
        }
        let addr = len
            .checked_mul(8)
            .and_then(mem::alloc)
            .unwrap_or_else(|| object::internal_panic_out_of_memory());
        let mut s = Self {
            inline: [0; 2 * INLINE_LIMBS],
            addr,
            len,
        };
        s.slice().fill(0);
        s
    }

    pub(super) fn slice(&mut self) -> &mut [u64] {
        if self.addr == 0 {
            return &mut self.inline[..self.len];
        }
        // SAFETY: `addr` is a live allocation of `len` limbs this scratch owns.
        unsafe { core::slice::from_raw_parts_mut(self.addr as *mut u64, self.len) }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if self.addr != 0 && !mem::free(self.addr) {
            fatal("big number scratch lost");
        }
    }
}

/// A `Nat` from a native value, boxed when it fits (`mpz_to_nat`).
fn nat_of_u128(v: u128) -> Obj {
    if v <= MAX_SMALL_NAT as u128 {
        return boxed(v as usize);
    }
    let mut b = Building::new(2);
    b.limbs()[0] = v as u64;
    b.limbs()[1] = (v >> 64) as u64;
    b.nat(2)
}

// ==========================================================================
// Signed arithmetic on magnitudes
// ==========================================================================

/// Truncating quotient and remainder magnitudes of nonzero `b`, into fresh
/// builders.  The quotient has one spare limb, for the Euclidean adjustment.
fn divrem_mags(a: &[u64], b: &[u64]) -> (Building, usize, Building, usize) {
    let mut q = Building::new(a.len().saturating_sub(b.len()) + 2);
    let mut r = Building::new(b.len());
    let (qn, rn) = limbs::divrem(a, b, q.limbs(), r.limbs());
    (q, qn, r, rn)
}

// ==========================================================================
// Nat
// ==========================================================================

/// `lean_cstr_to_nat(s)`: a decimal literal the compiler emitted.
///
/// # Safety
///
/// `s` must point to a zero-terminated string.
pub unsafe fn cstr_to_nat(s: *const u8) -> Obj {
    // SAFETY: forwarded from the caller.
    let digits = unsafe { core::ffi::CStr::from_ptr(s.cast()) }.to_bytes();
    // Each 64-bit limb holds more than 19 decimal digits.
    let mut b = Building::new(digits.len() / 19 + 1);
    match limbs::parse_decimal(digits, b.limbs()) {
        Some(n) => b.nat(n),
        None => fatal("lean_cstr_to_nat: not a decimal literal"),
    }
}

/// `lean_big_usize_to_nat` / `lean_big_uint64_to_nat`.
#[must_use]
pub fn big_u64_to_nat(n: u64) -> Obj {
    nat_of_u128(u128::from(n))
}

/// `lean_nat_overflow_mul(a1, a2)`: the product of two small `Nat`s whose
/// inline multiplication overflowed.
#[must_use]
pub fn nat_overflow_mul(a1: usize, a2: usize) -> Obj {
    nat_of_u128(a1 as u128 * a2 as u128)
}

/// Runs `f` on the views of two borrowed `Nat` operands.
///
/// # Safety
///
/// Both arguments must be `Nat`s — scalars or live big numbers — and are
/// borrowed for the call.
unsafe fn with_nats(a1: Obj, a2: Obj, f: impl FnOnce(Val<'_>, Val<'_>) -> Obj) -> Obj {
    let (mut s1, mut s2) = ([0u64; 1], [0u64; 1]);
    // SAFETY: both are `Nat`s by this function's contract, borrowed for `f`.
    let (a, b) = unsafe { (nat_val(a1, &mut s1), nat_val(a2, &mut s2)) };
    f(a, b)
}

/// `lean_nat_big_add`.
///
/// # Safety
///
/// Both arguments must be `Nat`s — scalars or live big numbers — and are
/// borrowed.
pub unsafe fn nat_big_add(a1: Obj, a2: Obj) -> Obj {
    // SAFETY: forwarded from the caller.
    unsafe {
        with_nats(a1, a2, |a, b| {
            let mut r = Building::new(a.mag.len().max(b.mag.len()) + 1);
            let n = limbs::add(a.mag, b.mag, r.limbs());
            r.nat(n)
        })
    }
}

/// `lean_nat_big_sub`: truncated at zero.
///
/// # Safety
///
/// Both arguments must be `Nat`s — scalars or live big numbers — and are
/// borrowed.
pub unsafe fn nat_big_sub(a1: Obj, a2: Obj) -> Obj {
    // SAFETY: forwarded from the caller.
    unsafe {
        with_nats(a1, a2, |a, b| {
            if limbs::cmp(a.mag, b.mag) == Ordering::Less {
                return boxed(0);
            }
            let mut r = Building::new(a.mag.len());
            let n = limbs::sub(a.mag, b.mag, r.limbs());
            r.nat(n)
        })
    }
}

/// `lean_nat_big_mul`.
///
/// # Safety
///
/// Both arguments must be `Nat`s — scalars or live big numbers — and are
/// borrowed.
pub unsafe fn nat_big_mul(a1: Obj, a2: Obj) -> Obj {
    // SAFETY: forwarded from the caller.
    unsafe {
        with_nats(a1, a2, |a, b| {
            let mut r = Building::new(a.mag.len() + b.mag.len());
            let n = limbs::mul(a.mag, b.mag, r.limbs());
            r.nat(n)
        })
    }
}

/// `lean_nat_big_land`.
///
/// # Safety
///
/// Both arguments must be `Nat`s — scalars or live big numbers — and are
/// borrowed.
pub unsafe fn nat_big_land(a1: Obj, a2: Obj) -> Obj {
    // SAFETY: forwarded from the caller.
    unsafe {
        with_nats(a1, a2, |a, b| {
            let mut r = Building::new(a.mag.len().min(b.mag.len()));
            let n = limbs::bitwise(a.mag, b.mag, r.limbs(), |x, y| x & y);
            r.nat(n)
        })
    }
}

/// `lean_nat_big_div`: division by zero is zero; `a2` itself is returned then,
/// as upstream does (it is the scalar zero).
///
/// # Safety
///
/// Both arguments must be `Nat`s and are borrowed.
pub unsafe fn nat_big_div(a1: Obj, a2: Obj) -> Obj {
    if is_scalar(a2) && unbox(a2) == 0 {
        return a2;
    }
    let (mut s1, mut s2) = ([0u64; 1], [0u64; 1]);
    // SAFETY: forwarded from the caller.
    let (a, b) = unsafe { (nat_val(a1, &mut s1), nat_val(a2, &mut s2)) };
    let (q, qn, r, _) = divrem_mags(a.mag, b.mag);
    r.discard();
    q.nat(qn)
}

/// `lean_nat_big_mod`: `a mod 0 = a`, returned with a new reference.
///
/// # Safety
///
/// Both arguments must be `Nat`s and are borrowed.
pub unsafe fn nat_big_mod(a1: Obj, a2: Obj) -> Obj {
    if is_scalar(a2) && unbox(a2) == 0 {
        // SAFETY: `a1` is a live `Nat` borrowed from the caller.
        unsafe { super::inc(a1) };
        return a1;
    }
    let (mut s1, mut s2) = ([0u64; 1], [0u64; 1]);
    // SAFETY: forwarded from the caller.
    let (a, b) = unsafe { (nat_val(a1, &mut s1), nat_val(a2, &mut s2)) };
    let (q, _, r, rn) = divrem_mags(a.mag, b.mag);
    q.discard();
    r.nat(rn)
}

/// The three `Nat` comparisons.
///
/// # Safety
///
/// Both arguments must be `Nat`s and are borrowed.
pub unsafe fn nat_big_cmp(a1: Obj, a2: Obj) -> Ordering {
    let (mut s1, mut s2) = ([0u64; 1], [0u64; 1]);
    // SAFETY: forwarded from the caller.
    unsafe { limbs::cmp(nat_val(a1, &mut s1).mag, nat_val(a2, &mut s2).mag) }
}

/// Shift amounts and exponents above this are refused, as upstream refuses
/// anything that does not fit an `unsigned`.
const MAX_EXPONENT: usize = u32::MAX as usize;

/// `lean_nat_big_shiftr(a1, a2)`.
///
/// # Safety
///
/// Both arguments must be `Nat`s and are borrowed.
pub unsafe fn nat_big_shiftr(a1: Obj, a2: Obj) -> Obj {
    if !is_scalar(a2) {
        return boxed(0);
    }
    let s = unbox(a2);
    let mut s1 = [0u64; 1];
    // SAFETY: forwarded from the caller.
    let a = unsafe { nat_val(a1, &mut s1) };
    if s > MAX_EXPONENT {
        if limbs::log2(a.mag) >= s {
            fatal("Nat.shiftr exponent is too big");
        }
        return boxed(0);
    }
    let mut r = Building::new(a.mag.len());
    let n = limbs::shr(a.mag, s, r.limbs());
    r.nat(n)
}

/// `lean_nat_pow(a1, a2)`.
///
/// # Safety
///
/// Both arguments must be `Nat`s and are borrowed.
pub unsafe fn nat_pow(a1: Obj, a2: Obj) -> Obj {
    if !is_scalar(a2) || unbox(a2) > MAX_EXPONENT {
        fatal("Nat.pow exponent is too big");
    }
    let e = unbox(a2);
    let mut s1 = [0u64; 1];
    // SAFETY: forwarded from the caller.
    let a = unsafe { nat_val(a1, &mut s1) };
    let bits = (limbs::log2(a.mag) + 1)
        .checked_mul(e)
        .unwrap_or_else(|| object::internal_panic_out_of_memory());
    let mut r = Building::new(bits / 64 + 1);
    let n = limbs::pow(a.mag, e, r.limbs());
    r.nat(n)
}

/// The low 64 bits of a `Nat`'s value (`mpz::mod64`, `get_size_t`): the
/// `UIntN.ofNat` and `USize.ofNat` conversions truncate this further.
///
/// # Safety
///
/// `a` must be a live big `Nat`, borrowed.
pub unsafe fn nat_low_u64(a: Obj) -> u64 {
    let mut s = [0u64; 1];
    // SAFETY: forwarded from the caller.
    unsafe { nat_val(a, &mut s).mag.first().copied().unwrap_or(0) }
}

/// The canonical `Nat` for a magnitude — the constructor the tests build
/// operands with.
#[cfg(test)]
pub(super) fn canonical(mag: &[u64]) -> Obj {
    let mut b = Building::new(mag.len());
    b.limbs()[..mag.len()].copy_from_slice(mag);
    b.nat(mag.len())
}

/// A `Nat`'s magnitude, and whether it is boxed.
///
/// # Safety
///
/// `o` must be a borrowed `Nat`.
#[cfg(test)]
pub(super) unsafe fn parts(o: Obj) -> (std::vec::Vec<u64>, bool) {
    let mut s = [0u64; 1];
    // SAFETY: forwarded from the caller.
    let v = unsafe { nat_val(o, &mut s) };
    (v.mag.to_vec(), is_scalar(o))
}

/// A big `Nat` that fits a `usize` (`mpz::is_size_t` / `get_size_t`), borrowed.
///
/// # Safety
///
/// `a` must be a live big `Nat`.
#[must_use]
pub unsafe fn nat_to_usize(a: Obj) -> Option<usize> {
    let mut s = [0u64; 1];
    // SAFETY: forwarded from the caller.
    match unsafe { nat_val(a, &mut s).mag } {
        [] => Some(0),
        [x] => Some(*x as usize),
        _ => None,
    }
}

// ==========================================================================
// Int
// ==========================================================================

// ==========================================================================
// The exported names
// ==========================================================================

#[cfg(feature = "exports")]
mod exports {
    use super::*;
    use core::cmp::Ordering;

    macro_rules! borrowed2 {
        ($($name:ident => $f:ident;)+) => {$(
            /// A two-argument `Nat`/`Int` export of `lean.h`'s, minted by `borrowed2`.
            ///
            /// # Safety
            ///
            /// Both arguments are `Nat`s or `Int`s — scalars or live big numbers — borrowed for the call, as `lean.h`'s inline fast paths pass them.
            #[no_mangle]
            pub unsafe extern "C" fn $name(a1: Obj, a2: Obj) -> Obj {
                // SAFETY: `lean.h`'s calling convention: both borrowed numbers.
                unsafe { $f(a1, a2) }
            }
        )+};
    }

    borrowed2! {
        lean_nat_big_add => nat_big_add;
        lean_nat_big_sub => nat_big_sub;
        lean_nat_big_mul => nat_big_mul;
        lean_nat_big_div => nat_big_div;
        lean_nat_big_mod => nat_big_mod;
        lean_nat_big_land => nat_big_land;
        lean_nat_big_shiftr => nat_big_shiftr;
        lean_nat_pow => nat_pow;
    }

    macro_rules! compare {
        ($($name:ident => $cmp:ident, |$o:ident| $test:expr;)+) => {$(
            /// A `Nat`/`Int` comparison export of `lean.h`'s, minted by `compare`.
            ///
            /// # Safety
            ///
            /// Both arguments are `Nat`s or `Int`s — scalars or live big numbers — borrowed for the call, as `lean.h`'s inline fast paths pass them.
            #[no_mangle]
            pub unsafe extern "C" fn $name(a1: Obj, a2: Obj) -> bool {
                // SAFETY: `lean.h`'s calling convention: both borrowed numbers.
                let $o: Ordering = unsafe { $cmp(a1, a2) };
                $test
            }
        )+};
    }

    compare! {
        lean_nat_big_eq => nat_big_cmp, |o| o.is_eq();
        lean_nat_big_le => nat_big_cmp, |o| o.is_le();
        lean_nat_big_lt => nat_big_cmp, |o| o.is_lt();
    }

    /// `lean_nat_overflow_mul`.
    #[no_mangle]
    pub extern "C" fn lean_nat_overflow_mul(a1: usize, a2: usize) -> Obj {
        nat_overflow_mul(a1, a2)
    }

    /// `lean_cstr_to_nat`.
    ///
    /// # Safety
    ///
    /// `s` must be a zero-terminated decimal literal.
    #[no_mangle]
    pub unsafe extern "C" fn lean_cstr_to_nat(s: *const u8) -> Obj {
        // SAFETY: forwarded from the caller.
        unsafe { cstr_to_nat(s) }
    }

    /// `lean_big_usize_to_nat`.
    #[no_mangle]
    pub extern "C" fn lean_big_usize_to_nat(n: usize) -> Obj {
        big_u64_to_nat(n as u64)
    }

    /// `lean_big_uint64_to_nat`.
    #[no_mangle]
    pub extern "C" fn lean_big_uint64_to_nat(n: u64) -> Obj {
        big_u64_to_nat(n)
    }

    macro_rules! narrow {
        ($($name:ident => $f:ident as $t:ty;)+) => {$(
            /// A narrowing export of `lean.h`'s, minted by `narrow`: the value's low bits.
            ///
            /// # Safety
            ///
            /// The argument is a borrowed number of the kind the underlying primitive reads (a `Nat` for the `Nat` exports, an `Int` for the `Int` ones): a scalar or a live big number.
            #[no_mangle]
            pub unsafe extern "C" fn $name(a: Obj) -> $t {
                // SAFETY: a borrowed number of the kind `$f` reads.
                unsafe { $f(a) as $t }
            }
        )+};
    }

    narrow! {
        lean_uint8_of_big_nat => nat_low_u64 as u8;
        lean_uint16_of_big_nat => nat_low_u64 as u16;
        lean_uint32_of_big_nat => nat_low_u64 as u32;
        lean_uint64_of_big_nat => nat_low_u64 as u64;
        lean_usize_of_big_nat => nat_low_u64 as usize;
    }
}
