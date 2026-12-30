//! Strings: construction, UTF-8 navigation, comparison and hashing.
//!
//! Ported from the string section of `src/runtime/object.cpp` and from
//! `src/runtime/utf8.cpp`.  A string object holds its bytes followed by a zero
//! terminator: `size` counts the terminator, `length` the UTF-8 characters.
//! Positions are byte offsets, and every function answers for any position —
//! including one inside a character or past the end — exactly as upstream
//! does, because `String` is a structure over a byte array whose positions the
//! type system does not constrain.

use super::{
    dec, fatal, is_scalar, object, set_st_header, unbox, Obj, StringObject, STRING_BYTES,
    TAG_STRING,
};

/// The string record of `o`.
///
/// # Safety
///
/// `o` must be a live string object, not otherwise referenced for `'a`.
unsafe fn string<'a>(o: Obj) -> &'a mut StringObject {
    // SAFETY: `o` is a live string by this function's contract.
    unsafe { &mut *o.cast::<StringObject>() }
}

pub(crate) fn data(o: Obj) -> *mut u8 {
    o.cast::<u8>().wrapping_add(STRING_BYTES)
}

/// The bytes of a string, without its terminator.
///
/// # Safety
///
/// `o` must be a live string object, which outlives the returned slice.
#[must_use]
pub unsafe fn bytes<'a>(o: Obj) -> &'a [u8] {
    // SAFETY: `o` is a live string by the caller's contract, holding `size`
    // bytes of data, the last its terminator.
    unsafe {
        let size = string(o).size;
        core::slice::from_raw_parts(data(o), size.saturating_sub(1))
    }
}

/// `lean_alloc_string(size, capacity, len)`.
#[must_use]
pub fn alloc_string(size: usize, capacity: usize, len: usize) -> Obj {
    let bytes = STRING_BYTES
        .checked_add(capacity)
        .unwrap_or_else(|| object::internal_panic_out_of_memory());
    let o = object::alloc_object(bytes);
    // SAFETY: `o` is a fresh allocation of a string with `capacity` bytes.
    unsafe {
        set_st_header(o, TAG_STRING, 0);
        let s = &mut *o.cast::<StringObject>();
        s.size = size;
        s.capacity = capacity;
        s.length = len;
    }
    o
}

/// A string holding `content`, which is `len` characters (`lean_mk_string_unchecked`).
#[must_use]
pub fn from_bytes_unchecked(content: &[u8], len: usize) -> Obj {
    let size = content.len() + 1;
    let o = alloc_string(size, size, len);
    // SAFETY: `o` has room for `size` bytes.
    unsafe {
        core::ptr::copy_nonoverlapping(content.as_ptr(), data(o), content.len());
        data(o).add(content.len()).write(0);
    }
    o
}

/// `push_unicode_scalar`: the UTF-8 encoding of `code` into `out`, returning
/// its length.  Upstream encodes whatever it is given; a `Char` is a scalar
/// value by construction, so nothing here narrows that.
pub fn encode(code: u32, out: &mut [u8; 4]) -> usize {
    if code < 0x80 {
        out[0] = code as u8;
        1
    } else if code < 0x800 {
        out[0] = ((code >> 6) & 0x1f) as u8 | 0xc0;
        out[1] = (code & 0x3f) as u8 | 0x80;
        2
    } else if code < 0x10000 {
        out[0] = ((code >> 12) & 0x0f) as u8 | 0xe0;
        out[1] = ((code >> 6) & 0x3f) as u8 | 0x80;
        out[2] = (code & 0x3f) as u8 | 0x80;
        3
    } else {
        out[0] = ((code >> 18) & 0x07) as u8 | 0xf0;
        out[1] = ((code >> 12) & 0x3f) as u8 | 0x80;
        out[2] = ((code >> 6) & 0x3f) as u8 | 0x80;
        out[3] = (code & 0x3f) as u8 | 0x80;
        4
    }
}

/// `lean_string_eq_cold`: byte equality, after `lean.h` has compared sizes.
///
/// # Safety
///
/// Both must be live strings.
#[must_use]
pub unsafe fn eq_cold(s1: Obj, s2: Obj) -> bool {
    // SAFETY: forwarded from the caller.
    unsafe { bytes(s1) == bytes(s2) }
}

/// `lean_string_mk(cs)`: the string of a `List Char`, consuming it.
///
/// # Safety
///
/// `cs` must be a live `List Char` (a scalar for the empty list); consumed.
pub unsafe fn mk(cs: Obj) -> Obj {
    let chars = || {
        let mut o = cs;
        core::iter::from_fn(move || {
            if is_scalar(o) {
                return None;
            }
            // SAFETY: a list cell has the head and the tail as its fields.
            let (head, tail) = unsafe { (super::ctor_get(o, 0), super::ctor_get(o, 1)) };
            o = tail;
            Some(unbox(head) as u32)
        })
    };
    let mut enc = [0u8; 4];
    let (size, len) = chars().fold((0usize, 0usize), |(s, l), c| {
        (s + encode(c, &mut enc), l + 1)
    });
    let r = alloc_string(size + 1, size + 1, len);
    let mut at = 0usize;
    for c in chars() {
        let n = encode(c, &mut enc);
        // SAFETY: `r` was sized from the same characters.
        unsafe { core::ptr::copy_nonoverlapping(enc.as_ptr(), data(r).add(at), n) };
        at += n;
    }
    // SAFETY: `r` has `size + 1` bytes; the list is released only after its
    // last character was read.
    unsafe {
        data(r).add(size).write(0);
        dec(cs);
    }
    r
}

/// `lean_string_memcmp(s1, s2, lstart, rstart, len)`: whether the two ranges
/// hold the same bytes.  The caller's proofs keep both ranges in bounds; a
/// range that is not is refused rather than read.
///
/// # Safety
///
/// Both must be live strings and the three numbers scalars.
#[must_use]
pub unsafe fn memcmp(s1: Obj, s2: Obj, lstart: Obj, rstart: Obj, len: Obj) -> bool {
    // SAFETY: forwarded from the caller.
    unsafe { memcmp_order(s1, s2, lstart, rstart, len) }.is_eq()
}

/// `string_memcmp_core`: the order of two byte ranges, which the caller's
/// proofs keep in bounds; a range that is not is refused rather than read.
///
/// # Safety
///
/// Both must be live strings and the three numbers scalars.
unsafe fn memcmp_order(
    s1: Obj,
    s2: Obj,
    lstart: Obj,
    rstart: Obj,
    len: Obj,
) -> core::cmp::Ordering {
    // SAFETY: forwarded from the caller.
    let (a, b) = unsafe { (bytes(s1), bytes(s2)) };
    let (l, r, n) = (unbox(lstart), unbox(rstart), unbox(len));
    match (a.get(l..l.saturating_add(n)), b.get(r..r.saturating_add(n))) {
        (Some(x), Some(y)) => x.cmp(y),
        _ => fatal("lean_string_memcmp: a range outside its string"),
    }
}

// ==========================================================================
// The exported names
// ==========================================================================

#[cfg(feature = "exports")]
mod exports {
    use super::*;

    /// `lean_string_eq_cold`.
    ///
    /// # Safety
    ///
    /// The caller passes two borrowed strings.
    #[no_mangle]
    pub unsafe extern "C" fn lean_string_eq_cold(s1: Obj, s2: Obj) -> bool {
        // SAFETY: two borrowed strings.
        unsafe { eq_cold(s1, s2) }
    }

    /// `lean_string_mk`.
    ///
    /// # Safety
    ///
    /// The caller passes an owned `List Char`.
    #[no_mangle]
    pub unsafe extern "C" fn lean_string_mk(cs: Obj) -> Obj {
        // SAFETY: an owned `List Char`.
        unsafe { mk(cs) }
    }

    /// `lean_string_memcmp`.
    ///
    /// # Safety
    ///
    /// The caller passes borrowed strings and positions.
    #[no_mangle]
    pub unsafe extern "C" fn lean_string_memcmp(s1: Obj, s2: Obj, l: Obj, r: Obj, n: Obj) -> bool {
        // SAFETY: borrowed strings and positions.
        unsafe { memcmp(s1, s2, l, r, n) }
    }
}
