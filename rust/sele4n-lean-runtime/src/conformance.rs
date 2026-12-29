//! The shared conformance fixture, recomputed with this runtime.
//!
//! `tests/fixtures/lean_runtime_conformance.expected` is produced by
//! `tests/LeanRuntimeConformanceSuite.lean` running on upstream's runtime, and
//! that suite checks the file is exactly what upstream computes.  Here every
//! line is recomputed with the kernel's runtime and compared.  The corpus
//! operands are rebuilt from their hexadecimal digits by a parser that shares
//! nothing with the arithmetic under test, and every result is also checked to
//! be canonical — boxed exactly when it fits — since two representations of one
//! value would break the comparisons that answer from the representation.
//!
//! Lines for operations this runtime does not provide are named in
//! `RETIRED_KINDS` and skipped; every other line is recomputed.
//!
//! Each mutating string operation runs twice, on an exclusive and on a shared
//! argument, because those are different code paths with one required answer;
//! and the whole run ends with the heap holding exactly what it held at the
//! start, so a leaked or doubly released reference fails the test.

extern crate std;

use super::{boxed, dec, is_scalar, nat, string, unbox, Obj};
use core::cmp::Ordering;
use std::collections::HashMap;
use std::string::ToString;
use std::vec::Vec;

const FIXTURE: &str = include_str!("../../../tests/fixtures/lean_runtime_conformance.expected");

/// Hexadecimal digits (`0x…`, `-0x…`) to sign and limbs.
fn parse_hex_number(s: &str) -> (bool, Vec<u64>) {
    let (neg, digits) = match s.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, s),
    };
    let digits = digits.strip_prefix("0x").expect("hex number");
    let mut limbs = Vec::new();
    let bytes = digits.as_bytes();
    let mut end = bytes.len();
    while end > 0 {
        let start = end.saturating_sub(16);
        let chunk = core::str::from_utf8(&bytes[start..end]).unwrap();
        limbs.push(u64::from_str_radix(chunk, 16).expect("hex digits"));
        end = start;
    }
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    (neg && !limbs.is_empty(), limbs)
}

fn parse_hex_bytes(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

/// A `Nat` result, compared with its expected hex and checked canonical.
///
/// # Safety
///
/// `o` must be a borrowed `Nat`.
unsafe fn check_number(line: &str, o: Obj, expected: &str) {
    let (neg, mag) = parse_hex_number(expected);
    assert!(!neg, "a Nat fixture value is never negative: {line}");
    // SAFETY: forwarded from the caller.
    let (got_mag, boxed_now) = unsafe { nat::parts(o) };
    assert_eq!(got_mag, mag, "value differs: {line}");
    let fits = mag.len() <= 1
        && mag
            .first()
            .is_none_or(|&x| x <= super::MAX_SMALL_NAT as u64);
    assert_eq!(boxed_now, fits, "representation not canonical: {line}");
}

/// The character count of a fixture string, which is valid UTF-8 because
/// upstream's `String` is.
fn utf8_chars(b: &[u8]) -> usize {
    core::str::from_utf8(b)
        .expect("fixture strings are UTF-8")
        .chars()
        .count()
}

/// The fixture's line kinds for operations this runtime no longer provides,
/// with the operand kinds only they read.  No Lean image reaches them, the
/// archive builder refuses a runtime export no image reaches, and upstream's
/// suite still checks the lines against upstream; a kind outside this list and
/// outside the match fails the test, so a new upstream kind cannot go unread.
const RETIRED_KINDS: [&str; 32] = [
    "nat_lor",
    "nat_shiftl",
    "str_append",
    "platform_nbits",
    "int",
    "int_add",
    "int_sub",
    "int_mul",
    "int_tdiv",
    "int_tmod",
    "int_ediv",
    "int_emod",
    "int_cmp",
    "int_neg",
    "int_low",
    "int_to_nat",
    "nat_xor",
    "nat_gcd",
    "nat_log2",
    "str_hash",
    "str_get",
    "str_next",
    "str_valid",
    "str_set",
    "str_extract",
    "str_push",
    "str_lt",
    "char",
    "bytes",
    "bytes_hash",
    "mix_hash",
    "io_error_unsupported_operation_ctor",
];

fn ordering_word(o: Ordering) -> &'static str {
    match o {
        Ordering::Less => "lt",
        Ordering::Equal => "eq",
        Ordering::Greater => "gt",
    }
}

#[test]
fn every_fixture_line_is_what_upstream_computes() {
    let before = super::test_platform::live_allocations();
    let mut nats: HashMap<usize, Obj> = HashMap::new();
    let mut strs: HashMap<usize, Obj> = HashMap::new();
    let mut checked = 0usize;
    let mut retired = 0usize;
    for line in FIXTURE.lines() {
        let f: Vec<&str> = line.split(' ').collect();
        let idx = |k: usize| f[k].parse::<usize>().unwrap();
        // SAFETY: over the whole match, every object handed to the runtime is a live
        // corpus operand or a fresh result, released once below.
        unsafe {
            match f[0] {
                "nat" => {
                    let (_, mag) = parse_hex_number(f[2]);
                    let o = nat::canonical(&mag);
                    check_number(line, o, f[2]);
                    nats.insert(idx(1), o);
                }
                "str" => {
                    let b = parse_hex_bytes(f[2]);
                    strs.insert(idx(1), string::from_bytes_unchecked(&b, utf8_chars(&b)));
                }
                op @ ("nat_add" | "nat_sub" | "nat_mul" | "nat_div" | "nat_mod" | "nat_land") => {
                    let (a, b) = (nats[&idx(1)], nats[&idx(2)]);
                    let r = match op {
                        "nat_add" => nat::nat_big_add(a, b),
                        "nat_sub" => nat::nat_big_sub(a, b),
                        "nat_mul" => nat::nat_big_mul(a, b),
                        "nat_div" => nat::nat_big_div(a, b),
                        "nat_mod" => nat::nat_big_mod(a, b),
                        _ => nat::nat_big_land(a, b),
                    };
                    check_number(line, r, f[3]);
                    dec(r);
                }
                "nat_cmp" => {
                    let o = nat::nat_big_cmp(nats[&idx(1)], nats[&idx(2)]);
                    assert_eq!(ordering_word(o), f[3], "{line}");
                }
                op @ ("nat_shiftr" | "nat_pow") => {
                    let (a, s) = (nats[&idx(1)], boxed(idx(2)));
                    let r = match op {
                        "nat_shiftr" => nat::nat_big_shiftr(a, s),
                        _ => nat::nat_pow(a, s),
                    };
                    check_number(line, r, f[3]);
                    dec(r);
                }
                "nat_low" => {
                    let a = nats[&idx(1)];
                    let low = if is_scalar(a) {
                        unbox(a) as u64
                    } else {
                        nat::nat_low_u64(a)
                    };
                    let want: Vec<u64> = f[2..].iter().map(|x| x.parse().unwrap()).collect();
                    let got = [
                        u64::from(low as u8),
                        u64::from(low as u16),
                        u64::from(low as u32),
                        low,
                        low as usize as u64,
                    ];
                    assert_eq!(got.as_slice(), want.as_slice(), "{line}");
                }
                "nat_decimal" => {
                    let c = std::ffi::CString::new(f[2]).unwrap();
                    let r = nat::cstr_to_nat(c.as_ptr().cast());
                    let (want, _) = nat::parts(nats[&idx(1)]);
                    let (got, _) = nat::parts(r);
                    assert_eq!(got, want, "{line}");
                    dec(r);
                }
                "str_length" => {
                    let s = &*strs[&idx(1)].cast::<super::StringObject>();
                    assert_eq!(s.length.to_string(), f[2], "{line}");
                }
                other if RETIRED_KINDS.contains(&other) => {
                    retired += 1;
                    continue;
                }
                other => panic!("fixture line kind the runtime tests do not know: {other}"),
            }
        }
        checked += 1;
    }
    assert_eq!(
        checked + retired,
        FIXTURE.lines().count(),
        "every fixture line was read"
    );
    assert!(
        checked > 4000,
        "the fixture's live kinds were read whole ({checked} lines)"
    );
    for o in nats.values().chain(strs.values()) {
        // SAFETY: each corpus operand holds one reference, released here.
        unsafe { dec(*o) };
    }
    assert_eq!(
        super::test_platform::live_allocations(),
        before,
        "the run leaked or double-freed"
    );
}
