// SPDX-License-Identifier: GPL-3.0-or-later
// seLe4n  - A Lean Microkernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE

//! **The ABI's object sizes are the compiled kernel's** (WS-UC UC7): for every
//! type tag and every size word up to past the largest bound, `sele4n-abi`'s
//! `object_size` answers what the compiled Lean decode and
//! `CarveRequest.size` answer (`sele4n_probe_carve_size`), refusal included.
//! There is no second hand-written list to drift: a size changed on either
//! side alone fails here.

#![cfg(sele4n_lean_host_archive)]

use sele4n_abi::args::{object_size, TypeTag, MAX_UNTYPED_SIZE_BITS};
use sele4n_lean_boundary::lean::carve_size;

#[test]
fn every_kind_and_size_word_agrees_with_the_compiled_kernel() {
    let mut checked = 0u32;
    for tag in 0..=9u64 {
        let kind = TypeTag::from_u64(tag).expect("a tag the ABI names");
        for size_bits in 0..=MAX_UNTYPED_SIZE_BITS + 2 {
            let lean = carve_size(tag, size_bits);
            let abi = object_size(kind, size_bits).unwrap_or(0);
            assert_eq!(
                abi, lean,
                "object_size({kind:?}, {size_bits}) is {abi}, the kernel charges {lean}"
            );
            checked += 1;
        }
    }
    assert_eq!(checked, 10 * (MAX_UNTYPED_SIZE_BITS as u32 + 3));
}

#[test]
fn a_tag_past_the_kinds_is_refused() {
    assert_eq!(carve_size(10, 0), 0);
    assert_eq!(carve_size(u64::MAX, 0), 0);
}
