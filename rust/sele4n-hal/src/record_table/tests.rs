// SPDX-License-Identifier: GPL-3.0-or-later
//! Host tests of the record table: places, cells, frees, the backstop and the
//! boot layout check.

use super::*;
extern crate std;
use std::{vec, vec::Vec};

/// A test table of `places` places over leaked memory.
fn table(places: usize) -> Table<'static> {
    let bytes: &'static mut [u64] = Vec::leak(vec![0u64; places * PLACE_BYTES / 8]);
    let states: &'static [AtomicU16] =
        Vec::leak((0..places).map(|_| AtomicU16::new(0)).collect::<Vec<_>>());
    // SAFETY: the memory is leaked and only this table names it.
    unsafe { Table::new(bytes.as_mut_ptr() as usize, states) }
}

/// A record's three cells (the `some`, the constructor and the 32-byte
/// object), bumped as the Lean builder allocates them.
fn build_record(t: &Table<'_>, id: u64) -> [usize; 3] {
    let place = t.begin(id).unwrap();
    let (a, c) = t.bump(place, 0, 16).unwrap();
    let (b, c) = t.bump(place, c, 16).unwrap();
    let (o, c) = t.bump(place, c, 32).unwrap();
    assert_eq!(c, PLACE_BYTES);
    [a, b, o]
}

#[test]
fn a_record_fills_its_place_and_the_place_is_fixed_by_the_id() {
    let t = table(4);
    let [a, b, o] = build_record(&t, 2);
    assert_eq!(a, t.place_of(2).unwrap());
    assert_eq!((b - a, o - a), (16, 32));
    assert_eq!(t.live_count(2), Ok(3));
    assert_eq!(t.cell_size(a), Ok(16));
    assert_eq!(t.cell_size(b), Ok(16));
    assert_eq!(t.cell_size(o), Ok(32));
    assert_eq!(t.live_count(1), Ok(0));
}

#[test]
fn a_cell_past_the_place_is_refused_and_changes_nothing() {
    let t = table(1);
    let place = t.begin(0).unwrap();
    let (_, c) = t.bump(place, 0, 40).unwrap();
    assert_eq!(
        t.bump(place, c, 32),
        Err(RecordFault::PlaceFull {
            id: 0,
            cursor: 40,
            size: 32
        })
    );
    assert_eq!(t.live_count(0), Ok(1));
}

#[test]
fn an_id_outside_the_table_has_no_place() {
    let t = table(2);
    assert_eq!(t.place_of(2), Err(RecordFault::NoPlace { id: 2 }));
    assert_eq!(
        t.begin(u64::MAX),
        Err(RecordFault::NoPlace { id: u64::MAX })
    );
}

#[test]
fn frees_clear_live_bits_once_and_refuse_what_is_no_cell() {
    let t = table(2);
    let [a, b, o] = build_record(&t, 1);
    assert_eq!(t.free(a + 8), Err(RecordFault::NotCell));
    assert_eq!(t.free(a + 3), Err(RecordFault::NotCell));
    assert_eq!(t.free(b), Ok(()));
    assert_eq!(t.free(b), Err(RecordFault::NotLive));
    assert_eq!(t.cell_size(b), Err(RecordFault::NotLive));
    assert_eq!(t.live_count(1), Ok(2));
    t.free(a).unwrap();
    t.free(o).unwrap();
    assert_eq!(t.live_count(1), Ok(0));
    assert!(!t.holds(t.place_of(1).unwrap() + PLACE_BYTES));
}

/// The planted double use: an id's place begun again while a cell of its last
/// record is still live is refused, and the live record is left as it was.
#[test]
fn the_backstop_refuses_a_place_whose_record_is_still_live() {
    let t = table(3);
    let [a, b, o] = build_record(&t, 0);
    t.free(a).unwrap();
    t.free(b).unwrap();
    assert_eq!(
        t.begin(0),
        Err(RecordFault::LivePlace {
            id: 0,
            live: 0b1_0000
        })
    );
    assert_eq!(t.cell_size(o), Ok(32));
    t.free(o).unwrap();
    // Once every cell is freed the id's next record is built in the same
    // place, from its start.
    let again = build_record(&t, 0);
    assert_eq!(again, [a, b, o]);
}

#[test]
fn the_last_cell_of_a_partly_filled_place_ends_at_its_mark() {
    let t = table(1);
    let place = t.begin(0).unwrap();
    let (a, c) = t.bump(place, 0, 24).unwrap();
    assert_eq!(t.cell_size(a), Ok(24));
    let (b, _) = t.bump(place, c, 8).unwrap();
    assert_eq!(t.cell_size(b), Ok(8));
    assert_eq!(t.free(place + 32), Err(RecordFault::NotLive));
}

#[test]
fn the_boot_layout_is_whole_pages_sized_from_the_places_alone() {
    let page = crate::lean_heap::PAGE_SIZE;
    assert_eq!(
        table_bytes(65_536),
        Some(65_536 * (PLACE_BYTES + STATE_BYTES))
    );
    assert_eq!(table_bytes(1), Some(page));
    assert_eq!(table_bytes(usize::MAX), None);
    let yes = |_: u64, _: u64| true;
    let none = |_: usize, _: usize| false;
    assert_eq!(table_layout(0x10_0000, 64, yes, none), Ok(page * 2));
    assert_eq!(
        table_layout(0x10_0800, 64, yes, none),
        Err(RecordFault::Misaligned)
    );
    assert_eq!(
        table_layout(0x10_0000, 0, yes, none),
        Err(RecordFault::Misaligned)
    );
    assert_eq!(
        table_layout(0x10_0000, 64, yes, |_, _| true),
        Err(RecordFault::Overlap)
    );
    assert_eq!(
        table_layout(0x10_0000, 64, |_, _| false, none),
        Err(RecordFault::Unmapped)
    );
}
