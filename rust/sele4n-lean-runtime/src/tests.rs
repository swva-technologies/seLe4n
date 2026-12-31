//! Witnesses for what the shared fixture cannot reach: object lifetimes,
//! closures, arrays, the lossy UTF-8 decoder, reference cells, names, the
//! limb algorithms on random operands, and every fail-closed path.  Each test
//! that allocates ends by checking the heap holds what it held at the start.

extern crate std;

use super::*;
use std::vec::Vec;

fn live() -> usize {
    test_platform::live_allocations()
}

/// A list of `n` boxed numbers, `[0, 1, …, n - 1]`.
fn list_of(n: usize) -> Obj {
    let mut l = boxed(0);
    for i in (0..n).rev() {
        let cell = alloc_ctor(1, 2, 0);
        // SAFETY: `cell` has two fields.
        unsafe {
            ctor_set(cell, 0, boxed(i));
            ctor_set(cell, 1, l);
        }
        l = cell;
    }
    l
}

/// The reference count of `o`.
///
/// # Safety
///
/// `o` must be a live heap object.
unsafe fn rc(o: Obj) -> i32 {
    // SAFETY: `o` is a live heap object by this function's contract.
    unsafe { header(o).rc }
}

#[test]
fn releasing_a_long_list_frees_every_cell_without_recursing() {
    let before = live();
    // Deep enough that a recursive release would exhaust a test thread's stack.
    let l = list_of(200_000);
    assert_eq!(live(), before + 200_000);
    // SAFETY: `l` is owned.
    unsafe { dec(l) };
    assert_eq!(live(), before);
}

#[test]
fn a_shared_child_survives_its_first_parent() {
    let before = live();
    let child = alloc_ctor(0, 0, 8);
    let p1 = alloc_ctor(0, 1, 0);
    let p2 = alloc_ctor(0, 1, 0);
    // SAFETY: fresh objects; the child gains one reference per parent.
    unsafe {
        inc(child);
        ctor_set(p1, 0, child);
        ctor_set(p2, 0, child);
        dec(p1);
        assert_eq!(rc(child), 1);
        dec(p2);
    }
    assert_eq!(live(), before);
}

#[test]
fn a_persistent_object_is_never_freed_and_marking_reaches_everything() {
    let before = live();
    let l = list_of(1000);
    let arr = array::alloc_array(2, 2);
    // SAFETY: `arr` has room for two elements; `l` is shared by both slots.
    unsafe {
        inc(l);
        array::elements_ptr(arr).write(l);
        array::elements_ptr(arr).add(1).write(l);
        object::mark_persistent(arr);
        assert_eq!(rc(arr), 0);
        let mut o = l;
        while !is_scalar(o) {
            assert_eq!(rc(o), 0, "every reachable cell is persistent");
            o = ctor_get(o, 1);
        }
        // Reference counting no longer touches them.
        dec(arr);
        inc(l);
        dec(l);
        dec(l);
    }
    assert_eq!(live(), before + 1001, "persistent objects stay allocated");
}

static FINALIZED: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
extern "C" fn finalize(_data: *mut core::ffi::c_void) {
    FINALIZED.fetch_add(1, core::sync::atomic::Ordering::SeqCst);
}
extern "C" fn foreach(_data: *mut core::ffi::c_void, _f: Obj) {}
static CLASS: ExternalClass = ExternalClass { finalize, foreach };

#[test]
fn an_external_object_is_finalized_by_its_class() {
    let before = live();
    let o = object::alloc_object(core::mem::size_of::<ExternalObject>());
    // SAFETY: `o` is a fresh allocation of an external object's size.
    unsafe {
        set_st_header(o, TAG_EXTERNAL, 0);
        (*o.cast::<ExternalObject>()).class = &CLASS;
        (*o.cast::<ExternalObject>()).data = core::ptr::null_mut();
        let n = FINALIZED.load(core::sync::atomic::Ordering::SeqCst);
        dec(o);
        assert_eq!(FINALIZED.load(core::sync::atomic::Ordering::SeqCst), n + 1);
    }
    assert_eq!(live(), before);
}

#[test]
#[should_panic(expected = "multi-threaded")]
fn a_multi_threaded_object_is_refused() {
    let o = alloc_ctor(0, 0, 0);
    // SAFETY: `o` is live; the negative count is the state being refused.
    unsafe {
        header(o).rc = -1;
        object::dec_ref_cold(o);
    }
}

#[test]
#[should_panic(expected = "task, promise")]
fn a_task_object_is_refused() {
    let o = alloc_ctor(0, 0, 8);
    // SAFETY: `o` is live; the task tag is the state being refused.
    unsafe {
        header(o).tag = TAG_TASK;
        object::dec_ref_cold(o);
    }
}

// --------------------------------------------------------------------------
// Closures
// --------------------------------------------------------------------------

/// Sums its boxed arguments, consuming them (they are scalars).
macro_rules! summing {
    ($name:ident($($a:ident),+)) => {
        extern "C" fn $name($($a: Obj),+) -> Obj {
            boxed(0 $(+ unbox($a))+)
        }
    };
}
summing!(sum1(a));
summing!(sum2(a, b));
summing!(sum3(a, b, c));
summing!(sum5(a, b, c, d, e));
summing!(sum16(a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p));

extern "C" fn sum20(args: *mut Obj) -> Obj {
    // SAFETY: the runtime passes an array of the function's twenty arguments.
    let a = unsafe { core::slice::from_raw_parts(args, 20) };
    boxed(a.iter().map(|&x| unbox(x)).sum())
}

/// Returns a closure that adds its argument to `k` (over-application target).
extern "C" fn adder(k: Obj) -> Obj {
    let c = apply::alloc_closure(sum2 as *const (), 2, 1);
    // SAFETY: `c` has one fixed field.
    unsafe { *c.cast::<u8>().add(CLOSURE_BYTES).cast::<Obj>() = k };
    c
}

/// Applies `f` to scalar arguments, returning the scalar result.
///
/// # Safety
///
/// `f` must be an owned closure over scalars returning a scalar; consumed.
unsafe fn call(f: Obj, args: &[usize]) -> usize {
    let a: Vec<Obj> = args.iter().map(|&x| boxed(x)).collect();
    // SAFETY: `f` is an owned closure by this function's contract; the
    // arguments are scalars.
    unbox(unsafe { apply::apply(f, &a) })
}

#[test]
fn exact_under_and_over_application_agree_at_every_arity() {
    let before = live();
    let cases: [(*const (), u16); 6] = [
        (sum1 as *const (), 1),
        (sum2 as *const (), 2),
        (sum3 as *const (), 3),
        (sum5 as *const (), 5),
        (sum16 as *const (), 16),
        (sum20 as *const (), 20),
    ];
    for (fun, arity) in cases {
        let n = usize::from(arity);
        let args: Vec<usize> = (1..=n).collect();
        let want: usize = args.iter().sum();
        // Exact, on an exclusive closure.
        // SAFETY: a fresh closure over scalars, handed over.
        let got = unsafe { call(apply::alloc_closure(fun, arity, 0), &args) };
        assert_eq!(got, want);
        // Exact, on a shared closure (it survives the call).
        let f = apply::alloc_closure(fun, arity, 0);
        // SAFETY: `f` is live; the extra reference keeps it alive.
        unsafe { inc(f) };
        // SAFETY: one of `f`'s two references is handed over; the other keeps
        // it live for the count read.
        unsafe {
            assert_eq!(call(f, &args), want);
            assert_eq!(rc(f), 1);
        }
        // One argument at a time: every under-application in turn.
        let mut g = f;
        for (i, &x) in args.iter().enumerate() {
            // SAFETY: `g` is owned.
            let r = unsafe { apply::apply(g, &[boxed(x)]) };
            if i + 1 < n {
                g = r;
            } else {
                assert_eq!(unbox(r), want);
            }
        }
    }
    // Over-application: `adder 5` returns a closure the rest is applied to.
    // SAFETY: a fresh closure over scalars, handed over.
    let got = unsafe { call(apply::alloc_closure(adder as *const (), 1, 0), &[5, 7]) };
    assert_eq!(got, 12);
    // An erased proof applied to anything is itself.
    // SAFETY: a scalar function and scalar arguments.
    let erased = unsafe { apply::apply(boxed(3), &[boxed(1), boxed(2)]) };
    assert_eq!(erased, boxed(3));
    assert_eq!(live(), before);
}

#[test]
fn a_shared_partial_application_keeps_its_fixed_arguments_alive() {
    let before = live();
    let payload = alloc_ctor(0, 0, 8);
    extern "C" fn first(a: Obj, b: Obj) -> Obj {
        // SAFETY: `b` is an owned scalar or object; this function consumes it.
        unsafe { dec(b) };
        a
    }
    let f = apply::alloc_closure(first as *const (), 2, 1);
    // SAFETY: `f` has one fixed field, which takes the payload's reference.
    unsafe {
        *f.cast::<u8>().add(CLOSURE_BYTES).cast::<Obj>() = payload;
        inc(f);
        let r = apply::apply(f, &[boxed(0)]);
        assert_eq!(r, payload);
        assert_eq!(rc(payload), 2, "the closure and the result each hold it");
        dec(r);
        dec(f);
    }
    assert_eq!(live(), before);
}

// --------------------------------------------------------------------------
// Arrays
// --------------------------------------------------------------------------

#[test]
fn arrays_round_trip_through_lists_and_grow_by_push() {
    let before = live();
    // SAFETY: owned values throughout.
    unsafe {
        let a = array::array_mk(list_of(50));
        let e: Vec<usize> = array::elements(a).iter().map(|&x| unbox(x)).collect();
        assert_eq!(e, (0..50).collect::<Vec<_>>());
        let mut a = a;
        for i in 50..300 {
            a = array::array_push(a, boxed(i));
        }
        assert_eq!(array::elements(a).len(), 300);
        let l = array::array_to_list(a);
        let mut o = l;
        let mut k = 0;
        while !is_scalar(o) {
            assert_eq!(unbox(ctor_get(o, 0)), k);
            k += 1;
            o = ctor_get(o, 1);
        }
        assert_eq!(k, 300);
        dec(l);
        // A shared array pushes onto a copy and keeps its own contents.
        let s = array::mk_array(boxed(3), boxed(9));
        inc(s);
        let t = array::array_push(s, boxed(1));
        assert_eq!(array::elements(s).len(), 3);
        assert_eq!(array::elements(t).len(), 4);
        dec(s);
        dec(t);
        // `mk_array` of an object holds it once per element.
        let v = alloc_ctor(0, 0, 8);
        let m = array::mk_array(boxed(4), v);
        assert_eq!(rc(v), 4);
        dec(m);
    }
    assert_eq!(live(), before);
}

#[test]
fn copy_slice_clamps_and_grows_as_upstream() {
    let before = live();
    let mk = |b: &[u8]| {
        let o = array::alloc_sarray(1, b.len(), b.len());
        // SAFETY: `o` holds `b.len()` bytes.
        unsafe { array::sarray_bytes_mut(o).copy_from_slice(b) };
        o
    };
    // (src, src_off, dest, dest_off, len, expected)
    type Case<'a> = (&'a [u8], usize, &'a [u8], usize, usize, &'a [u8]);
    let cases: [Case<'_>; 5] = [
        (b"abcdef", 1, b"xyz", 1, 3, b"xbcd"),
        (b"abcdef", 9, b"xyz", 0, 3, b"xyz"),
        (b"abcdef", 4, b"xyz", 9, 9, b"xyzef"),
        (b"abc", 0, b"", 0, 3, b"abc"),
        (b"abc", 1, b"xyz", 0, 1, b"byz"),
    ];
    for (src, so, dest, dof, len, want) in cases {
        let (s, d) = (mk(src), mk(dest));
        // SAFETY: owned and borrowed byte arrays and scalar positions.
        unsafe {
            let r = array::byte_array_copy_slice(s, boxed(so), d, boxed(dof), boxed(len), true);
            assert_eq!(array::sarray_bytes(r), want);
            dec(r);
            dec(s);
        }
    }
    assert_eq!(live(), before);
}

/// The bounded overwrite (`WordArray.overwriteWithin`): the whole of `src`
/// copied from offset 0 to `dest_off`, with `dest_off + src.len() <=
/// dest.len()`.  The census counts it as copy-if-shared, so the copy must
/// keep `dest`'s size and, when `dest` is exclusive, be `dest` itself with
/// nothing allocated, including a zero-length source and an offset at the end.
#[test]
fn bounded_copy_slice_writes_an_exclusive_destination_in_place() {
    let before = live();
    let mk = |b: &[u8]| {
        let o = array::alloc_sarray(1, b.len(), b.len());
        // SAFETY: `o` holds `b.len()` bytes.
        unsafe { array::sarray_bytes_mut(o).copy_from_slice(b) };
        o
    };
    // (src, dest, dest_off, expected)
    type Case<'a> = (&'a [u8], &'a [u8], usize, &'a [u8]);
    let cases: [Case<'_>; 5] = [
        (b"ab", b"xyzw", 0, b"abzw"),
        (b"ab", b"xyzw", 1, b"xabw"),
        (b"ab", b"xyzw", 2, b"xyab"),
        (b"", b"xyzw", 4, b"xyzw"),
        (b"", b"", 0, b""),
    ];
    for (src, dest, dof, want) in cases {
        let (s, d) = (mk(src), mk(dest));
        let held = live();
        // SAFETY: owned and borrowed byte arrays and scalar positions.
        unsafe {
            let r =
                array::byte_array_copy_slice(s, boxed(0), d, boxed(dof), boxed(src.len()), true);
            assert_eq!(r, d, "an exclusive destination is written in place");
            assert_eq!(live(), held, "nothing is allocated");
            assert_eq!(array::sarray_bytes(r), want);
            dec(r);
            dec(s);
        }
    }
    // A shared destination is copied at its own size, and keeps its bytes.
    let (s, d) = (mk(b"ab"), mk(b"xyzw"));
    // SAFETY: as above; `d` is held twice and released twice.
    unsafe {
        inc(d);
        let r = array::byte_array_copy_slice(s, boxed(0), d, boxed(2), boxed(2), true);
        assert_ne!(r, d);
        assert_eq!(array::sarray_bytes(r), b"xyab");
        assert_eq!(array::sarray_bytes(d), b"xyzw");
        dec(r);
        dec(d);
        dec(s);
    }
    assert_eq!(live(), before);
}

// --------------------------------------------------------------------------
// Strings
// --------------------------------------------------------------------------

/// The bytes of a string.
///
/// # Safety
///
/// `o` must be a live string, borrowed.
unsafe fn text(o: Obj) -> Vec<u8> {
    // SAFETY: `o` is a live string by this function's contract.
    unsafe { string::bytes(o) }.to_vec()
}

#[test]
#[should_panic(expected = "outside its string")]
fn memcmp_refuses_a_range_past_the_end() {
    let s = string::from_bytes_unchecked(b"abc", 3);
    // SAFETY: a live string and scalar positions.
    let _ = unsafe { string::memcmp(s, s, boxed(2), boxed(0), boxed(2)) };
}

// --------------------------------------------------------------------------
// Reference cells, names, structural sharing, the environment
// --------------------------------------------------------------------------

#[test]
fn reference_cells_hand_values_in_and_out() {
    let before = live();
    let v = alloc_ctor(0, 0, 8);
    let r = object::st_mk_ref(v);
    // SAFETY: owned values throughout.
    unsafe {
        let got = object::st_ref_get(r);
        assert_eq!((got, rc(v)), (v, 2));
        dec(got);
        let taken = object::st_ref_take(r);
        assert_eq!(taken, v);
        object::st_ref_put(r, taken);
        let w = alloc_ctor(0, 0, 8);
        object::st_ref_put(r, w);
        // A swap hands back the value it replaces.
        let x = alloc_ctor(0, 0, 8);
        let old = object::st_ref_swap(r, x);
        assert_eq!(old, w);
        dec(old);
        dec(r);
    }
    assert_eq!(
        live(),
        before,
        "the replaced and the final value are both released"
    );
}

#[test]
#[should_panic(expected = "taken")]
fn a_taken_cell_cannot_be_read() {
    let r = object::st_mk_ref(boxed(1));
    // SAFETY: a live cell.
    unsafe {
        let _ = object::st_ref_take(r);
        let _ = object::st_ref_get(r);
    }
}

// --------------------------------------------------------------------------
// The limb algorithms on random operands
// --------------------------------------------------------------------------

struct XorShift(u64);
impl XorShift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn limbs(&mut self, max: usize) -> Vec<u64> {
        let n = (self.next() as usize) % (max + 1);
        let mut v: Vec<u64> = (0..n)
            .map(|_| match self.next() % 5 {
                0 => 0,
                1 => u64::MAX,
                _ => self.next(),
            })
            .collect();
        while v.last() == Some(&0) {
            v.pop();
        }
        v
    }
}

fn buf(n: usize) -> Vec<u64> {
    std::vec![0; n + 2]
}

#[test]
fn division_satisfies_its_definition_on_random_operands() {
    let mut rng = XorShift(0x9e37_79b9_7f4a_7c15);
    for _ in 0..3000 {
        let a = rng.limbs(9);
        let b = rng.limbs(6);
        if b.is_empty() {
            continue;
        }
        let (mut q, mut r) = (buf(a.len()), buf(b.len()));
        let (qn, rn) = nat::limbs::divrem(&a, &b, &mut q, &mut r);
        let (q, r) = (&q[..qn], &r[..rn]);
        assert_eq!(nat::limbs::cmp(r, &b), core::cmp::Ordering::Less, "r < b");
        let mut prod = buf(q.len() + b.len());
        let pn = nat::limbs::mul(q, &b, &mut prod);
        let mut sum = buf(pn.max(rn) + 1);
        let sn = nat::limbs::add(&prod[..pn], r, &mut sum);
        assert_eq!(&sum[..sn], a.as_slice(), "q * b + r = a");
    }
}

#[test]
fn shifts_invert_and_bitwise_operations_match_u128() {
    let mut rng = XorShift(12345);
    for _ in 0..2000 {
        let a = rng.limbs(5);
        let s = (rng.next() % 300) as usize;
        let mut l = buf(a.len() + s / 64 + 1);
        let ln = nat::limbs::shl(&a, s, &mut l);
        let mut r = buf(ln);
        let rn = nat::limbs::shr(&l[..ln], s, &mut r);
        assert_eq!(&r[..rn], a.as_slice());
        let (x, y) = (
            u128::from(rng.next()) << 64 | u128::from(rng.next()),
            u128::from(rng.next()),
        );
        let xl = [x as u64, (x >> 64) as u64];
        let yl = [y as u64];
        let xs = &xl[..nat::limbs::normalized_len(&xl)];
        let ys = &yl[..nat::limbs::normalized_len(&yl)];
        for (op, want) in [(0, x & y), (1, x | y), (2, x ^ y)] {
            let mut o = buf(2);
            let n = nat::limbs::bitwise(xs, ys, &mut o[..2], |p, q| match op {
                0 => p & q,
                1 => p | q,
                _ => p ^ q,
            });
            let got = u128::from(o[0]) | u128::from(o[1]) << 64;
            assert_eq!(got, want);
            assert_eq!(n, nat::limbs::normalized_len(&o[..2]));
        }
    }
}

/// A big-number operation whose result is a scalar allocates nothing, and one
/// whose result is big allocates exactly that object, while its limbs fit the
/// builder's inline store: the kernel's capability-address arithmetic
/// (`addr % 2 ^ 64`, `2 ^ guardWidth`) runs on every syscall.
#[test]
fn small_big_number_arithmetic_allocates_only_its_big_result() {
    let word = nat::canonical(&[0, 1]); // 2 ^ 64
    let before = test_platform::allocations();
    // SAFETY: borrowed numbers; owned results released.
    unsafe {
        let r = nat::nat_big_mod(boxed(4), word);
        assert_eq!(unbox(r), 4);
        let r = nat::nat_big_div(boxed(4), word);
        assert_eq!(unbox(r), 0);
        let r = nat::nat_pow(boxed(2), boxed(60));
        assert_eq!(unbox(r), 1 << 60);
        assert_eq!(test_platform::allocations(), before, "scalar results");
        let r = nat::nat_big_sub(word, boxed(1));
        assert!(!is_scalar(r));
        assert_eq!(
            test_platform::allocations(),
            before + 1,
            "the big result alone"
        );
        dec(r);
        let r = nat::nat_pow(boxed(2), boxed(64));
        assert_eq!(
            test_platform::allocations(),
            before + 2,
            "the big result alone"
        );
        assert_eq!(nat::nat_big_cmp(r, word), core::cmp::Ordering::Equal);
        dec(r);
        dec(word);
    }
}

#[test]
#[should_panic(expected = "exponent is too big")]
fn an_exponent_beyond_an_unsigned_is_refused() {
    let big = nat::canonical(&[0, 1]);
    // SAFETY: borrowed numbers.
    let _ = unsafe { nat::nat_pow(boxed(2), big) };
}

// --------------------------------------------------------------------------
// Ill-formed bytes, which a `String` never holds but the runtime is still
// called on — through the fast paths, and on strings built unchecked
// --------------------------------------------------------------------------

#[test]
fn an_exclusive_array_with_room_is_pushed_onto_in_place() {
    let before = live();
    // SAFETY: owned values.
    unsafe {
        let a = array::alloc_array(0, 4);
        let b = array::array_push(a, boxed(1));
        assert_eq!(a, b, "no copy when the array is exclusive and has room");
        let full = array::array_push(
            array::array_push(array::array_push(b, boxed(2)), boxed(3)),
            boxed(4),
        );
        assert_eq!(full, a);
        let grown = array::array_push(full, boxed(5));
        assert_ne!(grown, a, "a full array is copied to a larger one");
        dec(grown);
    }
    assert_eq!(live(), before);
}

/// Binary long division, one bit at a time: an algorithm sharing nothing with
/// Knuth's but the comparison and subtraction it is built from.
fn reference_divrem(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    let bits = a.len() * 64;
    let mut q = std::vec![0u64; a.len().max(1)];
    let mut r: Vec<u64> = Vec::new();
    for bit in (0..bits).rev() {
        // r = 2r + bit
        let mut shifted = std::vec![0u64; r.len() + 1];
        let n = nat::limbs::shl(&r, 1, &mut shifted);
        shifted.truncate(n);
        if a[bit / 64] >> (bit % 64) & 1 == 1 {
            if shifted.is_empty() {
                shifted.push(1);
            } else {
                shifted[0] |= 1;
            }
        }
        r = shifted;
        if nat::limbs::cmp(&r, b) != core::cmp::Ordering::Less {
            let mut d = std::vec![0u64; r.len()];
            let n = nat::limbs::sub(&r, b, &mut d);
            d.truncate(n);
            r = d;
            q[bit / 64] |= 1 << (bit % 64);
        }
    }
    let qn = nat::limbs::normalized_len(&q);
    q.truncate(qn);
    (q, r)
}

#[test]
fn knuth_division_agrees_with_bitwise_long_division_on_structured_operands() {
    let mut rng = XorShift(0xdead_beef_cafe_f00d);
    // Divisor top limbs that stress the quotient estimate: tiny, one below a
    // power of two, exactly a power of two, and random.
    let tops = [
        1u64,
        2,
        3,
        0x7fff_ffff_ffff_ffff,
        0x8000_0000_0000_0000,
        u64::MAX,
    ];
    for _ in 0..600 {
        for &top in &tops {
            let mut b = rng.limbs(3);
            b.push(top);
            let mut a = rng.limbs(6);
            a.extend(std::iter::repeat_n(u64::MAX, (rng.next() % 3) as usize));
            a.push(rng.next() | 1);
            let (mut q, mut r) = (buf(a.len()), buf(b.len()));
            let (qn, rn) = nat::limbs::divrem(&a, &b, &mut q, &mut r);
            let (wq, wr) = reference_divrem(&a, &b);
            assert_eq!(
                (&q[..qn], &r[..rn]),
                (wq.as_slice(), wr.as_slice()),
                "{a:x?} / {b:x?}"
            );
        }
    }
}

/// A `BaseIO Unit` export returns `lean_box(0)` directly under Lean 4.28 — no
/// world argument, no `IO` result constructor — so that is the value the
/// discharge accepts, and it allocates and frees nothing.
#[test]
fn a_base_io_unit_value_is_accepted() {
    let before = live();
    for _ in 0..1000 {
        // SAFETY: a scalar, owning nothing.
        unsafe { discharge_base_io(LeanBaseIoUnit(base_io_unit()), "test_export") };
    }
    assert_eq!(live(), before, "a boxed unit owns nothing");
    assert!(is_scalar(base_io_unit()) && unbox(base_io_unit()) == 0);
}

/// The retired reading: an `IO` result constructor is what a module
/// *initializer* returns, never a `BaseIO Unit` export, and the discharge the
/// HAL's five seams and the boot entry use refuses one.  Before the post-BP4.5
/// ABI audit the discharge accepted exactly this and refused `lean_box(0)`, so
/// the first tick on a ready core would have halted it.  The constructor is
/// released before the halt.
#[test]
#[should_panic(expected = "a BaseIO Unit export returned a value BaseIO Unit cannot produce")]
fn an_io_result_constructor_is_not_a_base_io_unit_value() {
    // SAFETY: a fresh heap object owned here.
    unsafe { discharge_base_io(LeanBaseIoUnit(io_result_mk_ok(boxed(0))), "test_export") };
}

/// A scalar other than `lean_box(0)` is not `Unit` either.
#[test]
#[should_panic(expected = "a BaseIO Unit export returned a value BaseIO Unit cannot produce")]
fn a_non_unit_scalar_halts() {
    // SAFETY: a scalar, owning nothing.
    unsafe { discharge_base_io(LeanBaseIoUnit(boxed(1)), "test_export") };
}

/// The classification an initializer's result is decided by: only a tag-0
/// heap constructor is `ok`, and every heap object is released whatever it held.
#[test]
fn an_io_result_is_classified_and_released() {
    let before = live();
    // SAFETY: each argument is a fresh object or a scalar, owned here.
    unsafe {
        assert_eq!(consume_io_result(io_result_mk_ok(boxed(0))), Ok(()));
        assert_eq!(
            consume_io_result(io_result_mk_error(boxed(0))),
            Err(IoResultRefused::Error)
        );
        assert_eq!(
            consume_io_result(alloc_ctor(7, 0, 0)),
            Err(IoResultRefused::Malformed { tag: Some(7) })
        );
        assert_eq!(
            consume_io_result(boxed(0)),
            Err(IoResultRefused::Malformed { tag: None })
        );
    }
    assert_eq!(live(), before, "every classified result must be freed");
}

/// WS-BP BP4.3: the device tree's copy is a `ByteArray` of exactly the blob's
/// bytes, and releasing its one reference leaves the heap as it was — the
/// entry takes that reference, so the copy is the kernel's to free.
#[test]
fn a_byte_array_copy_holds_the_bytes_and_is_released() {
    let before = live();
    let blob: [u8; 5] = [0xd0, 0x0d, 0xfe, 0xed, 0x2a];
    let o = array::byte_array_of(&blob);
    // SAFETY: `o` is the live scalar array just built, owned here.
    unsafe {
        assert_eq!(array::sarray_bytes(o), &blob);
        dec(o);
    }
    let empty = array::byte_array_of(&[]);
    // SAFETY: as above.
    unsafe {
        assert!(array::sarray_bytes(empty).is_empty());
        dec(empty);
    }
    assert_eq!(
        live(),
        before,
        "the copy must be freed with its last reference"
    );
}

#[test]
fn byte_array_push_and_copy_follow_sharing() {
    let before = live();
    // SAFETY: owned byte arrays throughout, each released once.
    unsafe {
        // An exclusive array with room is written in place.
        let a = array::alloc_sarray(1, 0, 2);
        let r = array::byte_array_push(a, 7);
        assert_eq!(r, a);
        // At capacity it grows, keeping the bytes.
        let r = array::byte_array_push(array::byte_array_push(r, 8), 9);
        assert_eq!(array::sarray_bytes(r), &[7, 8, 9]);
        // A shared array is copied and the original keeps its bytes.
        inc(r);
        let p = array::byte_array_push(r, 10);
        assert_ne!(p, r);
        assert_eq!(array::sarray_bytes(r), &[7, 8, 9]);
        assert_eq!(array::sarray_bytes(p), &[7, 8, 9, 10]);
        inc(p);
        let c = array::copy_sarray_nonlinear(p, 8);
        assert_ne!(c, p);
        assert_eq!(array::sarray_bytes(c), array::sarray_bytes(p));
        assert!(array::sarray_eq_cold(c, p));
        // The linearity mark rides along with a copy, and the element size
        // is read without it.
        header(c).other |= LINEAR_MARK;
        assert_eq!(array::elem_size(c), 1);
        assert_eq!(array::sarray_bytes(c), &[7, 8, 9, 10]);
        inc(c);
        let d = array::copy_sarray_nonlinear(c, 4);
        assert_eq!(header(d).other, 1 | LINEAR_MARK);
        assert_eq!(array::sarray_bytes(d), &[7, 8, 9, 10]);
        dec(d);
        dec(c);
        dec(p);
        dec(r);
    }
    assert_eq!(live(), before);
}

#[test]
fn strings_of_lists_and_numbers() {
    let before = live();
    // SAFETY: owned values throughout.
    unsafe {
        let mut l = boxed(0);
        for c in ['z', '😀', 'é', 'a'] {
            let cell = alloc_ctor(1, 2, 0);
            ctor_set(cell, 0, boxed(c as usize));
            ctor_set(cell, 1, l);
            l = cell;
        }
        let s = string::mk(l);
        assert_eq!(text(s), "aé😀z".as_bytes());
        dec(s);
    }
    assert_eq!(live(), before);
}

#[test]
fn every_scratch_buffer_is_returned() {
    let before = live();
    let a = nat::canonical(&[7; 12]);
    let b = nat::canonical(&[3, 5, 9]);
    // SAFETY: borrowed numbers; owned results released.
    unsafe {
        for r in [
            nat::nat_big_div(a, b),
            nat::nat_big_mod(a, b),
            nat::nat_pow(b, boxed(9)),
        ] {
            dec(r);
        }
        dec(a);
        dec(b);
    }
    assert_eq!(live(), before);
}

#[test]
fn pow_agrees_with_its_definition() {
    for base in [0u64, 1, 2, 3, 10, 255] {
        for e in 0..16usize {
            let bl: Vec<u64> = if base == 0 {
                Vec::new()
            } else {
                std::vec![base]
            };
            let mut o = buf(4);
            let n = nat::limbs::pow(&bl, e, &mut o);
            let want = (base as u128).checked_pow(e as u32).unwrap();
            let got = if n == 0 {
                0
            } else {
                u128::from(o[0]) | u128::from(o[1]) << 64
            };
            assert_eq!(got, want, "{base}^{e}");
        }
    }
}
