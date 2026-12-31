-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Builders

/-!
# Word arrays

Fixed-width words the kernel stores in its objects (a CNode's derivation links and
occupied-slot links), held **unboxed**: eight little-endian bytes per word in a
`ByteArray`, the toolchain's one array of scalars.  An `Array UInt64` would box
every word it holds (a heap cell per write), so the words live in bytes.

`get` / `set` are the specification, word by word through the bytes; the kernel
reads and writes a word of a fixed-size record (`getRecW` / `setRecW`) with one
bounds test on the record index and the eight bytes in place, proved equal to the
specification (`getRecW_eq`, `setRecW_eq`).  A record the fast path cannot address
(past the array) goes to an out-of-line read or write of the specification.
-/

namespace SeLe4n

/-- 64-bit words held unboxed: eight little-endian bytes each, in a byte array. -/
structure WordArray where
  bytes : ByteArray
  /-- **The bytes fit the machine's address space**: every byte has an address a
  `USize` holds, as every array the kernel keeps in memory does.  So a word
  offset that reaches past the array is decided on words (`getRecW`,
  `setRecW`), and no read or write forms a number. -/
  size_lt : bytes.size < USize.size

namespace WordArray

instance : DecidableEq WordArray := fun a b =>
  if h : a.bytes = b.bytes then isTrue (by cases a; cases b; simp only at h; subst h; rfl)
  else isFalse (fun e => h (e ▸ rfl))

/-- A byte count below `2 ^ 32` fits every machine's address space. -/
theorem fits_of_lt {n : Nat} (h : n < 2 ^ 32) : n < USize.size :=
  Nat.lt_of_lt_of_le h USize.le_size

/-- A word converts to the platform's index word and back unchanged exactly when
its number fits the address space: the test compiled code makes in place of
comparing with `USize.size`, which it cannot compute without a number. -/
theorem roundtrip_iff (k : UInt64) : k.toUSize.toUInt64 = k ↔ k.toNat < USize.size := by
  constructor
  · intro h
    have h1 : k.toUSize.toUInt64.toNat = k.toNat := congrArg UInt64.toNat h
    rw [← h1]
    simp only [USize.toNat_toUInt64]
    exact USize.toNat_lt_size _
  · intro h
    apply UInt64.toNat_inj.mp
    simp only [USize.toNat_toUInt64, UInt64.toNat_toUSize]
    exact Nat.mod_eq_of_lt h

/-- The word eight bytes make, least significant first. -/
@[inline] def ofBytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  ((((((b7.toUInt64 <<< 8 ||| b6.toUInt64) <<< 8 ||| b5.toUInt64) <<< 8 ||| b4.toUInt64)
    <<< 8 ||| b3.toUInt64) <<< 8 ||| b2.toUInt64) <<< 8 ||| b1.toUInt64) <<< 8 ||| b0.toUInt64

private theorem or_byte {x : UInt64} (hx : x.toNat < 2 ^ 56) (b : UInt8) :
    (x <<< 8 ||| b.toUInt64).toNat = x.toNat * 256 + b.toNat := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64]
  have h8 : (8 : UInt64).toNat % 64 = 8 := by decide
  rw [h8, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hb := b.toNat_lt
  rw [show x.toNat * 2 ^ 8 = x.toNat <<< 8 by rw [Nat.shiftLeft_eq]]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hb)]

theorem ofBytes_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (ofBytes b0 b1 b2 b3 b4 b5 b6 b7).toNat =
      ((((((b7.toNat * 256 + b6.toNat) * 256 + b5.toNat) * 256 + b4.toNat) * 256 + b3.toNat)
        * 256 + b2.toNat) * 256 + b1.toNat) * 256 + b0.toNat := by
  have l0 := b0.toNat_lt; have l1 := b1.toNat_lt; have l2 := b2.toNat_lt; have l3 := b3.toNat_lt
  have l4 := b4.toNat_lt; have l5 := b5.toNat_lt; have l6 := b6.toNat_lt; have l7 := b7.toNat_lt
  unfold ofBytes
  have e7 : b7.toUInt64.toNat = b7.toNat := UInt8.toNat_toUInt64 _
  have e6 := or_byte (x := b7.toUInt64) (by omega) b6
  have e5 := or_byte (x := b7.toUInt64 <<< 8 ||| b6.toUInt64) (by omega) b5
  have e4 := or_byte (x := (b7.toUInt64 <<< 8 ||| b6.toUInt64) <<< 8 ||| b5.toUInt64) (by omega) b4
  have e3 := or_byte (x := ((b7.toUInt64 <<< 8 ||| b6.toUInt64) <<< 8 ||| b5.toUInt64) <<< 8 |||
    b4.toUInt64) (by omega) b3
  have e2 := or_byte (x := (((b7.toUInt64 <<< 8 ||| b6.toUInt64) <<< 8 ||| b5.toUInt64) <<< 8 |||
    b4.toUInt64) <<< 8 ||| b3.toUInt64) (by omega) b2
  have e1 := or_byte (x := ((((b7.toUInt64 <<< 8 ||| b6.toUInt64) <<< 8 ||| b5.toUInt64) <<< 8 |||
    b4.toUInt64) <<< 8 ||| b3.toUInt64) <<< 8 ||| b2.toUInt64) (by omega) b1
  have e0 := or_byte (x := (((((b7.toUInt64 <<< 8 ||| b6.toUInt64) <<< 8 ||| b5.toUInt64) <<< 8 |||
    b4.toUInt64) <<< 8 ||| b3.toUInt64) <<< 8 ||| b2.toUInt64) <<< 8 ||| b1.toUInt64) (by omega) b0
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

/-- A word read back from its own eight bytes is the word. -/
theorem ofBytes_bytes (v : UInt64) :
    ofBytes v.toUInt8 (v >>> 8).toUInt8 (v >>> 16).toUInt8 (v >>> 24).toUInt8 (v >>> 32).toUInt8
      (v >>> 40).toUInt8 (v >>> 48).toUInt8 (v >>> 56).toUInt8 = v := by
  apply UInt64.toNat_inj.mp
  rw [ofBytes_toNat]
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have := v.toNat_lt
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow] at *
  omega

/-- The word of eight zero bytes. -/
@[simp] theorem ofBytes_zero : ofBytes 0 0 0 0 0 0 0 0 = 0 := by decide

/-! ### Bytes -/

theorem get!_eq (b : ByteArray) (k : Nat) : b.get! k = b.data.getD k 0 := by
  cases b with
  | mk d =>
    simp only [ByteArray.get!, getElem!_def, Array.getD_eq_getD_getElem?]
    cases d[k]? <;> rfl

@[simp] theorem size_set! (b : ByteArray) (k : Nat) (v : UInt8) : (b.set! k v).size = b.size := by
  cases b; simp [ByteArray.set!, ByteArray.size]

theorem get!_set!_self (b : ByteArray) {k : Nat} (h : k < b.size) (v : UInt8) :
    (b.set! k v).get! k = v := by
  cases b with
  | mk d =>
    simp only [ByteArray.size] at h
    simp [ByteArray.set!, ByteArray.get!, Array.set!_eq_setIfInBounds, h]

theorem get!_set!_ne (b : ByteArray) {k k' : Nat} (h : k ≠ k') (v : UInt8) :
    (b.set! k v).get! k' = b.get! k' := by
  cases b with
  | mk d =>
    simp [ByteArray.set!, ByteArray.get!, getElem!_def, Array.set!_eq_setIfInBounds, h]

theorem get!_of_size_le (b : ByteArray) {k : Nat} (h : b.size ≤ k) : b.get! k = 0 := by
  rw [get!_eq]
  cases b with
  | mk d =>
    simp only [ByteArray.size] at h
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

/-! ### Words, read and written through their bytes (the specification) -/

/-- Word `i`: bytes `8 i` to `8 i + 7`, least significant first; 0 past the end. -/
def get (a : WordArray) (i : Nat) : UInt64 :=
  ofBytes (a.bytes.get! (8 * i)) (a.bytes.get! (8 * i + 1)) (a.bytes.get! (8 * i + 2))
    (a.bytes.get! (8 * i + 3)) (a.bytes.get! (8 * i + 4)) (a.bytes.get! (8 * i + 5))
    (a.bytes.get! (8 * i + 6)) (a.bytes.get! (8 * i + 7))

/-- Write word `i` (nothing past the end). -/
def set (a : WordArray) (i : Nat) (v : UInt64) : WordArray :=
  ⟨((((((((a.bytes.set! (8 * i) v.toUInt8).set! (8 * i + 1) (v >>> 8).toUInt8).set! (8 * i + 2)
    (v >>> 16).toUInt8).set! (8 * i + 3) (v >>> 24).toUInt8).set! (8 * i + 4)
    (v >>> 32).toUInt8).set! (8 * i + 5) (v >>> 40).toUInt8).set! (8 * i + 6)
    (v >>> 48).toUInt8).set! (8 * i + 7) (v >>> 56).toUInt8), by
      simp only [size_set!]; exact a.size_lt⟩

/-- The number of whole words. -/
noncomputable def size (a : WordArray) : Nat := a.bytes.size / 8

@[simp] theorem bytes_size_set (a : WordArray) (i : Nat) (v : UInt64) :
    (a.set i v).bytes.size = a.bytes.size := by
  simp [set]

@[simp] theorem size_set (a : WordArray) (i : Nat) (v : UInt64) : (a.set i v).size = a.size := by
  simp [size]

theorem get_set_self (a : WordArray) {i : Nat} (h : i < a.size) (v : UInt64) :
    (a.set i v).get i = v := by
  have hb : 8 * i + 8 ≤ a.bytes.size := by unfold size at h; omega
  unfold get set
  simp (disch := ((try simp only [size_set!]); omega)) only [get!_set!_ne, get!_set!_self]
  exact ofBytes_bytes v

theorem get_set_ne (a : WordArray) {i j : Nat} (h : i ≠ j) (v : UInt64) :
    (a.set i v).get j = a.get j := by
  unfold get set
  simp (disch := omega) only [get!_set!_ne]

theorem get_of_size_le (a : WordArray) {i : Nat} (h : a.bytes.size ≤ 8 * i) : a.get i = 0 := by
  unfold get
  simp (disch := omega) only [get!_of_size_le]
  exact ofBytes_zero

/-! ### Words of a byte list -/

/-- A word's eight bytes, least significant first. -/
noncomputable def wordBytes (v : UInt64) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8, (v >>> 32).toUInt8,
    (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8]

/-- The word the first eight bytes of a list make; missing bytes read 0. -/
noncomputable def headOf (l : List UInt8) : UInt64 :=
  ofBytes (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0) (l.getD 4 0) (l.getD 5 0)
    (l.getD 6 0) (l.getD 7 0)

/-- Word `i` is the head word of the bytes from `8 i` on. -/
theorem get_eq_headOf (a : WordArray) (i : Nat) :
    a.get i = headOf (a.bytes.data.toList.drop (8 * i)) := by
  simp [get, headOf, get!_eq, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

/-! ### Records of `2 ^ lg` words, read and written at a word index -/

/-- Word `k` of record `s`, records being `2 ^ lg` words each (the specification). -/
noncomputable def getRec (a : WordArray) (lg : Nat) (s : UInt64) (k : Nat) : UInt64 :=
  a.get (s.toNat * 2 ^ lg + k)

/-- Write word `k` of record `s` (the specification). -/
noncomputable def setRec (a : WordArray) (lg : Nat) (s : UInt64) (k : Nat) (v : UInt64) : WordArray :=
  a.set (s.toNat * 2 ^ lg + k) v


theorem uget_eq_get! (b : ByteArray) (i : USize) (h : i.toNat < b.size) :
    b.uget i h = b.get! i.toNat := by
  cases b with
  | mk d =>
    simp only [ByteArray.size] at h
    simp [ByteArray.uget, ByteArray.get!, getElem!_def, Array.getElem?_eq_getElem h]

/-- The byte offset of word `k` of a record the fast path addresses, and its bounds. -/
theorem rec_offset (b : ByteArray) {lg : Nat} {sh s kw : UInt64} {k : Nat}
    (hsh : sh.toNat = lg + 3) (hlg : lg ≤ 8) (hkw : kw.toNat = 8 * k) (hk : k < 2 ^ lg)
    (h : s < b.usize.toUInt64 >>> sh) (j : Nat) (hj : j < 8) :
    ((s <<< sh + kw).toUSize + j.toUSize).toNat = 8 * (s.toNat * 2 ^ lg + k) + j ∧
      8 * (s.toNat * 2 ^ lg + k) + j < b.size := by
  have hU := USize.size_le
  have hU32 := USize.le_size
  have hp : 2 ^ (lg + 3) = 2 ^ lg * 8 := by rw [Nat.pow_add]
  have hpl : 2 ^ lg ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hlg
  have hus : b.usize.toNat = b.size % USize.size := by simp
  have hlt : s.toNat < b.usize.toNat / 2 ^ (lg + 3) := by
    have := UInt64.lt_iff_toNat_lt.mp h
    rw [UInt64.toNat_shiftRight, hsh, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow] at this
    simpa using this
  have hmod : b.size % USize.size ≤ b.size := Nat.mod_le _ _
  have hlt2 : b.size % USize.size < USize.size := Nat.mod_lt _ (by omega)
  rw [hp] at hlt
  rw [hus] at hlt
  generalize hP : 2 ^ lg = P at hlt hk hpl ⊢
  have hP1 : 1 ≤ P := by rw [← hP]; exact Nat.one_le_two_pow
  have hle : (s.toNat + 1) * (P * 8) ≤ b.size % USize.size :=
    Nat.mul_le_of_le_div _ _ _ hlt
  have e1 : (s.toNat + 1) * (P * 8) = s.toNat * P * 8 + P * 8 := by
    rw [Nat.succ_mul, Nat.mul_assoc]
  rw [e1] at hle
  have hsl : (s <<< sh).toNat = s.toNat * P * 8 := by
    have h3 : (lg + 3) % 64 = lg + 3 := Nat.mod_eq_of_lt (by omega)
    have e2 : 2 ^ (lg + 3) = P * 8 := by rw [Nat.pow_add, hP]
    rw [UInt64.toNat_shiftLeft, hsh, h3, Nat.shiftLeft_eq, e2, ← Nat.mul_assoc]
    exact Nat.mod_eq_of_lt (by omega)
  have hadd : (s <<< sh + kw).toNat = s.toNat * P * 8 + 8 * k := by
    rw [UInt64.toNat_add, hsl, hkw, Nat.mod_eq_of_lt (by omega)]
  have ho : (s <<< sh + kw).toUSize.toNat = s.toNat * P * 8 + 8 * k := by
    have hUS : (2 : Nat) ^ System.Platform.numBits = USize.size := rfl
    rw [UInt64.toNat_toUSize, hadd, hUS, Nat.mod_eq_of_lt (by omega)]
  have hj' : j.toUSize.toNat = j := by
    have : j % USize.size = j := Nat.mod_eq_of_lt (by omega)
    simpa using this
  have hUS : (2 : Nat) ^ System.Platform.numBits = USize.size := rfl
  rw [USize.toNat_add, ho, hj', hUS, Nat.mod_eq_of_lt (by omega)]
  constructor
  · rw [Nat.mul_add, Nat.mul_comm 8 (s.toNat * P)]
  · rw [Nat.mul_add, Nat.mul_comm 8 (s.toNat * P)]; omega

theorem rec_offset_lt (b : ByteArray) {lg : Nat} {sh s kw : UInt64} {k : Nat}
    (hsh : sh.toNat = lg + 3) (hlg : lg ≤ 8) (hkw : kw.toNat = 8 * k) (hk : k < 2 ^ lg)
    (h : s < b.usize.toUInt64 >>> sh) (j : Nat) (hj : j < 8) :
    ((s <<< sh + kw).toUSize + j.toUSize).toNat < b.size := by
  rw [(rec_offset b hsh hlg hkw hk h j hj).1]; exact (rec_offset b hsh hlg hkw hk h j hj).2

theorem size_uset (b : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < b.size) :
    (b.uset i v h).size = b.size := by
  cases b; simp only [ByteArray.uset, ByteArray.size, Array.uset, Array.size_set]

theorem uset_eq_set! (b : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < b.size) :
    b.uset i v h = b.set! i.toNat v := by
  cases b with
  | mk d =>
    simp only [ByteArray.size] at h
    simp only [ByteArray.uset, ByteArray.set!, Array.set!_eq_setIfInBounds, Array.uset,
      Array.setIfInBounds, h, dite_true]

theorem set!_of_size_le (b : ByteArray) {k : Nat} (h : b.size ≤ k) (v : UInt8) : b.set! k v = b := by
  cases b with
  | mk d =>
    simp only [ByteArray.size] at h
    simp only [ByteArray.set!, Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le h]

/-- A write past the end changes nothing. -/
theorem set_of_size_le (a : WordArray) {i : Nat} (h : a.bytes.size ≤ 8 * i) (v : UInt64) :
    a.set i v = a := by
  unfold set
  simp (disch := (try simp only [size_set!]); omega) only [set!_of_size_le]

/-! ### Past the end, on words

A record the fast path does not address reaches past the array's end.  The
bytes it still covers are read and written one by one at a word offset, each
tested against the array's size as a word (`byteAtW`, `setByteW`), which is the
size itself because the array fits the address space (`WordArray.size_lt`).  An
offset that does not fit a word lies past every byte. -/

/-- The array's size, as a word, is its size. -/
theorem usize_toUInt64_toNat (b : ByteArray) (h : b.size < USize.size) :
    b.usize.toUInt64.toNat = b.size := by
  have hU := USize.size_le
  simp only [ByteArray.usize, USize.toNat_toUInt64]
  rw [Nat.toUSize_eq, USize.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem offset_lt_of_lt_usize (b : ByteArray) {o : UInt64} (h : o < b.usize.toUInt64) :
    o.toUSize.toNat < b.size ∧ o.toUSize.toNat = o.toNat := by
  have hU := USize.size_le
  have h1 : o.toNat < b.usize.toUInt64.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h2 : b.usize.toUInt64.toNat = b.size % USize.size := by
    simp only [ByteArray.usize, USize.toNat_toUInt64]; rw [Nat.toUSize_eq, USize.toNat_ofNat']
  have h3 : b.size % USize.size < USize.size := Nat.mod_lt _ USize.size_pos
  have h4 : b.size % USize.size ≤ b.size := Nat.mod_le _ _
  have hUS : (2 : Nat) ^ System.Platform.numBits = USize.size := rfl
  have h5 : o.toUSize.toNat = o.toNat := by
    rw [UInt64.toNat_toUSize, hUS, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [h5]; exact Nat.lt_of_lt_of_le (h2 ▸ h1) h4, h5⟩

/-- Byte `o` of `b`, 0 past the end: one test of the offset against the size,
both words. -/
@[inline] def byteAtW (b : @& ByteArray) (o : UInt64) : UInt8 :=
  if h : o < b.usize.toUInt64 then b.uget o.toUSize (offset_lt_of_lt_usize b h).1 else 0

theorem byteAtW_eq (b : ByteArray) (hb : b.size < USize.size) (o : UInt64) :
    byteAtW b o = b.get! o.toNat := by
  unfold byteAtW
  split
  · next h =>
    rw [uget_eq_get!, (offset_lt_of_lt_usize b h).2]
  · next h =>
    have : b.size ≤ o.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.mpr h
      rw [usize_toUInt64_toNat b hb] at this; omega
    rw [get!_of_size_le b this]

/-- Byte `o` of `b` written, nothing past the end (`ByteArray.set!` on words). -/
@[inline] def setByteW (b : ByteArray) (o : UInt64) (v : UInt8) : ByteArray :=
  if h : o < b.usize.toUInt64 then b.uset o.toUSize v (offset_lt_of_lt_usize b h).1 else b

theorem setByteW_eq (b : ByteArray) (hb : b.size < USize.size) (o : UInt64) (v : UInt8) :
    setByteW b o v = b.set! o.toNat v := by
  unfold setByteW
  split
  · next h =>
    rw [uset_eq_set!, (offset_lt_of_lt_usize b h).2]
  · next h =>
    have : b.size ≤ o.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.mpr h
      rw [usize_toUInt64_toNat b hb] at this; omega
    rw [set!_of_size_le b this]

/-- Where a record's word lies, when its offset fits a word: byte `j` of word
`k` of record `s` is at `s <<< sh + kw + j`, with no wrap. -/
theorem cold_offset {lg : Nat} {sh s kw : UInt64} {k : Nat}
    (hsh : sh.toNat = lg + 3) (hlg : lg ≤ 8) (hkw : kw.toNat = 8 * k) (hk : k < 2 ^ lg)
    (h : s >>> (64 - sh) = 0) (j : Nat) (hj : j < 8) :
    (s <<< sh + kw + j.toUInt64).toNat = 8 * (s.toNat * 2 ^ lg + k) + j := by
  have hp : 2 ^ (lg + 3) = 2 ^ lg * 8 := by rw [Nat.pow_add]
  have hpl : 2 ^ lg ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hlg
  have hShift : (64 - sh).toNat = 64 - (lg + 3) := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hsh]; simp; omega), hsh]; simp
  have hs : s.toNat < 2 ^ (64 - (lg + 3)) := by
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_shiftRight, hShift, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow] at this
    simp only [UInt64.toNat_zero] at this
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp this
  have hmul : s.toNat * 2 ^ (lg + 3) < 2 ^ 64 := by
    calc s.toNat * 2 ^ (lg + 3) < 2 ^ (64 - (lg + 3)) * 2 ^ (lg + 3) :=
          Nat.mul_lt_mul_of_pos_right hs (Nat.two_pow_pos _)
      _ = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  generalize hP : 2 ^ lg = P at hk hpl hp
  have hsl : (s <<< sh).toNat = s.toNat * P * 8 := by
    have h3 : (lg + 3) % 64 = lg + 3 := Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_shiftLeft, hsh, h3, Nat.shiftLeft_eq, hp, ← Nat.mul_assoc]
    rw [hp, ← Nat.mul_assoc] at hmul
    exact Nat.mod_eq_of_lt hmul
  rw [hp, ← Nat.mul_assoc] at hmul
  have hlast : s.toNat * P * 8 + 8 * k + j < 2 ^ 64 := by
    have : (s.toNat + 1) * P * 8 ≤ 2 ^ 64 := by
      have := Nat.succ_le_of_lt hs
      calc (s.toNat + 1) * P * 8 = (s.toNat + 1) * 2 ^ (lg + 3) := by rw [hp, Nat.mul_assoc]
        _ ≤ 2 ^ (64 - (lg + 3)) * 2 ^ (lg + 3) := Nat.mul_le_mul_right _ this
        _ = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
    have e : (s.toNat + 1) * P * 8 = s.toNat * P * 8 + P * 8 := by
      rw [Nat.succ_mul, Nat.add_mul]
    omega
  have hj' : j.toUInt64.toNat = j := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, UInt64.toNat_add, hsl, hkw, hj', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  rw [← hP]; rw [Nat.mul_add, Nat.mul_comm 8 (s.toNat * 2 ^ lg)]

/-- The read of a record the fast read cannot address, on words: each byte the
array holds, 0 past it (`getRecCold_eq`). -/
@[noinline] def getRecCold (a : @& WordArray) (sh kw : UInt64) (s : UInt64) : UInt64 :=
  if s >>> (64 - sh) = 0 then
    let o := s <<< sh + kw
    ofBytes (byteAtW a.bytes (o + 0)) (byteAtW a.bytes (o + 1)) (byteAtW a.bytes (o + 2))
      (byteAtW a.bytes (o + 3)) (byteAtW a.bytes (o + 4)) (byteAtW a.bytes (o + 5))
      (byteAtW a.bytes (o + 6)) (byteAtW a.bytes (o + 7))
  else 0

theorem setByteW_size (b : ByteArray) (o : UInt64) (v : UInt8) : (setByteW b o v).size = b.size := by
  unfold setByteW; split
  · exact size_uset _ _ _ _
  · rfl

/-- A word's eight bytes written at byte offset `o`, each one the array holds. -/
@[inline] def setWordBytesW (b : ByteArray) (o v : UInt64) : ByteArray :=
  setByteW (setByteW (setByteW (setByteW (setByteW (setByteW (setByteW (setByteW b
    (o + 0) v.toUInt8) (o + 1) (v >>> 8).toUInt8) (o + 2) (v >>> 16).toUInt8)
    (o + 3) (v >>> 24).toUInt8) (o + 4) (v >>> 32).toUInt8) (o + 5) (v >>> 40).toUInt8)
    (o + 6) (v >>> 48).toUInt8) (o + 7) (v >>> 56).toUInt8

theorem setWordBytesW_size (b : ByteArray) (o v : UInt64) : (setWordBytesW b o v).size = b.size := by
  simp only [setWordBytesW, setByteW_size]

/-- The write of a record the fast write cannot address, on words: each byte
the array holds, nothing past it (`setRecCold_eq`). -/
@[noinline] def setRecCold (a : WordArray) (sh kw : UInt64) (s : UInt64) (v : UInt64) :
    WordArray :=
  if s >>> (64 - sh) = 0 then
    ⟨setWordBytesW a.bytes (s <<< sh + kw) v, by rw [setWordBytesW_size]; exact a.size_lt⟩
  else a

/-- An offset past every word lies past the array. -/
theorem big_index_past (a : WordArray) {lg : Nat} {sh s : UInt64} {k : Nat}
    (hsh : sh.toNat = lg + 3) (hlg : lg ≤ 8) (h : ¬ s >>> (64 - sh) = 0) (j : Nat) :
    a.bytes.size ≤ 8 * (s.toNat * 2 ^ lg + k) + j := by
  have hU := USize.size_le
  have hShift : (64 - sh).toNat = 64 - (lg + 3) := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hsh]; simp; omega), hsh]; simp
  have hs : 2 ^ (64 - (lg + 3)) ≤ s.toNat := by
    have hne : (s >>> (64 - sh)).toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
    rw [UInt64.toNat_shiftRight, hShift, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow] at hne
    exact Nat.le_of_not_lt (fun hl => hne ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mpr hl))
  have : 2 ^ 64 ≤ 8 * (s.toNat * 2 ^ lg) := by
    calc 2 ^ 64 = 2 ^ (64 - (lg + 3)) * 2 ^ lg * 8 := by
            rw [← Nat.pow_add, show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega
      _ ≤ s.toNat * 2 ^ lg * 8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)
      _ = 8 * (s.toNat * 2 ^ lg) := Nat.mul_comm _ _
  have := a.size_lt
  omega

theorem getRecCold_eq (a : WordArray) {lg : Nat} {sh kw : UInt64} {k : Nat}
    (hsh : sh.toNat = lg + 3) (hlg : lg ≤ 8) (hkw : kw.toNat = 8 * k) (hk : k < 2 ^ lg)
    (s : UInt64) : getRecCold a sh kw s = a.getRec lg s k := by
  unfold getRecCold getRec get
  split
  · next h =>
    dsimp only
    simp only [byteAtW_eq a.bytes a.size_lt]
    have e := fun j hj => cold_offset hsh hlg hkw hk h j hj
    rw [show (s <<< sh + kw + 0) = s <<< sh + kw + (0 : Nat).toUInt64 from rfl,
      show (s <<< sh + kw + 1) = s <<< sh + kw + (1 : Nat).toUInt64 from rfl,
      show (s <<< sh + kw + 2) = s <<< sh + kw + (2 : Nat).toUInt64 from rfl,
      show (s <<< sh + kw + 3) = s <<< sh + kw + (3 : Nat).toUInt64 from rfl,
      show (s <<< sh + kw + 4) = s <<< sh + kw + (4 : Nat).toUInt64 from rfl,
      show (s <<< sh + kw + 5) = s <<< sh + kw + (5 : Nat).toUInt64 from rfl,
      show (s <<< sh + kw + 6) = s <<< sh + kw + (6 : Nat).toUInt64 from rfl,
      show (s <<< sh + kw + 7) = s <<< sh + kw + (7 : Nat).toUInt64 from rfl]
    rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide),
      e 5 (by decide), e 6 (by decide), e 7 (by decide)]
    rfl
  · next h =>
    have p := fun j => big_index_past a (k := k) hsh hlg h j
    rw [get!_of_size_le _ (by have := p 0; omega), get!_of_size_le _ (p 1),
      get!_of_size_le _ (p 2), get!_of_size_le _ (p 3), get!_of_size_le _ (p 4),
      get!_of_size_le _ (p 5), get!_of_size_le _ (p 6), get!_of_size_le _ (p 7)]
    exact ofBytes_zero.symm

theorem setRecCold_eq (a : WordArray) {lg : Nat} {sh kw : UInt64} {k : Nat}
    (hsh : sh.toNat = lg + 3) (hlg : lg ≤ 8) (hkw : kw.toNat = 8 * k) (hk : k < 2 ^ lg)
    (s : UInt64) (v : UInt64) : setRecCold a sh kw s v = a.setRec lg s k v := by
  unfold setRecCold setRec
  split
  · next h =>
    have e := fun j hj => cold_offset hsh hlg hkw hk h j hj
    have hb := a.size_lt
    cases a with
    | mk b hb0 =>
    simp only [set, WordArray.mk.injEq, setWordBytesW]
    simp (disch := ((try simp only [setByteW_size, size_set!]); exact hb0)) only [setByteW_eq]
    rw [show (s <<< sh + kw + 0) = s <<< sh + kw + (0 : Nat).toUInt64 from rfl,
      show (s <<< sh + kw + 1) = s <<< sh + kw + (1 : Nat).toUInt64 from rfl,
      show (s <<< sh + kw + 2) = s <<< sh + kw + (2 : Nat).toUInt64 from rfl,
      show (s <<< sh + kw + 3) = s <<< sh + kw + (3 : Nat).toUInt64 from rfl,
      show (s <<< sh + kw + 4) = s <<< sh + kw + (4 : Nat).toUInt64 from rfl,
      show (s <<< sh + kw + 5) = s <<< sh + kw + (5 : Nat).toUInt64 from rfl,
      show (s <<< sh + kw + 6) = s <<< sh + kw + (6 : Nat).toUInt64 from rfl,
      show (s <<< sh + kw + 7) = s <<< sh + kw + (7 : Nat).toUInt64 from rfl]
    rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide),
      e 5 (by decide), e 6 (by decide), e 7 (by decide)]
    simp
  · next h =>
    have p := fun j => big_index_past a (k := k) hsh hlg h j
    symm
    apply set_of_size_le
    have := p 0; omega

/-- **The compiled read** of word `k` of record `s`: one bounds test on the record
index, then the eight bytes at the word's offset, read in place; the out-of-line
read only for a record past the array (`getRecW_eq`).  `sh` is `lg + 3` and `kw`
is `8 k`, as constants the caller writes. -/
@[inline] def getRecW (a : WordArray) (lg : Nat) (sh kw : UInt64) (k : Nat)
    (hsh : sh.toNat = lg + 3) (hlg : lg ≤ 8) (hkw : kw.toNat = 8 * k) (hk : k < 2 ^ lg)
    (s : UInt64) : UInt64 :=
  let b := a.bytes
  if h : s < b.usize.toUInt64 >>> sh then
    let o := (s <<< sh + kw).toUSize
    ofBytes
      (b.uget (o + (0 : Nat).toUSize) (rec_offset_lt b hsh hlg hkw hk h 0 (by decide)))
      (b.uget (o + (1 : Nat).toUSize) (rec_offset_lt b hsh hlg hkw hk h 1 (by decide)))
      (b.uget (o + (2 : Nat).toUSize) (rec_offset_lt b hsh hlg hkw hk h 2 (by decide)))
      (b.uget (o + (3 : Nat).toUSize) (rec_offset_lt b hsh hlg hkw hk h 3 (by decide)))
      (b.uget (o + (4 : Nat).toUSize) (rec_offset_lt b hsh hlg hkw hk h 4 (by decide)))
      (b.uget (o + (5 : Nat).toUSize) (rec_offset_lt b hsh hlg hkw hk h 5 (by decide)))
      (b.uget (o + (6 : Nat).toUSize) (rec_offset_lt b hsh hlg hkw hk h 6 (by decide)))
      (b.uget (o + (7 : Nat).toUSize) (rec_offset_lt b hsh hlg hkw hk h 7 (by decide)))
  else getRecCold a sh kw s

theorem getRecW_eq (a : WordArray) (lg : Nat) (sh kw : UInt64) (k : Nat)
    (hsh : sh.toNat = lg + 3) (hlg : lg ≤ 8) (hkw : kw.toNat = 8 * k) (hk : k < 2 ^ lg)
    (s : UInt64) : a.getRecW lg sh kw k hsh hlg hkw hk s = a.getRec lg s k := by
  unfold getRecW
  dsimp only
  split
  · next h =>
    simp only [uget_eq_get!]
    rw [(rec_offset a.bytes hsh hlg hkw hk h 0 (by decide)).1]
    rw [(rec_offset a.bytes hsh hlg hkw hk h 1 (by decide)).1]
    rw [(rec_offset a.bytes hsh hlg hkw hk h 2 (by decide)).1]
    rw [(rec_offset a.bytes hsh hlg hkw hk h 3 (by decide)).1]
    rw [(rec_offset a.bytes hsh hlg hkw hk h 4 (by decide)).1]
    rw [(rec_offset a.bytes hsh hlg hkw hk h 5 (by decide)).1]
    rw [(rec_offset a.bytes hsh hlg hkw hk h 6 (by decide)).1]
    rw [(rec_offset a.bytes hsh hlg hkw hk h 7 (by decide)).1]
    rfl
  · exact getRecCold_eq a hsh hlg hkw hk s

/-- **The compiled write** of word `k` of record `s`, in place, at the bytes
`getRecW` reads (`setRecW_eq`). -/
@[inline] def setRecW (a : WordArray) (lg : Nat) (sh kw : UInt64) (k : Nat)
    (hsh : sh.toNat = lg + 3) (hlg : lg ≤ 8) (hkw : kw.toNat = 8 * k) (hk : k < 2 ^ lg)
    (s : UInt64) (v : UInt64) : WordArray :=
  let b := a.bytes
  if h : s < b.usize.toUInt64 >>> sh then
    let o := (s <<< sh + kw).toUSize
    let b0 := b.uset (o + (0 : Nat).toUSize) v.toUInt8 (rec_offset_lt b hsh hlg hkw hk h 0 (by decide))
    let b1 := b0.uset (o + (1 : Nat).toUSize) (v >>> 8).toUInt8 (by simp only [b0, size_uset]; exact (rec_offset_lt b hsh hlg hkw hk h 1 (by decide)))
    let b2 := b1.uset (o + (2 : Nat).toUSize) (v >>> 16).toUInt8 (by simp only [b0, b1, size_uset]; exact (rec_offset_lt b hsh hlg hkw hk h 2 (by decide)))
    let b3 := b2.uset (o + (3 : Nat).toUSize) (v >>> 24).toUInt8 (by simp only [b0, b1, b2, size_uset]; exact (rec_offset_lt b hsh hlg hkw hk h 3 (by decide)))
    let b4 := b3.uset (o + (4 : Nat).toUSize) (v >>> 32).toUInt8 (by simp only [b0, b1, b2, b3, size_uset]; exact (rec_offset_lt b hsh hlg hkw hk h 4 (by decide)))
    let b5 := b4.uset (o + (5 : Nat).toUSize) (v >>> 40).toUInt8 (by simp only [b0, b1, b2, b3, b4, size_uset]; exact (rec_offset_lt b hsh hlg hkw hk h 5 (by decide)))
    let b6 := b5.uset (o + (6 : Nat).toUSize) (v >>> 48).toUInt8 (by simp only [b0, b1, b2, b3, b4, b5, size_uset]; exact (rec_offset_lt b hsh hlg hkw hk h 6 (by decide)))
    let b7 := b6.uset (o + (7 : Nat).toUSize) (v >>> 56).toUInt8 (by simp only [b0, b1, b2, b3, b4, b5, b6, size_uset]; exact (rec_offset_lt b hsh hlg hkw hk h 7 (by decide)))
    ⟨b7, by simp only [b7, b6, b5, b4, b3, b2, b1, b0, b, size_uset]; exact a.size_lt⟩
  else setRecCold a sh kw s v

theorem setRecW_eq (a : WordArray) (lg : Nat) (sh kw : UInt64) (k : Nat)
    (hsh : sh.toNat = lg + 3) (hlg : lg ≤ 8) (hkw : kw.toNat = 8 * k) (hk : k < 2 ^ lg)
    (s : UInt64) (v : UInt64) : a.setRecW lg sh kw k hsh hlg hkw hk s v = a.setRec lg s k v := by
  unfold setRecW
  dsimp only
  split
  · next h =>
    simp only [setRec, set, WordArray.mk.injEq]
    rw [uset_eq_set!, uset_eq_set!, uset_eq_set!, uset_eq_set!, uset_eq_set!, uset_eq_set!,
      uset_eq_set!, uset_eq_set!]
    rw [(rec_offset a.bytes hsh hlg hkw hk h 0 (by decide)).1]
    rw [(rec_offset a.bytes hsh hlg hkw hk h 1 (by decide)).1]
    rw [(rec_offset a.bytes hsh hlg hkw hk h 2 (by decide)).1]
    rw [(rec_offset a.bytes hsh hlg hkw hk h 3 (by decide)).1]
    rw [(rec_offset a.bytes hsh hlg hkw hk h 4 (by decide)).1]
    rw [(rec_offset a.bytes hsh hlg hkw hk h 5 (by decide)).1]
    rw [(rec_offset a.bytes hsh hlg hkw hk h 6 (by decide)).1]
    rw [(rec_offset a.bytes hsh hlg hkw hk h 7 (by decide)).1]
    rfl
  · exact setRecCold_eq a hsh hlg hkw hk s v

/-! ### Zero words -/

/-- `n` zero words (the specification; compiled as `zerosImpl`).  Their bytes
fit the address space (`h`). -/
noncomputable def zeros (n : Nat) (h : 8 * n < USize.size) : WordArray :=
  ⟨⟨Array.replicate (8 * n) 0⟩, by simpa [ByteArray.size] using h⟩

@[simp] theorem bytes_size_zeros (n : Nat) (h : 8 * n < USize.size) :
    (zeros n h).bytes.size = 8 * n := by
  simp [zeros, ByteArray.size]

@[simp] theorem size_zeros (n : Nat) (h : 8 * n < USize.size) : (zeros n h).size = n := by
  simp [size]

@[simp] theorem get_zeros (n : Nat) (h : 8 * n < USize.size) (i : Nat) : (zeros n h).get i = 0 := by
  have hz : ∀ k, (zeros n h).bytes.get! k = 0 := fun k => by
    rw [get!_eq]; simp only [zeros, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  simp only [get, hz]; exact ofBytes_zero

/-- Push `n` zero bytes onto `b`, by structural recursion: the form proofs and
`decide` read, and the fill of the constant block every other fill copies
(`pushZeros`). -/
def pushZerosN : ByteArray → Nat → ByteArray
  | b, 0 => b
  | b, n + 1 => pushZerosN (b.push 0) n

theorem pushZerosN_eq (b : ByteArray) (n : Nat) :
    pushZerosN b n = ⟨b.data ++ Array.replicate n 0⟩ := by
  induction n generalizing b with
  | zero => cases b; simp [pushZerosN]
  | succ n ih =>
    rw [pushZerosN, ih]
    cases b with
    | mk d =>
      simp only [ByteArray.push, Array.push_eq_append, Array.append_assoc, Array.replicate_succ']

/-- **The zero block**: 4096 zero bytes, one constant built at boot.  Every fill
copies from it. -/
def zeroBlock : ByteArray := pushZerosN (ByteArray.emptyWithCapacity 4096) 4096

theorem zeroBlock_eq : zeroBlock = ⟨Array.replicate 4096 0⟩ := by
  have h : ∀ n, pushZerosN (ByteArray.emptyWithCapacity n) n = ⟨Array.replicate n 0⟩ := fun n => by
    rw [pushZerosN_eq]; simp only [ByteArray.emptyWithCapacity]; simp; rfl
  exact h 4096

/-- **`src` written over `dst` from `off`, inside `dst`**: the whole of `src`,
and the bound `off + src.size ≤ dst.size` is an argument, so the copy never
lengthens `dst`.  The runtime then writes into `dst` itself when it is not
shared and copies it, at its own size, when it is; it never grows it.  The
no-allocation census reads this shape off the compiled code
(`NoAllocationAnalysis.isBoundedOverwrite`) and counts the copy as
copy-if-shared; any other `copySlice` is growth. -/
@[noinline] def overwriteWithin (src dst : ByteArray) (off : Nat)
    (_hfit : off + src.size ≤ dst.size) : ByteArray :=
  src.copySlice 0 dst off src.size

/-- The overwrite keeps `dst`'s size. -/
theorem overwriteWithin_size (src dst : ByteArray) (off : Nat) (h : off + src.size ≤ dst.size) :
    (overwriteWithin src dst off h).size = dst.size := by
  have hs : src.size = src.data.size := rfl
  have hd : dst.size = dst.data.size := rfl
  simp only [overwriteWithin, ByteArray.copySlice, ByteArray.size, Array.size_append,
    Array.size_extract]
  rw [hs, hd] at h
  omega

/-- Copying `m` of `n` zero bytes after `b` appends `m` zeros. -/
theorem copySlice_zeros (b : ByteArray) {m n : Nat} (h : m ≤ n) (exact : Bool) :
    (ByteArray.mk (Array.replicate n 0)).copySlice 0 b b.size m exact =
      ⟨b.data ++ Array.replicate m 0⟩ := by
  have hz : (Array.replicate n (0 : UInt8)).extract 0 m = Array.replicate m 0 := by
    rw [Array.extract_replicate]; congr 1; omega
  have hs : b.size = b.data.size := rfl
  simp only [ByteArray.copySlice, hs, Nat.zero_add, hz, Array.extract_size]
  rw [Array.extract_empty_of_size_le_start (by omega), Array.append_empty]

/-- Appending `m` zeros and then `n` is appending `m + n`. -/
theorem append_zeros_append_zeros (d : Array UInt8) {m n k : Nat} (h : m + n = k) :
    d ++ Array.replicate m 0 ++ Array.replicate n 0 = d ++ Array.replicate k 0 := by
  subst h; rw [Array.append_assoc, Array.replicate_append_replicate]

/-- Push `k` zero bytes onto `b`: the fill of a new object's words, into a byte
array made at its full size (seL4 clears an object's memory on retype).  Each
step is one copy of up to 4096 bytes of `zeroBlock`, so a fill of `k` bytes makes
`k / 4096 + 1` copies and, its array being unshared with room for every byte,
allocates nothing.  An array without the room doubles its own, as a push does. -/
def pushZeros (b : ByteArray) (k : UInt64) : ByteArray :=
  let m := if k < 4096 then k.toUInt16.toNat else 4096
  let b' := zeroBlock.copySlice 0 b b.size m (exact := false)
  if h : k < 4096 then b' else pushZeros b' (k - 4096)
  termination_by k.toNat
  decreasing_by
    have hk : 4096 ≤ k.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.mpr h; simp at this; omega
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simpa using hk)]
    simp; omega

theorem pushZeros_eq (b : ByteArray) (k : UInt64) :
    pushZeros b k = ⟨b.data ++ Array.replicate k.toNat 0⟩ := by
  induction hn : k.toNat using Nat.strongRecOn generalizing b k with
  | _ n ih =>
    subst hn
    rw [pushZeros]
    by_cases h : k < 4096
    · have hk : k.toNat < 4096 := by simpa using UInt64.lt_iff_toNat_lt.mp h
      have hm : k.toUInt16.toNat = k.toNat := by
        rw [UInt64.toNat_toUInt16]; exact Nat.mod_eq_of_lt (by omega)
      simp only [h, ↓reduceIte, ↓reduceDIte, hm]
      rw [zeroBlock_eq]; exact copySlice_zeros b (by omega) _
    · have hk : 4096 ≤ k.toNat := by
        have := mt UInt64.lt_iff_toNat_lt.mpr h; simp at this; omega
      have hs : (k - 4096).toNat = k.toNat - 4096 := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simpa using hk)]; simp
      simp only [h, ↓reduceIte, ↓reduceDIte]
      rw [zeroBlock_eq, copySlice_zeros b (Nat.le_refl _) _, ih _ (by omega) _ _ rfl, hs]
      exact congrArg ByteArray.mk (append_zeros_append_zeros _ (by omega))

/-- `zeros` as compiled: the block fill (`pushZeros`) into a byte array made at
its full size, so no boxed byte array is made and turned into a packed one.  A
size no word counts, which no memory holds, is filled by pushes. -/
theorem pushZeros_size_toUInt64 (n : Nat) (h : n < USize.size) :
    (pushZeros (ByteArray.emptyWithCapacity n) n.toUInt64).size = n := by
  have := USize.size_le
  rw [pushZeros_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp [ByteArray.emptyWithCapacity, ByteArray.size]; rfl

def zerosImpl (n : Nat) (h : 8 * n < USize.size) : WordArray :=
  ⟨pushZeros (ByteArray.emptyWithCapacity (8 * n)) (8 * n).toUInt64, by
    rw [pushZeros_size_toUInt64 _ h]; exact h⟩

@[csimp] theorem zeros_eq_impl : @zeros = @zerosImpl := by
  funext n h
  have := USize.size_le
  simp only [zerosImpl, zeros, WordArray.mk.injEq]
  rw [pushZeros_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp [ByteArray.emptyWithCapacity]
  rfl

/-- **The zero words**: `count` zero bytes pushed onto a byte array made with
capacity `cap` (the caller passes the size twice, as a number and as a word:
`zerosW_eq`).  Compiled as `zerosWImpl`, the fill by blocks. -/
noncomputable def zerosW (cap : Nat) (count : UInt64) (h : count.toNat < USize.size) : WordArray :=
  ⟨pushZerosN (ByteArray.emptyWithCapacity cap) count.toNat, by
    rw [pushZerosN_eq]; simp only [ByteArray.emptyWithCapacity, ByteArray.size, Array.size_append,
      Array.size_replicate]; exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by simp; rfl)) h⟩

/-- The compiled zero words: the fill counts down a word, so it makes no
number.  The array's capacity is only a hint (`ByteArray.emptyWithCapacity` is
the empty array whatever it is asked), so it is read off the count's own word
rather than the caller's number, which is then never made: a count below
`2 ^ 32` as its 32-bit word, which converts without a number. -/
@[inline] def zerosWImpl (_cap : Nat) (count : UInt64) (h : count.toNat < USize.size) : WordArray :=
  ⟨pushZeros (ByteArray.emptyWithCapacity
      (if count < 4294967296 then count.toUInt32.toNat else 0)) count, by
    rw [pushZeros_eq]; simp only [ByteArray.emptyWithCapacity, ByteArray.size, Array.size_append,
      Array.size_replicate]; exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by simp; rfl)) h⟩

@[csimp] theorem zerosW_eq_impl : @zerosW = @zerosWImpl := by
  funext cap count h
  simp only [zerosW, zerosWImpl, pushZeros_eq, pushZerosN_eq, ByteArray.emptyWithCapacity]

theorem zerosW_eq {n : Nat} (cap : Nat) {count : UInt64} (hc : count.toNat < USize.size)
    (h : count.toNat = 8 * n) : zerosW cap count hc = zeros n (h ▸ hc) := by
  simp only [zerosW, pushZerosN_eq, zeros, ByteArray.emptyWithCapacity, WordArray.mk.injEq]
  simp [h]; rfl

/-- **Every word is 0** (the boot check that a fresh object holds no link). -/
noncomputable def allZero (a : WordArray) : Bool := a.bytes.data.toList.all (· == 0)

set_option compiler.extract_closed false in
/-- The compiled zero test walks the byte array in place (`allZero_eq_impl`);
`allZero` reads the bytes as a list, which the kernel can evaluate. -/
@[inline] def allZeroImpl (a : WordArray) : Bool := a.bytes.data.all (· == 0)

@[csimp] theorem allZero_eq_impl : @allZero = @allZeroImpl := by
  funext a; simp only [allZero, allZeroImpl, Array.all_toList]

theorem get_of_allZero {a : WordArray} (h : a.allZero = true) (i : Nat) : a.get i = 0 := by
  have hz : ∀ k, a.bytes.get! k = 0 := fun k => by
    rw [get!_eq, Array.getD_eq_getD_getElem?]
    cases hk : a.bytes.data[k]? with
    | none => rfl
    | some v =>
      have hm : v ∈ a.bytes.data := Array.mem_of_getElem? hk
      rw [allZero_eq_impl] at h
      unfold allZeroImpl at h
      rw [Array.all_eq_true_iff_forall_mem] at h
      simpa using h v hm
  simp only [get, hz]; exact ofBytes_zero

@[simp] theorem allZero_zeros (n : Nat) (h : 8 * n < USize.size) : (zeros n h).allZero = true := by
  rw [allZero_eq_impl]; unfold allZeroImpl zeros
  rw [Array.all_eq_true_iff_forall_mem]
  intro x hx
  simp [Array.mem_replicate] at hx
  simp [hx.2]

noncomputable instance : Inhabited WordArray := ⟨⟨ByteArray.empty, by
  simp only [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity]
  exact USize.size_pos⟩⟩

/-- 320 bytes fit the address space. -/
theorem fits_320 : (320 : UInt64).toNat < USize.size := fits_of_lt (by decide)

/-- A thread's default link words read zero. -/
@[simp] theorem allZero_zerosW_spaceLinks : (zerosW 320 320 fits_320).allZero = true := by
  rw [zerosW_eq 320 (n := 40) fits_320 (by decide)]; exact allZero_zeros _ _

/-- The size of a thread's default link words (five slots of eight words). -/
theorem zerosW_spaceLinks_size : (zerosW 320 320 fits_320).bytes.size = 320 := by
  rw [zerosW_eq (n := 40) _ fits_320 (by decide), bytes_size_zeros]

/-- The words, in bytes the caller owns: a write of byte 0 over itself, which
copies the bytes when they are shared (a carve's default words are one static
value) and writes nothing otherwise (`unshare_eq`). -/
@[inline] def unshare (a : WordArray) : WordArray :=
  ⟨a.bytes.set! 0 (a.bytes.get! 0), by rw [size_set!]; exact a.size_lt⟩

@[simp] theorem unshare_eq (a : WordArray) : a.unshare = a := by
  cases a with
  | mk b =>
    cases b with
    | mk d =>
      simp only [unshare, WordArray.mk.injEq, ByteArray.set!, ByteArray.get!,
        Array.set!_eq_setIfInBounds, ByteArray.mk.injEq]
      by_cases h : 0 < d.size
      · simp [getElem!_def, Array.getElem?_eq_getElem h]
        apply Array.ext (by simp)
        intro i h1 h2
        rw [Array.getElem_setIfInBounds h2]
        split <;> simp_all
      · simp [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt h)]

/-- Equal words have equal bytes. -/
theorem ofBytes_inj {b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 : UInt8}
    (h : ofBytes b0 b1 b2 b3 b4 b5 b6 b7 = ofBytes c0 c1 c2 c3 c4 c5 c6 c7) :
    b0 = c0 ∧ b1 = c1 ∧ b2 = c2 ∧ b3 = c3 ∧ b4 = c4 ∧ b5 = c5 ∧ b6 = c6 ∧ b7 = c7 := by
  have e := congrArg UInt64.toNat h
  rw [ofBytes_toNat, ofBytes_toNat] at e
  have l0 := b0.toNat_lt; have l1 := b1.toNat_lt; have l2 := b2.toNat_lt; have l3 := b3.toNat_lt
  have l4 := b4.toNat_lt; have l5 := b5.toNat_lt; have l6 := b6.toNat_lt; have l7 := b7.toNat_lt
  have m0 := c0.toNat_lt; have m1 := c1.toNat_lt; have m2 := c2.toNat_lt; have m3 := c3.toNat_lt
  have m4 := c4.toNat_lt; have m5 := c5.toNat_lt; have m6 := c6.toNat_lt; have m7 := c7.toNat_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> omega

/-- The bytes of a word read equal in two arrays are equal. -/
theorem get!_eq_of_get_eq {a b : WordArray} {i : Nat} (h : a.get i = b.get i) {k : Nat}
    (hk : k < 8) : a.bytes.get! (8 * i + k) = b.bytes.get! (8 * i + k) := by
  unfold get at h
  have := ofBytes_inj h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := this
  match k, hk with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7

/-- **Two word arrays of `8 n` bytes that read the same `n` words are equal.** -/
theorem ext_words {a b : WordArray} {n : Nat} (ha : a.bytes.size = 8 * n)
    (hb : b.bytes.size = 8 * n) (h : ∀ i, i < n → a.get i = b.get i) : a = b := by
  cases a with | mk a => cases b with | mk b =>
  cases a with | mk da => cases b with | mk db =>
  simp only [ByteArray.size] at ha hb
  congr 1; congr 1
  apply Array.ext (by rw [ha, hb])
  intro j h1 h2
  have hq : j / 8 < n := by omega
  have e := get!_eq_of_get_eq (h (j / 8) hq) (k := j % 8) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at e
  simpa [ByteArray.get!, getElem!_def, h1, h2] using e

end WordArray

/-- **`n` words held unboxed**: a byte array of exactly `8 n` bytes, read and
written in place at a `Fin n` index.  Unlike `Vector UInt64 n`, whose elements
are boxed objects (a write boxes the word), a write here stores eight bytes. -/
structure WordVec (n : Nat) where
  arr : WordArray
  size_eq : arr.bytes.size = 8 * n

namespace WordVec

variable {n : Nat}

/-- Every index, and the size in bytes, is a word: the bytes fit the address
space (`WordArray.size_lt`). -/
theorem bound (v : WordVec n) : 8 * n < 2 ^ 64 := by
  have := v.arr.size_lt; have := USize.size_le; rw [v.size_eq] at *; omega

/-- A vector of at most `2 ^ 28` words fits every machine's address space. -/
theorem fits_of_le {n : Nat} (h : n ≤ 2 ^ 28) : 8 * n < USize.size :=
  WordArray.fits_of_lt (by omega)

/-- Word `i` of the array, out of line.  It takes no length, so a caller holds
no length value that nothing reads. -/
@[noinline] def readAt (a : WordArray) (i : Nat) : UInt64 :=
  a.getRecW 0 3 0 0 (by decide) (by decide) (by decide) (by decide) i.toUInt64

/-- Word `i` of the array written in place, out of line (see `readAt`). -/
@[noinline] def writeAt (a : WordArray) (i : Nat) (x : UInt64) : WordArray :=
  a.setRecW 0 3 0 0 (by decide) (by decide) (by decide) (by decide) i.toUInt64 x

/-- Word `i`, read in place. -/
@[inline, irreducible] def get (v : WordVec n) (i : Fin n) : UInt64 := readAt v.arr i.val

theorem toUInt64_toNat_of_lt {i : Nat} (h : i < 2 ^ 64) : i.toUInt64.toNat = i := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem get_eq (v : WordVec n) (i : Fin n) : v.get i = v.arr.get i.val := by
  unfold get readAt; rw [WordArray.getRecW_eq]; unfold WordArray.getRec
  have := i.isLt; have := v.bound
  rw [toUInt64_toNat_of_lt (by omega)]; simp

/-- Write word `i` in place. -/
@[inline, irreducible] def set (v : WordVec n) (i : Nat) (x : UInt64) (_h : i < n) : WordVec n :=
  ⟨writeAt v.arr i x, by
    unfold writeAt; rw [WordArray.setRecW_eq]; unfold WordArray.setRec; rw [WordArray.bytes_size_set]
    exact v.size_eq⟩

theorem set_arr (v : WordVec n) (i : Nat) (x : UInt64) (h : i < n) :
    (v.set i x h).arr = v.arr.set i x := by
  unfold set writeAt; dsimp only; rw [WordArray.setRecW_eq]; unfold WordArray.setRec
  have := v.bound
  rw [toUInt64_toNat_of_lt (by omega)]; simp

@[simp] theorem get_set_eq (v : WordVec n) (i : Fin n) (x : UInt64) :
    (v.set i.val x i.isLt).get i = x := by
  rw [get_eq, set_arr]
  exact WordArray.get_set_self _ (by unfold WordArray.size; rw [v.size_eq]; omega) _

theorem get_set_ne (v : WordVec n) (i j : Fin n) (x : UInt64) (h : i ≠ j) :
    (v.set i.val x i.isLt).get j = v.get j := by
  rw [get_eq, get_eq, set_arr]
  exact WordArray.get_set_ne _ (Fin.val_ne_of_ne h) _

theorem ext {v w : WordVec n} (h : ∀ i : Fin n, v.get i = w.get i) : v = w := by
  cases v with | mk a ha => cases w with | mk b hb =>
  have : a = b := WordArray.ext_words ha hb (fun i hi => by
    have := h ⟨i, hi⟩; rwa [get_eq, get_eq] at this)
  subst this; rfl

/-- Writing a word back unchanged is the identity. -/
@[simp] theorem set_get_self (v : WordVec n) (i : Fin n) : v.set i.val (v.get i) i.isLt = v :=
  ext fun j => by
    by_cases h : i = j
    · subst h; exact get_set_eq _ _ _
    · exact get_set_ne _ _ _ _ h

/-- The words, each read through `f`, as a vector (a proof view). -/
noncomputable def map {α : Type} (f : UInt64 → α) (v : WordVec n) : Vector α n := Vector.ofFn fun i => f (v.get i)

@[simp] theorem get_map {α : Type} (f : UInt64 → α) (v : WordVec n) (i : Fin n) :
    (v.map f).get i = f (v.get i) := by
  unfold map
  exact Vector.getElem_ofFn i.isLt

theorem byteCount_toNat {n : Nat} (h : 8 * n < USize.size) :
    ((8 : UInt64) * n.toUInt64).toNat = 8 * n := by
  have := USize.size_le
  rw [UInt64.toNat_mul, toUInt64_toNat_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by show 8 * n < 2 ^ 64; omega)

/-- `n` zero words, filled as the carve fills a new object's words
(`WordArray.zerosW`), so no boxed byte array is made on the way. -/
def zero (n : Nat) (h : 8 * n < USize.size) : WordVec n :=
  ⟨WordArray.zerosW (8 * n) (8 * n.toUInt64) ((byteCount_toNat h).symm ▸ h), by
    rw [WordArray.zerosW_eq _ ((byteCount_toNat h).symm ▸ h) (byteCount_toNat h)]
    exact WordArray.bytes_size_zeros n h⟩

theorem zero_arr (n : Nat) (h : 8 * n < USize.size) : (zero n h).arr = WordArray.zeros n h :=
  WordArray.zerosW_eq _ ((byteCount_toNat h).symm ▸ h) (byteCount_toNat h)

@[simp] theorem get_zero (m : Nat) (h : 8 * m < USize.size) (i : Fin m) : (zero m h).get i = 0 := by
  rw [get_eq, zero_arr]; exact WordArray.get_zeros _ _ _

/-- A fresh copy that shares nothing (`WordArray.unshare`). -/
@[inline] def unshare (v : WordVec n) : WordVec n :=
  ⟨v.arr.unshare, by rw [WordArray.unshare_eq]; exact v.size_eq⟩

@[simp] theorem unshare_eq (v : WordVec n) : v.unshare = v := by
  cases v; simp [unshare, WordArray.unshare_eq]

/-- Word `i` of the array at a word index, out of line (see `readAt`): a caller
that computes the index in words does no `Nat` arithmetic. -/
@[noinline] def readAtWord (a : WordArray) (i : UInt64) : UInt64 :=
  a.getRecW 0 3 0 0 (by decide) (by decide) (by decide) (by decide) i

/-- Word `i` of the array written in place at a word index (see `readAtWord`). -/
@[noinline] def writeAtWord (a : WordArray) (i : UInt64) (x : UInt64) : WordArray :=
  a.setRecW 0 3 0 0 (by decide) (by decide) (by decide) (by decide) i x

/-- Word `i`, read in place at a word index. -/
@[inline] def getW (v : WordVec n) (i : UInt64) (_h : i.toNat < n) : UInt64 :=
  readAtWord v.arr i

theorem toNat_toUInt64_self (i : UInt64) : i.toNat.toUInt64 = i :=
  UInt64.toNat_inj.mp (toUInt64_toNat_of_lt i.toNat_lt)

theorem getW_eq (v : WordVec n) (i : UInt64) (h : i.toNat < n) :
    v.getW i h = v.get ⟨i.toNat, h⟩ := by
  unfold getW get readAt readAtWord
  rw [show (⟨i.toNat, h⟩ : Fin n).val.toUInt64 = i from toNat_toUInt64_self i]

/-- Write word `i` in place at a word index. -/
@[inline] def setW (v : WordVec n) (i : UInt64) (x : UInt64) (h : i.toNat < n) : WordVec n :=
  ⟨writeAtWord v.arr i x, by
    have e : writeAtWord v.arr i x = writeAt v.arr i.toNat x := by
      unfold writeAt writeAtWord; rw [toNat_toUInt64_self]
    rw [e]; have hs := (v.set i.toNat x h).size_eq; unfold set at hs; exact hs⟩

theorem setW_eq (v : WordVec n) (i : UInt64) (x : UInt64) (h : i.toNat < n) :
    v.setW i x h = v.set i.toNat x h := by
  unfold setW set writeAt writeAtWord
  simp only [toNat_toUInt64_self]

set_option compiler.extract_closed false in
instance : GetElem (WordVec n) Nat UInt64 (fun _ i => i < n) where
  getElem v i h := v.get ⟨i, h⟩

@[simp] theorem getElem_eq_get (v : WordVec n) (i : Nat) (h : i < n) : v[i] = v.get ⟨i, h⟩ := rfl

/-- Write word `i` when it lies in the vector, else leave every word
(`Array.setIfInBounds`). -/
@[inline] def setD (v : WordVec n) (i : Nat) (x : UInt64) : WordVec n :=
  if h : i < n then v.set i x h else v

theorem get_setD (v : WordVec n) (i : Nat) (x : UInt64) (j : Fin n) :
    (v.setD i x).get j = if i = j.val then x else v.get j := by
  unfold setD
  split
  · rename_i h
    by_cases hij : i = j.val
    · subst hij; rw [ite_eq_left rfl]; exact get_set_eq v j x
    · rw [ite_eq_right hij]; exact get_set_ne v ⟨i, h⟩ j x (fun e => hij (congrArg Fin.val e))
  · rename_i h; rw [ite_eq_right (fun e => h (by rw [e]; exact j.isLt))]

/-- The words `f` names, written one by one over zeros (boot and test tables).
Inline, so each table's fill is its own loop and applies no closure. The
indices come from `finRangeR`: an inlined body is compiled after the call
site's `@[csimp]` pass, so `List.finRange` here would not be replaced. -/
@[inline] def ofFn (f : Fin n → UInt64) (h : 8 * n < USize.size) : WordVec n :=
  (SeLe4n.Builders.finRangeR n).foldl (fun v i => v.set i.val (f i) i.isLt) (zero n h)

private theorem get_foldl_set (f : Fin n → UInt64) (i : Fin n) :
    ∀ (l : List (Fin n)) (v : WordVec n),
      (l.foldl (fun v k => v.set k.val (f k) k.isLt) v).get i = if i ∈ l then f i else v.get i := by
  intro l
  induction l with
  | nil => intro v; simp
  | cons x xs ih =>
    intro v
    rw [List.foldl_cons, ih]
    by_cases hx : i ∈ xs
    · rw [ite_eq_left hx, ite_eq_left (List.mem_cons_of_mem _ hx)]
    · rw [ite_eq_right hx]
      by_cases hix : x = i
      · subst hix; rw [ite_eq_left List.mem_cons_self]; exact get_set_eq v x (f x)
      · have hn : i ∉ x :: xs := fun hm => by
          rcases List.mem_cons.mp hm with e | e
          · exact hix e.symm
          · exact hx e
        rw [ite_eq_right hn]; exact get_set_ne v x i (f x) hix

@[simp] theorem get_ofFn (f : Fin n → UInt64) (h : 8 * n < USize.size) (i : Fin n) :
    (ofFn f h).get i = f i := by
  unfold ofFn
  rw [get_foldl_set, ite_eq_left (by rw [← SeLe4n.Builders.finRange_eq_finRangeR]; exact List.mem_finRange i)]

instance : DecidableEq (WordVec n) := fun a b =>
  if h : a.arr = b.arr then isTrue (by cases a; cases b; simp only at h; subst h; rfl)
  else isFalse (fun e => h (e ▸ rfl))

end WordVec

/-- **`n` 32-bit words held unboxed**: a `WordVec` whose every word fits 32
bits, read as a `UInt32` and written from one.  A per-core thread link is a
32-bit object id, so the vector's type says so: a read cannot see a word past
`2 ^ 32`, and a reader needs no refusal. -/
structure WordVec32 (n : Nat) where
  words : WordVec n
  fits : ∀ i : Fin n, words.get i < 0x100000000

namespace WordVec32

variable {n : Nat}

/-- Word `i`, read in place. -/
@[inline] def get (v : WordVec32 n) (i : Fin n) : UInt32 := (v.words.get i).toUInt32

theorem get_toUInt64 (v : WordVec32 n) (i : Fin n) : (v.get i).toUInt64 = v.words.get i := by
  have := v.fits i
  unfold get
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
  exact Nat.mod_eq_of_lt (by rw [UInt64.lt_iff_toNat_lt] at this; simpa using this)

/-- Write word `i` in place. -/
@[inline] def set (v : WordVec32 n) (i : Nat) (x : UInt32) (h : i < n) : WordVec32 n :=
  ⟨v.words.set i x.toUInt64 h, fun j => by
    by_cases e : (⟨i, h⟩ : Fin n) = j
    · subst e
      rw [show v.words.set i x.toUInt64 h = v.words.set (⟨i, h⟩ : Fin n).val x.toUInt64
          (⟨i, h⟩ : Fin n).isLt from rfl, WordVec.get_set_eq, UInt64.lt_iff_toNat_lt,
        UInt32.toNat_toUInt64]
      exact x.toNat_lt
    · rw [WordVec.get_set_ne v.words ⟨i, h⟩ j _ e]; exact v.fits j⟩

@[simp] theorem get_set_eq (v : WordVec32 n) (i : Fin n) (x : UInt32) :
    (v.set i.val x i.isLt).get i = x := by
  unfold get set; dsimp only; rw [WordVec.get_set_eq]; simp

theorem get_set_ne (v : WordVec32 n) (i j : Fin n) (x : UInt32) (h : i ≠ j) :
    (v.set i.val x i.isLt).get j = v.get j := by
  unfold get set; dsimp only; rw [WordVec.get_set_ne _ _ _ _ h]

theorem ext {v w : WordVec32 n} (h : ∀ i : Fin n, v.get i = w.get i) : v = w := by
  cases v with | mk a ha => cases w with | mk b hb =>
  have : a = b := WordVec.ext fun i => by
    have e := congrArg UInt32.toUInt64 (h i)
    rwa [get_toUInt64, get_toUInt64] at e
  subst this; rfl

/-- Writing a word back unchanged is the identity. -/
@[simp] theorem set_get_self (v : WordVec32 n) (i : Fin n) : v.set i.val (v.get i) i.isLt = v :=
  ext fun j => by
    by_cases h : i = j
    · subst h; exact get_set_eq _ _ _
    · exact get_set_ne _ _ _ _ h

/-- The words, each read through `f`, as a vector (a proof view). -/
noncomputable def map {α : Type} (f : UInt32 → α) (v : WordVec32 n) : Vector α n :=
  Vector.ofFn fun i => f (v.get i)

@[simp] theorem get_map {α : Type} (f : UInt32 → α) (v : WordVec32 n) (i : Fin n) :
    (v.map f).get i = f (v.get i) := by
  unfold map
  exact Vector.getElem_ofFn i.isLt

/-- `n` zero words. -/
def zero (n : Nat) (h : 8 * n < USize.size) : WordVec32 n :=
  ⟨WordVec.zero n h, fun i => by rw [WordVec.get_zero]; decide⟩

@[simp] theorem get_zero (m : Nat) (h : 8 * m < USize.size) (i : Fin m) : (zero m h).get i = 0 := by
  unfold get zero; dsimp only; rw [WordVec.get_zero]; rfl

/-- A fresh copy that shares nothing (`WordVec.unshare`). -/
@[inline] def unshare (v : WordVec32 n) : WordVec32 n :=
  ⟨v.words.unshare, by rw [WordVec.unshare_eq]; exact v.fits⟩

@[simp] theorem unshare_eq (v : WordVec32 n) : v.unshare = v := by
  cases v; simp [unshare]

instance : DecidableEq (WordVec32 n) := fun a b =>
  if h : a.words = b.words then isTrue (by cases a; cases b; simp only at h; subst h; rfl)
  else isFalse (fun e => h (e ▸ rfl))

end WordVec32

end SeLe4n
