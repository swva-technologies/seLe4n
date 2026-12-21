-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Prelude
import SeLe4n.Kernel.Architecture.LittleEndianWords

/-!
# A translation table's entries

WS-SX SX53.3 part 3.1 (D101): each translation table, and an address space's
top level, holds its own 512 entries, as a seL4 page table holds its PTEs.  The
entries are one unboxed byte array, 16 bytes an entry: the descriptor word the
walker reads, then a second word, the mapping epoch at a page's entry or the
object of the table at a table's entry, so the walk needs no map from physical
addresses to objects.  One array rather than two: an array past the heap's
largest small class is served as a run of whole pages, so the two words
interleaved take three pages where two arrays would take four.

An array is built only where a table or an address space is (`TableEntries.fresh`,
which the compiler neither inlines nor hoists), so no two objects share one and
a write to one is in place.
-/

namespace SeLe4n.Model

/-- **A table's entries**: `bytes` holds 512 entries of two little-endian
words each. -/
structure TableEntries where
  bytes : ByteArray
  size_eq : bytes.size = 8192

namespace TableEntries

instance : DecidableEq TableEntries := fun a b =>
  if h : a.bytes = b.bytes then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (e ▸ rfl))

/-- `b` with `k` zero bytes pushed after it. -/
def zeroFill (b : ByteArray) : Nat → ByteArray
  | 0 => b
  | k + 1 => zeroFill (b.push 0) k

theorem zeroFill_data (b : ByteArray) (k : Nat) :
    (zeroFill b k).data = b.data ++ Array.replicate k 0 := by
  induction k generalizing b with
  | zero => simp [zeroFill]
  | succ k ih =>
    rw [zeroFill, ih, ByteArray.data_push, Array.push_eq_append, Array.append_assoc]
    congr 1
    rw [← Array.replicate_succ']

theorem zeroFill_empty_size (k : Nat) : (zeroFill (ByteArray.emptyWithCapacity k) k).size = k := by
  show (zeroFill _ k).data.size = k
  rw [zeroFill_data]; simp [ByteArray.emptyWithCapacity]; rfl

/-- **`n` zero bytes in an array built where it is called**, with room for all
of them, so no push grows it.  The size is an argument, so the empty array is
not a constant the compiler could hoist and share. -/
@[noinline, never_extract] def zeroBytes (n : Nat) : ByteArray :=
  zeroFill (ByteArray.emptyWithCapacity n) n

/-- **A table's entries, all invalid**: a fresh array of zero bytes, built
where it is called.  `never_extract` keeps each call where it is written and
two calls apart, so every table and address space gets its own array. -/
@[noinline, never_extract] def fresh (_ : Unit) : TableEntries :=
  ⟨zeroBytes 8192, zeroFill_empty_size 8192⟩

theorem fresh_bytes (u : Unit) : (fresh u).bytes = ⟨Array.replicate 8192 0⟩ := by
  cases h : (fresh u).bytes with
  | mk d =>
    have := zeroFill_data (ByteArray.emptyWithCapacity 8192) 8192
    simp only [fresh, zeroBytes] at h
    rw [h] at this; simp [ByteArray.emptyWithCapacity] at this; rw [this]; simp; rfl

theorem bytes_set_get (b : ByteArray) (i : Nat) : b.set! i (b.get! i) = b := by
  cases b with
  | mk d =>
    show ByteArray.mk (d.set! i d[i]!) = ByteArray.mk d
    congr 1
    by_cases h : i < d.size
    · simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, h]
    · simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, h]

/-- The identity: entries whose array is copied when shared. -/
noncomputable def unshare (t : TableEntries) : TableEntries := t

/-- `unshare` as compiled: one byte written back over itself, which copies the
array when it is shared and writes it in place when it is not. -/
def unshareImpl (t : TableEntries) : TableEntries :=
  ⟨t.bytes.set! 0 (t.bytes.get! 0), by rw [bytes_set_get]; exact t.size_eq⟩

@[csimp] theorem unshare_eq_impl : @unshare = @unshareImpl := by
  funext t; cases t; simp only [unshare, unshareImpl, bytes_set_get]

/-! ## Entries written and read -/

open SeLe4n.Kernel.Architecture (le64At setLe64 size_setLe64 le64At_setLe64_same
  le64At_setLe64_of_disjoint)

/-- The byte offset of entry `j`'s first word: 16 bytes an entry, the index
taken modulo the 512 entries. -/
@[inline] def entryOffset (j : Nat) : Nat := 16 * (j % 512)

theorem entryOffset_bound (j : Nat) : entryOffset j + 16 ≤ 8192 := by
  unfold entryOffset; omega

/-- **Entry `j` holds the words `d` and `e`**: its descriptor word and its
second word, read as the little-endian words the walker and the HAL read. -/
def entryIs (t : TableEntries) (j : Nat) (d e : UInt64) : Prop :=
  le64At t.bytes (entryOffset j) = d ∧ le64At t.bytes (entryOffset j + 8) = e

/-- **Entry `j` written with the words `d` and `e`**, its sixteen bytes set in
place when the array is not shared (`setLe64`). -/
@[inline] def writeEntry (t : TableEntries) (j : Nat) (d e : UInt64) : TableEntries :=
  ⟨setLe64 (setLe64 t.bytes (entryOffset j) d) (entryOffset j + 8) e,
    by rw [size_setLe64, size_setLe64]; exact t.size_eq⟩

theorem writeEntry_entryIs_self (t : TableEntries) (j : Nat) (d e : UInt64) :
    (t.writeEntry j d e).entryIs j d e := by
  have hb := entryOffset_bound j
  have hs := t.size_eq
  refine ⟨?_, ?_⟩
  · show le64At (setLe64 (setLe64 t.bytes _ d) _ e) _ = _
    rw [le64At_setLe64_of_disjoint _ _ _ _ (by omega),
      le64At_setLe64_same _ _ _ (by omega)]
  · show le64At (setLe64 (setLe64 t.bytes _ d) _ e) _ = _
    rw [le64At_setLe64_same _ _ _ (by rw [size_setLe64]; omega)]

/-- A word clear of entry `j`'s sixteen bytes reads as it did before the write. -/
theorem le64At_writeEntry_of_disjoint (t : TableEntries) (j o : Nat) (d e : UInt64)
    (h : o + 8 ≤ entryOffset j ∨ entryOffset j + 16 ≤ o) :
    le64At (t.writeEntry j d e).bytes o = le64At t.bytes o := by
  show le64At (setLe64 (setLe64 t.bytes _ d) _ e) _ = _
  rw [le64At_setLe64_of_disjoint _ _ _ _ (by omega),
    le64At_setLe64_of_disjoint _ _ _ _ (by omega)]

/-- **A write leaves every other entry as it was.** -/
theorem entryIs_writeEntry_ne (t : TableEntries) {j j' : Nat} (d e d' e' : UInt64)
    (h : j % 512 ≠ j' % 512) :
    (t.writeEntry j d e).entryIs j' d' e' ↔ t.entryIs j' d' e' := by
  have hd : entryOffset j' + 16 ≤ entryOffset j ∨ entryOffset j + 16 ≤ entryOffset j' := by
    unfold entryOffset; omega
  unfold entryIs
  rw [le64At_writeEntry_of_disjoint _ _ _ _ _ (by omega),
    le64At_writeEntry_of_disjoint _ _ _ _ _ (by omega)]

/-- **Every entry of a fresh array is invalid**: both words zero. -/
theorem fresh_entryIs (u : Unit) (j : Nat) : (fresh u).entryIs j 0 0 := by
  have hb := entryOffset_bound j
  have hr : ∀ i, i < 8192 → (fresh u).bytes.get! i = 0 := by
    intro i hi
    rw [fresh_bytes]
    simp only [ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_replicate, if_pos hi]
    rfl
  unfold entryIs le64At
  simp only [hr _ (show entryOffset j < 8192 by omega),
    hr _ (show entryOffset j + 1 < 8192 by omega), hr _ (show entryOffset j + 2 < 8192 by omega),
    hr _ (show entryOffset j + 3 < 8192 by omega), hr _ (show entryOffset j + 4 < 8192 by omega),
    hr _ (show entryOffset j + 5 < 8192 by omega), hr _ (show entryOffset j + 6 < 8192 by omega),
    hr _ (show entryOffset j + 7 < 8192 by omega), hr _ (show entryOffset j + 8 < 8192 by omega),
    hr _ (show entryOffset j + 8 + 1 < 8192 by omega),
    hr _ (show entryOffset j + 8 + 2 < 8192 by omega),
    hr _ (show entryOffset j + 8 + 3 < 8192 by omega),
    hr _ (show entryOffset j + 8 + 4 < 8192 by omega),
    hr _ (show entryOffset j + 8 + 5 < 8192 by omega),
    hr _ (show entryOffset j + 8 + 6 < 8192 by omega),
    hr _ (show entryOffset j + 8 + 7 < 8192 by omega)]
  exact ⟨rfl, rfl⟩

/-! ## Entries cleared -/

/-- `b` with its bytes below `k` set to zero, from the top down, each in place
when `b` is not shared. -/
def zeroBelow (b : ByteArray) : Nat → ByteArray
  | 0 => b
  | k + 1 => zeroBelow (b.set! k 0) k

theorem size_zeroBelow (b : ByteArray) (k : Nat) : (zeroBelow b k).size = b.size := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => rw [zeroBelow, ih, SeLe4n.Kernel.Architecture.ByteArray.size_set!]

theorem get!_zeroBelow (b : ByteArray) (k i : Nat) (hk : k ≤ b.size) :
    (zeroBelow b k).get! i = if i < k then 0 else b.get! i := by
  induction k generalizing b with
  | zero => simp [zeroBelow]
  | succ k ih =>
    rw [zeroBelow, ih _ (by rw [SeLe4n.Kernel.Architecture.ByteArray.size_set!]; omega),
      SeLe4n.Kernel.Architecture.ByteArray.get!_set!]
    by_cases h1 : i < k
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      by_cases h2 : i = k
      · subst h2; simp [show i < b.size by omega]
      · rw [if_neg (by omega), if_neg (by omega)]

/-- **Every entry cleared**: all of its bytes zeroed in place when the array is
not shared, as seL4's `clearMemory` zeroes an unmapped table's page. -/
def clearAll (t : TableEntries) : TableEntries :=
  ⟨zeroBelow t.bytes t.bytes.size, by rw [size_zeroBelow]; exact t.size_eq⟩

theorem clearAll_bytes (t : TableEntries) : t.clearAll.bytes = zeroBelow t.bytes t.bytes.size :=
  rfl

/-- **Every entry of a cleared array is invalid**: both words zero. -/
theorem clearAll_entryIs (t : TableEntries) (j : Nat) : t.clearAll.entryIs j 0 0 := by
  have hb := entryOffset_bound j
  have hr : ∀ i, i < 8192 → t.clearAll.bytes.get! i = 0 := by
    intro i hi
    rw [clearAll_bytes, get!_zeroBelow _ _ _ (Nat.le_refl _), if_pos (by rw [t.size_eq]; exact hi)]
  unfold entryIs le64At
  simp only [hr _ (show entryOffset j < 8192 by omega),
    hr _ (show entryOffset j + 1 < 8192 by omega), hr _ (show entryOffset j + 2 < 8192 by omega),
    hr _ (show entryOffset j + 3 < 8192 by omega), hr _ (show entryOffset j + 4 < 8192 by omega),
    hr _ (show entryOffset j + 5 < 8192 by omega), hr _ (show entryOffset j + 6 < 8192 by omega),
    hr _ (show entryOffset j + 7 < 8192 by omega), hr _ (show entryOffset j + 8 < 8192 by omega),
    hr _ (show entryOffset j + 8 + 1 < 8192 by omega),
    hr _ (show entryOffset j + 8 + 2 < 8192 by omega),
    hr _ (show entryOffset j + 8 + 3 < 8192 by omega),
    hr _ (show entryOffset j + 8 + 4 < 8192 by omega),
    hr _ (show entryOffset j + 8 + 5 < 8192 by omega),
    hr _ (show entryOffset j + 8 + 6 < 8192 by omega),
    hr _ (show entryOffset j + 8 + 7 < 8192 by omega)]
  exact ⟨rfl, rfl⟩

/-! ## Entry words read with machine-word offsets

The kernel reads a leaf entry's words on every map, unmap and capability
check.  `le64At` takes its offset as a `Nat`, and each of its eight byte
offsets is a `Nat` sum the compiler cannot prove small; `descriptorWord` and
`secondWord` compile instead to `wordAtU`, which computes the entry's offset
in a `USize` and reads its bytes in bounds (`descriptorWord_eq_impl`,
`secondWord_eq_impl`). -/

theorem usize_entryBase (j : Nat) : (USize.ofNat j % 512 * 16).toNat = 16 * (j % 512) := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp only [USize.toNat_mul, USize.toNat_mod, USize.toNat_ofNat', USize.toNat_ofNat, h,
      Nat.reducePow, Nat.reduceMod] <;> omega

theorem usize_add_toNat {b : USize} (k : Nat) (hb : b.toNat ≤ 8184) (hk : k < 16) :
    (b + (OfNat.ofNat k : USize)).toNat = b.toNat + k := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp only [USize.toNat_add, USize.toNat_ofNat, h, Nat.reducePow] <;> omega

theorem usize_toNat_le_of_lt {b : USize} (h : b < 8185) : b.toNat ≤ 8184 := by
  have h' := USize.lt_iff_toNat_lt.mp h
  have h8 : (8185 : USize).toNat = 8185 := by
    rcases System.Platform.numBits_eq with h | h <;> simp only [USize.toNat_ofNat, h, Nat.reducePow]
  omega

theorem uget_eq_get! (b : ByteArray) (i : USize) (h : i.toNat < b.size) :
    b.uget i h = b.get! i.toNat := by
  cases b with
  | mk d =>
  simp only [ByteArray.uget, ByteArray.get!]
  rw [getElem!_pos d i.toNat h]; rfl

/-- The little-endian word at byte `base` of the table, the offset a machine
word: the eight bytes are read in bounds (`ByteArray.uget`), so no offset is a
`Nat`.  `base` past the last word reads 0, which no entry offset is. -/
@[inline] def wordAtU (t : TableEntries) (base : USize) : UInt64 :=
  if hb' : base < 8185 then
    have hs := t.size_eq
    have hb : base.toNat ≤ 8184 := usize_toNat_le_of_lt hb'
    (t.bytes.uget base (by omega)).toUInt64 |||
    ((t.bytes.uget (base + 1) (by rw [usize_add_toNat 1 hb (by omega)]; omega)).toUInt64 <<< 8) |||
    ((t.bytes.uget (base + 2) (by rw [usize_add_toNat 2 hb (by omega)]; omega)).toUInt64 <<< 16) |||
    ((t.bytes.uget (base + 3) (by rw [usize_add_toNat 3 hb (by omega)]; omega)).toUInt64 <<< 24) |||
    ((t.bytes.uget (base + 4) (by rw [usize_add_toNat 4 hb (by omega)]; omega)).toUInt64 <<< 32) |||
    ((t.bytes.uget (base + 5) (by rw [usize_add_toNat 5 hb (by omega)]; omega)).toUInt64 <<< 40) |||
    ((t.bytes.uget (base + 6) (by rw [usize_add_toNat 6 hb (by omega)]; omega)).toUInt64 <<< 48) |||
    ((t.bytes.uget (base + 7) (by rw [usize_add_toNat 7 hb (by omega)]; omega)).toUInt64 <<< 56)
  else 0

theorem wordAtU_eq (t : TableEntries) (base : USize) (hb : base.toNat ≤ 8184) :
    t.wordAtU base = le64At t.bytes base.toNat := by
  have hb' : base < 8185 := by
    rw [USize.lt_iff_toNat_lt]
    rcases System.Platform.numBits_eq with h | h <;>
      simp only [USize.toNat_ofNat, h, Nat.reducePow] <;> omega
  unfold wordAtU le64At
  rw [dif_pos hb']
  simp only [uget_eq_get!, usize_add_toNat _ hb (by omega : (1:Nat) < 16),
    usize_add_toNat _ hb (by omega : (2:Nat) < 16), usize_add_toNat _ hb (by omega : (3:Nat) < 16),
    usize_add_toNat _ hb (by omega : (4:Nat) < 16), usize_add_toNat _ hb (by omega : (5:Nat) < 16),
    usize_add_toNat _ hb (by omega : (6:Nat) < 16), usize_add_toNat _ hb (by omega : (7:Nat) < 16)]

/-- **Entry `j`'s descriptor word**, its first little-endian word. -/
noncomputable def descriptorWord (t : TableEntries) (j : Nat) : UInt64 := le64At t.bytes (entryOffset j)

/-- **Entry `j`'s second word**, the mapping epoch of a leaf entry. -/
noncomputable def secondWord (t : TableEntries) (j : Nat) : UInt64 := le64At t.bytes (entryOffset j + 8)

/-- `descriptorWord` with the entry's offset computed in a machine word. -/
@[inline] def descriptorWordImpl (t : TableEntries) (j : Nat) : UInt64 :=
  t.wordAtU (USize.ofNat j % 512 * 16)

/-- `secondWord` with the entry's offset computed in a machine word. -/
@[inline] def secondWordImpl (t : TableEntries) (j : Nat) : UInt64 :=
  t.wordAtU (USize.ofNat j % 512 * 16 + 8)

@[csimp] theorem descriptorWord_eq_impl : @descriptorWord = @descriptorWordImpl := by
  funext t j
  have h := usize_entryBase j
  rw [descriptorWord, descriptorWordImpl, wordAtU_eq _ _ (by omega), h]; rfl

@[csimp] theorem secondWord_eq_impl : @secondWord = @secondWordImpl := by
  funext t j
  have h := usize_entryBase j
  have h8 : (USize.ofNat j % 512 * 16 + 8).toNat = 16 * (j % 512) + 8 := by
    rw [usize_add_toNat 8 (by omega) (by omega), h]
  rw [secondWord, secondWordImpl, wordAtU_eq _ _ (by omega), h8]; rfl

/-! ## Entries written with machine-word offsets

`writeEntry` takes its offset as a `Nat`, and each of its sixteen byte offsets
is a `Nat` sum; compiled, it is `writeEntryImpl`, which computes the entry's
offset in a `USize` and writes each byte in bounds (`ByteArray.uset`), in place
when the array is not shared (`writeEntry_eq_impl`). -/

theorem uset_eq_set! (b : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < b.size) :
    b.uset i v h = b.set! i.toNat v := by
  cases b with
  | mk d =>
  simp only [ByteArray.uset, ByteArray.set!, Array.uset, Array.set!_eq_setIfInBounds,
    Array.setIfInBounds]
  rw [dif_pos (show i.toNat < d.size from h)]

/-- Byte `i` of the entries set to `v`, in bounds and in place. -/
@[inline] def setByteU (t : TableEntries) (i : USize) (hi : i.toNat < 8192) (v : UInt8) :
    TableEntries :=
  ⟨t.bytes.uset i v (by rw [t.size_eq]; exact hi),
    by rw [uset_eq_set!, SeLe4n.Kernel.Architecture.ByteArray.size_set!]; exact t.size_eq⟩

theorem setByteU_bytes (t : TableEntries) (i : USize) (hi : i.toNat < 8192) (v : UInt8) :
    (t.setByteU i hi v).bytes = t.bytes.set! i.toNat v := uset_eq_set! _ _ _ _

/-- `setLe64` on the entries with the offset a machine word, each byte written
in bounds; an offset past the last word writes nothing, which no entry offset
is. -/
@[inline] def setWordAtU (t : TableEntries) (base : USize) (x : UInt64) : TableEntries :=
  if hb' : base < 8185 then
    have hb : base.toNat ≤ 8184 := usize_toNat_le_of_lt hb'
    ((((((((t.setByteU base (by omega) x.toUInt8).setByteU (base + 1)
      (by rw [usize_add_toNat 1 hb (by omega)]; omega) (x >>> 8).toUInt8).setByteU (base + 2)
      (by rw [usize_add_toNat 2 hb (by omega)]; omega) (x >>> 16).toUInt8).setByteU (base + 3)
      (by rw [usize_add_toNat 3 hb (by omega)]; omega) (x >>> 24).toUInt8).setByteU (base + 4)
      (by rw [usize_add_toNat 4 hb (by omega)]; omega) (x >>> 32).toUInt8).setByteU (base + 5)
      (by rw [usize_add_toNat 5 hb (by omega)]; omega) (x >>> 40).toUInt8).setByteU (base + 6)
      (by rw [usize_add_toNat 6 hb (by omega)]; omega) (x >>> 48).toUInt8).setByteU (base + 7)
      (by rw [usize_add_toNat 7 hb (by omega)]; omega) (x >>> 56).toUInt8)
  else t

theorem setWordAtU_bytes (t : TableEntries) (base : USize) (x : UInt64)
    (hb : base.toNat ≤ 8184) : (setWordAtU t base x).bytes = setLe64 t.bytes base.toNat x := by
  have hb' : base < 8185 := by
    rw [USize.lt_iff_toNat_lt]
    rcases System.Platform.numBits_eq with h | h <;>
      simp only [USize.toNat_ofNat, h, Nat.reducePow] <;> omega
  unfold setWordAtU
  rw [dif_pos hb']
  simp only [setByteU_bytes, usize_add_toNat _ hb (by omega : (1:Nat) < 16),
    usize_add_toNat _ hb (by omega : (2:Nat) < 16), usize_add_toNat _ hb (by omega : (3:Nat) < 16),
    usize_add_toNat _ hb (by omega : (4:Nat) < 16), usize_add_toNat _ hb (by omega : (5:Nat) < 16),
    usize_add_toNat _ hb (by omega : (6:Nat) < 16), usize_add_toNat _ hb (by omega : (7:Nat) < 16)]
  rfl

/-- `writeEntry` with the entry's offset computed in a machine word. -/
@[inline] def writeEntryImpl (t : TableEntries) (j : Nat) (d e : UInt64) : TableEntries :=
  let off := USize.ofNat j % 512 * 16
  (t.setWordAtU off d).setWordAtU (off + 8) e

@[csimp] theorem writeEntry_eq_impl : @writeEntry = @writeEntryImpl := by
  funext t j d e
  have h := usize_entryBase j
  have h8 : (USize.ofNat j % 512 * 16 + 8).toNat = 16 * (j % 512) + 8 := by
    rw [usize_add_toNat 8 (by omega) (by omega), h]
  cases hw : writeEntryImpl t j d e with
  | mk bw hbw =>
  unfold writeEntry
  have := congrArg TableEntries.bytes hw
  simp only [writeEntryImpl] at this
  rw [setWordAtU_bytes _ _ _ (by omega), setWordAtU_bytes _ _ _ (by omega), h8, h] at this
  simp only [TableEntries.mk.injEq]
  rw [← this]; rfl


/-! ## Entries addressed by a word index

The kernel computes a walk's index as a machine word (a shift of the address's
word), so it reads and writes an entry at a word index: the offset is the
index's nine low bits times sixteen, computed in the word and then the
machine's size (`word_entryBase`).  Each is its `Nat` form at the word's
value. -/

theorem word_entryBase (j : UInt64) : (j % 512 * 16).toUSize.toNat = 16 * (j.toNat % 512) := by
  have h1 : (j % 512 * 16).toNat = 16 * (j.toNat % 512) := by
    rw [UInt64.toNat_mul, UInt64.toNat_mod]; simp; omega
  rw [UInt64.toNat_toUSize, h1]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

/-- Entry `j`'s descriptor word, `j` a word. -/
@[inline] def descriptorWordW (t : TableEntries) (j : UInt64) : UInt64 :=
  t.wordAtU (j % 512 * 16).toUSize

/-- Entry `j`'s second word, `j` a word. -/
@[inline] def secondWordW (t : TableEntries) (j : UInt64) : UInt64 :=
  t.wordAtU ((j % 512 * 16).toUSize + 8)

theorem descriptorWordW_eq (t : TableEntries) (j : UInt64) :
    t.descriptorWordW j = t.descriptorWord j.toNat := by
  have h := word_entryBase j
  rw [descriptorWordW, descriptorWord, wordAtU_eq _ _ (by omega), h]; rfl

theorem secondWordW_eq (t : TableEntries) (j : UInt64) :
    t.secondWordW j = t.secondWord j.toNat := by
  have h := word_entryBase j
  have h8 : ((j % 512 * 16).toUSize + 8).toNat = 16 * (j.toNat % 512) + 8 := by
    rw [usize_add_toNat 8 (by omega) (by omega), h]
  rw [secondWordW, secondWord, wordAtU_eq _ _ (by omega), h8]; rfl

/-- Entry `j` written with the words `d` and `e`, `j` a word. -/
@[inline] def writeEntryW (t : TableEntries) (j : UInt64) (d e : UInt64) : TableEntries :=
  let off := (j % 512 * 16).toUSize
  (t.setWordAtU off d).setWordAtU (off + 8) e

theorem writeEntryW_eq (t : TableEntries) (j : UInt64) (d e : UInt64) :
    t.writeEntryW j d e = t.writeEntry j.toNat d e := by
  have h := word_entryBase j
  have h8 : ((j % 512 * 16).toUSize + 8).toNat = 16 * (j.toNat % 512) + 8 := by
    rw [usize_add_toNat 8 (by omega) (by omega), h]
  cases hw : t.writeEntryW j d e with
  | mk bw hbw =>
  unfold writeEntry
  have := congrArg TableEntries.bytes hw
  simp only [writeEntryW] at this
  rw [setWordAtU_bytes _ _ _ (by omega), setWordAtU_bytes _ _ _ (by omega), h8, h] at this
  simp only [TableEntries.mk.injEq]
  rw [← this]; rfl

end TableEntries

end SeLe4n.Model
