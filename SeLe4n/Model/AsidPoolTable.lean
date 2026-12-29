-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Prelude
import SeLe4n.Model.WordArray

/-!
# The ASID pool table and its pools' binding arrays

seL4's AArch64 ASID resolution is two-level: `armKSASIDTable` maps an ASID's
high bits to an ASID pool, a 4 KiB kernel object, and the pool's array maps
its low bits to the address space assigned there (`findMapForASID`).
`AsidPoolTable` is that table: slot `k` holds `0` until a pool is made there,
and then the word naming the pool object (`asidEntryWord`, the object's id
itself, as seL4's table holds the pool's pointer), so the table holds no boxed
value and a slot is written in place.

A pool's binding array (`AsidPoolEntries`) lives in its object
(`AsidPool`, `KernelObject.asidPool`): one word per low-ASID entry, `0` for an
empty entry and the root's id for an entry naming it (no root is the reserved
id `0`).  The lookup
reads the table's word, then the pool object it names, then the entry
(`SystemState.asidLookup`).  An array is built only through
`AsidPoolTable.freshPool`, so no two pools share one.  `ASID.invalid` names no
entry: it is never bound (seL4's `asidInvalid`).
-/

namespace SeLe4n.Model

/-- **A pool's binding array**: one word per low-ASID entry. -/
abbrev AsidPoolEntries := SeLe4n.WordVec asidPoolSize

/-- **The kernel's ASID pool table**, seL4's `armKSASIDTable`: slot `k` holds
the word naming the pool object made there, or `0`. -/
abbrev AsidPoolTable := SeLe4n.WordVec asidPoolCount

/-- **The word an entry naming the root at `oid` holds**: the id itself, so
`0`, the reserved id, means an empty entry. -/
@[inline] def asidEntryWord (oid : SeLe4n.ObjId) : UInt64 := oid.word

/-- **The root an entry's word names**, `none` for the empty word `0`. -/
@[inline] def asidEntryRoot? (w : UInt64) : Option SeLe4n.ObjId :=
  if w = 0 then none else some ⟨w⟩

@[simp] theorem asidEntryRoot?_word {oid : SeLe4n.ObjId} (h : oid.word ≠ 0) :
    asidEntryRoot? (asidEntryWord oid) = some oid := by
  simp [asidEntryRoot?, asidEntryWord, h]

/-- An entry's word names the root it was written with, or nothing. -/
theorem asidEntryRoot?_eq_some_iff {w : UInt64} {oid : SeLe4n.ObjId} :
    asidEntryRoot? w = some oid ↔ w ≠ 0 ∧ w = oid.word := by
  unfold asidEntryRoot?
  split
  · simp_all
  · next h => cases oid; simp [h]

@[simp] theorem asidEntryRoot?_zero : asidEntryRoot? 0 = none := rfl

/-- **An ASID's entry in its pool**, its low bits (seL4's
`asid & mask asidLowBits`). -/
@[inline] def _root_.SeLe4n.ASID.entryIndex (a : SeLe4n.ASID) : Nat := (a.word &&& 511).toNat

/-- The entry is the ASID's number modulo a pool's size. -/
theorem _root_.SeLe4n.ASID.entryIndex_eq (a : SeLe4n.ASID) :
    a.entryIndex = a.val % asidPoolSize := by
  unfold SeLe4n.ASID.entryIndex SeLe4n.ASID.val asidPoolSize asidLowBits
  rw [UInt16.toNat_and, show (511 : UInt16).toNat = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem _root_.SeLe4n.ASID.entryIndex_lt (a : SeLe4n.ASID) : a.entryIndex < asidPoolSize := by
  rw [SeLe4n.ASID.entryIndex_eq]; exact Nat.mod_lt _ (by decide)

/-- Two ASIDs with the same pool slot and the same entry are the same ASID. -/
theorem _root_.SeLe4n.ASID.eq_of_slot_entry {a b : SeLe4n.ASID} (hS : a.poolSlot = b.poolSlot)
    (hE : a.entryIndex = b.entryIndex) : a = b := by
  have ha := Nat.div_add_mod a.val asidPoolSize
  have hb := Nat.div_add_mod b.val asidPoolSize
  rw [SeLe4n.ASID.poolSlot_eq, SeLe4n.ASID.poolSlot_eq] at hS
  rw [SeLe4n.ASID.entryIndex_eq, SeLe4n.ASID.entryIndex_eq] at hE
  apply SeLe4n.ASID.ext
  rw [← ha, ← hb, hS, hE]


namespace AsidPoolTable

/-- **A pool's binding array, built where it is called, never a module
constant**: every entry empty.  A closed `Vector.replicate asidPoolSize 0` is
lifted by the compiler into one constant the module's initializer builds and
keeps for the program's life, shared by every pool built from it, and the first
assign into a pool still holding that shared array copies it inside the
syscall.  The size is a parameter, so the body is not closed, and
`never_extract` keeps each call where it is written and two calls apart, so
every pool owns its array (`ObjectStore.emptyFresh`'s shape).  Every pool object is
built through it: the boot's and MakePool's carve. -/
@[noinline, never_extract]
def freshPool (size : Nat) (h : 8 * size < USize.size) : SeLe4n.WordVec size := SeLe4n.WordVec.zero size h

@[simp] theorem freshPool_eq (size : Nat) (h : 8 * size < USize.size) :
    freshPool size h = SeLe4n.WordVec.zero size h := rfl

/-- **The word in slot `k`**: `0` for a slot that holds no pool and for a slot
past the table, read in place. -/
@[inline] def poolWord (t : AsidPoolTable) (k : Nat) : UInt64 :=
  if h : k < asidPoolCount then t[k] else 0

/-- **The pool object slot `k` names**, `none` for a free slot. -/
@[inline] def poolAt? (t : AsidPoolTable) (k : Nat) : Option SeLe4n.ObjId :=
  asidEntryRoot? (t.poolWord k)

/-- A slot that names a pool lies in the table. -/
theorem poolAt?_lt {t : AsidPoolTable} {k : Nat} {o : SeLe4n.ObjId} (h : t.poolAt? k = some o) :
    k < asidPoolCount := by
  unfold poolAt? poolWord at h
  split at h
  · assumption
  · simp [asidEntryRoot?] at h

/-- **The table with the pool object `oid` in slot `k` for each `(k, oid)`
`pools` lists**, every other slot free.  The boot builds its table this way
before it installs an address space (seL4's boot creates ASID pool `0` before
it assigns the initial thread's address space its ASID). -/
def withPools (pools : List (Nat × SeLe4n.ObjId)) : AsidPoolTable :=
  SeLe4n.WordVec.ofFn (fun k =>
    match pools.lookup k.val with
    | some oid => asidEntryWord oid
    | none => 0) (SeLe4n.WordVec.fits_of_le (by decide))

/-- The empty table: no slot holds a pool. -/
def empty : AsidPoolTable := withPools []

private theorem mem_of_lookup {l : List (Nat × SeLe4n.ObjId)} {k : Nat} {o : SeLe4n.ObjId}
    (h : l.lookup k = some o) : (k, o) ∈ l := by
  induction l with
  | nil => cases h
  | cons p r ih =>
    obtain ⟨a, b⟩ := p
    by_cases hk : k = a
    · subst hk; simp [List.lookup] at h; subst h; exact List.mem_cons_self ..
    · have : (k == a) = false := by simp [hk]
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- **The pool object slot `k` of the boot's table names**: the one listed for
it, in the table's range. -/
theorem poolAt?_withPools (pools : List (Nat × SeLe4n.ObjId))
    (hp : ∀ p ∈ pools, p.2.word ≠ 0) (k : Nat) :
    (withPools pools).poolAt? k = if k < asidPoolCount then pools.lookup k else none := by
  unfold poolAt? poolWord withPools
  by_cases h : k < asidPoolCount
  · rw [dite_eq_left h, ite_eq_left h, SeLe4n.WordVec.getElem_eq_get, SeLe4n.WordVec.get_ofFn]
    cases hl : pools.lookup k with
    | none => simp
    | some oid =>
      have := hp (k, oid) (mem_of_lookup hl)
      simp [this]
  · rw [dite_eq_right h, ite_eq_right h]; rfl

/-- **Put the pool object `oid` in slot `k`**, in place (seL4's
`armKSASIDTable[i] = pool`): the slot's word written (`Array.setIfInBounds`,
which writes a uniquely held table in place).  A slot past the table is left as
it is. -/
@[inline] def makePool (t : AsidPoolTable) (k : Nat) (oid : SeLe4n.ObjId) : AsidPoolTable :=
  t.setD k (asidEntryWord oid)

/-- **The slots after a pool is made in `k`**: slot `k`, when in the table,
names the pool, and every other slot is as it was. -/
theorem poolAt?_makePool (t : AsidPoolTable) (k j : Nat) {oid : SeLe4n.ObjId} (ho : oid.word ≠ 0) :
    (t.makePool k oid).poolAt? j =
      if k = j ∧ j < asidPoolCount then some oid else t.poolAt? j := by
  unfold poolAt? poolWord makePool
  by_cases hj : j < asidPoolCount
  · rw [dite_eq_left hj, dite_eq_left hj]
    simp only [SeLe4n.WordVec.getElem_eq_get, SeLe4n.WordVec.get_setD]
    by_cases h : k = j
    · subst h; simp [hj, ho]
    · simp [h]
  · rw [dite_eq_right hj, dite_eq_right hj]; simp [hj]

/-- A slot other than the made one is as it was. -/
theorem poolAt?_makePool_ne (t : AsidPoolTable) {k j : Nat} (oid : SeLe4n.ObjId) (h : k ≠ j) :
    (t.makePool k oid).poolAt? j = t.poolAt? j := by
  unfold poolAt? poolWord makePool
  by_cases hj : j < asidPoolCount
  · rw [dite_eq_left hj, dite_eq_left hj]
    simp only [SeLe4n.WordVec.getElem_eq_get, SeLe4n.WordVec.get_setD, ite_eq_right h]
  · rw [dite_eq_right hj, dite_eq_right hj]

/-- **Free slot `k`**, in place (seL4's `armKSASIDTable[k] = NULL`, written by
`deleteASIDPool`): the slot's word zeroed.  A slot past the table is left as it
is. -/
@[inline] def clearSlot (t : AsidPoolTable) (k : Nat) : AsidPoolTable :=
  t.setD k 0

/-- **The slots after slot `k` is freed**: slot `k` names no pool, and every
other slot is as it was. -/
theorem poolAt?_clearSlot (t : AsidPoolTable) (k j : Nat) :
    (t.clearSlot k).poolAt? j = if k = j then none else t.poolAt? j := by
  unfold poolAt? poolWord clearSlot
  by_cases hj : j < asidPoolCount
  · rw [dite_eq_left hj, dite_eq_left hj]
    simp only [SeLe4n.WordVec.getElem_eq_get, SeLe4n.WordVec.get_setD]
    by_cases h : k = j
    · subst h; simp [asidEntryRoot?]
    · simp [h]
  · rw [dite_eq_right hj, dite_eq_right hj]
    by_cases h : k = j <;> simp [h, asidEntryRoot?]

/-- A slot the freed table names a pool in named it before. -/
theorem poolAt?_of_clearSlot {t : AsidPoolTable} {k j : Nat} {o : SeLe4n.ObjId}
    (h : (t.clearSlot k).poolAt? j = some o) : t.poolAt? j = some o := by
  rw [poolAt?_clearSlot] at h
  split at h
  · cases h
  · exact h

end AsidPoolTable

/-- **The root ASID `a`'s entry names in array `e`**, `none` for an empty
entry. -/
@[inline] def AsidPoolEntries.root? (e : AsidPoolEntries) (a : SeLe4n.ASID) : Option SeLe4n.ObjId :=
  asidEntryRoot? (e[a.entryIndex]'a.entryIndex_lt)

/-- **Write the word `w` into ASID `a`'s entry**, at an index proved in bounds
(`WordVec.set`, which writes a uniquely held word array in place). -/
@[inline] def AsidPoolEntries.write (e : AsidPoolEntries) (a : SeLe4n.ASID) (w : UInt64) :
    AsidPoolEntries :=
  e.set a.entryIndex w a.entryIndex_lt

@[simp] theorem AsidPoolEntries.root?_write_self (e : AsidPoolEntries) (a : SeLe4n.ASID) (w : UInt64) :
    (e.write a w).root? a = asidEntryRoot? w := by
  unfold AsidPoolEntries.root? AsidPoolEntries.write
  rw [SeLe4n.WordVec.getElem_eq_get]
  exact congrArg asidEntryRoot? (SeLe4n.WordVec.get_set_eq e ⟨a.entryIndex, a.entryIndex_lt⟩ w)

/-- A write leaves every other entry of its array as it was. -/
theorem AsidPoolEntries.root?_write_ne (e : AsidPoolEntries) {a b : SeLe4n.ASID} (w : UInt64)
    (h : a.entryIndex ≠ b.entryIndex) : (e.write a w).root? b = e.root? b := by
  unfold AsidPoolEntries.root? AsidPoolEntries.write
  rw [SeLe4n.WordVec.getElem_eq_get, SeLe4n.WordVec.getElem_eq_get]
  exact congrArg asidEntryRoot? (SeLe4n.WordVec.get_set_ne e ⟨a.entryIndex, a.entryIndex_lt⟩
    ⟨b.entryIndex, b.entryIndex_lt⟩ w (fun hab => h (Fin.mk.inj hab)))

/-- **A cleared entry names nothing**: after `a`'s entry is written `0`, an
entry that names a root named it before. -/
theorem AsidPoolEntries.root?_of_write_zero (e : AsidPoolEntries) (a b : SeLe4n.ASID)
    {r : SeLe4n.ObjId} (h : (e.write a 0).root? b = some r) : e.root? b = some r := by
  by_cases hi : a.entryIndex = b.entryIndex
  · unfold AsidPoolEntries.root? AsidPoolEntries.write at h
    rw [SeLe4n.WordVec.getElem_eq_get] at h
    have he : (⟨b.entryIndex, b.entryIndex_lt⟩ : Fin asidPoolSize) = ⟨a.entryIndex, a.entryIndex_lt⟩ :=
      Fin.ext hi.symm
    rw [he] at h
    erw [SeLe4n.WordVec.get_set_eq e ⟨a.entryIndex, a.entryIndex_lt⟩ 0] at h
    cases h
  · rwa [AsidPoolEntries.root?_write_ne _ _ hi] at h

@[simp] theorem AsidPoolEntries.root?_fresh (a : SeLe4n.ASID) :
    AsidPoolEntries.root? (AsidPoolTable.freshPool asidPoolSize (SeLe4n.WordVec.fits_of_le (by decide))) a = none := by
  simp [AsidPoolEntries.root?, asidEntryRoot?]

end SeLe4n.Model
