-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

/-!
# The boot translation tables, word by word

What the boot identity map says of every address, and the descriptor word each
entry of the boot translation tables holds, for the AArch64 stage-1 format with
a 4 KiB granule.  The HAL writes the words; this module decides them.

## Called before Lean exists

The boot builds these tables before translation is enabled and before Lean's
module initializers run.  So every function here takes and returns machine
words, allocates nothing and reads no constant an initializer would set: a
constant would read 0, and an allocation would reach a heap that does not exist
yet.  `tests/BootTranslationAudit.lean` reads the compiled code the export
reaches and refuses anything else, failing closed.

## No board, no core count

Every board fact (where RAM and the kernel's reserved extent lie, the device
window, the image's layout, how many kernel stacks there are and where) is an
argument.  The boot passes its own; a board with more cores passes more
secondary stacks, and the map follows.

## The tables

Table `0` is the level-0 table, whose entry `0` reaches table `1`, the level-1
table.  Table `1` reaches table `2` for the gigabyte holding the kernel's
reserved extent and table `3` for the device window's gigabyte.  Tables `2` and
`3` describe their gigabytes in 2 MiB blocks, except a block an image boundary
falls strictly inside, which table `4 + s` describes in 4 KiB pages, `s`
counting such blocks in boundary order.  Table `holeTable`, after those, is
the console hole's: when the boot hands the board's console to a user program
(`hole`, its page, is nonzero), table `3` reaches it for the 2 MiB block
holding the console, and it describes that block in pages with the console's
page left without a descriptor, so the kernel window, which every thread's
root shares, cannot reach the device the kernel gave away.  With `hole = 0`
the table holds nothing and nothing reaches it.  The walk starts at level 0 and every
leaf is a stage-1 descriptor; a later start level or a stage-2 encoding is a
new table layout and a new encoder, with this one unchanged.
-/

namespace SeLe4n.Kernel.Architecture.BootTranslation

/-! ## Descriptor bits (ARM ARM D8.3) -/

/-- Valid. -/
@[inline] def descValid : UInt64 := 1
/-- Access flag. -/
@[inline] def accessFlag : UInt64 := 0x400
/-- Inner shareable. -/
@[inline] def innerShareable : UInt64 := 0x300
/-- `MAIR_EL1` attribute index 1: Device-nGnRnE.  Index 0, Normal write-back, is
the value 0. -/
@[inline] def attrDevice : UInt64 := 0x4
/-- `AP[2]`: read-only at EL1. -/
@[inline] def apReadOnly : UInt64 := 0x80
/-- Never executable at EL0. -/
@[inline] def unprivExecuteNever : UInt64 := 0x40000000000000
/-- Never executable at EL1. -/
@[inline] def privExecuteNever : UInt64 := 0x20000000000000
/-- The type bits of a level-3 page descriptor beside a block's. -/
@[inline] def pageType : UInt64 := 2
/-- The type bits of a table descriptor. -/
@[inline] def tableType : UInt64 := 3
/-- A next-level table's address, bits `[47:12]`. -/
@[inline] def tableAddrMask : UInt64 := 0x0000FFFFFFFFF000

/-- Normal memory: valid, accessed, inner shareable, never executable at EL0. -/
@[inline] def normalBase : UInt64 := descValid ||| accessFlag ||| innerShareable ||| unprivExecuteNever

/-! ## Sizes -/

/-- A page. -/
@[inline] def pageSize : UInt64 := 0x1000
/-- A level-2 block. -/
@[inline] def blockSize : UInt64 := 0x200000
/-- A level-1 block: one gigabyte. -/
@[inline] def gigabyte : UInt64 := 0x40000000
/-- Entries in a table. -/
@[inline] def tableEntries : UInt64 := 512
/-- A kernel stack's guard page. -/
@[inline] def guardSize : UInt64 := 0x1000

/-! ## What an address is mapped as -/

/-- No descriptor: an access takes a translation fault. -/
@[inline] def kindUnmapped : UInt64 := 0
/-- The kernel's text: read-only, executable at EL1. -/
@[inline] def kindText : UInt64 := 1
/-- The kernel's read-only data. -/
@[inline] def kindReadOnly : UInt64 := 2
/-- Every other byte of the kernel's memory: writable, never executable. -/
@[inline] def kindNormal : UInt64 := 3
/-- The device window: Device-nGnRnE, never executable. -/
@[inline] def kindDevice : UInt64 := 4

/-- `i < bound` leaves room for `i + 1`. -/
theorem succ_toNat_of_lt {i bound : UInt64} (h : i < bound) : (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.lt_iff_toNat_lt] at h
  have := UInt64.toNat_lt_size bound
  have hs : UInt64.size = 18446744073709551616 := rfl
  rw [hs] at this
  rw [UInt64.toNat_add, UInt64.toNat_one]
  apply Nat.mod_eq_of_lt
  omega

/-- Whether `addr` lies in one of the secondary stacks' guard pages from the
`j`-th on: the `k`-th sits at `secondaryBottom + k * secondaryStride`. -/
def inSecondaryGuardFrom (secondaryBottom secondaryStride secondaryCount addr j : UInt64) : Bool :=
  if h : j < secondaryCount then
    let g := secondaryBottom + j * secondaryStride
    if g ≤ addr && addr - g < guardSize then true
    else inSecondaryGuardFrom secondaryBottom secondaryStride secondaryCount addr (j + 1)
  else false
  termination_by secondaryCount.toNat - j.toNat
  decreasing_by rw [succ_toNat_of_lt h]; rw [UInt64.lt_iff_toNat_lt] at h; omega

/-- Whether `addr` lies in a kernel stack's guard page: the boot stack's at
`bootGuard`, or a secondary's. -/
@[inline] def inStackGuard (bootGuard secondaryBottom secondaryStride secondaryCount addr : UInt64) :
    Bool :=
  (bootGuard ≤ addr && addr - bootGuard < guardSize) ||
    inSecondaryGuardFrom secondaryBottom secondaryStride secondaryCount addr 0

/-- What the boot map maps `addr` as.  Inside `[imageOrigin, reservedEnd)` the
kernel's memory: a guard page unmapped, the text and the read-only data with
their own permissions, the rest writable.  The device window is Device.
Everything else, the reserved extent's prefix below the image origin included,
is unmapped. -/
@[inline] def kindOf (imageOrigin reservedEnd deviceBase deviceTop textStart textEnd rodataEnd
    bootGuard secondaryBottom secondaryStride secondaryCount addr : UInt64) : UInt64 :=
  if addr - imageOrigin < reservedEnd - imageOrigin then
    if inStackGuard bootGuard secondaryBottom secondaryStride secondaryCount addr then kindUnmapped
    else if textStart ≤ addr && addr < textEnd then kindText
    else if textEnd ≤ addr && addr < rodataEnd then kindReadOnly
    else kindNormal
  else if deviceBase ≤ addr && addr < deviceTop then kindDevice
  else kindUnmapped

/-! ## Descriptors -/

/-- The block descriptor mapping `base` as `kind`, or 0 for an unmapped one. -/
@[inline] def blockDescriptor (base kind : UInt64) : UInt64 :=
  if kind = kindText then base ||| normalBase ||| apReadOnly
  else if kind = kindReadOnly then base ||| normalBase ||| apReadOnly ||| privExecuteNever
  else if kind = kindNormal then base ||| normalBase ||| privExecuteNever
  else if kind = kindDevice then
    base ||| descValid ||| accessFlag ||| attrDevice ||| privExecuteNever ||| unprivExecuteNever
  else 0

/-- The page descriptor mapping `page` as `kind`, or 0: the block's attributes
with the page type. -/
@[inline] def pageDescriptor (page kind : UInt64) : UInt64 :=
  if kind = kindUnmapped then 0 else blockDescriptor page kind ||| pageType

/-- The table descriptor reaching table `table` of the tables at `tablesBase`. -/
@[inline] def tableDescriptor (tablesBase table : UInt64) : UInt64 :=
  ((tablesBase + table * pageSize) &&& tableAddrMask) ||| tableType

/-! ## Which blocks take pages -/

/-- The `i`-th boundary of the map inside the kernel's memory, in address
order: the image origin, the text's start and end, the read-only data's end,
then both edges of each stack guard page, the boot stack's first. -/
@[inline] def boundary (imageOrigin textStart textEnd rodataEnd bootGuard secondaryBottom
    secondaryStride i : UInt64) : UInt64 :=
  if i = 0 then imageOrigin
  else if i = 1 then textStart
  else if i = 2 then textEnd
  else if i = 3 then rodataEnd
  else
    let k := (i - 4) >>> 1
    let g := if k = 0 then bootGuard else secondaryBottom + (k - 1) * secondaryStride
    if (i - 4) &&& 1 = 0 then g else g + guardSize

/-- How many boundaries there are for `secondaryCount` secondary stacks. -/
@[inline] def boundaryCount (secondaryCount : UInt64) : UInt64 := 4 + 2 * (1 + secondaryCount)

/-- Walk the boundaries from the `i`-th, counting the distinct blocks a boundary
falls strictly inside (`slot` of them so far, the last `previous`): the slot of
block `target`, if a boundary falls inside it, else `UInt64.max`.  With
`byBlock` false it answers the other way: the block of slot `target`, else
`UInt64.max`. -/
def slotWalk (imageOrigin textStart textEnd rodataEnd bootGuard secondaryBottom secondaryStride
    secondaryCount : UInt64) (byBlock : Bool) (target i slot previous : UInt64) : UInt64 :=
  if h : i < boundaryCount secondaryCount then
    let b := boundary imageOrigin textStart textEnd rodataEnd bootGuard secondaryBottom
      secondaryStride i
    let block := b - b % blockSize
    if b % blockSize ≠ 0 && block ≠ previous then
      if (if byBlock then block = target else slot = target) then
        (if byBlock then slot else block)
      else
        slotWalk imageOrigin textStart textEnd rodataEnd bootGuard secondaryBottom secondaryStride
          secondaryCount byBlock target (i + 1) (slot + 1) block
    else
      slotWalk imageOrigin textStart textEnd rodataEnd bootGuard secondaryBottom secondaryStride
        secondaryCount byBlock target (i + 1) slot previous
  else 0xFFFFFFFFFFFFFFFF
  termination_by (boundaryCount secondaryCount).toNat - i.toNat
  decreasing_by
    all_goals (rw [succ_toNat_of_lt h]; rw [UInt64.lt_iff_toNat_lt] at h; omega)

/-! ## The tables -/

/-- The console hole's page table: after the upper four and the image's. -/
@[inline] def holeTable (secondaryCount : UInt64) : UInt64 := 4 + boundaryCount secondaryCount

/-- The 2 MiB block holding the console hole. -/
@[inline] def holeBlock (hole : UInt64) : UInt64 := hole - hole % blockSize

/-- The hole's entry in its page table. -/
@[inline] def holeEntry (hole : UInt64) : UInt64 := (hole % blockSize) / pageSize

/-- Whether the boot leaves a hole: a console page given away, inside the
device window. -/
@[inline] def holeIn (deviceBase deviceTop hole : UInt64) : Bool :=
  hole ≠ 0 && deviceBase ≤ hole && hole < deviceTop

/-- The word entry `entry` of table `table` holds.  A table or an entry past
the layout holds 0. -/
@[inline] def bootTableWord (ramBase reservedEnd imageOrigin deviceBase deviceTop textStart textEnd
    rodataEnd bootGuard secondaryBottom secondaryStride secondaryCount hole tablesBase table entry :
    UInt64) : UInt64 :=
  let kind := kindOf imageOrigin reservedEnd deviceBase deviceTop textStart textEnd rodataEnd
    bootGuard secondaryBottom secondaryStride secondaryCount
  let none := 0xFFFFFFFFFFFFFFFF
  if tableEntries ≤ entry then 0
  else if table = 0 then
    if entry = 0 then tableDescriptor tablesBase 1 else 0
  else if table = 1 then
    if entry = deviceBase / gigabyte then tableDescriptor tablesBase 3
    else if entry = ramBase / gigabyte then tableDescriptor tablesBase 2
    else 0
  else if table = 2 then
    let base := (ramBase / gigabyte) * gigabyte + entry * blockSize
    let slot := slotWalk imageOrigin textStart textEnd rodataEnd bootGuard secondaryBottom
      secondaryStride secondaryCount true base 0 0 none
    if slot = none then blockDescriptor base (kind base)
    else tableDescriptor tablesBase (4 + slot)
  else if table = 3 then
    let base := (deviceBase / gigabyte) * gigabyte + entry * blockSize
    if holeIn deviceBase deviceTop hole && base = holeBlock hole then
      tableDescriptor tablesBase (holeTable secondaryCount)
    else blockDescriptor base (kind base)
  else if table = holeTable secondaryCount then
    if holeIn deviceBase deviceTop hole then
      if entry = holeEntry hole then 0
      else
        let page := holeBlock hole + entry * pageSize
        pageDescriptor page (kind page)
    else 0
  else if table - 4 < boundaryCount secondaryCount then
    let block := slotWalk imageOrigin textStart textEnd rodataEnd bootGuard secondaryBottom
      secondaryStride secondaryCount false (table - 4) 0 0 none
    if block = none then 0
    else
      let page := block + entry * pageSize
      pageDescriptor page (kind page)
  else 0


/-! ## What the words guarantee

No word the boot tables hold maps memory both writable and executable, and none
lets EL0 execute: every entry is a table descriptor (which grants nothing of its
own), an invalid descriptor, or a leaf that is never executable at EL0 and is
read-only at EL1 or never executable there.  Only the kernel's text is mapped
executable at EL1. -/

/-- `y` sets a bit of `m`, so `x ||| y` does. -/
theorem and_or_ne_zero_right {x y m : UInt64} (h : y &&& m ≠ 0) : (x ||| y) &&& m ≠ 0 := by
  intro h'
  apply h
  apply UInt64.toBitVec_inj.mp
  have h2 := congrArg UInt64.toBitVec h'
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_zero] at h2 ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have := congrArg (·.getLsbD i) h2
  simp at this ⊢
  intro hy
  exact this (Or.inr hy)

/-- `x` sets a bit of `m`, so `x ||| y` does. -/
theorem and_or_ne_zero_left {x y m : UInt64} (h : x &&& m ≠ 0) : (x ||| y) &&& m ≠ 0 := by
  rw [UInt64.or_comm]
  exact and_or_ne_zero_right h

/-- Close `w &&& m ≠ 0` for `w` an `|||` chain one of whose literal operands
sets a bit of `m`. -/
syntax "or_sets_bit" : tactic
macro_rules
  | `(tactic| or_sets_bit) =>
    `(tactic| first
      | exact and_or_ne_zero_right (by decide)
      | (apply and_or_ne_zero_left; or_sets_bit))

/-- A leaf the boot map may hold: invalid, or never executable at EL0 and either
read-only or never executable at EL1. -/
def bootLeafSafe (w : UInt64) : Prop :=
  w &&& descValid = 0 ∨
    (w &&& unprivExecuteNever ≠ 0 ∧ (w &&& apReadOnly ≠ 0 ∨ w &&& privExecuteNever ≠ 0))

/-- Every block descriptor is 0, or never executable at EL0 and not both
writable and executable at EL1. -/
theorem blockDescriptor_wx (base kind : UInt64) :
    blockDescriptor base kind = 0 ∨
      (blockDescriptor base kind &&& unprivExecuteNever ≠ 0 ∧
        (blockDescriptor base kind &&& apReadOnly ≠ 0 ∨
          blockDescriptor base kind &&& privExecuteNever ≠ 0)) := by
  unfold blockDescriptor
  repeat' split
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr ⟨by or_sets_bit, Or.inl (by or_sets_bit)⟩
    | exact Or.inr ⟨by or_sets_bit, Or.inr (by or_sets_bit)⟩

/-- Only the text's block descriptor is executable at EL1. -/
theorem blockDescriptor_privExecuteNever (base kind : UInt64) (h : kind ≠ kindText) :
    blockDescriptor base kind = 0 ∨ blockDescriptor base kind &&& privExecuteNever ≠ 0 := by
  unfold blockDescriptor
  repeat' split
  all_goals first
    | exact absurd ‹_› h
    | exact Or.inl rfl
    | exact Or.inr (by or_sets_bit)

/-- Every block descriptor is a safe leaf. -/
theorem blockDescriptor_bootLeafSafe (base kind : UInt64) :
    bootLeafSafe (blockDescriptor base kind) := by
  rcases blockDescriptor_wx base kind with h | h
  · left; rw [h]; decide
  · exact Or.inr h

/-- Every page descriptor is a safe leaf. -/
theorem pageDescriptor_bootLeafSafe (page kind : UInt64) :
    bootLeafSafe (pageDescriptor page kind) := by
  unfold pageDescriptor bootLeafSafe
  split
  · left; decide
  · rcases blockDescriptor_wx page kind with h | ⟨hu, h | h⟩
    · left; rw [h]; decide
    · exact Or.inr ⟨and_or_ne_zero_left hu, Or.inl (and_or_ne_zero_left h)⟩
    · exact Or.inr ⟨and_or_ne_zero_left hu, Or.inr (and_or_ne_zero_left h)⟩

/-- An address mapped as text lies in the text. -/
theorem kindOf_text {imageOrigin reservedEnd deviceBase deviceTop textStart textEnd rodataEnd
    bootGuard secondaryBottom secondaryStride secondaryCount addr : UInt64}
    (h : kindOf imageOrigin reservedEnd deviceBase deviceTop textStart textEnd rodataEnd bootGuard
      secondaryBottom secondaryStride secondaryCount addr = kindText) :
    textStart ≤ addr ∧ addr < textEnd := by
  unfold kindOf at h
  repeat' split at h
  all_goals first
    | (simp_all [kindText, kindUnmapped, kindReadOnly, kindNormal, kindDevice])
    | exact absurd h (by decide)

/-- **The boot map is W^X, and EL0 executes none of it**: every word of every
boot table, for every board and every layout, is a table descriptor or a safe
leaf. -/
theorem bootTableWord_safe (ramBase reservedEnd imageOrigin deviceBase deviceTop textStart textEnd
    rodataEnd bootGuard secondaryBottom secondaryStride secondaryCount hole tablesBase table entry :
    UInt64) :
    (∃ t, bootTableWord ramBase reservedEnd imageOrigin deviceBase deviceTop textStart textEnd
        rodataEnd bootGuard secondaryBottom secondaryStride secondaryCount hole tablesBase table
        entry = tableDescriptor tablesBase t) ∨
      bootLeafSafe (bootTableWord ramBase reservedEnd imageOrigin deviceBase deviceTop textStart
        textEnd rodataEnd bootGuard secondaryBottom secondaryStride secondaryCount hole tablesBase
        table entry) := by
  unfold bootTableWord
  dsimp only
  repeat' split
  all_goals first
    | exact Or.inr (Or.inl (by decide))
    | exact Or.inl ⟨_, rfl⟩
    | exact Or.inr (blockDescriptor_bootLeafSafe _ _)
    | exact Or.inr (pageDescriptor_bootLeafSafe _ _)

/-- The hole's page table sits past the upper four tables, for any core count
a board can have. -/
theorem holeTable_toNat {secondaryCount : UInt64} (h : secondaryCount < 0x10000) :
    (holeTable secondaryCount).toNat = 10 + 2 * secondaryCount.toNat := by
  unfold holeTable boundaryCount
  rw [UInt64.lt_iff_toNat_lt] at h
  have h1 : (0x10000 : UInt64).toNat = 65536 := rfl
  rw [h1] at h
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat]
  omega

/-- **The console hole: the kernel window does not reach a console the boot
gave away.**  When the boot leaves a hole, table `3`'s entry for the block
holding it reaches the hole's page table rather than mapping the block, and
that table's entry for the hole's page is no descriptor at all.  With
`bootTableWord_safe`, which says every other word is a table descriptor or a
safe leaf, the walk for the console's page ends in a translation fault: no
kernel access, under any thread's root, reaches the device. -/
theorem bootTableWord_hole (ramBase reservedEnd imageOrigin deviceBase deviceTop textStart textEnd
    rodataEnd bootGuard secondaryBottom secondaryStride secondaryCount hole tablesBase entry :
    UInt64)
    (hCount : secondaryCount < 0x10000)
    (hHole : holeIn deviceBase deviceTop hole = true)
    (hEntry : entry < tableEntries)
    (hBlock : (deviceBase / gigabyte) * gigabyte + entry * blockSize = holeBlock hole) :
    bootTableWord ramBase reservedEnd imageOrigin deviceBase deviceTop textStart textEnd rodataEnd
        bootGuard secondaryBottom secondaryStride secondaryCount hole tablesBase 3 entry =
      tableDescriptor tablesBase (holeTable secondaryCount) ∧
    bootTableWord ramBase reservedEnd imageOrigin deviceBase deviceTop textStart textEnd rodataEnd
        bootGuard secondaryBottom secondaryStride secondaryCount hole tablesBase
        (holeTable secondaryCount) (holeEntry hole) = 0 := by
  have hT := holeTable_toNat hCount
  have hne : ∀ k : UInt64, k.toNat < 4 → holeTable secondaryCount ≠ k := by
    intro k hk heq; rw [heq] at hT; omega
  have hle : ¬ tableEntries ≤ entry := by
    rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hEntry; omega
  have hHoleEntry : ¬ tableEntries ≤ holeEntry hole := by
    unfold holeEntry tableEntries blockSize pageSize
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, UInt64.toNat_mod]
    have : hole.toNat % (0x200000 : UInt64).toNat < 0x200000 := Nat.mod_lt _ (by decide)
    have h2 : (0x200000 : UInt64).toNat = 0x200000 := rfl
    have h3 : (0x1000 : UInt64).toNat = 0x1000 := rfl
    have h4 : (512 : UInt64).toNat = 512 := rfl
    rw [h2] at this; rw [h2, h3, h4]; omega
  constructor
  · unfold bootTableWord
    simp only [hle, ite_false, hHole, hBlock, Bool.true_and, decide_true, ite_true]
    rfl
  · unfold bootTableWord
    simp only [hHoleEntry, ite_false, hne 0 (by decide), hne 1 (by decide), hne 2 (by decide),
      hne 3 (by decide), ite_true, hHole]

/-- **The boot table seam**: `bootTableWord` for the HAL, which calls it for
every entry of every boot table before translation is enabled and before Lean's
initializers run (`mmu::build_identity_tables`).  Machine words in, a machine
word out; it reads no kernel state. -/
@[export lean_boot_table_word]
def bootTableWordExport (ramBase reservedEnd imageOrigin deviceBase deviceTop textStart textEnd
    rodataEnd bootGuard secondaryBottom secondaryStride secondaryCount hole tablesBase table entry :
    UInt64) : UInt64 :=
  bootTableWord ramBase reservedEnd imageOrigin deviceBase deviceTop textStart textEnd rodataEnd
    bootGuard secondaryBottom secondaryStride secondaryCount hole tablesBase table entry

/-- The seam is the specification, so `bootTableWord_safe` is about what the
HAL writes. -/
theorem bootTableWordExport_eq (ramBase reservedEnd imageOrigin deviceBase deviceTop textStart
    textEnd rodataEnd bootGuard secondaryBottom secondaryStride secondaryCount hole tablesBase table
    entry : UInt64) :
    bootTableWordExport ramBase reservedEnd imageOrigin deviceBase deviceTop textStart textEnd
      rodataEnd bootGuard secondaryBottom secondaryStride secondaryCount hole tablesBase table
      entry =
    bootTableWord ramBase reservedEnd imageOrigin deviceBase deviceTop textStart textEnd rodataEnd
      bootGuard secondaryBottom secondaryStride secondaryCount hole tablesBase table entry := rfl

end SeLe4n.Kernel.Architecture.BootTranslation
