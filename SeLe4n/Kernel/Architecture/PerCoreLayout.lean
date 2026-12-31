-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.BootTranslation

/-!
# Where each started core keeps its stacks and its per-core block

The boot core runs before Lean exists, so its stack, its fault stack and its
per-core block are in the image.  Every other core the boot starts takes one
**slot** of a range the HAL sets up once boot has returned and before it starts
any core:

```
slot:  [guard page][kernel stack][fault stack][core block]
range: [slot 1][slot 2] … [slot n-1][the HAL's shared bytes][level-3 tables]
```

The range is whole 2 MiB blocks at the top of the kernel's reserved extent,
just below the boot table pool's block: the reserved extent is never handed to
an untyped, so the range needs no reservation, and it is in the boot map
already, as Normal memory in 2 MiB blocks.  The HAL describes each of the
range's blocks in pages instead, with the level-3 table this module gives it,
so each slot's guard page has no descriptor and a stack overflow takes a
translation fault, as the secondary stacks' guards do in the image.  Every
other page of the block keeps the block's own translation
(`perCoreTableWord_eq_block`), so the swap changes only the guards.

## Called before Lean exists, like the boot tables

Every function takes and returns machine words, allocates nothing and reads no
constant an initializer would set (`tests/BootTranslationAudit.lean` checks the
compiled code).  The HAL owns the size of its core block (its own struct) and
of the bytes it shares between cores; this module owns the layout: the slot's
shape, the range's length and placement, and the table words.
-/

namespace SeLe4n.Kernel.Architecture.PerCoreLayout

open SeLe4n.Kernel.Architecture.BootTranslation

/-! ## The slot -/

/-- A slot's kernel stack, above its guard page: 124 KiB, as the image's
secondary stacks. -/
@[inline] def stackBytes : UInt64 := 0x1F000

/-- A slot's fault stack, the stack a synchronous exception at the kernel's
level halts on: 16 KiB, as the image's fault stacks. -/
@[inline] def faultStackBytes : UInt64 := 0x4000

/-- The most bytes a core block or the shared bytes may ask for: 1 MiB each.
Larger requests are refused, which keeps every sum below in range. -/
@[inline] def requestLimit : UInt64 := 0x100000

/-- The most cores a range is laid out for. -/
@[inline] def coreLimit : UInt64 := 4096

/-- `x` rounded up to a multiple of the page size. -/
@[inline] def pageRound (x : UInt64) : UInt64 := (x + (pageSize - 1)) / pageSize * pageSize

/-- The distance between consecutive slots: guard, stack, fault stack and the
core block's pages. -/
@[inline] def slotStride (blockBytes : UInt64) : UInt64 :=
  guardSize + stackBytes + faultStackBytes + pageRound blockBytes

/-- Field `0` of a slot is its guard page, `1` its stack's top, `2` its fault
stack's top, `3` its core block; any other field is the slot's base. -/
@[inline] def slotFieldOffset (field : UInt64) : UInt64 :=
  if field = 1 then guardSize + stackBytes
  else if field = 2 then guardSize + stackBytes + faultStackBytes
  else if field = 3 then guardSize + stackBytes + faultStackBytes
  else 0

/-! ## The range -/

/-- Whether the HAL's request is one this module lays out: a core count from 1
to `coreLimit`, and a block and shared bytes of at most `requestLimit` each. -/
@[inline] def requestInRange (cores blockBytes sharedBytes : UInt64) : Bool :=
  1 ≤ cores && cores ≤ coreLimit && blockBytes ≤ requestLimit && sharedBytes ≤ requestLimit

/-- The bytes the slots and the shared bytes take, before the tables. -/
@[inline] def payloadBytes (cores blockBytes sharedBytes : UInt64) : UInt64 :=
  (cores - 1) * slotStride blockBytes + pageRound sharedBytes

/-- How many 2 MiB blocks the range takes: enough for the payload and one
level-3 table per block. -/
@[inline] def rangeBlocks (cores blockBytes sharedBytes : UInt64) : UInt64 :=
  if requestInRange cores blockBytes sharedBytes then
    let payload := payloadBytes cores blockBytes sharedBytes
    let room := blockSize - pageSize
    (payload + (room - 1)) / room
  else 0

/-- The range's length in bytes: 0 for a request out of range. -/
@[inline] def rangeBytes (cores blockBytes sharedBytes : UInt64) : UInt64 :=
  rangeBlocks cores blockBytes sharedBytes * blockSize

/-- Whether `[lo, hi)` and `[lo', hi')` overlap. -/
@[inline] def overlaps (lo hi lo' hi' : UInt64) : Bool := lo < hi' && lo' < hi

/-- **Where the range goes**: its top is the start of the 2 MiB block holding
the boot table pool, so it shares no block with the pool; its base must lie at
or above the first block boundary past the image's end, so it shares no block
with the image either, and it must not overlap the device tree.  Answers 0
when it does not fit, a request out of range included; with nothing to lay out
(no slots and no shared bytes) the range is empty and the answer is its top. -/
@[inline] def rangeBase (poolBase imageEnd dtbBase dtbEnd cores blockBytes sharedBytes : UInt64) :
    UInt64 :=
  let top := poolBase - poolBase % blockSize
  let bytes := rangeBytes cores blockBytes sharedBytes
  let floor := (imageEnd + (blockSize - 1)) / blockSize * blockSize
  if !requestInRange cores blockBytes sharedBytes then 0
  else if top < bytes then 0
  else if top - bytes < floor || floor < imageEnd then 0
  else if overlaps (top - bytes) top dtbBase dtbEnd then 0
  else top - bytes

/-- Slot `i`'s address of `field` (`slotFieldOffset`), for `1 ≤ i < cores`;
0 for any other `i`. -/
@[inline] def slotAddress (base cores blockBytes i field : UInt64) : UInt64 :=
  if 1 ≤ i && i < cores && cores ≤ coreLimit && blockBytes ≤ requestLimit then
    base + (i - 1) * slotStride blockBytes + slotFieldOffset field
  else 0

/-- The shared bytes' first address: just past the last slot. -/
@[inline] def sharedAddress (base cores blockBytes : UInt64) : UInt64 :=
  base + (cores - 1) * slotStride blockBytes

/-- Level-3 table `t`'s address: the tables are the range's last pages, in block
order. -/
@[inline] def tableAddress (base cores blockBytes sharedBytes t : UInt64) : UInt64 :=
  let blocks := rangeBlocks cores blockBytes sharedBytes
  base + blocks * blockSize - (blocks - t) * pageSize

/-- Whether `addr` lies in a slot's guard page. -/
@[inline] def inSlotGuard (base cores blockBytes addr : UInt64) : Bool :=
  base ≤ addr && addr - base < (cores - 1) * slotStride blockBytes &&
    (addr - base) % slotStride blockBytes < guardSize

/-- **The words of level-3 table `t`**: entry `e` describes page
`base + t · 2 MiB + e · 4 KiB` as kernel Normal memory, the block's own
translation, except a slot's guard page, which has no descriptor.  A table or
an entry past the range holds 0. -/
@[inline] def perCoreTableWord (base cores blockBytes sharedBytes t e : UInt64) : UInt64 :=
  if t < rangeBlocks cores blockBytes sharedBytes && e < tableEntries then
    let page := base + t * blockSize + e * pageSize
    if inSlotGuard base cores blockBytes page then 0 else pageDescriptor page kindNormal
  else 0

/-- **The descriptor that replaces block `t`'s**: a table descriptor reaching
table `t`.  Past the range, 0. -/
@[inline] def perCoreBlockDescriptor (base cores blockBytes sharedBytes t : UInt64) : UInt64 :=
  if t < rangeBlocks cores blockBytes sharedBytes then
    (tableAddress base cores blockBytes sharedBytes t &&& tableAddrMask) ||| tableType
  else 0

/-! ## What the words guarantee -/

/-- A slot's guard page has no descriptor. -/
theorem perCoreTableWord_guard {base cores blockBytes sharedBytes t e : UInt64}
    (h : inSlotGuard base cores blockBytes (base + t * blockSize + e * pageSize) = true) :
    perCoreTableWord base cores blockBytes sharedBytes t e = 0 := by
  unfold perCoreTableWord
  split
  · simp only [h, ite_true]
  · rfl

/-- **The swap changes only the guards**: every other entry of a table in the
range maps its page exactly as the 2 MiB block descriptor the boot map holds for
kernel Normal memory does, page by page (`pageDescriptor`'s attributes are the
block's). -/
theorem perCoreTableWord_eq_block {base cores blockBytes sharedBytes t e : UInt64}
    (hT : t < rangeBlocks cores blockBytes sharedBytes) (hE : e < tableEntries)
    (hG : inSlotGuard base cores blockBytes (base + t * blockSize + e * pageSize) = false) :
    perCoreTableWord base cores blockBytes sharedBytes t e =
      blockDescriptor (base + t * blockSize + e * pageSize) kindNormal ||| pageType := by
  unfold perCoreTableWord pageDescriptor
  simp only [hT, hE, decide_true, Bool.and_self, ite_true, hG, Bool.false_eq_true, ite_false]
  rfl

/-- Every word of a range table is a safe leaf: never executable at EL0 or EL1,
or no descriptor. -/
theorem perCoreTableWord_safe (base cores blockBytes sharedBytes t e : UInt64) :
    bootLeafSafe (perCoreTableWord base cores blockBytes sharedBytes t e) := by
  unfold perCoreTableWord
  split
  · dsimp only
    split
    · left; decide
    · exact pageDescriptor_bootLeafSafe _ _
  · left; decide

/-- The words are never executable at EL1. -/
theorem perCoreTableWord_privExecuteNever (base cores blockBytes sharedBytes t e : UInt64) :
    perCoreTableWord base cores blockBytes sharedBytes t e = 0 ∨
      perCoreTableWord base cores blockBytes sharedBytes t e &&& privExecuteNever ≠ 0 := by
  unfold perCoreTableWord
  split
  · dsimp only
    split
    · exact Or.inl rfl
    · unfold pageDescriptor
      simp only [show kindNormal ≠ kindUnmapped by decide, ite_false]
      right
      apply and_or_ne_zero_left
      unfold blockDescriptor
      simp only [show kindNormal ≠ kindText by decide, show kindNormal ≠ kindReadOnly by decide,
        ite_true, ite_false]
      or_sets_bit
  · exact Or.inl rfl

/-- A placed range lies below the pool's block, at or above the image's end and
off the device tree. -/
theorem rangeBase_placed {poolBase imageEnd dtbBase dtbEnd cores blockBytes sharedBytes : UInt64}
    (h : rangeBase poolBase imageEnd dtbBase dtbEnd cores blockBytes sharedBytes ≠ 0) :
    imageEnd ≤ rangeBase poolBase imageEnd dtbBase dtbEnd cores blockBytes sharedBytes ∧
    rangeBase poolBase imageEnd dtbBase dtbEnd cores blockBytes sharedBytes +
        rangeBytes cores blockBytes sharedBytes = poolBase - poolBase % blockSize ∧
    overlaps (rangeBase poolBase imageEnd dtbBase dtbEnd cores blockBytes sharedBytes)
        (poolBase - poolBase % blockSize) dtbBase dtbEnd = false := by
  unfold rangeBase at h ⊢
  dsimp only at h ⊢
  split at h
  · exact absurd rfl h
  · rename_i hReq
    split at h
    · exact absurd rfl h
    · rename_i hTop
      split at h
      · exact absurd rfl h
      · rename_i hFloor
        split at h
        · exact absurd rfl h
        · rename_i hDtb
          simp only [hReq, hTop, hFloor, hDtb, ite_false]
          refine ⟨?_, ?_, ?_⟩
          · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hFloor
            exact UInt64.le_trans (UInt64.not_lt.mp hFloor.2) (UInt64.not_lt.mp hFloor.1)
          · exact UInt64.sub_add_cancel _ _
          · simpa using hDtb

/-- The payload of an in-range request is below `2 ^ 33`. -/
theorem payloadBytes_toNat_lt {cores blockBytes sharedBytes : UInt64}
    (h : requestInRange cores blockBytes sharedBytes = true) :
    (payloadBytes cores blockBytes sharedBytes).toNat < 2 ^ 33 := by
  unfold requestInRange at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [UInt64.le_iff_toNat_le] at h1 h2 h3 h4
  have e2 : coreLimit.toNat = 4096 := rfl
  have e3 : requestLimit.toNat = 0x100000 := rfl
  have e1 : (1 : UInt64).toNat = 1 := rfl
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3 h4
  unfold payloadBytes slotStride pageRound guardSize stackBytes faultStackBytes pageSize
  have hb : blockBytes.toNat + 4095 < 2 ^ 64 := by omega
  have hs : sharedBytes.toNat + 4095 < 2 ^ 64 := by omega
  have hc : (cores - 1).toNat = cores.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)]; rfl
  have hB : (blockBytes + (0x1000 - 1)).toNat / (0x1000 : UInt64).toNat * (0x1000 : UInt64).toNat
      ≤ 0x101000 := by
    rw [UInt64.toNat_add]
    have : (0x1000 - 1 : UInt64).toNat = 4095 := rfl
    have h' : (0x1000 : UInt64).toNat = 4096 := rfl
    rw [this, h', Nat.mod_eq_of_lt hb]; omega
  have hS : (sharedBytes + (0x1000 - 1)).toNat / (0x1000 : UInt64).toNat * (0x1000 : UInt64).toNat
      ≤ 0x101000 := by
    rw [UInt64.toNat_add]
    have : (0x1000 - 1 : UInt64).toNat = 4095 := rfl
    have h' : (0x1000 : UInt64).toNat = 4096 := rfl
    rw [this, h', Nat.mod_eq_of_lt hs]; omega
  generalize hX : (blockBytes + (0x1000 - 1)) / 0x1000 * 0x1000 = X at *
  generalize hY : (sharedBytes + (0x1000 - 1)) / 0x1000 * 0x1000 = Y at *
  have hXn : X.toNat ≤ 0x101000 := by
    rw [← hX, UInt64.toNat_mul, UInt64.toNat_div]
    exact Nat.le_trans (Nat.mod_le _ _) hB
  have hYn : Y.toNat ≤ 0x101000 := by
    rw [← hY, UInt64.toNat_mul, UInt64.toNat_div]
    exact Nat.le_trans (Nat.mod_le _ _) hS
  have hStride : (0x1000 + 0x1F000 + 0x4000 + X : UInt64).toNat = 0x24000 + X.toNat := by
    rw [UInt64.toNat_add]
    have : (0x1000 + 0x1F000 + 0x4000 : UInt64).toNat = 0x24000 := rfl
    rw [this]; omega
  rw [UInt64.toNat_add, UInt64.toNat_mul, hc, hStride]
  have hm : (cores.toNat - 1) * (0x24000 + X.toNat) ≤ 4095 * 0x125000 :=
    Nat.mul_le_mul (by omega) (by omega)
  have : (cores.toNat - 1) * (0x24000 + X.toNat) % 2 ^ 64 =
      (cores.toNat - 1) * (0x24000 + X.toNat) := Nat.mod_eq_of_lt (by omega)
  rw [this]
  omega

/-- The tables never overlap a slot or the shared bytes: the payload and one
table page per block fit in the blocks the range takes. -/
theorem payload_and_tables_fit {cores blockBytes sharedBytes : UInt64}
    (h : requestInRange cores blockBytes sharedBytes = true) :
    (payloadBytes cores blockBytes sharedBytes).toNat +
        (rangeBlocks cores blockBytes sharedBytes).toNat * 4096 ≤
      (rangeBlocks cores blockBytes sharedBytes).toNat * 0x200000 := by
  have hp := payloadBytes_toNat_lt h
  unfold rangeBlocks
  simp only [h, ite_true]
  generalize payloadBytes cores blockBytes sharedBytes = p at *
  have hroom : (blockSize - pageSize : UInt64).toNat = 0x1FF000 := rfl
  have hroom1 : (blockSize - pageSize - 1 : UInt64).toNat = 0x1FEFFF := rfl
  rw [UInt64.toNat_div, UInt64.toNat_add, hroom, hroom1, Nat.mod_eq_of_lt (by omega)]
  have := Nat.lt_div_mul_add (a := p.toNat + 0x1FEFFF) (b := 0x1FF000) (by decide)
  omega

/-! ## The seams -/

/-- `slotStride`, for the HAL. -/
@[export lean_per_core_stride]
def slotStrideExport (blockBytes : UInt64) : UInt64 := slotStride blockBytes

/-- `rangeBytes`, for the HAL. -/
@[export lean_per_core_range_bytes]
def rangeBytesExport (cores blockBytes sharedBytes : UInt64) : UInt64 :=
  rangeBytes cores blockBytes sharedBytes

/-- `rangeBlocks`, for the HAL: how many tables it writes. -/
@[export lean_per_core_range_blocks]
def rangeBlocksExport (cores blockBytes sharedBytes : UInt64) : UInt64 :=
  rangeBlocks cores blockBytes sharedBytes

/-- `rangeBase`, for the HAL. -/
@[export lean_per_core_range_base]
def rangeBaseExport (poolBase imageEnd dtbBase dtbEnd cores blockBytes sharedBytes : UInt64) :
    UInt64 :=
  rangeBase poolBase imageEnd dtbBase dtbEnd cores blockBytes sharedBytes

/-- `slotAddress`, for the HAL. -/
@[export lean_per_core_slot]
def slotAddressExport (base cores blockBytes i field : UInt64) : UInt64 :=
  slotAddress base cores blockBytes i field

/-- `sharedAddress`, for the HAL. -/
@[export lean_per_core_shared]
def sharedAddressExport (base cores blockBytes : UInt64) : UInt64 :=
  sharedAddress base cores blockBytes

/-- `tableAddress`, for the HAL. -/
@[export lean_per_core_table_address]
def tableAddressExport (base cores blockBytes sharedBytes t : UInt64) : UInt64 :=
  tableAddress base cores blockBytes sharedBytes t

/-- `perCoreTableWord`, for the HAL. -/
@[export lean_per_core_table_word]
def perCoreTableWordExport (base cores blockBytes sharedBytes t e : UInt64) : UInt64 :=
  perCoreTableWord base cores blockBytes sharedBytes t e

/-- `perCoreBlockDescriptor`, for the HAL. -/
@[export lean_per_core_block_descriptor]
def perCoreBlockDescriptorExport (base cores blockBytes sharedBytes t : UInt64) : UInt64 :=
  perCoreBlockDescriptor base cores blockBytes sharedBytes t

end SeLe4n.Kernel.Architecture.PerCoreLayout
