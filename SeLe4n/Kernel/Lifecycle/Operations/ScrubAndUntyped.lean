-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Operations.CleanupPreservation
import SeLe4n.Model.Object.Unshare
import SeLe4n.Model.StoredState

/-!
AN4-G.5 (LIF-M05) child module extracted from
`SeLe4n.Kernel.Lifecycle.Operations`. Contains the untyped-memory model
(`objectTypeAllocSize`, `requiresPageAlignment`, `allocationBasePageAligned`),
the object-identifier address-space guard, the carve (`untypedRetypeObject`)
definition, and the complete preservation / soundness theorem cluster
that witnesses its capacity-gated, fresh-id-allocating, and
sequentially-atomic behaviour.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- WS-F2: Untyped Memory Model — the carve's untyped stage
-- ============================================================================

/-- WS-F2: The smallest allocation a kernel object type can be carved in — the
floor the carve (`untypedRetypeObject`) holds every carve to (`untypedAllocSizeTooSmall`).

WS-UC UC7 (D5, D7): **honest sizes**.  Each kind is charged the smallest power
of two, at least 512 bytes, that holds what the kernel builds for it (its cells
in the kernel heap, measured by the QEMU carve gate, `carve_cells`) and its
region's range header (`24 + S/32` bytes for a range of `S`,
`region::header_bytes`): an endpoint, a notification and a reply 512 B, a
thread 2 KiB, a page table and a VSpace root 16 KiB (the walked page and its
records, D1), an ASID pool 8 KiB.  A frame and a child untyped are a page
each.  For the two kinds whose size the caller names, the least it may name: a
CNode of one radix bit (`2 ^ (1 + cnodeSlotBits)`, a slot 256 bytes) and a
scheduling context of `2 ^ minSchedContextSizeBits` (512 B).  seL4's AArch64 MCS
sizes are smaller (an endpoint 16 B, a slot 32 B): its objects are the bytes
themselves, where a seLe4n object is the cells the compiled kernel builds.  A
carve's own size is `CarveRequest.size`, which is never below these. -/
def objectTypeAllocSize : KernelObjectType → Nat
  | .tcb => 2 ^ 11
  | .endpoint => 2 ^ 9
  | .notification => 2 ^ 9
  | .cnode => 2 ^ (1 + 8)
  | .vspaceRoot => 2 ^ 14
  | .untyped => 4096
  | .schedContext => 2 ^ 9
  | .reply => 2 ^ 9
  -- WS-BP BP7.1: a frame is one page of the memory it is carved from.
  | .frame => SeLe4n.pageBytes
  | .pageTable => 2 ^ 14
  | .asidPool => 2 ^ 13

/-- S5-G: Predicate for object types that require page-aligned allocation bases:
a frame is itself a page a mapping names by address, so its memory must start
on a 4KB page boundary.  A child untyped is not here: it is aligned to its own
size (`requiresSizeAlignment`), as seL4's `alignUp(freeRef, 2^b)`, which is a
page or more (`minUntypedSizeBits`).  WS-UC UC10: nor are a VSpace root and a
page table, which are built in their own 16 KiB range and so sit on a multiple
of it (`requiresSizeAlignment`); the page a descriptor names, the range's top
page (`tablePageOffset`), is then on a page too. -/
def requiresPageAlignment : KernelObjectType → Bool
  -- WS-BP BP7.1: a frame is mapped by address, and a mapping names a page.
  | .frame => true
  | _ => false

/-- WS-ZA ZA5.4 part 14: **the kinds aligned to their own size**, as seL4's
`Untyped_Retype` places every object at a multiple of its size
(`alignUp(freeRef, objectSize)` in `decodeUntypedInvocation`): the kernel
objects — a thread, an endpoint, a notification, a reply, a CNode, a
scheduling context, an ASID pool, a VSpace root and a page table — and a child
untyped of `2^b` bytes.  A CNode is aligned to its size and not to a page, as in
seL4, so a CNode of one radix bit is 64 bytes on a 64-byte boundary.

The carve is at the invoked capability's free index rounded up to that
multiple (`alignedCarveIndex`), as seL4's `alignUp(freeRef, objectSize)`: a
misaligned free index is skipped over, never refused. -/
def requiresSizeAlignment : KernelObjectType → Bool
  | .tcb => true
  | .endpoint => true
  | .notification => true
  | .cnode => true
  | .schedContext => true
  | .reply => true
  -- WS-ZA ZA5.4 part 14: a child untyped of `2^b` bytes on a multiple of
  -- `2^b`, as seL4 (`alignUp(freeRef, 2^b)`); `b ≥ 12`, so it is on a page.
  | .untyped => true
  -- WS-UC UC10: a VSpace root and a page table on a multiple of their 16 KiB
  -- range, the region allocator's unit (`CarveRequest.regionLog2W`).
  | .vspaceRoot => true
  | .frame => false
  | .pageTable => true
  -- WS-SX SX53.2 part 8: an ASID pool on a multiple of its 4 KiB, as seL4's.
  | .asidPool => true

/-- S5-G: Check whether the untyped allocation base at free index `idx`
(`regionBase + idx`) is page-aligned. Returns `true` when alignment is satisfied.
The index is the invoked capability's (`Capability.freeIndex`, seL4's
`capFreeIndex`), not the object's. -/
noncomputable def allocationBasePageAligned (ut : UntypedObject) (idx : Nat) : Bool :=
  (ut.regionBase.toNat + idx) % 4096 == 0

/-- WS-ZA ZA5.4 part 14: **is the base at free index `idx` aligned as a carve of
`size` bytes of kind `ty` must be?**  On a page for the page kinds
(`requiresPageAlignment`), on a multiple of its own size for the kernel kinds
(`requiresSizeAlignment`), and anywhere otherwise.  The one alignment question
the carve asks before it writes. -/
noncomputable def carveBaseAligned (ty : KernelObjectType) (size : Nat) (ut : UntypedObject) (idx : Nat) :
    Bool :=
  if requiresPageAlignment ty then allocationBasePageAligned ut idx
  else if requiresSizeAlignment ty then (ut.regionBase.toNat + idx) % size == 0
  else true

/-- WS-ZA ZA5.4 part 14: **the boundary a carve of `size` bytes of kind `ty`
starts on** — a page for the page kinds, the object's own size for the kernel
kinds, and any byte otherwise.  The one owner of the alignment unit:
`carveBaseAligned` asks whether a base is on it and `alignedCarveIndex` rounds
up to it. -/
noncomputable def carveAlignment (ty : KernelObjectType) (size : Nat) : Nat :=
  if requiresPageAlignment ty then 4096
  else if requiresSizeAlignment ty then size
  else 1

/-- `n` rounded up to a multiple of `a` (`n` itself when `a` is `0`). -/
noncomputable def alignUpNat (n a : Nat) : Nat :=
  if a = 0 then n else (n + a - 1) / a * a

theorem le_alignUpNat (n a : Nat) : n ≤ alignUpNat n a := by
  unfold alignUpNat
  split
  · exact Nat.le_refl n
  · rename_i ha
    have hpos : 0 < a := Nat.pos_of_ne_zero ha
    have h := Nat.lt_div_mul_add (a := n + a - 1) hpos
    omega

theorem alignUpNat_mod (n a : Nat) (ha : a ≠ 0) : alignUpNat n a % a = 0 := by
  simp [alignUpNat, ha, Nat.mul_mod_left]

/-- WS-ZA ZA5.4 part 14: **the free index a carve is made at** — the invoked
capability's index `idx`, rounded up so the base `regionBase + idx` is on the
carve's boundary (`carveAlignment`), as seL4's `decodeUntypedInvocation` hands
`invokeUntyped_Retype` the `alignUp(freeRef, objectSize)` base.  The bytes
skipped are left free and are never handed out by this capability, as in seL4. -/
noncomputable def alignedCarveIndex (ty : KernelObjectType) (size : Nat) (ut : UntypedObject) (idx : Nat) :
    Nat :=
  alignUpNat (ut.regionBase.toNat + idx) (carveAlignment ty size) - ut.regionBase.toNat

theorem le_alignedCarveIndex (ty : KernelObjectType) (size : Nat) (ut : UntypedObject)
    (idx : Nat) : idx ≤ alignedCarveIndex ty size ut idx := by
  have := le_alignUpNat (ut.regionBase.toNat + idx) (carveAlignment ty size)
  unfold alignedCarveIndex; omega

/-- **The rounded index is aligned**, for every kind and every capability index —
which is why the carve asks no alignment question of the caller. -/
theorem carveBaseAligned_alignedCarveIndex (ty : KernelObjectType) (size : Nat)
    (ut : UntypedObject) (idx : Nat) (hSize : requiresSizeAlignment ty = true → size ≠ 0) :
    carveBaseAligned ty size ut (alignedCarveIndex ty size ut idx) = true := by
  have hle := le_alignUpNat (ut.regionBase.toNat + idx) (carveAlignment ty size)
  have hEq : ut.regionBase.toNat + alignedCarveIndex ty size ut idx =
      alignUpNat (ut.regionBase.toNat + idx) (carveAlignment ty size) := by
    unfold alignedCarveIndex; omega
  unfold carveBaseAligned allocationBasePageAligned
  rw [hEq]
  by_cases hP : requiresPageAlignment ty = true
  · have h := alignUpNat_mod (ut.regionBase.toNat + idx) (carveAlignment ty size)
      (by simp [carveAlignment, hP])
    have hc : carveAlignment ty size = 4096 := by simp [carveAlignment, hP]
    simp only [carveAlignment, hP, ↓reduceIte] at h
    simp [hP, hc, h]
  · by_cases hS : requiresSizeAlignment ty = true
    · have h := alignUpNat_mod (ut.regionBase.toNat + idx) (carveAlignment ty size)
        (by simp [carveAlignment, hP, hS, hSize hS])
      have hc : carveAlignment ty size = size := by simp [carveAlignment, hP, hS]
      simp only [carveAlignment, hP, hS, Bool.false_eq_true, ↓reduceIte] at h
      simp [hP, hS, hc, h]
    · simp [hP, hS]

/-- A page kind's carve base is aligned exactly when it is on a page. -/
theorem carveBaseAligned_of_page {ty : KernelObjectType} (h : requiresPageAlignment ty = true)
    (size : Nat) (ut : UntypedObject) (idx : Nat) :
    carveBaseAligned ty size ut idx = allocationBasePageAligned ut idx := by
  simp [carveBaseAligned, h]

-- ============================================================================
-- The object identifier's extent stays inside the physical address space
-- ============================================================================

/-- `n` rounded up to a multiple of `a` is `n` plus the distance to the next multiple. -/
theorem alignUpNat_eq_add (n a : Nat) (ha : 0 < a) :
    alignUpNat n a = n + (if n % a = 0 then 0 else a - n % a) := by
  unfold alignUpNat
  rw [ite_eq_right (by omega)]
  have hdm := Nat.div_add_mod n a
  have hlt := Nat.mod_lt n ha
  generalize n / a = q at hdm
  generalize n % a = r at hdm hlt ⊢
  subst hdm
  split
  · subst_vars
    have : (a * q + 0 + a - 1) / a = q := by
      rw [show a * q + 0 + a - 1 = (a - 1) + q * a by rw [Nat.mul_comm]; omega,
        Nat.add_mul_div_right _ _ ha, Nat.div_eq_of_lt (by omega)]; omega
    rw [this, Nat.mul_comm]; omega
  · have : (a * q + r + a - 1) / a = q + 1 := by
      rw [show a * q + r + a - 1 = (r - 1) + (q + 1) * a by rw [Nat.add_mul, Nat.mul_comm]; omega,
        Nat.add_mul_div_right _ _ ha, Nat.div_eq_of_lt (by omega)]; omega
    rw [this, Nat.add_mul, Nat.mul_comm]; omega

/-- The bytes from `b + i` up to the next multiple of `a` (none when `a` is 0),
read in words without overflow: the two remainders are added modulo `a`. -/
@[inline] def carvePadWord (b i a : UInt64) : UInt64 :=
  if a = 0 then 0 else
  let x := b % a
  let y := i % a
  let r := if a - x ≤ y then y - (a - x) else x + y
  if r = 0 then 0 else a - r

theorem carvePadWord_toNat (b i a : UInt64) :
    (carvePadWord b i a).toNat = alignUpNat (b.toNat + i.toNat) a.toNat - (b.toNat + i.toNat) := by
  unfold carvePadWord
  by_cases ha : a = 0
  · subst ha; simp [alignUpNat]
  · have ha' : 0 < a.toNat := by
      have : a.toNat ≠ 0 := fun h => ha (UInt64.toNat_inj.mp (by simpa using h))
      omega
    rw [ite_eq_right ha, alignUpNat_eq_add _ _ ha']
    have hx : (b % a).toNat = b.toNat % a.toNat := UInt64.toNat_mod b a
    have hy : (i % a).toNat = i.toNat % a.toNat := UInt64.toNat_mod i a
    have hxl : b.toNat % a.toNat < a.toNat := Nat.mod_lt _ ha'
    have hyl : i.toNat % a.toNat < a.toNat := Nat.mod_lt _ ha'
    have haw := a.toNat_lt
    -- the word remainder of the sum
    have hxa : b % a ≤ a := UInt64.le_iff_toNat_le.mpr (by omega)
    have hax : (a - b % a).toNat = a.toNat - b.toNat % a.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hxa, hx]
    have hr : (if a - b % a ≤ i % a then i % a - (a - b % a) else b % a + i % a).toNat =
        (b.toNat + i.toNat) % a.toNat := by
      rw [Nat.add_mod]
      generalize hX : b.toNat % a.toNat = X at hx hxl hax ⊢
      generalize hY : i.toNat % a.toNat = Y at hy hyl ⊢
      split
      · rename_i h
        have h' := UInt64.le_iff_toNat_le.mp h
        rw [hax, hy] at h'
        rw [UInt64.toNat_sub_of_le _ _ h, hax, hy]
        have hge : a.toNat ≤ X + Y := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        omega
      · rename_i h
        have h' : ¬ (a - b % a).toNat ≤ (i % a).toNat := fun h2 => h (UInt64.le_iff_toNat_le.mpr h2)
        rw [hax, hy] at h'
        rw [UInt64.toNat_add, hx, hy, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only
    generalize hR : (if a - b % a ≤ i % a then i % a - (a - b % a) else b % a + i % a) = R at hr
    rw [← hr]
    have hRl : R.toNat < a.toNat := by rw [hr]; exact Nat.mod_lt _ ha'
    by_cases h0 : R = 0
    · subst h0; simp
    · have h0' : R.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp (by simpa using h))
      rw [ite_eq_right h0, ite_eq_right h0', UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
      omega

/-- `carveAlignment` at a size word. -/
@[inline] def carveAlignmentWord (ty : KernelObjectType) (size : UInt64) : UInt64 :=
  if requiresPageAlignment ty then 4096
  else if requiresSizeAlignment ty then size
  else 1

theorem carveAlignmentWord_toNat (ty : KernelObjectType) {size : Nat} (h : size < 2 ^ 64) :
    (carveAlignmentWord ty (UInt64.ofNat size)).toNat = carveAlignment ty size := by
  unfold carveAlignmentWord carveAlignment
  split
  · rfl
  · split
    · exact UInt64.toNat_ofNat_of_lt' h
    · rfl

/-- **Whether `count` objects of `size` bytes of kind `ty` fit in `ut` from free
index word `idx`** rounded up to their boundary, read in words: the size and the
count each a word, the index inside the region, the padding to the boundary
inside what is left, and the objects inside what is left past it — a division,
so no product of two words is formed (`carveFits_eq`). -/
@[inline] def carveFits (ty : KernelObjectType) (size count : Nat) (ut : UntypedObject)
    (idx : UInt64) : Bool :=
  decide (size < 2 ^ 64) && decide (count < 2 ^ 64) &&
  (let s := UInt64.ofNat size
   let c := UInt64.ofNat count
   let r := ut.regionSizeWord
   let pad := carvePadWord ut.regionBase.word idx (carveAlignmentWord ty s)
   s != 0 && c != 0 && idx ≤ r && pad ≤ r - idx && c ≤ (r - idx - pad) / s)

@[simp] theorem carveFits_eq (ty : KernelObjectType) (size count : Nat) (ut : UntypedObject)
    (idx : UInt64) :
    carveFits ty size count ut idx =
      ut.canAllocate (alignedCarveIndex ty size ut idx.toNat) (count * size) := by
  unfold carveFits UntypedObject.canAllocate alignedCarveIndex
  have hR := ut.regionSize_lt
  have hI := idx.toNat_lt
  by_cases hS : size < 2 ^ 64
  · by_cases hC : count < 2 ^ 64
    · simp only [hS, hC, decide_true, Bool.true_and]
      have hs : (UInt64.ofNat size).toNat = size := UInt64.toNat_ofNat_of_lt' hS
      have hc : (UInt64.ofNat count).toNat = count := UInt64.toNat_ofNat_of_lt' hC
      have hP := carvePadWord_toNat ut.regionBase.word idx (carveAlignmentWord ty (UInt64.ofNat size))
      rw [carveAlignmentWord_toNat ty hS] at hP
      have hLe := le_alignUpNat (ut.regionBase.word.toNat + idx.toNat) (carveAlignment ty size)
      generalize carvePadWord ut.regionBase.word idx (carveAlignmentWord ty (UInt64.ofNat size)) = pad at hP ⊢
      have hbase : ut.regionBase.toNat = ut.regionBase.word.toNat := rfl
      rw [hbase]
      generalize alignUpNat (ut.regionBase.word.toNat + idx.toNat) (carveAlignment ty size) = U at hP hLe ⊢
      have hRw : ut.regionSize = ut.regionSizeWord.toNat := rfl
      rw [hRw] at hR ⊢
      generalize ut.regionSizeWord = r at hR ⊢
      generalize UInt64.ofNat size = s at hs ⊢
      generalize UInt64.ofNat count = c at hc ⊢
      subst hs hc
      -- both sides as statements about the words' values
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, gt_iff_lt]
      constructor
      · rintro ⟨⟨⟨⟨hs0, hc0⟩, hir⟩, hpr⟩, hcd⟩
        have hs0' : s.toNat ≠ 0 := fun h => hs0 (UInt64.toNat_inj.mp (by simpa using h))
        have hc0' : c.toNat ≠ 0 := fun h => hc0 (UInt64.toNat_inj.mp (by simpa using h))
        have hir' := UInt64.le_iff_toNat_le.mp hir
        have hpr' := UInt64.le_iff_toNat_le.mp hpr
        rw [UInt64.toNat_sub_of_le _ _ hir] at hpr'
        have hcd' := UInt64.le_iff_toNat_le.mp hcd
        rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ hpr, UInt64.toNat_sub_of_le _ _ hir] at hcd'
        have hmul := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hs0')).mp hcd'
        refine ⟨Nat.mul_pos (Nat.pos_of_ne_zero hc0') (Nat.pos_of_ne_zero hs0'), ?_⟩
        omega
      · rintro ⟨hpos, hfit⟩
        have hs0' : 0 < s.toNat := Nat.pos_of_mul_pos_left hpos
        have hc0' : 0 < c.toNat := Nat.pos_of_mul_pos_right hpos
        have hcs : c.toNat ≤ c.toNat * s.toNat := Nat.le_mul_of_pos_right _ hs0'
        have hir : idx ≤ r := UInt64.le_iff_toNat_le.mpr (by omega)
        have hpr : pad ≤ r - idx := UInt64.le_iff_toNat_le.mpr (by
          rw [UInt64.toNat_sub_of_le _ _ hir]; omega)
        refine ⟨⟨⟨⟨fun h => by subst h; simp at hs0', fun h => by subst h; simp at hc0'⟩, hir⟩, hpr⟩, ?_⟩
        apply UInt64.le_iff_toNat_le.mpr
        rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ hpr, UInt64.toNat_sub_of_le _ _ hir]
        exact (Nat.le_div_iff_mul_le hs0').mpr (by omega)
    · simp only [hC, decide_false, Bool.and_false, Bool.false_and]
      symm
      rw [Bool.eq_false_iff]
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hsz : 0 < size := Nat.pos_of_mul_pos_left h.1
      have : count ≤ count * size := Nat.le_mul_of_pos_right _ hsz
      omega
  · simp only [hS, decide_false, Bool.false_and]
    symm
    rw [Bool.eq_false_iff]
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : 0 < count := Nat.pos_of_mul_pos_right h.1
    have : size ≤ count * size := Nat.le_mul_of_pos_left _ hc
    omega

/-- **`carveFits` at a size held as a word** (WS-UC UC7): `s` is the size's
word and `fits` whether the size is below `2 ^ 64`, so the size's number is
never formed; a size past the word fits nothing (`carveFitsWord_eq`). -/
@[inline] def carveFitsWord (ty : KernelObjectType) (fits : Bool) (s : UInt64) (count : Nat)
    (ut : UntypedObject) (idx : UInt64) : Bool :=
  fits && decide (count < 2 ^ 64) &&
  (let c := UInt64.ofNat count
   let r := ut.regionSizeWord
   let pad := carvePadWord ut.regionBase.word idx (carveAlignmentWord ty s)
   s != 0 && c != 0 && idx ≤ r && pad ≤ r - idx && c ≤ (r - idx - pad) / s)

theorem carveFitsWord_eq (ty : KernelObjectType) (size count : Nat) (ut : UntypedObject)
    (idx : UInt64) (fits : Bool) (s : UInt64) (hf : fits = decide (size < 2 ^ 64))
    (hs : size < 2 ^ 64 → s = UInt64.ofNat size) :
    carveFitsWord ty fits s count ut idx = carveFits ty size count ut idx := by
  subst hf
  unfold carveFitsWord carveFits
  by_cases h : size < 2 ^ 64
  · rw [hs h]
  · simp only [h, decide_false, Bool.false_and]

/-- **The allocation-size check at a size held as a word**: `size <
objectTypeAllocSize ty` read off the size's word `s` and whether it fits. -/
theorem allocSizeBelow_word (ty : KernelObjectType) (size : Nat) (fits : Bool) (s : UInt64)
    (hf : fits = decide (size < 2 ^ 64)) (hs : size < 2 ^ 64 → s = UInt64.ofNat size) :
    (fits && decide (s < UInt64.ofNat (objectTypeAllocSize ty))) =
      decide (size < objectTypeAllocSize ty) := by
  subst hf
  have hA : objectTypeAllocSize ty < 2 ^ 64 := by cases ty <;> decide
  by_cases h : size < 2 ^ 64
  · rw [hs h]
    simp only [h, decide_true, Bool.true_and, UInt64.lt_iff_toNat_lt,
      UInt64.toNat_ofNat_of_lt' h, UInt64.toNat_ofNat_of_lt' hA]
  · simp only [h, decide_false, Bool.false_and]
    exact (decide_eq_false (by omega)).symm

/-- `alignedCarveIndexWord` at a size word. -/
@[inline] def alignedCarveIndexAt (ty : KernelObjectType) (size : UInt64) (ut : UntypedObject)
    (idx : UInt64) : UInt64 :=
  idx + carvePadWord ut.regionBase.word idx (carveAlignmentWord ty size)

/-- `alignedCarveIndex` as a word: the free index word plus the padding to the
carve's boundary.  It is the index itself wherever the carve fits
(`alignedCarveIndexWord_toNat`), which is the only place a carve is made. -/
@[inline] def alignedCarveIndexWord (ty : KernelObjectType) (size : Nat) (ut : UntypedObject)
    (idx : UInt64) : UInt64 :=
  alignedCarveIndexAt ty (UInt64.ofNat size) ut idx

/-- A carve that fits has a size below the word's width. -/
theorem carveFits_size_lt {ty : KernelObjectType} {size count : Nat}
    {ut : UntypedObject} {idx : UInt64} (h : carveFits ty size count ut idx = true) :
    size < 2 ^ 64 := by
  unfold carveFits at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem alignedCarveIndexWord_toNat {ty : KernelObjectType} {size count : Nat}
    {ut : UntypedObject} {idx : UInt64} (h : carveFits ty size count ut idx = true) :
    (alignedCarveIndexWord ty size ut idx).toNat = alignedCarveIndex ty size ut idx.toNat := by
  unfold carveFits at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hS, -⟩, ⟨⟨⟨⟨-, -⟩, hir⟩, hpr⟩, -⟩⟩ := h
  unfold alignedCarveIndexWord alignedCarveIndexAt alignedCarveIndex
  have hP := carvePadWord_toNat ut.regionBase.word idx (carveAlignmentWord ty (UInt64.ofNat size))
  rw [carveAlignmentWord_toNat ty hS] at hP
  have hLe := le_alignUpNat (ut.regionBase.word.toNat + idx.toNat) (carveAlignment ty size)
  have hir' := UInt64.le_iff_toNat_le.mp hir
  have hpr' := UInt64.le_iff_toNat_le.mp hpr
  rw [UInt64.toNat_sub_of_le _ _ hir] at hpr'
  have hR := ut.regionSizeWord.toNat_lt
  have hb : ut.regionBase.toNat = ut.regionBase.word.toNat := rfl
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), hb]
  omega

/-- The largest extent any object kind has: a page table's or a root's
16 KiB. -/
def maxObjectAllocSize : Nat := 2 ^ 14

theorem objectTypeAllocSize_le_max (ty : KernelObjectType) :
    objectTypeAllocSize ty ≤ maxObjectAllocSize := by
  cases ty <;> simp [objectTypeAllocSize, maxObjectAllocSize, SeLe4n.pageBytes]

/-- Whether every extent `[childId × size, + size)` an identifier names (`size`
the `objectTypeAllocSize` of any kind) lies inside the machine's physical
address space: `(childId + 1) × maxObjectAllocSize ≤ 2 ^ width`,
compared as `childId < 2 ^ width / maxObjectAllocSize` so a refused identifier
is never multiplied out.  An object is memory, so its extent is a physical
range; an extent past the address width names no memory. -/
noncomputable def objectIdInAddressSpace (ms : MachineState) (childId : SeLe4n.ObjId) : Bool :=
  childId.toNat < 2 ^ ms.physicalAddressWidth / maxObjectAllocSize

/-- `objectIdInAddressSpace` as compiled: the id's word shifted right by the
address width less the largest extent's fourteen bits, so no number is
formed. -/
def objectIdInAddressSpaceImpl (ms : MachineState) (childId : SeLe4n.ObjId) : Bool :=
  let w := ms.physicalAddressWidth
  if w < 14 then false
  else if w < 78 then childId.word64 >>> (w.toUInt64 - 14) == 0
  else true

@[csimp] theorem objectIdInAddressSpace_eq_impl :
    @objectIdInAddressSpace = @objectIdInAddressSpaceImpl := by
  funext ms childId
  unfold objectIdInAddressSpace objectIdInAddressSpaceImpl
  dsimp only
  generalize ms.physicalAddressWidth = w
  rw [show maxObjectAllocSize = 2 ^ 14 from rfl]
  by_cases h1 : w < 14
  · rw [ite_eq_left h1, Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) h1)]
    simp
  rw [ite_eq_right h1, Nat.pow_div (by omega) (by omega)]
  by_cases h2 : w < 78
  · have hw : w.toUInt64.toNat = w := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hs : (w.toUInt64 - 14).toNat = w - 14 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hw]; simp; omega)), hw]
      rfl
    have hp := Nat.pow_pos (n := w - 14) (show 0 < 2 by omega)
    rw [ite_eq_left h2, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj,
      UInt64.toNat_shiftRight, hs, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow,
      UInt64.toNat_zero, Nat.div_eq_zero_iff]
    show childId.word.toNat < 2 ^ (w - 14) ↔ _
    rw [SeLe4n.ObjId.word64_toNat]; omega
  · rw [ite_eq_right h2, decide_eq_true_eq]
    exact Nat.lt_of_lt_of_le childId.word.toNat_lt
      (Nat.pow_le_pow_right (by omega) (by omega))

theorem objectIdInAddressSpace_extent (ms : MachineState) (childId : SeLe4n.ObjId)
    (h : objectIdInAddressSpace ms childId = true) (ty : KernelObjectType) :
    childId.toNat * objectTypeAllocSize ty + objectTypeAllocSize ty ≤
      2 ^ ms.physicalAddressWidth := by
  have hPos : 0 < maxObjectAllocSize := by simp [maxObjectAllocSize]
  have hLt : childId.toNat < 2 ^ ms.physicalAddressWidth / maxObjectAllocSize := by
    simpa [objectIdInAddressSpace] using h
  have hLe : (childId.toNat + 1) * maxObjectAllocSize ≤ 2 ^ ms.physicalAddressWidth :=
    (Nat.le_div_iff_mul_le hPos).mp hLt
  have hTy : (childId.toNat + 1) * objectTypeAllocSize ty ≤ 2 ^ ms.physicalAddressWidth :=
    Nat.le_trans (Nat.mul_le_mul_left _ (objectTypeAllocSize_le_max ty)) hLe
  rw [Nat.succ_mul] at hTy
  exact hTy

/-- `retypeFreeIndex` as the capability's word: its free index word, or 0.
The index read in words, so the carve's checks and its bytes-left payload share
one read. -/
@[inline] def retypeFreeIndexWord (st : SystemState) (authority : CSpaceAddr) (cap : Capability) :
    UInt64 :=
  if hasCdtChildren st authority then cap.freeIndexWord else 0

/-- WS-ZA ZA5.4 part 41: **the free index a carve through `authority` starts
from** — seL4's `decodeUntypedInvocation`: a capability with no derivation child
(`hasCdtChildren`, seL4's `ensureNoChildren`) is treated as reset, so the carve
starts at 0; one with a child starts at its own free index (`capFreeIndex`).  The
carve then rounds it up to its boundary (`alignedCarveIndex`). -/
@[inline] def retypeFreeIndex (st : SystemState) (authority : CSpaceAddr) (cap : Capability) :
    Nat :=
  (retypeFreeIndexWord st authority cap).toNat

@[simp] theorem retypeFreeIndexWord_toNat (st : SystemState) (authority : CSpaceAddr) (cap : Capability) :
    (retypeFreeIndexWord st authority cap).toNat = retypeFreeIndex st authority cap := rfl

/-- The free index a carve starts from, read as its cases. -/
theorem retypeFreeIndex_eq_ite (st : SystemState) (authority : CSpaceAddr) (cap : Capability) :
    retypeFreeIndex st authority cap = if hasCdtChildren st authority then cap.freeIndex else 0 := by
  unfold retypeFreeIndex retypeFreeIndexWord; split <;> rfl

/-- WS-ZA ZA5.4 part 41: **the reset's refusal, asked by the carve** — a carve
through a capability with no derivation child resets the untyped (seL4 resets
inside `Untyped_Retype`; the model has no separate reset since WS-SX SX7.1), and
the reset refuses while an object of the untyped's id range has outlived its last
capability (`strandedAt`): a carve from 0 would hand its memory out again.  Every
other object the untyped was carved into has a capability, which is derived from
this one, so an untyped the reset admits holds none
(`kids_nil_of_reset`). -/
@[inline] def retypeResetAdmitted (st : SystemState) (authority : CSpaceAddr)
    (untypedId : SeLe4n.ObjId) : Bool :=
  hasCdtChildren st authority || !strandedAt st.idPools untypedId

/-- With the reset admitted, the carve starts either at the capability's index or
at 0 over an untyped with no stranded object. -/
theorem retypeFreeIndex_cases {st : SystemState} {authority : CSpaceAddr} {cap : Capability}
    {untypedId : SeLe4n.ObjId} (h : retypeResetAdmitted st authority untypedId = true) :
    (hasCdtChildren st authority = true ∧ retypeFreeIndex st authority cap = cap.freeIndex) ∨
    (hasCdtChildren st authority = false ∧ strandedAt st.idPools untypedId = false ∧
      retypeFreeIndex st authority cap = 0) := by
  unfold retypeResetAdmitted at h
  rw [retypeFreeIndex_eq_ite]
  cases hC : hasCdtChildren st authority
  · rw [hC, Bool.false_or, Bool.not_eq_true'] at h
    exact Or.inr ⟨rfl, h, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- WS-ZA ZA5.4: `storedState` as compiled: `storeObjectImpl`'s branches read as
states, so the store's result is never built. -/
@[inline] def storedStateImpl (id : SeLe4n.ObjId) (obj : KernelObject) (st : SystemState) :
    SystemState :=
  if storeLeavesIndexAndTypes st id obj.objectType then withObjectWritten st id obj
  else if storeIsFresh st id then storeFresh st id obj
  else match storeObjectImpl id obj st with
    | .ok ((), st') => st'
    | .error _ => st

@[csimp] theorem storedState_eq_impl : @storedState = @storedStateImpl := by
  funext id obj st
  unfold storedState storedStateImpl
  rw [storeObject_eq_impl]
  unfold storeObjectImpl storeObjectRekinded
  by_cases h1 : storeLeavesIndexAndTypes st id obj.objectType = true
  · simp only [h1, ↓reduceIte, withObjectWritten]
  · by_cases h2 : storeIsFresh st id = true
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

/-- WS-UC UC6: **`storedState` at an id with a slot** (`id.val <
st.objects.capacity`): `storeObjectImpl`'s branches, each writing the object
table without growing it (a present id through `storeObjectPresent`), so a
carve, which holds the slot from its admission
(`CarveRequest.heapAdmitted`'s `fits`), reaches no growing write
(`storedState_eq_room`).  Since WS-UC UC10.3 no compiled carve stores a
built object through it: every carve stores the cell its builder made
(`storedCellStateRoom`), and this is the form the proofs read. -/
noncomputable def storedStateRoom (id : SeLe4n.ObjId) (obj : KernelObject) (st : SystemState)
    (_h : id.val < st.objects.capacity) : SystemState :=
  if storeLeavesIndexAndTypes st id obj.objectType then withObjectWritten st id obj
  else if hF : storeIsFresh st id then
    withFreshBookkeeping (withObjectWritten st id obj) id obj.objectType
  else match storeObjectPresent id obj st (isSome_of_not_storeIsFresh hF) with
    | .ok ((), st') => st'
    | .error _ => st

/-- WS-UC UC9: **`storedStateRoom` of a cell**: the same store, writing the
cell it is handed into the slot (`withCellWritten`), so a carve's cell, built in
its untyped's range, is stored as it is rather than boxed again. -/
@[inline] def storedCellStateRoom (id : SeLe4n.ObjId) (cell : Option KernelObject)
    (st : SystemState) (h : id.val < st.objects.capacity) : SystemState :=
  match cell with
  | some obj =>
    if storeLeavesIndexAndTypes st id obj.objectType then withCellWritten st id cell
    else if hF : storeIsFresh st id then
      withFreshBookkeeping (withCellWritten st id cell) id obj.objectType
    else match storeObjectPresent id obj st (isSome_of_not_storeIsFresh hF) with
      | .ok ((), st') => st'
      | .error _ => st
  | none => let _ := h; st

/-- A `some` cell's store is the object's. -/
@[simp] theorem storedCellStateRoom_some (id : SeLe4n.ObjId) (obj : KernelObject)
    (st : SystemState) (h : id.val < st.objects.capacity) :
    storedCellStateRoom id (some obj) st h = storedStateRoom id obj st h := rfl

/-- WS-UC UC6: a store at an id with a slot is the no-growth store. -/
theorem storedState_eq_room {id : SeLe4n.ObjId} {obj : KernelObject} {st : SystemState}
    (h : id.val < st.objects.capacity) : storedState id obj st = storedStateRoom id obj st h := by
  rw [storedState_eq_impl]
  unfold storedStateImpl storedStateRoom
  have hW : withObjectInserted st id obj = withObjectWritten st id obj := by
    unfold withObjectInserted withObjectWritten
    rw [SeLe4n.Model.ObjectStore.insert_eq_insertNoResize_of_room _ _ _ h]
  by_cases h1 : storeLeavesIndexAndTypes st id obj.objectType = true
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : storeIsFresh st id = true
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, dite_true, storeFresh, hW]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, dite_false, storeObjectPresent_eq,
        storeObject_eq_impl]

/-- WS-ZA ZA5.4: **the carve's refusals** for an untyped `ut` at
`untypedId`, the authority capability `authCap` already read from the slot
`authCnode`/`authSlot`, read before any write; the carve is at the index it
starts from (`retypeFreeIndex`: `authCap`'s free index, or 0 through a slot with
no derivation child) rounded up to the carve's boundary (`alignedCarveIndex`).
The new object enters as its type `ty` alone, so the check builds no object, and
the slot as its two words, so no slot reference is built. -/
noncomputable def untypedStageAdmitted (st : SystemState) (authCnode : SeLe4n.ObjId)
    (authSlot : SeLe4n.Slot) (authCap : Capability)
    (untypedId childId : SeLe4n.ObjId) (ty : KernelObjectType) (size : Nat)
    (ut : UntypedObject) : Bool :=
  !(ut.isDevice && !ty.deviceBackable) &&
  objectIdInAddressSpace st.machine childId &&
  !decide (size < objectTypeAllocSize ty) &&
  untypedRetypeAuthority authCap untypedId &&
  retypeResetAdmitted st { cnode := authCnode, slot := authSlot } untypedId &&
  carveFits ty size 1 ut (retypeFreeIndexWord st { cnode := authCnode, slot := authSlot } authCap)

/-- `untypedStageAdmitted` on what it asks of the authority capability: whether
it names the untyped, and its free index; the size is its word `s` and whether
it fits one (`fits`, WS-UC UC7), so no number is formed. -/
def untypedStageAdmittedW (st : SystemState) (authCnode : SeLe4n.ObjId)
    (authSlot : SeLe4n.Slot) (names : Bool) (freeIndex : UInt64)
    (untypedId childId : SeLe4n.ObjId) (ty : KernelObjectType) (fits : Bool) (s : UInt64)
    (ut : UntypedObject) : Bool :=
  !(ut.isDevice && !ty.deviceBackable) &&
  objectIdInAddressSpace st.machine childId &&
  !(fits && decide (s < UInt64.ofNat (objectTypeAllocSize ty))) &&
  names &&
  retypeResetAdmitted st { cnode := authCnode, slot := authSlot } untypedId &&
  carveFitsWord ty fits s 1 ut
    (if hasCdtChildren st { cnode := authCnode, slot := authSlot } then freeIndex else 0)

/-- `untypedStageAdmitted` as compiled. -/
@[inline] def untypedStageAdmittedImpl (st : SystemState) (authCnode : SeLe4n.ObjId)
    (authSlot : SeLe4n.Slot) (authCap : Capability)
    (untypedId childId : SeLe4n.ObjId) (ty : KernelObjectType) (size : Nat)
    (ut : UntypedObject) : Bool :=
  untypedStageAdmittedW st authCnode authSlot (untypedRetypeAuthority authCap untypedId)
    authCap.freeIndexWord untypedId childId ty (decide (size < 2 ^ 64)) (UInt64.ofNat size) ut

@[csimp] theorem untypedStageAdmitted_eq_impl :
    @untypedStageAdmitted = @untypedStageAdmittedImpl := by
  funext st authCnode authSlot authCap untypedId childId ty size ut
  unfold untypedStageAdmitted untypedStageAdmittedImpl untypedStageAdmittedW
  rw [allocSizeBelow_word ty size _ _ rfl (fun _ => rfl),
    carveFitsWord_eq ty size 1 ut _ _ _ rfl (fun _ => rfl)]
  rfl

/-- **The stage's checks at a size held as a word** are its checks at the size
(`fits` whether it is below `2 ^ 64`, `s` its word wherever it is). -/
theorem untypedStageAdmittedW_size (st : SystemState) (authCnode : SeLe4n.ObjId)
    (authSlot : SeLe4n.Slot) (authCap : Capability) (untypedId childId : SeLe4n.ObjId)
    (ty : KernelObjectType) (size : Nat) (fits : Bool) (s : UInt64) (ut : UntypedObject)
    (hf : fits = decide (size < 2 ^ 64)) (hs : size < 2 ^ 64 → s = UInt64.ofNat size) :
    untypedStageAdmittedW st authCnode authSlot (untypedRetypeAuthority authCap untypedId)
        authCap.freeIndexWord untypedId childId ty fits s ut =
      untypedStageAdmitted st authCnode authSlot authCap untypedId childId ty size ut := by
  rw [untypedStageAdmitted_eq_impl]
  unfold untypedStageAdmittedImpl untypedStageAdmittedW
  rw [allocSizeBelow_word ty size fits s hf hs, allocSizeBelow_word ty size _ _ rfl (fun _ => rfl),
    carveFitsWord_eq ty size 1 ut _ fits s hf hs, carveFitsWord_eq ty size 1 ut _ _ _ rfl (fun _ => rfl)]

/-- WS-ZA ZA5.4: **the carve's writes**: the new object stored at its id, and
the authority capability's free index advanced past it in its slot.  The untyped
object is not written: what it was carved into is recorded in proofs alone, when
the child's capability is derived (`SystemState.recordCarve`). -/
@[inline] noncomputable def untypedStageWrites (authority : CSpaceAddr) (idx : Nat)
    (childId : SeLe4n.ObjId) (newObj : KernelObject) (size : Nat) (st : SystemState) :
    SystemState :=
  setCapFreeIndex (storedState childId newObj st) authority (idx + size)

/-- WS-SX SX53.1 part 5: **a carve's child id is fresh at `st`**: it names no
object, no interrupt node and not the null id, and (WS-WQ WQ3.2) its word fits
the 32-bit thread code a ring link stores, as every id an id pool draws does
(`windowIdBound_lt_two_pow_32`).  The window proves it of every carve it makes from its
refusal and the store's bookkeeping (`RetypeWindowFrame.carveIdFresh`); the
proofs of a carve read it here, not off the carve's own checks. -/
def carveIdFresh (st : SystemState) (childId : SeLe4n.ObjId) : Prop :=
  st.objects[childId]? = none ∧
    isIrqNodeObjId InterruptLineSet.capacity childId = false ∧
    childId.word ≠ 0 ∧ childId.word.toNat < 2 ^ 32

/-- WS-SX SX53.1: **the untyped stage of a carve** — what a carve does to the
new object and the invoked capability before it scrubs and installs: the authority
slot `authority` holds `authCap`, the untyped `ut` is at `untypedId`, the stage's
checks admit it (`untypedStageAdmitted`), the child id is fresh
(`carveIdFresh`), and `st'` is the stage's writes
(`untypedStageWrites`) at the index the carve starts from rounded up to the
carve's boundary.  A relation the proofs read, not a transition: the carve
(`untypedRetypeObject`) is the only path that makes these writes, at the id the
window draws from its untyped's range. -/
def UntypedStage (authority : CSpaceAddr) (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject) (allocSize : Nat) (st st' : SystemState) : Prop :=
  ∃ (authCap : Capability) (ut : UntypedObject),
    SystemState.lookupSlotCap st authority = some authCap ∧
    st.getObject? untypedId = some (.untyped ut) ∧
    untypedStageAdmitted st authority.cnode authority.slot authCap untypedId childId
      newObj.objectType allocSize ut = true ∧
    carveIdFresh st childId ∧
    st' = untypedStageWrites authority
      (alignedCarveIndex newObj.objectType allocSize ut (retypeFreeIndex st authority authCap))
      childId newObj allocSize st

/-- The stage's checks, one by one. -/
theorem untypedStageAdmitted_parts {st : SystemState} {authority : CSpaceAddr}
    {authCap : Capability} {untypedId childId : SeLe4n.ObjId} {ty : KernelObjectType}
    {size : Nat} {ut : UntypedObject}
    (hA : untypedStageAdmitted st authority.cnode authority.slot authCap untypedId childId
      ty size ut = true) :
    (ut.isDevice = false ∨ ty.deviceBackable = true) ∧
      objectIdInAddressSpace st.machine childId = true ∧
      ¬(size < objectTypeAllocSize ty) ∧
      untypedRetypeAuthority authCap untypedId = true ∧
      retypeResetAdmitted st authority untypedId = true ∧
      ut.canAllocate (alignedCarveIndex ty size ut (retypeFreeIndex st authority authCap))
        size = true := by
  unfold untypedStageAdmitted at hA
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.and_eq_false_iff, Bool.not_eq_false'] at hA
  obtain ⟨⟨⟨⟨⟨hDev, hAddr⟩, hSize⟩, hAuth⟩, hReset⟩, hCan⟩ := hA
  rw [carveFits_eq, retypeFreeIndexWord_toNat, Nat.one_mul] at hCan
  refine ⟨?_, hAddr, hSize, hAuth, hReset, hCan⟩
  cases hD : ut.isDevice
  · exact Or.inl rfl
  · rcases hDev with h | h
    · rw [hD] at h; cases h
    · exact Or.inr h

/-- AJ2-D (M-09): **allocation freshness** — the stage's child id names no
object before the stage: every new object is created at a previously empty id,
so two typed ids of one number cannot both name live objects. -/
theorem untypedStage_childId_fresh
    (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject)
    (allocSize : Nat)
    (st st' : SystemState)
    (hOk : UntypedStage authority untypedId childId newObj allocSize st st') :
    st.objects[childId]?.isSome = false := by
  obtain ⟨_, _, _, _, _, ⟨hF, _⟩, _⟩ := hOk
  rw [hF]; rfl

/-- **The stage's child is at no null id**: seL4 places no object at the null
pointer, and a carve's id is drawn from a pool placed above 0. -/
theorem untypedStage_childId_ne_zero
    (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject)
    (allocSize : Nat)
    (st st' : SystemState)
    (hOk : UntypedStage authority untypedId childId newObj allocSize st st') :
    childId.word ≠ 0 := by
  obtain ⟨_, _, _, _, _, ⟨_, _, h0, _⟩, _⟩ := hOk
  exact h0

/-- WS-ZA ZA6.32: **the stage's child is no interrupt node**: a fresh child id
is none of the nodes' reserved ids. -/
theorem untypedStage_childId_notIrqNode
    (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject)
    (allocSize : Nat)
    (st st' : SystemState)
    (hOk : UntypedStage authority untypedId childId newObj allocSize st st') :
    isIrqNodeObjId InterruptLineSet.capacity childId = false := by
  obtain ⟨_, _, _, _, _, ⟨_, hN, _⟩, _⟩ := hOk
  exact hN

/-- WS-F2: **the stage as its constituent steps.**  WS-ZA ZA5.4 part 13: the
carve is at the authority capability's free index, and its last step advances
that index in the authority's slot; part 14: that index rounded up to the
carve's boundary (`alignedCarveIndex`); part 41: the index the carve starts
from is `retypeFreeIndex` (0 through a capability with no derivation child). -/
theorem untypedStage_ok_decompose
    (st st' : SystemState)
    (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject)
    (allocSize : Nat)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    ∃ ut cap stCh,
      st.objects[untypedId]? = some (.untyped ut) ∧
      (ut.isDevice = false ∨ newObj.objectType.deviceBackable = true) ∧
      ¬(allocSize < objectTypeAllocSize newObj.objectType) ∧
      cspaceLookupSlot authority st = .ok (cap, st) ∧
      untypedRetypeAuthority cap untypedId = true ∧
      ut.canAllocate (alignedCarveIndex newObj.objectType allocSize ut
        (retypeFreeIndex st authority cap)) allocSize = true ∧
      storeObject childId newObj st = .ok ((), stCh) ∧
      st' = setCapFreeIndex stCh authority
        (alignedCarveIndex newObj.objectType allocSize ut (retypeFreeIndex st authority cap) +
          allocSize) := by
  obtain ⟨cap, ut, hLk, hUt, hA, -, rfl⟩ := hStep
  obtain ⟨hDev, _, hSize, hAuth, _, hCan⟩ := untypedStageAdmitted_parts hA
  have hLkS : cspaceLookupSlot authority st = .ok (cap, st) := by
    unfold cspaceLookupSlot; rw [hLk]
  exact ⟨ut, cap, _, hUt, hDev, hSize, hLkS, hAuth, hCan,
    storeObject_eq_storedState _ _ _, rfl⟩

/-- AN4-G.4 (LIF-M04): **retype atomicity under sequential semantics.**
The carve's untyped stage performs two mutations back-to-back: the
fresh-object store (`storeObject childId newObj`) that materialises the child,
and the advance of the authority capability's free index
(`setCapFreeIndex`). In Lean's deterministic evaluation, these steps
collapse into a single indivisible transition from caller's perspective — there
is no observable intermediate state between them, so the two stores are
atomic at the model layer.

This witness discharges the "retype atomicity" obligation at the
sequential semantic level. On real hardware (SMP / preemption-capable
AArch64) the same atomicity must be re-established by a critical section
around the carve; the obligation is tracked for AN9-D (HAL
bracket) and AN12-B (SMP inventory confirmation — recorded as a post-1.0
hardening candidate; registered in `docs/REGISTERED_DEBT.md`
(Registered debt index, C.1)). -/
theorem untypedStage_atomicity_under_sequential_semantics
    (st st' : SystemState)
    (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject)
    (allocSize : Nat)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    ∃ stCh idx, storeObject childId newObj st = .ok ((), stCh) ∧
      st' = setCapFreeIndex stCh authority idx := by
  obtain ⟨_, _, stCh, _, _, _, _, _, _, hStoreChild, hIdx⟩ :=
    untypedStage_ok_decompose st st' authority untypedId childId newObj allocSize hStep
  exact ⟨stCh, _, hStoreChild, hIdx⟩

/-- WS-ZA ZA5.4 part 41: **a successful carve passed the reset's refusal** — the
authority slot has a derivation child, or no object of the untyped's range is
stranded. -/
theorem untypedStage_ok_resetAdmitted
    (st st' : SystemState) (authority : CSpaceAddr) (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject) (allocSize : Nat)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    ∃ ut, st.objects[untypedId]? = some (.untyped ut) ∧
      retypeResetAdmitted st authority untypedId = true := by
  obtain ⟨_, ut, _, hUt, hA, _, _⟩ := hStep
  exact ⟨ut, hUt, (untypedStageAdmitted_parts hA).2.2.2.2.1⟩

/- Local lifecycle transition helper lemmas (M4-A step 4).
These theorems keep preservation scripts focused on invariant obligations rather than
repeating transition case analysis. -/

theorem cspaceLookupSlot_ok_state_eq
    (st : SystemState)
    (addr : CSpaceAddr)
    (cap : Capability)
    (st' : SystemState)
    (hLookup : cspaceLookupSlot addr st = .ok (cap, st')) :
    st' = st := by
  unfold cspaceLookupSlot at hLookup
  cases hCap : SystemState.lookupSlotCap st addr with
  | none =>
      -- AN10-residual (R1): destructure on the typed helper.
      cases hCN : st.getCNode? addr.cnode with
      | none => simp [hCap, hCN] at hLookup
      | some _ => simp [hCap, hCN] at hLookup
  | some cap' =>
      simp [hCap] at hLookup
      exact hLookup.2.symm

/-- WS-ZA ZA5.4 part 13: **the carve's untyped stage as two stores**
from the state it was handed — the child, and the authority's CNode with the capability holding its advanced free index — for the
proofs that carry an invariant store by store.  The authority's CNode is the one
the lookup read, untouched by the child's store (a fresh id is not it). -/
theorem untypedStage_ok_stores
    (st st' : SystemState)
    (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject)
    (allocSize : Nat)
    (hObjInv : st.objects.invExt)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    ∃ ut cap stCh cn,
      st.objects[untypedId]? = some (.untyped ut) ∧
      (ut.isDevice = false ∨ newObj.objectType.deviceBackable = true) ∧
      ¬(allocSize < objectTypeAllocSize newObj.objectType) ∧
      cspaceLookupSlot authority st = .ok (cap, st) ∧
      untypedRetypeAuthority cap untypedId = true ∧
      ut.canAllocate (alignedCarveIndex newObj.objectType allocSize ut
        (retypeFreeIndex st authority cap)) allocSize = true ∧
      st.objects[authority.cnode]? = some (.cnode cn) ∧
      cn.lookup authority.slot = some cap ∧
      authority.cnode ≠ untypedId ∧ authority.cnode ≠ childId ∧
      storeObject childId newObj st = .ok ((), stCh) ∧
      stCh.objects[authority.cnode]? = some (.cnode cn) ∧
      storeObject authority.cnode
        (.cnode (cn.insert authority.slot (cap.withFreeIndex
          (alignedCarveIndex newObj.objectType allocSize ut (retypeFreeIndex st authority cap) +
            allocSize)))) stCh
        = .ok ((), st') := by
  have hFresh := untypedStage_childId_fresh authority untypedId childId newObj allocSize
    st st' hStep
  obtain ⟨ut, cap, stCh, hObj, hDev, hSz, hLk, hAuth, hAlloc, hC, rfl⟩ :=
    untypedStage_ok_decompose st st' authority untypedId childId newObj allocSize hStep
  have hL : SystemState.lookupSlotCap st authority = some cap := by
    unfold cspaceLookupSlot at hLk
    cases hq : SystemState.lookupSlotCap st authority with
    | none => rw [hq] at hLk; exfalso; revert hLk; dsimp only; split <;> simp
    | some c =>
      rw [hq] at hLk
      simp only [Except.ok.injEq, Prod.mk.injEq] at hLk
      rw [hLk.1]
  unfold SystemState.lookupSlotCap SystemState.lookupCNode at hL
  cases hO : st.objects[authority.cnode]? with
  | none => rw [hO] at hL; cases hL
  | some o =>
    rw [hO] at hL
    cases o with
    | cnode cn =>
      have hNeU : authority.cnode ≠ untypedId := by
        intro h; rw [h, hObj] at hO; cases hO
      have hNeC : authority.cnode ≠ childId := by
        intro h; rw [← h, hO] at hFresh; cases hFresh
      have hOCh : stCh.objects[authority.cnode]? = some (.cnode cn) := by
        rw [storeObject_objects_ne _ _ _ _ _ hNeC hObjInv hC, hO]
      refine ⟨ut, cap, stCh, cn, hObj, hDev, hSz, hLk, hAuth, hAlloc, rfl, hL,
        hNeU, hNeC, hC, hOCh, ?_⟩
      rw [← CNode.setFreeIndex_of_lookup hL]
      exact setCapFreeIndex_eq_storeObject hOCh
    | _ => cases hL

-- ============================================================================
-- WS-BP BP7.1 (`v0.36.5`): the untyped carve that mints frames
-- ============================================================================

/-- WS-UC UC10: **where a table's page sits in its carve**: the top page of its
16 KiB range.  The range's region header and the table's own cells are built
from the range's base up, below this page, and the page is the one the MMU
walks: a descriptor names it, the carve zeroes it, and nothing else in the
range is a page the hardware reads.  UC10's descriptor array is placed on this
same page. -/
@[irreducible] def tablePageOffset : Nat := 12288

/-- `tablePageOffset`'s word. -/
@[inline] def tablePageOffsetWord : UInt64 := 12288

/-- The offset's value, for arithmetic. -/
theorem tablePageOffset_eq : tablePageOffset = 12288 := by unfold tablePageOffset; rfl

/-- The table page's index word, as the frame builder reads it: the sum wraps as
the index's word does. -/
theorem toUInt64_add_tablePageOffset (idx : UInt64) :
    (idx.toNat + tablePageOffset).toUInt64 = idx + tablePageOffsetWord := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat, tablePageOffset, tablePageOffsetWord]

/-- The table page's index as a number, read as a word: the offset's word added
to the index's word. -/
theorem toUInt64_add_tablePageOffset_nat (idx : Nat) :
    (idx + tablePageOffset).toUInt64 = idx.toUInt64 + tablePageOffsetWord := by
  rw [← toUInt64_add_tablePageOffset]
  apply UInt64.toNat_inj.mp
  rw [tablePageOffset_eq]
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  omega

/-- **WS-BP BP7.1: the frame an untyped's next page would be.**

The page at free index `idx` — `regionBase + idx`, the invoked capability's
index (`Capability.freeIndex`) — carrying the untyped's own device flag.  One definition, read by the carve that
creates the frame and by every statement about which memory it names, so the
two cannot describe different pages.  seL4's `Untyped_Retype` places a frame at
the untyped's free pointer the same way; a device untyped yields a device frame,
which is how a driver is handed MMIO.  Inlined, so a caller that reads only the
page's base or kind builds no frame record (WS-ZA ZA5.4). -/
@[inline] def untypedNextFrame (ut : UntypedObject) (idx : Nat) : FrameObject :=
  { base := SeLe4n.PAddr.ofWord (ut.regionBase.word + idx.toUInt64)
    isDevice := ut.isDevice }

/-- **WS-BP BP7.1: the capability a carve hands back for a frame.**  Read,
write and grant — the rights a frame capability's holder can exercise (map
readable, map writable, hand the frame on).  `.retype` is absent because a
frame is not retyped; its memory returns to its untyped once its last
capability is deleted, and the next carve through the then childless untyped
capability resets it (`retypeFreeIndex`). -/
def frameCapability (frameId : SeLe4n.ObjId) : Capability :=
  (Capability.of (.object frameId) (AccessRightSet.ofList [.read, .write, .grant]))

/-- **WS-BP BP7.1: the memory write a carve performs.**  A RAM frame's page is
zeroed before any capability to it exists, so the memory a thread is handed
reveals nothing that was there before — firmware scratch, boot data, a previous
owner.  A **device** frame is not touched: its page is MMIO, where a store is a
command to a device rather than a scrub. -/
noncomputable def carveZeroFrame (st : SystemState) (frame : FrameObject) : SystemState :=
  if frame.isDevice then st
  else { st with
          machine := SeLe4n.zeroMemoryRange st.machine frame.base SeLe4n.pageBytes
          -- WS-BP BP7.2: the same scrub, owed to physical memory.
          physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
            (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage frame.base)
          physicalWritesDrained := false }

/-- **WS-BP BP7.1 slice 4 (`v0.36.8`): the size bounds of a carved untyped**, as
a power of two.  The lower bound is one page, the primitive's own
`objectTypeAllocSize .untyped` minimum: a child is placed on a multiple of its
own size (`requiresSizeAlignment .untyped`), so a child of a page or more is on
a page, and every frame carved from it can be.  The upper bound is seL4's
`seL4_MaxUntypedBits` on AArch64 (`47`), which no physical region on the first
hardware target approaches; above it the size is not a region any carve could
satisfy, and a caller asking for one is refused at the decode rather than by the
region check. -/
def minUntypedSizeBits : Nat := 12
def maxUntypedSizeBits : Nat := 47

/-- **WS-BP BP7.1 slice 4 (`v0.36.8`): the child untyped a carve of `2 ^ sizeBits`
bytes would be.**

The region at free index `idx` — `[regionBase + idx,
regionBase + idx + 2 ^ sizeBits)` — of the parent's memory kind.  The carve is
the only way a live state acquires a child untyped, so this is the only child untyped a live
state can hold.  One definition, read by the carve and by every statement
about which memory the child owns. -/
noncomputable def untypedNextChild (ut : UntypedObject) (idx : Nat) (sizeBits : Nat) : UntypedObject :=
  { regionBase := SeLe4n.PAddr.ofWord (ut.regionBase.word + idx.toUInt64)
    regionSizeWord := 1 <<< sizeBits.toUInt64
    isDevice := ut.isDevice }

/-- **The child's size is `2 ^ sizeBits`**, below the word's width. -/
theorem untypedNextChild_regionSize (ut : UntypedObject) (idx : Nat)
    {sizeBits : Nat} (h : sizeBits < 64) :
    (untypedNextChild ut idx sizeBits).regionSize = 2 ^ sizeBits := by
  show ((1 : UInt64) <<< sizeBits.toUInt64).toNat = 2 ^ sizeBits
  rw [UInt64.toNat_shiftLeft]
  have h1 : (sizeBits.toUInt64).toNat % 64 = sizeBits := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  rw [h1, UInt64.toNat_one, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **WS-BP BP7.1 slice 4: the capability a carve hands back for a child
untyped.**  Read, write and retype — the rights the boot hands the root task for
its own untypeds (`rpi5RootTaskUntypeds`), so a carved untyped is exactly as
usable as a boot one.  Carving from the child asks no right of this
capability (`untypedRetypeAuthority` asks only that it name the untyped, as
seL4's `decodeUntypedInvocation` asks none). -/
noncomputable def untypedCapability (untypedId : SeLe4n.ObjId) : Capability :=
  (Capability.of (.object untypedId) (AccessRightSet.ofList [.read, .write, .retype]))

/-- **WS-ZA ZA5.4 part 14: the capability a carve hands back for a kernel
object** — seL4's `seL4_AllRights` (read, write, grant and grant-reply), the
rights `createNewObjects` gives every capability it makes.  `.retype` is not a
right in seL4 and here authorises only an invocation of an untyped, so a kernel
object's capability does not carry it. -/
def kernelObjectRights : AccessRightSet := AccessRightSet.ofList [.read, .write, .grant, .grantReply]

/-- The capability a carve hands back for a kernel object it made: the object,
with `kernelObjectRights`. -/
noncomputable def kernelObjectCapability (childId : SeLe4n.ObjId) : Capability :=
  (Capability.of (.object childId) kernelObjectRights)

/-- WS-UC UC7 (D5): a CNode slot's charged size, 256 bytes: a slot is a
capability's eight words, its derivation links and its occupancy (144 bytes of
arrays) and its share of the range header, rounded up to a power of two.  A
CNode of `r` radix bits is `2 ^ (r + cnodeSlotBits)` bytes.  seL4's slot is
32 bytes (`seL4_SlotBits` 5). -/
def cnodeSlotBits : Nat := 8

/-- The CNode radix a carve accepts: at least one bit (seL4 refuses a
zero-size CNode), and small enough that the CNode is no larger than the largest
untyped (`maxUntypedSizeBits`). -/
def minCNodeRadixBits : Nat := 1
def maxCNodeRadixBits : Nat := maxUntypedSizeBits - cnodeSlotBits

/-- The largest radix the carve accepts is within the CSpace depth bound, so a
CNode request the decode builds carries its bound (`CarveRequest.cnode`). -/
theorem maxCNodeRadixBits_le_maxCSpaceDepth : maxCNodeRadixBits ≤ maxCSpaceDepth := by decide

/-- The scheduling-context sizes a carve accepts, as powers of two: from 512
bytes (WS-UC UC7, D7: the context's cells and its range header; seL4's
`seL4_MinSchedContextBits` is 7) to the largest untyped. -/
def minSchedContextSizeBits : Nat := 9

/-- **WS-ZA ZA5.4 part 14: the thread a carve makes** — seL4's `createObject`
for `seL4_TCBObject`: inactive, at priority 0 with maximum controlled priority 0,
in the creating core's current domain (`ksCurDomain`) and with the creating
core as its affinity (`getCurrentCPUIndex`), no fault handler, no bound
notification, no scheduling context, and all three space slots empty
(`tcbCTable`, `tcbVTable` and `tcbBuffer` hold null capabilities).  Its identity is the id it
is stored at. -/
def carvedTcb (childId : SeLe4n.ObjId) (domain : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) : TCB :=
  { tid := SeLe4n.ThreadId.ofObjId childId
    priority := SeLe4n.Priority.ofNat 0
    maxControlledPriority := SeLe4n.Priority.ofNat 0
    domain := domain
    cpuAffinity := some core
    ipcBuffer := SeLe4n.VAddr.ofNat 0 }

/-- **WS-ZA ZA5.4 part 14: the CNode a carve makes** — `2 ^ radixBits` empty
slots, no guard, resolving exactly its radix bits: the CNode seL4's
`createObject` makes for `seL4_CapTableObject`, whose capability carries guard
size 0. -/
noncomputable def carvedCNode (radixBits : Nat) : CNode :=
  CNode.ofSlots radixBits []

/-- No slot list gives every slot nothing. -/
theorem slotArrayOf_nil (rw : Nat) : slotArrayOf rw [] = Array.replicate (2 ^ rw) none := by
  apply Array.ext <;> simp [slotArrayOf]

/-- The byte count of a carved CNode's link words, as the word shift the carve
computes it: 64 bytes (eight words) per slot. -/
theorem carveLinkBytes_toNat (rw : Nat) (h : rw ≤ 57) :
    ((64 : UInt64) <<< rw.toUInt64).toNat = 8 * (slotLinkWords * 2 ^ rw) := by
  have hr : rw.toUInt64.toNat = rw := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_shiftLeft, hr, Nat.mod_eq_of_lt (by omega : rw < 64), Nat.shiftLeft_eq]
  have : 2 ^ rw ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) h
  show 64 * 2 ^ rw % 2 ^ 64 = 8 * (8 * 2 ^ rw)
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- The byte count of a carved CNode's occupancy words: 16 bytes (two words)
per slot. -/
theorem carveOccBytes_toNat (rw : Nat) (h : rw ≤ 57) :
    ((16 : UInt64) <<< rw.toUInt64).toNat = 8 * (2 * 2 ^ rw) := by
  have hr : rw.toUInt64.toNat = rw := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_shiftLeft, hr, Nat.mod_eq_of_lt (by omega : rw < 64), Nat.shiftLeft_eq]
  have : 2 ^ rw ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) h
  show 16 * 2 ^ rw % 2 ^ 64 = 8 * (2 * 2 ^ rw)
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- The compiled carve: the empty slots written as one block of zero words, so no
per-slot function is built or called (`carvedCNode_eq_impl`).  The slots and the
links are the same zero words, which the compiler makes once; `unshare` gives the
slots their own copy, so the first capability stored writes in place. -/
def carvedCNodeImpl (radixBits : Nat) : CNode :=
  let radixWidth := cnodeRadixFor radixBits
  have hle : radixWidth ≤ 57 := cnodeRadixFor_le radixBits
  have hf : 64 * 2 ^ radixWidth < USize.size := cnodeRadixFor_fits radixBits
  have hl : ((64 : UInt64) <<< radixWidth.toUInt64).toNat < USize.size := by
    rw [carveLinkBytes_toNat _ hle]; unfold slotLinkWords; omega
  have ho : ((16 : UInt64) <<< radixWidth.toUInt64).toNat < USize.size := by
    rw [carveOccBytes_toNat _ hle]; omega
  { radixWidth := radixWidth
    caps := CapArray.ofZeros (WordArray.zerosW (64 * 2 ^ radixWidth)
        ((64 : UInt64) <<< radixWidth.toUInt64) hl).unshare (by omega)
      ((WordArray.unshare_eq _).trans
        (WordArray.zerosW_eq _ hl (carveLinkBytes_toNat _ hle)))
    radixWidth_le := hle
    links := WordArray.zerosW (64 * 2 ^ radixWidth)
      ((64 : UInt64) <<< radixWidth.toUInt64) hl
    links_size := by
      rw [WordArray.zerosW_eq _ hl (carveLinkBytes_toNat _ hle)]
      exact WordArray.bytes_size_zeros _ _
    occ := WordArray.zerosW (16 * 2 ^ radixWidth) ((16 : UInt64) <<< radixWidth.toUInt64) ho
    occ_size := by
      rw [WordArray.zerosW_eq _ ho (carveOccBytes_toNat _ hle)]
      exact WordArray.bytes_size_zeros _ _
    occHead := 0
    occ_agree := by
      rw [WordArray.zerosW_eq _ ho (carveOccBytes_toNat _ hle),
        CapArray.ofZeros_eq, CapArray.view_empty]
      exact ⟨[], SlotOccupancy.encodes_empty _
        (fun i => by
          simp only [SlotOccupancy.occupied, Array.getD_eq_getD_getElem?,
            Array.getElem?_replicate]
          split <;> simp) _⟩ }

@[csimp] theorem carvedCNode_eq_impl : @carvedCNode = @carvedCNodeImpl := by
  funext rw
  unfold carvedCNode CNode.ofSlots carvedCNodeImpl
  simp only [slotArrayOf_nil, CapArray.ofZeros_eq,
    WordArray.zerosW_eq _ _ (carveLinkBytes_toNat _ (cnodeRadixFor_le rw)),
    WordArray.zerosW_eq _ _ (carveOccBytes_toNat _ (cnodeRadixFor_le rw)), WordArray.unshare_eq,
    SlotOccupancy.buildWordsW_replicate_none, SlotOccupancy.buildHeadW_replicate_none]
  refine CNode.ext_of_fields rfl ?_ rfl rfl rfl
  exact (CapArray.view_ofCells _ (by simp) (by have := cnodeRadixFor_fits rw; dsimp only; omega)).trans (CapArray.view_empty _ _).symm

/-- **WS-BP BP7.1 slice 4 (`v0.36.8`), every kind since WS-ZA ZA5.4 part 14:
what a carve can make.**

The four kinds an untyped's memory backs *as memory*: a frame (one page a thread
maps), a child untyped (a sub-region it carves from in turn), and — since slice 4b
(`v0.36.10`) and `v0.36.12` — a VSpace root and an intermediate page table, each
one page of translation table.  Since part 14 also every kernel object, as
seL4's `Untyped_Retype` makes them (decided by Adam, 2026-10-21: "carve every
kind"): a thread, an endpoint, a notification, a CNode of a chosen radix, a
reply and a scheduling context of a chosen size, each of seL4's size
(`CarveRequest.size`) and on a multiple of it (`requiresSizeAlignment`).  A
request is built only by the syscall arm's decode (`carveRequestOf?`), which
bounds the sizes the caller names and supplies what the creating core decides;
every other guard — authority, capacity, fresh id, device rule, alignment,
region — is the carve primitive's. -/
inductive CarveRequest where
  | frame
  | untyped (sizeBits : Nat)
  /-- **WS-BP BP7.1 slice 4b (`v0.36.10`)**: a VSpace root — one page, its
      top-level translation table.  WS-SX SX53.2 part 4: carved unassigned
      (`ASID.invalid`), as seL4's `Untyped_Retype` makes a VSpace object with no
      ASID; it is given one by `ARM_ASIDPool_Assign`. -/
  | vspaceRoot
  /-- **WS-BP BP7.1 (`v0.36.12`)**: an intermediate translation table — one page,
      installed into an address space by `.pageTableMap`. -/
  | pageTable
  /-- **WS-ZA ZA5.4 part 14**: a thread (`carvedTcb`), in the domain of the
      core that carves it and with that core as its affinity. -/
  | tcb (domain : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
  /-- An endpoint with both queues empty. -/
  | endpoint
  /-- A notification, idle, with no waiter and no pending badge. -/
  | notification
  /-- A CNode of `2 ^ radixBits` empty slots (`carvedCNode`).  WS-ZA ZA5.4
      part 17: the request carries the proof that its radix is within
      `maxCSpaceDepth`, so a carved CNode is depth-consistent by construction;
      the proof is erased, so the constructor holds the radix alone. -/
  | cnode (radixBits : Nat) (bounded : radixBits ≤ maxCSpaceDepth)
  /-- A reply with no caller and no stack link. -/
  | reply
  /-- A scheduling context of `2 ^ sizeBits` bytes, with no budget and no
      bound thread. -/
  | schedContext (sizeBits : Nat)
  /-- **WS-SX SX53.2 part 8**: an ASID pool for pool-table slot `slot`, its
      binding array fresh with every entry empty — the object seL4's
      `ARM_ASIDControl_MakePool` makes of an 8 KiB untyped.  Only the MakePool
      asks for one (`asidControlMakePool`); the retype decode makes none. -/
  | asidPool (slot : Nat)

/-- **WS-BP BP7.1 (`v0.36.12`): the page table a carve makes** — installed
nowhere, on the page at the free index, the same page
`untypedNextFrame` names. -/
noncomputable def untypedNextPageTable (ut : UntypedObject) (idx : Nat) : PageTableObject :=
  { base := (untypedNextFrame ut (idx + tablePageOffset)).base }

/-- **WS-BP BP7.1 (`v0.36.12`): the capability a carve hands back for a page
table.**  Read and write — `.pageTableMap` and `.pageTableUnmap` ask `.write`.
`.retype` is absent: a table's page returns to its untyped through the reset. -/
def pageTableCapability (tableId : SeLe4n.ObjId) : Capability :=
  (Capability.of (.object tableId) (AccessRightSet.ofList [.read, .write]))

/-- **WS-BP BP7.1 slice 4b (`v0.36.10`): the VSpace root a carve makes** — no
mappings, and its **table base the page at the
untyped's free index**, the same page `untypedNextFrame` names, so the root owns
exactly one page its untyped owned.  seL4's VSpace object is that page.
WS-SX SX53.2 part 4: the root is unassigned (`ASID.invalid`), as seL4 carves a
VSpace object; `ARM_ASIDPool_Assign` gives it an ASID. -/
noncomputable def untypedNextVSpaceRoot (ut : UntypedObject) (idx : Nat) : VSpaceRoot :=
  { asid := SeLe4n.ASID.invalid, tableBaseWord := (untypedNextFrame ut (idx + tablePageOffset)).base.word,
    tableBased := true }

/-- `untypedNextFrame` at the index's word, so the carve makes no number of it. -/
@[inline] def untypedNextFrameW (ut : UntypedObject) (idx : UInt64) : FrameObject :=
  { base := SeLe4n.PAddr.ofWord (ut.regionBase.word + idx)
    isDevice := ut.isDevice }

/-- `untypedNextChild` at the index's word. -/
@[inline] def untypedNextChildW (ut : UntypedObject) (idx : UInt64) (sizeBits : Nat) : UntypedObject :=
  { regionBase := SeLe4n.PAddr.ofWord (ut.regionBase.word + idx)
    regionSizeWord := 1 <<< sizeBits.toUInt64
    isDevice := ut.isDevice }

/-- `untypedNextPageTable` at the index's word: the word form of the
specification's table, which a carve now builds in its range
(`carvedPageTableAt`), so the kernel calls neither form. -/
@[inline] def untypedNextPageTableW (ut : UntypedObject) (idx : UInt64) : PageTableObject :=
  { base := (untypedNextFrameW ut (idx + tablePageOffsetWord)).base }

/-- `untypedNextVSpaceRoot` at the index's word, as `untypedNextPageTableW`. -/
@[inline] def untypedNextVSpaceRootW (ut : UntypedObject) (idx : UInt64) : VSpaceRoot :=
  { asid := SeLe4n.ASID.invalid, tableBaseWord := (untypedNextFrameW ut (idx + tablePageOffsetWord)).base.word,
    tableBased := true }

theorem untypedNextFrameW_eq (ut : UntypedObject) (idx : UInt64) :
    untypedNextFrameW ut idx = untypedNextFrame ut idx.toNat := by
  simp only [untypedNextFrameW, untypedNextFrame, SeLe4n.WordVec.toNat_toUInt64_self]

theorem untypedNextChildW_eq (ut : UntypedObject) (idx : UInt64) (sizeBits : Nat) :
    untypedNextChildW ut idx sizeBits = untypedNextChild ut idx.toNat sizeBits := by
  simp only [untypedNextChildW, untypedNextChild, SeLe4n.WordVec.toNat_toUInt64_self]

theorem untypedNextPageTableW_eq (ut : UntypedObject) (idx : UInt64) :
    untypedNextPageTableW ut idx = untypedNextPageTable ut idx.toNat := by
  simp only [untypedNextPageTableW, untypedNextPageTable, untypedNextFrameW, untypedNextFrame, toUInt64_add_tablePageOffset]

theorem untypedNextVSpaceRootW_eq (ut : UntypedObject) (idx : UInt64) :
    untypedNextVSpaceRootW ut idx = untypedNextVSpaceRoot ut idx.toNat := by
  simp only [untypedNextVSpaceRootW, untypedNextVSpaceRoot, untypedNextFrameW, untypedNextFrame, toUInt64_add_tablePageOffset]

/-- **WS-BP BP7.1 slice 4b: the capability a carve hands back for a VSpace
root.**  Read and write — the rights `.vspaceMap` and `.vspaceUnmap` ask of an
address-space capability.  `.retype` is absent: a root's page returns to its
untyped through the reset. -/
noncomputable def vspaceRootCapability (rootId : SeLe4n.ObjId) : Capability :=
  (Capability.of (.object rootId) (AccessRightSet.ofList [.read, .write]))

/-- The type of the object a request carves, read without building it
(`CarveRequest.object_objectType`).  WS-ZA ZA5.4. -/
noncomputable def CarveRequest.objectType : CarveRequest → KernelObjectType
  | .frame => .frame
  | .untyped _ => .untyped
  | .vspaceRoot => .vspaceRoot
  | .pageTable => .pageTable
  | .tcb _ _ => .tcb
  | .endpoint => .endpoint
  | .notification => .notification
  | .cnode _ _ => .cnode
  | .reply => .reply
  | .schedContext _ => .schedContext
  | .asidPool _ => .asidPool

/-- The object a request carves out of `ut` at free
index `idx`, to be stored at `childId`.  A kernel object carries the id it is
stored at as its own identity (`KernelObject.embeddedIdentityMatches`). -/
noncomputable def CarveRequest.object (childId : SeLe4n.ObjId) (ut : UntypedObject) (idx : Nat) :
    CarveRequest → KernelObject
  | .frame => .frame (untypedNextFrame ut idx)
  | .untyped b => .untyped (untypedNextChild ut idx b)
  | .vspaceRoot => .vspaceRoot (untypedNextVSpaceRoot ut idx)
  | .pageTable => .pageTable (untypedNextPageTable ut idx)
  | .tcb dom core => .tcb (carvedTcb childId dom core)
  | .endpoint => .endpoint (({} : Endpoint))
  | .notification => .notification ({ state := .idle } : Notification)
  | .cnode r _ => .cnode (carvedCNode r)
  | .reply => .reply (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId))
  | .schedContext _ =>
      .schedContext (SeLe4n.Kernel.SchedContext.empty (SeLe4n.SchedContextId.ofObjId childId))
  | .asidPool k => .asidPool { slot := k, entries := AsidPoolTable.freshPool asidPoolSize (SeLe4n.WordVec.fits_of_le (by decide)) }

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- `CarveRequest.object` as compiled: the endpoint and the notification, built
from constant fields alone, are closed terms the compiler would hold as one
shared static value, so the first in-place write to a carved one (a receive's
queue end, a wait's) would copy it; each is given its own cells where it is
built (`KernelObject.unshareFresh`).  A thread is too: its record is built from
the carve's operands, but its space slots, their links and their spare records
are constants, so the thread's first space set would copy the slot and link
arrays and could not write over a shared record.  A VSpace root is too: its
mapping and epoch tables are the empty table, a constant, so its first map
copied both slot arrays and built its translation's cells; given its own
tables and a spare cell for each of their slots, as the boot gives every root
it stores, no map into it allocates until a table resizes.  Every other kind is
built from the carve's operands, so its cells are already its own. -/
noncomputable def CarveRequest.objectImpl (childId : SeLe4n.ObjId) (ut : UntypedObject) (idx : Nat) :
    CarveRequest → KernelObject
  | .frame => .frame (untypedNextFrame ut idx)
  | .untyped b => .untyped (untypedNextChild ut idx b)
  | .vspaceRoot => (KernelObject.vspaceRoot (untypedNextVSpaceRoot ut idx)).unshareFresh
  | .pageTable => .pageTable (untypedNextPageTable ut idx)
  | .tcb dom core => (KernelObject.tcb (carvedTcb childId dom core)).unshareFresh
  | .endpoint => (KernelObject.endpoint (({} : Endpoint))).unshareFresh
  | .notification =>
      (KernelObject.notification ({ state := .idle } : Notification)).unshareFresh
  | .cnode r _ => .cnode (carvedCNode r)
  | .reply => .reply (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId))
  | .schedContext _ =>
      .schedContext (SeLe4n.Kernel.SchedContext.empty (SeLe4n.SchedContextId.ofObjId childId))
  | .asidPool k => .asidPool { slot := k, entries := AsidPoolTable.freshPool asidPoolSize (SeLe4n.WordVec.fits_of_le (by decide)) }

@[csimp] theorem CarveRequest.object_eq_impl :
    @CarveRequest.object = @CarveRequest.objectImpl := by
  funext childId ut idx req
  cases req <;> rfl

theorem CarveRequest.object_objectType (childId : SeLe4n.ObjId) (ut : UntypedObject)
    (idx : Nat) (req : CarveRequest) :
    (req.object childId ut idx).objectType = req.objectType := by
  cases req <;> rfl

/-- A carved object carries the id it is stored at: the runtime half of the
agreement the boot enforces with `embeddedIdentitiesMatchSlots`. -/
theorem CarveRequest.object_embeddedIdentityMatches (childId : SeLe4n.ObjId)
    (ut : UntypedObject) (idx : Nat) (req : CarveRequest) :
    (req.object childId ut idx).embeddedIdentityMatches childId = true := by
  cases req <;> simp [CarveRequest.object, KernelObject.embeddedIdentityMatches, carvedTcb,
    SeLe4n.Kernel.Reply.empty, SeLe4n.Kernel.SchedContext.empty]

/-- The bytes a request takes from the parent's region: a page for the page
kinds, `2 ^ b` for a child untyped, and seL4's `getObjectSize` for a kernel
object (`objectTypeAllocSize` for the fixed-size ones). -/
noncomputable def CarveRequest.size : CarveRequest → Nat
  | .frame => SeLe4n.pageBytes
  | .untyped b => 2 ^ b
  | .vspaceRoot => objectTypeAllocSize .vspaceRoot
  | .pageTable => objectTypeAllocSize .pageTable
  | .tcb _ _ => objectTypeAllocSize .tcb
  | .endpoint => objectTypeAllocSize .endpoint
  | .notification => objectTypeAllocSize .notification
  | .cnode r _ => 2 ^ (r + cnodeSlotBits)
  | .reply => objectTypeAllocSize .reply
  | .schedContext b => 2 ^ b
  | .asidPool _ => objectTypeAllocSize .asidPool

/-- The rights of the capability a request hands back (`CarveRequest.capability_eq`),
so the capability is written into its slot as fields.  WS-ZA ZA5.4. -/
noncomputable def CarveRequest.rights : CarveRequest → AccessRightSet
  | .frame => AccessRightSet.ofList [.read, .write, .grant]
  | .untyped _ => AccessRightSet.ofList [.read, .write, .retype]
  | .vspaceRoot => AccessRightSet.ofList [.read, .write]
  | .pageTable => AccessRightSet.ofList [.read, .write]
  | .tcb _ _ => kernelObjectRights
  | .endpoint => kernelObjectRights
  | .notification => kernelObjectRights
  | .cnode _ _ => kernelObjectRights
  | .reply => kernelObjectRights
  | .schedContext _ => kernelObjectRights
  -- WS-SX SX53.2 part 8: the pool capability's `.write` (`Capability.asidPoolOf`).
  | .asidPool _ => AccessRightSet.ofList [.write]

/-- WS-SX SX53.2 part 8, part 9: **the target of the capability a request hands
back**: the carved object, as an object capability, or for a pool as seL4's
`ASIDPoolCap` naming the pool object (`Capability.asidPoolOf`). -/
noncomputable def CarveRequest.target (childId : SeLe4n.ObjId) : CarveRequest → CapTarget
  | .asidPool _ => .asidPool childId
  | _ => .object childId

/-- The capability a request hands back for the carved object: the memory
kinds' own (`frameCapability`, `untypedCapability`, `vspaceRootCapability`,
`pageTableCapability`) and, for a kernel object, `kernelObjectRights` to it. -/
noncomputable def CarveRequest.capability (childId : SeLe4n.ObjId) : CarveRequest → Capability
  | .frame => frameCapability childId
  | .untyped _ => untypedCapability childId
  | .vspaceRoot => vspaceRootCapability childId
  | .pageTable => pageTableCapability childId
  | .tcb _ _ => kernelObjectCapability childId
  | .endpoint => kernelObjectCapability childId
  | .notification => kernelObjectCapability childId
  | .cnode _ _ => kernelObjectCapability childId
  | .reply => kernelObjectCapability childId
  | .schedContext _ => kernelObjectCapability childId
  | .asidPool _ => Capability.asidPoolOf childId

theorem CarveRequest.capability_eq (childId : SeLe4n.ObjId) (req : CarveRequest) :
    req.capability childId = (Capability.of (req.target childId) req.rights) := by
  cases req <;> rfl

/-- A request's capability names the carved object: as an object capability,
or (a pool) as a pool capability. -/
theorem CarveRequest.target_cases (childId : SeLe4n.ObjId) (req : CarveRequest) :
    req.target childId = .object childId ∨ req.target childId = .asidPool childId := by
  cases req <;> simp [CarveRequest.target]

/-- A request whose capability is a pool capability carves a pool, which is no
untyped. -/
theorem CarveRequest.object_untyped?_of_asidPool (childId : SeLe4n.ObjId)
    (ut : UntypedObject) (idx : Nat) {req : CarveRequest}
    (h : req.target childId = .asidPool childId) :
    (req.object childId ut idx).untyped? = none := by
  cases req <;> first | rfl | simp [CarveRequest.target] at h

/-- The memory write a request performs.  A RAM frame's page is zeroed before
any capability to it exists (`carveZeroFrame`).  A child untyped writes nothing:
its memory is handed out only through its own carves, and each frame carve
zeroes its page, so scrubbing here would scrub twice — and a device child's
memory is MMIO, where a store is a command.  Every scrub is also recorded as a
physical write (WS-BP BP7.2), since the model's memory is not the machine's.  A
VSpace root's page is zeroed too
(slice 4b): a zeroed table page is a table of invalid descriptors, so a PE told
to walk it translates nothing — and a device untyped cannot back a root at all
(`KernelObjectType.deviceBackable`), so the page is always RAM. -/
noncomputable def CarveRequest.scrub (st : SystemState) (ut : UntypedObject) (idx : Nat) :
    CarveRequest → SystemState
  | .frame => carveZeroFrame st (untypedNextFrame ut idx)
  | .untyped _ => st
  -- WS-ZA ZA5.4 part 14: a kernel object is the store's record, never mapped:
  -- no capability names its memory as memory, so nothing a thread can read
  -- is written.  Its memory returns through the reset, and a frame carved
  -- from it later zeroes its own page.
  | .tcb _ _ | .endpoint | .notification | .cnode _ _ | .reply | .schedContext _ => st
  -- WS-SX SX53.2 part 8: a pool too: its array is built fresh, every entry
  -- empty (`AsidPoolTable.freshPool`), which is seL4's `memzero` of the pool.
  | .asidPool _ => st
  | .vspaceRoot =>
      { st with
          machine := SeLe4n.zeroMemoryRange st.machine (untypedNextFrame ut (idx + tablePageOffset)).base SeLe4n.pageBytes
          physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
            (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage (untypedNextFrame ut (idx + tablePageOffset)).base)
          physicalWritesDrained := false }
  -- WS-BP BP7.1 (`v0.36.12`): a table page is zeroed for the root's reason — a
  -- zeroed table holds only invalid descriptors.  WS-UC UC10: both zero the
  -- table's page, the range's top page (`tablePageOffset`), never the range's
  -- base, where the table's own cells are built.
  | .pageTable =>
      { st with
          machine := SeLe4n.zeroMemoryRange st.machine (untypedNextFrame ut (idx + tablePageOffset)).base SeLe4n.pageBytes
          physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
            (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage (untypedNextFrame ut (idx + tablePageOffset)).base)
          physicalWritesDrained := false }

/-- WS-ZA ZA5.4 part 14: **the free index a request is carved at**: the index
`idx` the carve starts from (`retypeFreeIndex`, part 41) rounded up to the request's boundary
(`alignedCarveIndex` at the request's kind and size).  The object is built at
it, the scrub zeroes from it, and the untyped stage records the child at it. -/
noncomputable def CarveRequest.carveIndex (req : CarveRequest) (ut : UntypedObject) (idx : Nat) : Nat :=
  alignedCarveIndex req.objectType req.size ut idx

-- ============================================================================
-- The kernel heap's capacity, checked before a carve writes anything
-- ============================================================================

/-- Bytes of kernel heap a carve may need beyond its own objects: the
transient cells the syscall's commit, return and settlement build around it. -/
def retypeHeapReserveBytes : Nat := 64 * 1024

/-- Bytes of kernel heap a carved fixed-size object takes, over-approximated:
the object's record and cells together with the store's bookkeeping for it —
its object-table, index-set and type-table entries, its index row, the
untyped's child record and the capability written for it.  A frame, a child
untyped, a table page and a VSpace root are records in the store, not the
memory they name, so they take this too. -/
def carvedObjectHeapBytes : Nat := 1024

/-- WS-SX SX53.3 part 3.1: **the kernel heap's page**, the HAL arena's 4 KiB
granule (`lean_heap::PAGE_SIZE`). -/
noncomputable def kernelHeapPageBytes : Nat := 4096

/-- WS-SX SX53.3 part 3.1: **the largest small object the kernel heap serves
from a size class** (`lean_heap::MAX_SMALL_OBJECT_SIZE`, `lean.h`'s
`LEAN_MAX_SMALL_OBJECT_SIZE`). -/
noncomputable def kernelHeapMaxSmallBytes : Nat := 4096

/-- WS-SX SX53.3 part 3.1: **the size quantum of the heap's small classes**
(`lean_heap::OBJECT_SIZE_DELTA`, `LEAN_OBJECT_SIZE_DELTA`). -/
noncomputable def kernelHeapSizeQuantum : Nat := 8

/-- WS-SX SX53.3 part 3.1: **the bytes the kernel heap takes for a request of
`n` bytes**, as `lean_heap::Heap::alloc` serves it: the next multiple of the
quantum when that fits a small class, otherwise a run of whole pages.  The one
place a carve's charge for an object larger than a small class is derived. -/
noncomputable def kernelHeapCellBytes (n : Nat) : Nat :=
  let c := (max n 1 + kernelHeapSizeQuantum - 1) / kernelHeapSizeQuantum * kernelHeapSizeQuantum
  if c ≤ kernelHeapMaxSmallBytes then c
  else (n + kernelHeapPageBytes - 1) / kernelHeapPageBytes * kernelHeapPageBytes

/-- WS-SX SX53.3 part 3.1: **the header of a Lean scalar array**
(`lean_sarray_object`: the object header, its size and its capacity, a word
each), which a `ByteArray`'s heap cell holds before its bytes. -/
noncomputable def scalarArrayHeaderBytes : Nat := 24

/-- WS-SX SX53.3 part 3.1: **the heap a table's entry array takes**
(`PageTableObject.tableEntryBytes`): its header and its bytes, served by the
heap as a run of whole pages (`tableEntriesHeapBytes_eq`: three pages). -/
noncomputable def tableEntriesHeapBytes : Nat :=
  kernelHeapCellBytes (scalarArrayHeaderBytes + tableEntryArrayBytes)

theorem tableEntriesHeapBytes_eq : tableEntriesHeapBytes = 12288 := by
  unfold tableEntriesHeapBytes kernelHeapCellBytes scalarArrayHeaderBytes tableEntryArrayBytes
    kernelHeapSizeQuantum kernelHeapMaxSmallBytes kernelHeapPageBytes tableEntryCount
    tableEntryBytes
  decide

/-- Bytes a carved thread takes, over-approximated: its record, register file,
FP/SIMD context, space slots and their spare records. -/
def carvedTcbHeapBytes : Nat := 8 * 1024

/-- Bytes a carved VSpace root takes, over-approximated: its record and the
store's bookkeeping (`carvedObjectHeapBytes`), its own mapping and epoch tables,
and a spare translation cell and a spare epoch cell for each of their slots
(`KernelObject.unshareFresh`), with the arrays that hold them. -/
def carvedVSpaceRootHeapBytes : Nat := 17408

/-- WS-SX SX53.3 part 3.1: the root's charge is its record and bookkeeping, its
flat tables and their spare cells, and its top-level entry array
(`tableEntriesHeapBytes`); the literal is that sum. -/
theorem carvedVSpaceRootHeapBytes_eq :
    carvedVSpaceRootHeapBytes = carvedObjectHeapBytes + 4 * 1024 + tableEntriesHeapBytes := by
  rw [tableEntriesHeapBytes_eq]; rfl

/-- WS-SX SX53.3 part 3.1: **bytes a carved page table takes**: its record and
the store's bookkeeping (`carvedObjectHeapBytes`) and its entry array
(`tableEntriesHeapBytes`, the heap's run for it). -/
noncomputable def carvedPageTableHeapBytes : Nat := carvedObjectHeapBytes + tableEntriesHeapBytes

theorem carvedPageTableHeapBytes_eq : carvedPageTableHeapBytes = 13312 := by
  unfold carvedPageTableHeapBytes; rw [tableEntriesHeapBytes_eq]; rfl

/-- WS-SX SX53.2 part 8: **bytes a carved ASID pool takes**, over-approximated:
its record and the store's bookkeeping (`carvedObjectHeapBytes`), its pool
record, and its binding array (`AsidPoolTable.freshPool`, a word per entry and
the array's header). -/
def carvedAsidPoolHeapBytes : Nat := carvedObjectHeapBytes + 9 * 1024

/-- Bytes each slot of a carved CNode takes, over-approximated: its cell, its
link and occupancy words and its spare capability record with that record's
`some` cell and target. -/
def cnodeSlotHeapBytes : Nat := 256

/-- The bytes of kernel heap the object a request carves takes: a CNode's
scale with its slot count, every other kind's are fixed. -/
noncomputable def CarveRequest.objectHeapBytes : CarveRequest → Nat
  | .tcb _ _ => carvedTcbHeapBytes
  | .cnode r _ => carvedObjectHeapBytes + cnodeSlotHeapBytes * 2 ^ r
  | .vspaceRoot => carvedVSpaceRootHeapBytes
  -- `carvedPageTableHeapBytes`, as a literal (`objectHeapBytes_pageTable`)
  | .pageTable => 13312
  | .asidPool _ => carvedAsidPoolHeapBytes
  | _ => carvedObjectHeapBytes

/-- A page table's charge is `carvedPageTableHeapBytes`, its record and its
entry array's heap run. -/
theorem CarveRequest.objectHeapBytes_pageTable :
    CarveRequest.pageTable.objectHeapBytes = carvedPageTableHeapBytes :=
  carvedPageTableHeapBytes_eq.symm

/-- **What a carve needs of the kernel heap**, over-approximated: the reserve
and the carved object.  WS-SX SX53.2 part 4: a carved VSpace root is
unassigned, so its store inserts nothing into the ASID table.  WS-UC UC2: the
index set and the type table are ghost state, so no insert into them allocates.
WS-UC UC6: the object store never grows on a carve, which needs a slot for its
id (`CarveRequest.heapAdmitted`), so the store takes no heap. -/
noncomputable def CarveRequest.heapBytes (req : CarveRequest) : Nat :=
  retypeHeapReserveBytes + req.objectHeapBytes

/-- **Can the kernel hold what the carve makes?**  The request's bytes
(`CarveRequest.heapBytes`) against the heap's free bytes the syscall entry
read (`MachineState.kernelHeapFreeBytes`), and a slot of the object store for
the child's id `childId` (`ObjectStore.fits`).  A carve the heap cannot hold is
refused before any write, as seL4's `Untyped_Retype` answers
`seL4_NotEnoughMemory`: the Lean runtime cannot recover from a failed
allocation (`lean_heap::heap_halt`), so a carve that ran out of heap would
halt the system instead of answering its caller.  WS-UC UC6: the slot is what
lets the carve write the store without growing it
(`storedStateRoom`); every id a window draws has one on a reachable state
(`SystemState.tablesPresized`, `idPoolsPlaced.windowObjId_lt`). -/
noncomputable def CarveRequest.heapAdmitted (st : SystemState) (req : CarveRequest) (childId : SeLe4n.ObjId) :
    Bool :=
  decide (req.heapBytes ≤ st.machine.kernelHeapFreeBytes.toNat) && st.objects.fits childId

/-- WS-ZA ZA5.4: **every refusal of `untypedRetypeObject`**, read from the state
it is handed: the kernel heap's capacity for what the carve makes
(`CarveRequest.heapAdmitted`), the untyped capability in `src` naming an
untyped, the destination slot, and the carve's checks.  Admission is their
conjunction; which refusal a refused carve answers is
`untypedRetypeRefusalWith`'s order, where the heap comes last. -/
@[inline] noncomputable def untypedRetypeAdmittedAt (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (req : CarveRequest) : Bool :=
  req.heapAdmitted st childId &&
  match SystemState.lookupSlotCap st src with
  | some utCap =>
    match utCap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | some ut =>
        cspaceDstAdmitted dst st &&
        untypedStageAdmitted st src.cnode src.slot utCap untypedId childId req.objectType
          req.size ut
      | none => false
    | _ => false
  | none => false

/-- WS-ZA ZA5.4: **`untypedRetypeObject`'s writes**: the carve, the scrub, the
capability written into the destination slot, its derivation edge, and the
carve recorded for the proofs (`SystemState.recordCarve`, no compiled write). -/
noncomputable def untypedRetypePerformAt (src dst : CSpaceAddr) (childId : SeLe4n.ObjId)
    (req : CarveRequest) (st : SystemState) : SystemState :=
  match SystemState.lookupSlotCap st src with
  | some utCap =>
    match utCap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | some ut =>
        let idx := req.carveIndex ut (retypeFreeIndex st src utCap)
        let st1 := untypedStageWrites src idx childId (req.object childId ut idx) req.size st
        (((req.scrub st1 ut idx).storeCNodeWith dst.cnode
          (·.insert dst.slot (req.capability childId))).cdtAddChild src dst .retype).recordCarve
            untypedId { objId := childId, offset := idx, size := req.size }
      | none => st
    | _ => st
  | none => st

/-- `cspaceDstRefusal`, inlined, so its caller reads the destination's two
words and builds no slot reference. -/
@[inline] def untypedRetypeDstRefusal (dst : CSpaceAddr) (st : SystemState) :
    Except KernelError Unit :=
  match st.getCNode? dst.cnode with
  | some cn =>
      if !cn.slotAddressable dst.slot then .error (.invalidArgument 0)
      else
        match cn.lookup dst.slot with
        | some _ => .error .targetSlotOccupied
        | none => .ok ()
  | none => .error .objectNotFound

theorem untypedRetypeDstRefusal_eq (dst : CSpaceAddr) (st : SystemState) :
    untypedRetypeDstRefusal dst st = cspaceDstRefusal dst st := rfl

/-- The bytes a region of `size` bytes has left past `idx`.  Out of line, so the
refusal that carries them is built once, not once for each side of the test. -/
@[noinline] def regionBytesLeft (size idx : UInt64) : UInt64 :=
  if idx ≤ size then size - idx else 0

/-- The bytes an untyped has left past free index word `idx`: its size less
the index, and none when the index lies past it. -/
@[inline] def untypedMemoryLeftAt (ut : UntypedObject) (idx : UInt64) : UInt64 :=
  regionBytesLeft ut.regionSizeWord idx

/-- **The bytes an untyped has left for a retype** through the capability
`utCap` in slot `src`: its region past the free index the carve starts from
(`retypeFreeIndex`) — seL4's `memoryLeft`, the payload of
`seL4_NotEnoughMemory`.  It is the one owner of that payload: the
region-exhausted refusal and the heap refusal of the carve and of the window
all answer it, so a refusal tells its caller only what the caller's own
untyped holds, never the kernel heap's free bytes, which every security label
shares and the information-flow projection omits. -/
@[inline] def untypedMemoryLeft (st : SystemState) (src : CSpaceAddr)
    (utCap : Capability) (ut : UntypedObject) : UInt64 :=
  untypedMemoryLeftAt ut (retypeFreeIndexWord st src utCap)

/-- The bytes left at the free index the carve reads are `untypedMemoryLeft`. -/
@[simp] theorem untypedMemoryLeftAt_retypeFreeIndexWord (st : SystemState) (src : CSpaceAddr)
    (utCap : Capability) (ut : UntypedObject) :
    untypedMemoryLeftAt ut (retypeFreeIndexWord st src utCap) = untypedMemoryLeft st src utCap ut :=
  rfl

/-- **The refusal `untypedRetypeObject` answers**, read from the checks'
results in the specification's order, without building the request or
running the carve: the issuing slot's, the destination's, the untyped stage's,
then the heap's (`heapOk`) last, as the window asks it
(`untypedRetypeWindowRefusalWith`) and as seL4's `decodeUntypedInvocation`
checks the capability before the memory.  Every result is a word or a shared
constant.  A heap refusal answers the issuing untyped's own bytes left
(`untypedMemoryLeft`), never the heap's free bytes.  An admitted carve has no refusal, and reads
`illegalState` here (`untypedRetypeObject_refused` holds only for a refused
one). -/
@[inline] def untypedRetypeRefusalWith (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (heapOk : Bool) (ty : KernelObjectType)
    (size : Nat) : KernelError :=
  match SystemState.lookupSlotCap st src with
  | none =>
    match st.getCNode? src.cnode with
    | some _ => .invalidCapability 0
    | none => .objectNotFound
  | some utCap =>
    match utCap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | none => .untypedTypeMismatch
      | some ut =>
        match untypedRetypeDstRefusal dst st with
        | .error e => e
        | .ok () =>
          if ut.isDevice && !ty.deviceBackable then .untypedDeviceRestriction
          else if !objectIdInAddressSpace st.machine childId then .addressOutOfBounds
          else if size < objectTypeAllocSize ty then .untypedAllocSizeTooSmall
          else if !retypeResetAdmitted st src untypedId then .revocationRequired
          else
            -- The free index read once, for the check and for the bytes left.
            let idx := retypeFreeIndexWord st src utCap
            if !carveFits ty size 1 ut idx then
              .untypedRegionExhausted (untypedMemoryLeftAt ut idx)
            else if !heapOk then .untypedRegionExhausted (untypedMemoryLeftAt ut idx)
            else .illegalState
    | _ => .invalidCapability 0

/-- **WS-BP BP7.1 (`v0.36.5`, generalized at slice 4, `v0.36.8`): carve one object
out of an untyped the caller holds — seL4's `Untyped_Retype`.**

`src` is the slot of the untyped capability the syscall was invoked on, `childId`
the object id the carved object takes, `dst` the empty slot its capability goes
to, and `req` what is carved — a frame, or a child untyped of `2 ^ b` bytes.
The kernel heap must also hold what the carve makes
(`CarveRequest.heapAdmitted`; `untypedRegionExhausted` with the untyped's own
bytes left otherwise, seL4's `seL4_NotEnoughMemory`), asked after every other
check.  Four steps, and every refusal commits nothing:

1. **The carve** is the untyped stage (`untypedStageAdmitted`, `untypedStageWrites`) at `req.object childId ut idx` and
   `req.size` bytes, where `idx` is the index the carve starts from
   (`retypeFreeIndex`: the invoked capability's free index while its slot has a
   derivation child, and 0 otherwise, as seL4's `decodeUntypedInvocation`
   resets a capability with no child) rounded up — so the
   authority check (`untypedRetypeAuthority`: the capability names this untyped;
   seL4's `decodeUntypedInvocation` asks no right of it), the capacity check, the
   device rule (a device untyped backs memory-backed kinds only), page alignment,
   the minimum size, the reset's refusal of an untyped with a stranded
   object, and the advance of the capability's free index in its slot
   are the primitive's own, not a second copy.  The carved object's base is the
   rounded index before the advance, which is the offset the proofs record for the
   child.
2. **The scrub** (`req.scrub`): a RAM frame's page is zeroed; a child untyped is
   not written.
3. **The capability**: `req.capability childId` is written into `dst`, which
   must be an empty slot its CNode can address — `cspaceInsertSlot`'s refusals
   (`cspaceDstRefusal`), asked of the state the retype was handed, before the
   carve writes anything, as seL4's `decodeUntypedInvocation` checks the
   destination slots before `invokeUntyped` (WS-ZA ZA5.4: every check precedes
   every write, so the writes are made in place).
4. **The derivation**: the new capability is recorded as a CDT child of the
   untyped capability (`DerivationOp.retype`), so revoking the untyped
   capability reaches it — the edge every other install path records.

This is the only path that creates an object on a live state, of every kind:
the boot refuses configured frames and requires every boot untyped pristine,
so every object a live transition creates was carved from an untyped by a
holder of a capability to it.

*Tombstone:* `untypedRetypeFrame` (`v0.36.5`–`v0.36.7`) was this operation at
`req = .frame`; it is deleted rather than kept beside the general carve. -/
noncomputable def untypedRetypeObject (src : CSpaceAddr) (childId : SeLe4n.ObjId)
    (dst : CSpaceAddr) (req : CarveRequest) : Kernel Unit :=
  fun st =>
    if untypedRetypeAdmittedAt st src dst childId req then
      .ok ((), untypedRetypePerformAt src dst childId req st)
    else
      .error (untypedRetypeRefusalWith st src dst childId (req.heapAdmitted st childId)
        req.objectType req.size)

/-- WS-ZA ZA5.4: **an admitted carve is its writes.** -/
theorem untypedRetypeObject_of_admitted {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st : SystemState}
    (hA : untypedRetypeAdmittedAt st src dst childId req = true) :
    untypedRetypeObject src childId dst req st =
      .ok ((), untypedRetypePerformAt src dst childId req st) := by
  unfold untypedRetypeObject; rw [ite_eq_left hA]

/-- **A refused carve answers `untypedRetypeRefusalWith`**, and writes
nothing: the compiled dispatch answers it without decoding the invocation
again. -/
theorem untypedRetypeObject_refused {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st : SystemState}
    (hA : untypedRetypeAdmittedAt st src dst childId req = false) :
    untypedRetypeObject src childId dst req st =
      .error (untypedRetypeRefusalWith st src dst childId (req.heapAdmitted st childId)
        req.objectType req.size) := by
  unfold untypedRetypeObject; rw [ite_eq_right (by rw [hA]; decide)]

/-- **A carve through a capability that names no untyped is refused with
`untypedTypeMismatch`**, whatever the kernel heap holds —
the guarantee `retypeFromUntyped_error_typeMismatch` gave the retired
transition, restated over the carve. -/
theorem untypedRetypeObject_refused_typeMismatch {src dst : CSpaceAddr}
    {childId untypedId : SeLe4n.ObjId} {req : CarveRequest} {st : SystemState}
    {cap : Capability}
    (hLk : SystemState.lookupSlotCap st src = some cap)
    (hTgt : cap.target = .object untypedId)
    (hNotUt : st.getUntyped? untypedId = none) :
    untypedRetypeObject src childId dst req st = .error .untypedTypeMismatch := by
  rw [untypedRetypeObject_refused (by simp [untypedRetypeAdmittedAt, hLk, hTgt, hNotUt])]
  simp [untypedRetypeRefusalWith, hLk, hTgt, hNotUt]

/-- **A carve whose size is below its kind's allocation size is refused with
`untypedAllocSizeTooSmall`**, once every earlier check passes and whatever the
kernel heap holds — the guarantee
`retypeFromUntyped_error_allocSizeTooSmall` gave the retired transition,
restated over the carve. -/
theorem untypedRetypeObject_refused_allocSizeTooSmall {src dst : CSpaceAddr}
    {childId untypedId : SeLe4n.ObjId} {req : CarveRequest} {st : SystemState}
    {cap : Capability} {ut : UntypedObject}
    (hLk : SystemState.lookupSlotCap st src = some cap)
    (hTgt : cap.target = .object untypedId)
    (hUt : st.getUntyped? untypedId = some ut)
    (hDst : untypedRetypeDstRefusal dst st = .ok ())
    (hDev : (ut.isDevice && !req.objectType.deviceBackable) = false)
    (hExt : objectIdInAddressSpace st.machine childId = true)
    (hSmall : req.size < objectTypeAllocSize req.objectType) :
    untypedRetypeObject src childId dst req st = .error .untypedAllocSizeTooSmall := by
  rw [untypedRetypeObject_refused (by
    simp [untypedRetypeAdmittedAt, untypedStageAdmitted, hLk, hTgt, hUt, hSmall])]
  simp [untypedRetypeRefusalWith, hLk, hTgt, hUt, hDst, hDev, hExt, hSmall]

/-- **A carve the untyped's free region cannot hold is refused with
`untypedRegionExhausted`**, carrying the bytes left past the authority's free
index, once every earlier check passes and whatever the kernel heap holds —
the guarantee
`retypeFromUntyped_error_regionExhausted` gave the retired transition,
restated over the carve. -/
theorem untypedRetypeObject_refused_regionExhausted {src dst : CSpaceAddr}
    {childId untypedId : SeLe4n.ObjId} {req : CarveRequest} {st : SystemState}
    {cap : Capability} {ut : UntypedObject}
    (hLk : SystemState.lookupSlotCap st src = some cap)
    (hTgt : cap.target = .object untypedId)
    (hUt : st.getUntyped? untypedId = some ut)
    (hDst : untypedRetypeDstRefusal dst st = .ok ())
    (hDev : (ut.isDevice && !req.objectType.deviceBackable) = false)
    (hExt : objectIdInAddressSpace st.machine childId = true)
    (hSize : ¬ req.size < objectTypeAllocSize req.objectType)
    (hReset : retypeResetAdmitted st src untypedId = true)
    (hFull : ut.canAllocate (alignedCarveIndex req.objectType req.size ut
      (retypeFreeIndex st src cap)) req.size = false) :
    untypedRetypeObject src childId dst req st =
      .error (.untypedRegionExhausted (untypedMemoryLeft st src cap ut)) := by
  rw [untypedRetypeObject_refused (by
    simp [untypedRetypeAdmittedAt, untypedStageAdmitted, hLk, hTgt, hUt, hFull])]
  simp [untypedRetypeRefusalWith, hLk, hTgt, hUt, hDst, hDev, hExt, hSize, hReset,
    hFull]

theorem objectTypeAllocSize_pos (ty : KernelObjectType) : 0 < objectTypeAllocSize ty := by
  cases ty <;> simp [objectTypeAllocSize, SeLe4n.pageBytes]

/-- **WS-BP BP7.1; WS-ZA ZA5.4 part 14**: a successful carve is made on its
boundary — a page for the page kinds, a multiple of its own size for a kernel
object — at the authority capability's free index rounded up
(`alignedCarveIndex`), as seL4's `alignUp(freeRef, objectSize)`.  It is what
makes the base of a carved frame a page a descriptor can name. -/
theorem untypedStage_ok_aligned
    (st st' : SystemState) (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId) (newObj : KernelObject) (allocSize : Nat)
    (ut : UntypedObject) (cap : Capability)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    carveBaseAligned newObj.objectType allocSize ut
      (alignedCarveIndex newObj.objectType allocSize ut (retypeFreeIndex st authority cap)) = true := by
  obtain ⟨_, _, _, _, _, hSz, _⟩ :=
    untypedStage_ok_decompose st st' authority untypedId childId newObj allocSize hStep
  have hPos := objectTypeAllocSize_pos newObj.objectType
  exact carveBaseAligned_alignedCarveIndex _ _ _ _ (fun _ => by omega)

theorem untypedStage_ok_pageAligned
    (st st' : SystemState) (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId) (newObj : KernelObject) (allocSize : Nat)
    (ut : UntypedObject) (cap : Capability)
    (hReq : requiresPageAlignment newObj.objectType = true)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    allocationBasePageAligned ut
      (alignedCarveIndex newObj.objectType allocSize ut (retypeFreeIndex st authority cap)) = true := by
  rw [← carveBaseAligned_of_page hReq allocSize]
  exact untypedStage_ok_aligned st st' authority untypedId childId newObj allocSize ut cap
    hStep

/-- **WS-ZA ZA5.4 part 14**: a successful carve of a kernel kind is based on a
multiple of the carve's size — seL4's placement of every object — at the
capability's index rounded up, never below it. -/
theorem untypedStage_ok_sizeAligned
    (st st' : SystemState) (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId) (newObj : KernelObject) (allocSize : Nat)
    (ut : UntypedObject) (cap : Capability)
    (hReq : requiresSizeAlignment newObj.objectType = true)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    (ut.regionBase.toNat + alignedCarveIndex newObj.objectType allocSize ut (retypeFreeIndex st authority cap))
        % allocSize = 0 ∧
      (retypeFreeIndex st authority cap) ≤ alignedCarveIndex newObj.objectType allocSize ut (retypeFreeIndex st authority cap) := by
  have h := untypedStage_ok_aligned st st' authority untypedId childId newObj allocSize ut cap
    hStep
  have hNp : requiresPageAlignment newObj.objectType = false := by
    revert hReq; cases newObj.objectType <;> simp [requiresSizeAlignment, requiresPageAlignment]
  exact ⟨by simpa [carveBaseAligned, hNp, hReq] using h, le_alignedCarveIndex _ _ _ _⟩

/-- **WS-BP BP7.1 slice 4**: a request's scrub moves no object... -/
@[simp] theorem CarveRequest.scrub_objects (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) : (req.scrub st ut idx).objects = st.objects := by
  cases req <;> simp only [CarveRequest.scrub, carveZeroFrame, SeLe4n.zeroMemoryRange] <;> (try split) <;> rfl

/-- A scrub writes machine memory alone, so it keeps the derivation tree. -/
theorem CarveRequest.scrub_cdt (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) : (req.scrub st ut idx).cdt = st.cdt := by
  cases req <;> simp only [CarveRequest.scrub, carveZeroFrame, SeLe4n.zeroMemoryRange] <;> (try split) <;> rfl

/-- ...and none of the bookkeeping ghosts. -/
theorem CarveRequest.scrub_ghostsKept (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) : SystemState.ghostsKept (req.scrub st ut idx) st := by
  cases req <;> simp only [CarveRequest.scrub, carveZeroFrame, SeLe4n.zeroMemoryRange] <;> (try split) <;>
    exact ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩

/-- ...and no scheduler state. -/
@[simp] theorem CarveRequest.scrub_scheduler (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) : (req.scrub st ut idx).scheduler = st.scheduler := by
  cases req <;> simp only [CarveRequest.scrub, carveZeroFrame, SeLe4n.zeroMemoryRange] <;> (try split) <;> rfl

/-- ...and no core's resident thread: the scrub writes memory alone. -/
@[simp] theorem CarveRequest.scrub_residentCode (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) :
    (req.scrub st ut idx).machine.residentCode = st.machine.residentCode := by
  cases req <;> simp only [CarveRequest.scrub, carveZeroFrame, SeLe4n.zeroMemoryRange] <;> (try split) <;> rfl

@[simp] theorem CarveRequest.scrub_fpOwnerCode (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) :
    (req.scrub st ut idx).machine.fpOwnerCode = st.machine.fpOwnerCode := by
  cases req <;> simp only [CarveRequest.scrub, carveZeroFrame, SeLe4n.zeroMemoryRange] <;> (try split) <;> rfl

/-- **WS-ZA ZA5.4: what a successful carve writes** — `untypedRetypeObject`
read back on the state it was handed: the destination admitted there, the
carve, and the capability written into the destination slot over the scrubbed
state (`storeCNodeWith`), then its derivation edge.  Needs no invariant, so the
in-place form is proven equal to it unconditionally. -/
theorem untypedRetypeObject_ok_writes
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (req : CarveRequest)
    (st st' : SystemState)
    (hIdFresh : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    ∃ (utCap : Capability) (untypedId : SeLe4n.ObjId) (ut : UntypedObject)
      (st1 : SystemState),
      cspaceLookupSlot src st = .ok (utCap, st) ∧
      utCap.target = .object untypedId ∧
      st.getUntyped? untypedId = some ut ∧
      cspaceDstAdmitted dst st = true ∧
      UntypedStage src untypedId childId (req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))) req.size st st1 ∧
      st' = (((req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).storeCNodeWith dst.cnode
        (·.insert dst.slot (req.capability childId))).cdtAddChild src dst .retype).recordCarve
          untypedId ⟨childId, req.carveIndex ut (retypeFreeIndex st src utCap), req.size⟩ := by
  unfold untypedRetypeObject at hStep
  split at hStep
  · next hA =>
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
    subst hStep
    unfold untypedRetypeAdmittedAt at hA
    simp only [Bool.and_eq_true] at hA
    obtain ⟨_, hRest⟩ := hA
    cases hL : SystemState.lookupSlotCap st src with
    | none => rw [hL] at hRest; cases hRest
    | some utCap =>
      rw [hL] at hRest
      dsimp only at hRest
      cases hT : utCap.target with
      | object untypedId =>
        rw [hT] at hRest
        dsimp only at hRest
        cases hU : st.getUntyped? untypedId with
        | none => rw [hU] at hRest; cases hRest
        | some ut =>
          rw [hU] at hRest
          simp only [Bool.and_eq_true] at hRest
          obtain ⟨hD, hR⟩ := hRest
          have hUt : st.getObject? untypedId = some (.untyped ut) :=
            (SystemState.getUntyped?_eq_some_iff st untypedId ut).mp hU
          have hLkS : cspaceLookupSlot src st = .ok (utCap, st) := by
            unfold cspaceLookupSlot; rw [hL]
          refine ⟨utCap, untypedId, ut, untypedStageWrites src
            (req.carveIndex ut (retypeFreeIndex st src utCap)) childId
            (req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap)))
            req.size st, hLkS, hT, hU, hD,
            ⟨utCap, ut, hL, hUt, by rw [CarveRequest.object_objectType]; exact hR, hIdFresh, ?_⟩, ?_⟩
          · rw [CarveRequest.object_objectType]; rfl
          · unfold untypedRetypePerformAt
            simp only [hL, hT, hU]
      | _ => rw [hT] at hRest; cases hRest
  · cases hStep

/-- **WS-BP BP7.1: what a successful carve consists of** — the four steps of
`untypedRetypeObject`, read back.  The capability lookup returns the state it
was given, so every later step runs from `st` itself.  One owner for the case
analysis, so the invariant proofs that consume a carve read these equations
rather than re-running the operation's `match`.  The destination checked
before the carve is still admitted after it — the carve writes the untyped and
a fresh id, neither of them a CNode — so the write is `cspaceInsertSlot`'s. -/
theorem untypedRetypeObject_ok_decompose
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (req : CarveRequest)
    (st st' : SystemState) (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    ∃ (utCap : Capability) (untypedId : SeLe4n.ObjId) (ut : UntypedObject)
      (st1 st2 : SystemState),
      cspaceLookupSlot src st = .ok (utCap, st) ∧
      utCap.target = .object untypedId ∧
      st.getUntyped? untypedId = some ut ∧
      UntypedStage src untypedId childId (req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))) req.size st st1 ∧
      cspaceInsertSlot dst (req.capability childId) (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap)))
        = .ok ((), st2) ∧
      st' = (st2.cdtAddChild src dst .retype).recordCarve untypedId
        { objId := childId, offset := req.carveIndex ut (retypeFreeIndex st src utCap),
          size := req.size } := by
  obtain ⟨utCap, untypedId, ut, st1, hLk, hTgt, hUt, hD, hRt, rfl⟩ :=
    untypedRetypeObject_ok_writes src dst childId req st st' hIdFresh hStep
  have hFresh := untypedStage_childId_fresh src untypedId childId _ _ st st1 hRt
  obtain ⟨_, _, stCh, _, _, _, _, _, _, hStCh, hIdx⟩ :=
    untypedStage_ok_decompose st st1 src untypedId childId _ _ hRt
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hStCh
  have hDCh : cspaceDstAdmitted dst stCh = true := by
    unfold cspaceDstAdmitted at hD ⊢
    cases hC : st.getCNode? dst.cnode with
    | none => rw [hC] at hD; cases hD
    | some cn =>
      have hObjC : st.objects[dst.cnode]? = some (.cnode cn) :=
        (SystemState.getCNode?_eq_some_iff st dst.cnode cn).mp hC
      have hNeC : dst.cnode ≠ childId := by
        intro h; rw [h] at hObjC; rw [hObjC] at hFresh; cases hFresh
      have hC1 : stCh.getCNode? dst.cnode = some cn := by
        rw [SystemState.getCNode?_eq_some_iff,
          storeObject_objects_ne _ _ _ _ _ hNeC hObjInv hStCh, hObjC]
      rw [hC] at hD; rw [hC1]; exact hD
  have hD1 : cspaceDstAdmitted dst st1 = true := by
    rw [hIdx]; exact setCapFreeIndex_preserves_dstAdmitted hInvCh hDCh
  have hD' : cspaceDstAdmitted dst (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))) = true := by
    have hG : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).getCNode? dst.cnode = st1.getCNode? dst.cnode := by
      unfold SystemState.getCNode?; rw [CarveRequest.scrub_objects]
    unfold cspaceDstAdmitted at hD1 ⊢; rw [hG]; exact hD1
  exact ⟨utCap, untypedId, ut, st1, _, hLk, hTgt, hUt, hRt,
    cspaceInsertSlot_of_admitted hD' _, rfl⟩

/-- **A successful carve fit the kernel heap**: the request's bytes were within
the heap's free bytes the entry read (`CarveRequest.heapAdmitted`). -/
theorem untypedRetypeObject_ok_heapAdmitted
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (req : CarveRequest)
    (st st' : SystemState)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    req.heapAdmitted st childId = true := by
  unfold untypedRetypeObject at hStep
  split at hStep
  · next hA =>
    unfold untypedRetypeAdmittedAt at hA
    simp only [Bool.and_eq_true] at hA
    exact hA.1
  · cases hStep

/-- **A carve's refusal reads the kernel heap's free bytes only through its
admission bit** `heapOk`: two states that differ only in the heap's free bytes
answer the same refusal for the same bit, so the count itself never reaches the
caller.  What remains is the one bit, refused by the heap or not (CC-9,
`acceptedCovertChannel_heapAdmission`). -/
theorem untypedRetypeRefusalWith_heapFree (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (heapOk : Bool) (ty : KernelObjectType) (size : Nat) (free : UInt64) :
    untypedRetypeRefusalWith
        { st with machine := { st.machine with kernelHeapFreeBytes := free } }
        src dst childId heapOk ty size =
      untypedRetypeRefusalWith st src dst childId heapOk ty size := rfl

/-- **A carve the kernel heap cannot hold is refused last**, with
`untypedRegionExhausted` (seL4's `seL4_NotEnoughMemory`), once every other
check passes: the issuing capability names an untyped, the destination is an
empty addressable slot, and the device, address, size, reset and region checks
admit the carve — as the window asks the heap after every other check, and as
seL4's `decodeUntypedInvocation` checks the capability before the memory.  The
payload is the untyped's own bytes left (`untypedMemoryLeft`, seL4's
`memoryLeft`), never the kernel heap's free bytes, which every security label
shares. -/
theorem untypedRetypeObject_heapRefused {src dst : CSpaceAddr}
    {childId untypedId : SeLe4n.ObjId} {req : CarveRequest} {st : SystemState}
    {cap : Capability} {ut : UntypedObject}
    (hLk : SystemState.lookupSlotCap st src = some cap)
    (hTgt : cap.target = .object untypedId)
    (hUt : st.getUntyped? untypedId = some ut)
    (hDst : untypedRetypeDstRefusal dst st = .ok ())
    (hDev : (ut.isDevice && !req.objectType.deviceBackable) = false)
    (hExt : objectIdInAddressSpace st.machine childId = true)
    (hSize : ¬ req.size < objectTypeAllocSize req.objectType)
    (hReset : retypeResetAdmitted st src untypedId = true)
    (hRoom : ut.canAllocate (alignedCarveIndex req.objectType req.size ut
      (retypeFreeIndex st src cap)) req.size = true)
    (hHeap : req.heapAdmitted st childId = false) :
    untypedRetypeObject src childId dst req st =
      .error (.untypedRegionExhausted (untypedMemoryLeft st src cap ut)) := by
  rw [untypedRetypeObject_refused (by simp [untypedRetypeAdmittedAt, hHeap])]
  simp [untypedRetypeRefusalWith, hLk, hTgt, hUt, hDst, hDev, hExt, hSize, hReset, hRoom,
    hHeap]

/-- **The heap refusal leaves the state as it was**: answered in the state the
carve was handed (`RefusalCarrying.ofKernel`, the form the dispatcher answers
its caller from), so no object, slot, derivation edge or memory changed. -/
theorem untypedRetypeObject_heapRefused_stateUnchanged {src dst : CSpaceAddr}
    {childId untypedId : SeLe4n.ObjId} {req : CarveRequest} {st : SystemState}
    {cap : Capability} {ut : UntypedObject}
    (hLk : SystemState.lookupSlotCap st src = some cap)
    (hTgt : cap.target = .object untypedId)
    (hUt : st.getUntyped? untypedId = some ut)
    (hDst : untypedRetypeDstRefusal dst st = .ok ())
    (hDev : (ut.isDevice && !req.objectType.deviceBackable) = false)
    (hExt : objectIdInAddressSpace st.machine childId = true)
    (hSize : ¬ req.size < objectTypeAllocSize req.objectType)
    (hReset : retypeResetAdmitted st src untypedId = true)
    (hRoom : ut.canAllocate (alignedCarveIndex req.objectType req.size ut
      (retypeFreeIndex st src cap)) req.size = true)
    (hHeap : req.heapAdmitted st childId = false) :
    RefusalCarrying.ofKernel (untypedRetypeObject src childId dst req) st =
      .error (.untypedRegionExhausted (untypedMemoryLeft st src cap ut), st) := by
  unfold RefusalCarrying.ofKernel
  rw [untypedRetypeObject_heapRefused hLk hTgt hUt hDst hDev hExt hSize hReset hRoom hHeap]

/-- **Two heap refusals that differ only in the heap's free bytes answer the
same**: whenever the carve is refused by the heap in both states, its refusal
agrees — whatever else the states hold, so no check before the heap's reads
the count either. -/
theorem untypedRetypeObject_heapRefused_heapFree
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (req : CarveRequest)
    (st : SystemState) (free : UInt64) (hHeap : req.heapAdmitted st childId = false)
    (hHeap' : req.heapAdmitted
      { st with machine := { st.machine with kernelHeapFreeBytes := free } } childId = false) :
    untypedRetypeObject src childId dst req
        { st with machine := { st.machine with kernelHeapFreeBytes := free } } =
      untypedRetypeObject src childId dst req st := by
  have hA : ∀ s : SystemState, req.heapAdmitted s childId = false →
      untypedRetypeAdmittedAt s src dst childId req = false := by
    intro s h; unfold untypedRetypeAdmittedAt; simp only [h, Bool.false_and]
  rw [untypedRetypeObject_refused (hA _ hHeap'), untypedRetypeObject_refused (hA _ hHeap),
    hHeap', hHeap]
  exact congrArg Except.error
    (untypedRetypeRefusalWith_heapFree st src dst childId false req.objectType req.size free)

/-- **WS-BP BP7.1: the carved frame's page is inside its untyped, on a page
boundary, and of its untyped's memory kind.**  The whole of what "memory is
authority" asks of a carve: the frame names one page the untyped owned
(`[regionBase, regionBase + regionSize)`), a descriptor can name it, and a
device untyped cannot be turned into RAM or the reverse. -/
theorem untypedNextFrame_of_retype_ok
    (st st' : SystemState) (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId) (ut : UntypedObject) (cap : Capability)
    (hObj : st.objects[untypedId]? = some (.untyped ut))
    (hLk : cspaceLookupSlot authority st = .ok (cap, st))
    (hRegion : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64)
    (hStep : UntypedStage authority untypedId childId
      (.frame (untypedNextFrame ut (alignedCarveIndex .frame SeLe4n.pageBytes ut (retypeFreeIndex st authority cap)))) SeLe4n.pageBytes st st') :
    ut.regionBase.toNat ≤ (untypedNextFrame ut (alignedCarveIndex .frame SeLe4n.pageBytes ut (retypeFreeIndex st authority cap))).base.toNat ∧
    (untypedNextFrame ut (alignedCarveIndex .frame SeLe4n.pageBytes ut (retypeFreeIndex st authority cap))).base.toNat + SeLe4n.pageBytes ≤
      ut.regionBase.toNat + ut.regionSize ∧
    (untypedNextFrame ut (alignedCarveIndex .frame SeLe4n.pageBytes ut (retypeFreeIndex st authority cap))).wellFormed ∧
    (untypedNextFrame ut (alignedCarveIndex .frame SeLe4n.pageBytes ut (retypeFreeIndex st authority cap))).isDevice = ut.isDevice := by
  obtain ⟨ut₀, cap₀, _, hObj₀, _, _, hLk₀, _, hCan, _, _⟩ :=
    untypedStage_ok_decompose st st' authority untypedId childId _ _ hStep
  rw [hObj] at hObj₀
  have hEq : ut₀ = ut := by cases hObj₀; rfl
  subst hEq
  rw [hLk] at hLk₀
  have hEqC : cap₀ = cap := by cases hLk₀; rfl
  subst hEqC
  have hAligned := untypedStage_ok_pageAligned st st' authority untypedId childId
    _ _ ut₀ cap₀ rfl hStep
  simp only [KernelObject.objectType] at hCan hAligned
  simp only [UntypedObject.canAllocate, Bool.and_eq_true, decide_eq_true_eq] at hCan
  simp only [allocationBasePageAligned, beq_iff_eq] at hAligned
  -- The carve lies below the untyped's end, under `2 ^ 64`: its address does not wrap.
  have hB : (SeLe4n.PAddr.ofNat (ut₀.regionBase.toNat + alignedCarveIndex .frame SeLe4n.pageBytes ut₀ (retypeFreeIndex st authority cap₀))).toNat =
      ut₀.regionBase.toNat + alignedCarveIndex .frame SeLe4n.pageBytes ut₀ (retypeFreeIndex st authority cap₀) := SeLe4n.PAddr.toNat_ofNat _ (by omega)
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp only [untypedNextFrame, SeLe4n.PAddr.ofWord_add_toUInt64, hB]; omega
  · simp only [untypedNextFrame, SeLe4n.PAddr.ofWord_add_toUInt64, hB]; omega
  · simp only [untypedNextFrame, SeLe4n.PAddr.ofWord_add_toUInt64, FrameObject.wellFormed, hB]
    simpa [SeLe4n.pageBytes] using hAligned

/-- **WS-BP BP7.1 slice 4b (`v0.36.10`): a carved VSpace root's table page is
inside its untyped, on a page boundary, and RAM.**  The root counterpart of
`untypedNextFrame_of_retype_ok`: the page a PE will be told to walk is one page
the untyped owned, a descriptor base can name it, and it is never MMIO — a
device untyped cannot back a root (`KernelObjectType.deviceBackable`). -/
theorem untypedNextVSpaceRoot_of_retype_ok
    (st st' : SystemState) (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId) (ut : UntypedObject) (cap : Capability)
    (hObj : st.objects[untypedId]? = some (.untyped ut))
    (hLk : cspaceLookupSlot authority st = .ok (cap, st))
    (hRegion : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64)
    (hStep : UntypedStage authority untypedId childId
      (.vspaceRoot (untypedNextVSpaceRoot ut (alignedCarveIndex .vspaceRoot (objectTypeAllocSize .vspaceRoot) ut (retypeFreeIndex st authority cap)))) (objectTypeAllocSize .vspaceRoot) st st') :
    (untypedNextVSpaceRoot ut (alignedCarveIndex .vspaceRoot (objectTypeAllocSize .vspaceRoot) ut (retypeFreeIndex st authority cap))).tableBase =
      some (untypedNextFrame ut (alignedCarveIndex .vspaceRoot (objectTypeAllocSize .vspaceRoot) ut (retypeFreeIndex st authority cap) + tablePageOffset)).base ∧
    ut.regionBase.toNat ≤ (untypedNextFrame ut (alignedCarveIndex .vspaceRoot (objectTypeAllocSize .vspaceRoot) ut (retypeFreeIndex st authority cap) + tablePageOffset)).base.toNat ∧
    (untypedNextFrame ut (alignedCarveIndex .vspaceRoot (objectTypeAllocSize .vspaceRoot) ut (retypeFreeIndex st authority cap) + tablePageOffset)).base.toNat + SeLe4n.pageBytes ≤
      ut.regionBase.toNat + ut.regionSize ∧
    (untypedNextFrame ut (alignedCarveIndex .vspaceRoot (objectTypeAllocSize .vspaceRoot) ut (retypeFreeIndex st authority cap) + tablePageOffset)).base.toNat % SeLe4n.pageBytes = 0 ∧
    ut.isDevice = false := by
  obtain ⟨ut₀, cap₀, _, hObj₀, hDev, _, hLk₀, _, hCan, _, _⟩ :=
    untypedStage_ok_decompose st st' authority untypedId childId _ _ hStep
  rw [hObj] at hObj₀
  have hEq : ut₀ = ut := by cases hObj₀; rfl
  subst hEq
  rw [hLk] at hLk₀
  have hEqC : cap₀ = cap := by cases hLk₀; rfl
  subst hEqC
  have hAligned := (untypedStage_ok_sizeAligned st st' authority untypedId childId
    _ _ ut₀ cap₀ rfl hStep).1
  simp only [KernelObject.objectType] at hCan hAligned
  simp only [UntypedObject.canAllocate, Bool.and_eq_true, decide_eq_true_eq] at hCan
  -- The carve lies below the untyped's end, under `2 ^ 64`: its address does not wrap.
  have hB : (SeLe4n.PAddr.ofNat (ut₀.regionBase.toNat + alignedCarveIndex .vspaceRoot (objectTypeAllocSize .vspaceRoot) ut₀ (retypeFreeIndex st authority cap₀))).toNat =
      ut₀.regionBase.toNat + alignedCarveIndex .vspaceRoot (objectTypeAllocSize .vspaceRoot) ut₀ (retypeFreeIndex st authority cap₀) := SeLe4n.PAddr.toNat_ofNat _ (by omega)
  have hSz : objectTypeAllocSize .vspaceRoot = 16384 := rfl
  have hPg : SeLe4n.pageBytes = 4096 := rfl
  have hOff : tablePageOffset = 12288 := tablePageOffset_eq
  simp only [hSz] at hCan hB hAligned ⊢
  -- The table page is the range's top page, still below the untyped's end.
  have hT : (SeLe4n.PAddr.ofNat (ut₀.regionBase.toNat + (alignedCarveIndex .vspaceRoot 16384 ut₀
      (retypeFreeIndex st authority cap₀) + tablePageOffset))).toNat =
      ut₀.regionBase.toNat + (alignedCarveIndex .vspaceRoot 16384 ut₀
        (retypeFreeIndex st authority cap₀) + tablePageOffset) :=
    SeLe4n.PAddr.toNat_ofNat _ (by omega)
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp only [untypedNextFrame, SeLe4n.PAddr.ofWord_add_toUInt64, hT]; omega
  · simp only [untypedNextFrame, SeLe4n.PAddr.ofWord_add_toUInt64, hT, hPg]; omega
  · simp only [untypedNextFrame, SeLe4n.PAddr.ofWord_add_toUInt64, hT]
    simp only [SeLe4n.pageBytes] at hAligned ⊢
    omega
  · rcases hDev with h | h
    · exact h
    · simp [KernelObject.objectType, KernelObjectType.deviceBackable] at h

/-- **WS-BP BP7.1**: the scrub moves no object. -/
@[simp] theorem carveZeroFrame_objects (st : SystemState) (frame : FrameObject) :
    (carveZeroFrame st frame).objects = st.objects := by
  unfold carveZeroFrame; split <;> rfl

/-- **WS-BP BP7.1**: ...and no scheduler state. -/
@[simp] theorem carveZeroFrame_scheduler (st : SystemState) (frame : FrameObject) :
    (carveZeroFrame st frame).scheduler = st.scheduler := by
  unfold carveZeroFrame; split <;> rfl

/-- **WS-BP BP7.1**: ...and every other field but `machine` and the physical-write
ledger (WS-BP BP7.2) — the record is the input with the machine's memory
rewritten and the scrub recorded, or the input itself. -/
theorem carveZeroFrame_eq (st : SystemState) (frame : FrameObject) :
    carveZeroFrame st frame =
      { st with machine := (carveZeroFrame st frame).machine
                physicalWrites := (carveZeroFrame st frame).physicalWrites
                physicalWritesDrained := (carveZeroFrame st frame).physicalWritesDrained } := by
  unfold carveZeroFrame; split <;> rfl

/-- **WS-BP BP7.1**: a RAM frame's page is zero after the scrub. -/
theorem carveZeroFrame_zeroed (st : SystemState) (frame : FrameObject)
    (hRam : frame.isDevice = false) :
    SeLe4n.memoryZeroed (carveZeroFrame st frame).machine frame.base SeLe4n.pageBytes := by
  unfold carveZeroFrame
  simp only [hRam, Bool.false_eq_true, ↓reduceIte]
  exact SeLe4n.zeroMemoryRange_establishes_memoryZeroed st.machine _ _

/-- **WS-BP post-landing audit (`v0.36.32`)**: the scrub of a RAM frame records
exactly one physical write, the zeroing of the frame's own page — the write
whose `PhysicalWrite.icacheMaintenance` is the frame's clean-to-PoU
(`carveZeroFrame_discharges_carveScrub_obligation`). -/
theorem carveZeroFrame_pendingPhysicalWrites (st : SystemState) (frame : FrameObject)
    (hRam : frame.isDevice = false) :
    (carveZeroFrame st frame).pendingPhysicalWrites =
      st.pendingPhysicalWrites ++
        [SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage frame.base] := by
  unfold carveZeroFrame
  simp only [hRam, Bool.false_eq_true, ↓reduceIte, SystemState.pendingPhysicalWrites,
    SeLe4n.Kernel.Architecture.PhysicalWriteLedger.toList_pushAfter]

/-- **WS-BP post-landing audit (`v0.36.32`)**: a device frame's scrub records
nothing — its page is MMIO, where a store is a command — so it owes no
maintenance either. -/
theorem carveZeroFrame_device (st : SystemState) (frame : FrameObject)
    (hDev : frame.isDevice = true) : carveZeroFrame st frame = st := by
  unfold carveZeroFrame
  simp only [hDev, ↓reduceIte]

/-- **WS-BP BP7.1 slice 4: the carved child untyped's region is inside its
parent, on a multiple of its own size `2 ^ b` and so on a page boundary, and of its
parent's memory kind.**  The child-untyped counterpart of
`untypedNextFrame_of_retype_ok`. -/
theorem untypedNextChild_of_retype_ok
    (st st' : SystemState) (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId) (ut : UntypedObject) (cap : Capability) (b : Nat)
    (hObj : st.objects[untypedId]? = some (.untyped ut))
    (hLk : cspaceLookupSlot authority st = .ok (cap, st))
    (hRegion : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64)
    (hStep : UntypedStage authority untypedId childId
      (.untyped (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) b)) (2 ^ b) st st') :
    ut.regionBase.toNat ≤ (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) b).regionBase.toNat ∧
    (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) b).regionBase.toNat +
        (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) b).regionSize ≤
      ut.regionBase.toNat + ut.regionSize ∧
    (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) b).regionSize = 2 ^ b ∧
    (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) b).regionBase.toNat % 2 ^ b = 0 ∧
    (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) b).regionBase.toNat % SeLe4n.pageBytes = 0 ∧
    (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) b).isDevice = ut.isDevice := by
  obtain ⟨ut₀, cap₀, _, hObj₀, _, hSz, hLk₀, _, hCan, _, _⟩ :=
    untypedStage_ok_decompose st st' authority untypedId childId _ _ hStep
  rw [hObj] at hObj₀
  have hEq : ut₀ = ut := by cases hObj₀; rfl
  subst hEq
  rw [hLk] at hLk₀
  have hEqC : cap₀ = cap := by cases hLk₀; rfl
  subst hEqC
  have hAligned := (untypedStage_ok_sizeAligned st st' authority untypedId childId
    _ _ ut₀ cap₀ rfl hStep).1
  simp only [KernelObject.objectType] at hCan hAligned hSz
  simp only [UntypedObject.canAllocate, Bool.and_eq_true, decide_eq_true_eq] at hCan
  simp only [objectTypeAllocSize] at hSz
  -- The size is at least a page (`objectTypeAllocSize .untyped`), so `b ≥ 12`
  -- and a multiple of `2 ^ b` is a multiple of a page.
  have hb : 12 ≤ b := by
    apply Classical.byContradiction
    intro hlt
    have : 2 ^ b < 2 ^ 12 := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hPage : SeLe4n.pageBytes ∣ 2 ^ b := by
    have h := Nat.pow_dvd_pow 2 hb
    simpa [SeLe4n.pageBytes] using h
  -- The carve lies below the untyped's end, under `2 ^ 64`: its address does not wrap.
  have hB : (SeLe4n.PAddr.ofNat (ut₀.regionBase.toNat + alignedCarveIndex .untyped (2 ^ b) ut₀ (retypeFreeIndex st authority cap₀))).toNat =
      ut₀.regionBase.toNat + alignedCarveIndex .untyped (2 ^ b) ut₀ (retypeFreeIndex st authority cap₀) := SeLe4n.PAddr.toNat_ofNat _ (by omega)
  -- The child's size `2 ^ b` fits in the parent's word, so it is its word.
  have hb64 : b < 64 := by
    have hlt : 2 ^ b < 2 ^ 64 := by have := ut₀.regionSize_lt; omega
    exact (Nat.pow_lt_pow_iff_right (by decide)).mp hlt
  have hSzC := untypedNextChild_regionSize ut₀
    (alignedCarveIndex .untyped (2 ^ b) ut₀ (retypeFreeIndex st authority cap₀)) hb64
  refine ⟨?_, ?_, hSzC, ?_, ?_, rfl⟩
  · simp only [untypedNextChild, SeLe4n.PAddr.ofWord_add_toUInt64, hB]; omega
  · rw [hSzC]
    simp only [untypedNextChild, SeLe4n.PAddr.ofWord_add_toUInt64, hB]; omega
  · simp only [untypedNextChild, SeLe4n.PAddr.ofWord_add_toUInt64, hB]
    exact hAligned
  · simp only [untypedNextChild, SeLe4n.PAddr.ofWord_add_toUInt64, hB]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hPage (Nat.dvd_of_mod_eq_zero hAligned))

/-- **WS-BP BP7.1: the carve's payoff** — after a successful carve the store holds
the requested object at the child id, carved from the untyped the invoked
capability names, and the destination CNode holds the request's capability at
the destination slot.  With `untypedNextFrame_of_retype_ok` and
`untypedNextChild_of_retype_ok` this is the whole claim: the caller now holds a
capability to memory its untyped owned, and to nothing else. -/
theorem untypedRetypeObject_ok_carved
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (req : CarveRequest)
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    ∃ (untypedId : SeLe4n.ObjId) (ut : UntypedObject) (utCap : Capability) (st1 : SystemState),
      st.objects[untypedId]? = some (.untyped ut) ∧
      cspaceLookupSlot src st = .ok (utCap, st) ∧
      UntypedStage src untypedId childId (req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))) req.size st st1 ∧
      ((∀ cn, req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap)) ≠ .cnode cn) →
        (∀ t, req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap)) ≠ .tcb t) →
        st'.objects[childId]? = some (req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap)))) ∧
      (st'.objects[childId]?).map KernelObject.withoutLinks =
        some (req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))).withoutLinks ∧
      ∃ cn cn' : CNode, st'.objects[dst.cnode]? = some (.cnode cn') ∧
        cn'.withoutLinks = (cn.insert dst.slot (req.capability childId)).withoutLinks := by
  obtain ⟨_, _, _, _, _, _, _, hD, _, _⟩ :=
    untypedRetypeObject_ok_writes src dst childId req st st' hIdFresh hStep
  obtain ⟨utCap, untypedId, ut, st1, st2, hLk, _, hUt, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hObjInv hIdFresh hStep
  have hObj : st.objects[untypedId]? = some (.untyped ut) :=
    (SystemState.getUntyped?_eq_some_iff st untypedId ut).mp hUt
  obtain ⟨_, _, stCh, _, _, _, _, _, _, hStCh, hIdx⟩ :=
    untypedStage_ok_decompose st st1 src untypedId childId _ _ hRt
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hStCh
  have hInv1 : st1.objects.invExt := by
    rw [hIdx]; exact setCapFreeIndex_preserves_objects_invExt hInvCh
  have hAtCh : stCh.objects[childId]? = some (req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))) :=
    storeObject_objects_eq _ _ _ _ hObjInv hStCh
  have hNeSrc : childId ≠ src.cnode := by
    intro h
    have hFr := untypedStage_childId_fresh src untypedId childId _ _ st st1 hRt
    have hL : (SystemState.lookupSlotCap st src).isSome = true := by
      unfold cspaceLookupSlot at hLk
      cases hq : SystemState.lookupSlotCap st src with
      | none =>
        rw [hq] at hLk
        exfalso; revert hLk; dsimp only; split <;> simp
      | some _ => rfl
    have hC := cnodeInvoked_of_lookupSlotCap hL
    unfold cnodeInvoked SystemState.getCNode? at hC
    rw [← h] at hC
    cases hq : st.objects[childId]? with
    | none => rw [hq] at hC; cases hC
    | some _ => rw [hq] at hFr; cases hFr
  have hAt1 : st1.objects[childId]? = some (req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))) := by
    rw [hIdx, setCapFreeIndex_objects_ne hInvCh hNeSrc]; exact hAtCh
  have hInvZ : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).objects.invExt := by
    rw [CarveRequest.scrub_objects]; exact hInv1
  obtain ⟨cn, hCnPre, hCnPost⟩ := cspaceInsertSlot_objects_eq _ _ _ _ hInvZ hIns
  -- The destination CNode existed before the carve, and the child id held
  -- nothing (the child id is fresh, `carveIdFresh`): they are two keys.
  have hNe : childId ≠ dst.cnode := by
    intro h
    have hFr := untypedStage_childId_fresh src untypedId childId _ _ st st1 hRt
    unfold cspaceDstAdmitted SystemState.getCNode? at hD
    rw [← h] at hD
    cases hq : st.objects[childId]? with
    | none => rw [hq] at hD; cases hD
    | some _ => rw [hq] at hFr; cases hFr
  have hAt2 : st2.objects[childId]? = some (req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))) := by
    rw [cspaceInsertSlot_preserves_objects_ne _ _ _ _ _ hNe hInvZ hIns,
      CarveRequest.scrub_objects]; exact hAt1
  have hR := (SystemState.cdtAddChild_agreeObjects
    (cspaceInsertSlot_preserves_objects_invExt _ _ _ _ hInvZ hIns) src dst .retype).1
  obtain ⟨cn', hC, hw⟩ := hR.cnode_fwd hCnPost
  have hW : ((st2.cdtAddChild src dst .retype).objects[childId]?).map KernelObject.withoutLinks =
      some (req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))).withoutLinks := by
    rw [(hR childId).map_withoutLinks, hAt2]; rfl
  exact ⟨untypedId, ut, utCap, st1, hObj, hLk, hRt, fun hn ht => hR.obj_fwd hAt2 hn ht, hW, cn, cn',
    hC, hw⟩

/-- **WS-BP BP7.1: a frame carve's payoff** — the frame is the page at the
invoked capability's free index rounded up to a page, inside the untyped, on a page boundary and of its memory
kind, and the destination holds the frame capability. -/
theorem untypedRetypeObject_ok_frame
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hRegions : ∀ (oid : SeLe4n.ObjId) (ut : UntypedObject), st.objects[oid]? = some (.untyped ut) →
      ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64)
    (hIdFresh : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst .frame st = .ok ((), st')) :
    ∃ (untypedId : SeLe4n.ObjId) (ut : UntypedObject) (idx : Nat),
      st.objects[untypedId]? = some (.untyped ut) ∧
      st'.getFrame? childId = some (untypedNextFrame ut idx) ∧
      ut.regionBase.toNat ≤ (untypedNextFrame ut idx).base.toNat ∧
      (untypedNextFrame ut idx).base.toNat + SeLe4n.pageBytes ≤
        ut.regionBase.toNat + ut.regionSize ∧
      (untypedNextFrame ut idx).wellFormed ∧
      (untypedNextFrame ut idx).isDevice = ut.isDevice ∧
      ∃ cn cn' : CNode, st'.objects[dst.cnode]? = some (.cnode cn') ∧
        cn'.withoutLinks = (cn.insert dst.slot (frameCapability childId)).withoutLinks := by
  obtain ⟨untypedId, ut, utCap, st1, hObj, hLk, hRt, hAt, -, hCn⟩ :=
    untypedRetypeObject_ok_carved src dst childId .frame st st' hObjInv hIdFresh hStep
  obtain ⟨hLo, hHi, hWf, hDev⟩ := untypedNextFrame_of_retype_ok st st1 src untypedId childId
    ut utCap hObj hLk (hRegions _ _ hObj) hRt
  refine ⟨untypedId, ut, alignedCarveIndex .frame SeLe4n.pageBytes ut (retypeFreeIndex st src utCap), hObj, ?_, hLo,
    hHi, hWf, hDev, hCn⟩
  simp only [SystemState.getFrame?, hAt (by intro _ h; simp [CarveRequest.object] at h)
      (by intro _ h; simp [CarveRequest.object] at h),
    CarveRequest.object]
  rfl

/-- **WS-BP BP7.1 slice 4 (`v0.36.8`): a child-untyped carve's payoff** — the
store holds, at the child id, an untyped whose region lies inside its parent's
on a multiple of its own size `2 ^ b` (and so on a page), of the parent's memory
kind; and the destination holds a capability carrying
`.retype` to it, so the caller can carve from the child and reset it. -/
theorem untypedRetypeObject_ok_untyped
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (b : Nat) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hRegions : ∀ (oid : SeLe4n.ObjId) (ut : UntypedObject), st.objects[oid]? = some (.untyped ut) →
      ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64)
    (hIdFresh : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst (.untyped b) st = .ok ((), st')) :
    ∃ (untypedId : SeLe4n.ObjId) (ut : UntypedObject) (idx : Nat),
      st.objects[untypedId]? = some (.untyped ut) ∧
      st'.objects[childId]? = some (.untyped (untypedNextChild ut idx b)) ∧
      ut.regionBase.toNat ≤ (untypedNextChild ut idx b).regionBase.toNat ∧
      (untypedNextChild ut idx b).regionBase.toNat + 2 ^ b ≤
        ut.regionBase.toNat + ut.regionSize ∧
      (untypedNextChild ut idx b).regionBase.toNat % 2 ^ b = 0 ∧
      (untypedNextChild ut idx b).regionBase.toNat % SeLe4n.pageBytes = 0 ∧
      (untypedNextChild ut idx b).isDevice = ut.isDevice ∧
      ∃ cn cn' : CNode, st'.objects[dst.cnode]? = some (.cnode cn') ∧
        cn'.withoutLinks = (cn.insert dst.slot (untypedCapability childId)).withoutLinks := by
  obtain ⟨untypedId, ut, utCap, st1, hObj, hLk, hRt, hAt, -, hCn⟩ :=
    untypedRetypeObject_ok_carved src dst childId (.untyped b) st st' hObjInv hIdFresh hStep
  obtain ⟨hLo, hHi, hSz, hSzAl, hAl, hDev⟩ :=
    untypedNextChild_of_retype_ok st st1 src untypedId childId ut utCap b hObj hLk
      (hRegions _ _ hObj) hRt
  rw [hSz] at hHi
  exact ⟨untypedId, ut, alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st src utCap), hObj, hAt (by intro _ h; simp [CarveRequest.object] at h)
      (by intro _ h; simp [CarveRequest.object] at h),
    hLo, hHi, hSzAl, hAl, hDev, hCn⟩

/-- **WS-BP BP7.1 slice 4b (`v0.36.10`): a VSpace-root carve's payoff** — the
store holds, at the child id, a root with no mappings, registered under an ASID
that was non-zero, in range and **free in the ASID table before the carve**, and
whose table base is a page inside the untyped, on a page boundary, of RAM; and
the destination holds a read/write capability to it.  This is what the in-place
retype could not say (`v0.36.9`): the root it built at ASID `0` took an entry
another root held. -/
theorem untypedRetypeObject_ok_vspaceRoot
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId)
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hRegions : ∀ (oid : SeLe4n.ObjId) (ut : UntypedObject), st.objects[oid]? = some (.untyped ut) →
      ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64)
    (hIdFresh : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst .vspaceRoot st = .ok ((), st')) :
    ∃ (untypedId : SeLe4n.ObjId) (ut : UntypedObject) (idx : Nat),
      st.objects[untypedId]? = some (.untyped ut) ∧
      st'.objects[childId]? = some (.vspaceRoot (untypedNextVSpaceRoot ut idx)) ∧
      (untypedNextVSpaceRoot ut idx).asid = SeLe4n.ASID.invalid ∧
      (untypedNextVSpaceRoot ut idx).tableBase = some (untypedNextFrame ut (idx + tablePageOffset)).base ∧
      ut.regionBase.toNat ≤ (untypedNextFrame ut (idx + tablePageOffset)).base.toNat ∧
      (untypedNextFrame ut (idx + tablePageOffset)).base.toNat + SeLe4n.pageBytes ≤
        ut.regionBase.toNat + ut.regionSize ∧
      (untypedNextFrame ut (idx + tablePageOffset)).base.toNat % SeLe4n.pageBytes = 0 ∧
      ut.isDevice = false ∧
      ∃ cn cn' : CNode, st'.objects[dst.cnode]? = some (.cnode cn') ∧
        cn'.withoutLinks = (cn.insert dst.slot (vspaceRootCapability childId)).withoutLinks := by
  obtain ⟨untypedId, ut, utCap, st1, hObj, hLk, hRt, hAt, -, hCn⟩ :=
    untypedRetypeObject_ok_carved src dst childId .vspaceRoot st st' hObjInv hIdFresh hStep
  obtain ⟨hTb, hLo, hHi, hAl, hDev⟩ :=
    untypedNextVSpaceRoot_of_retype_ok st st1 src untypedId childId ut utCap hObj hLk
      (hRegions _ _ hObj) hRt
  exact ⟨untypedId, ut, alignedCarveIndex .vspaceRoot (objectTypeAllocSize .vspaceRoot) ut (retypeFreeIndex st src utCap), hObj, hAt (by intro _ h; simp [CarveRequest.object] at h)
      (by intro _ h; simp [CarveRequest.object] at h),
    rfl, hTb, hLo, hHi, hAl, hDev, hCn⟩

/-! ### WS-ZA ZA5.4 part 14: the kernel objects a carve makes

Each payoff names the object the store holds at the child id after a successful
carve — the object seL4's `createObject` makes for that type — and the
capability, with every right, that the destination slot now holds. -/

/-- A carve's slot write, for a kernel-object request: the destination CNode
holds the all-rights capability to the child. -/
theorem untypedRetypeObject_ok_kernelCapability
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (req : CarveRequest)
    (st st' : SystemState) (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st'))
    (hKernel : req.capability childId = kernelObjectCapability childId) :
    ∃ cn cn' : CNode, st'.objects[dst.cnode]? = some (.cnode cn') ∧
      cn'.withoutLinks = (cn.insert dst.slot (kernelObjectCapability childId)).withoutLinks := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hCn⟩ :=
    untypedRetypeObject_ok_carved src dst childId req st st' hObjInv hIdFresh hStep
  rw [hKernel] at hCn; exact hCn

/-- **A carved TCB** is the thread seL4's `createObject` makes for
`seL4_TCBObject`: inactive, not blocked in IPC, at priority and maximum
controlled priority `0`, in the domain and on the core the request names, bound
to no scheduling context or notification, queued on no run queue and with both
space slots empty.  Its space-slot links are the only part the derivation edge's
write may touch, so the payoff reads the thread through them. -/
theorem untypedRetypeObject_ok_tcb
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst (.tcb dom core) st = .ok ((), st')) :
    ∃ tcb : TCB, st'.objects[childId]? = some (.tcb tcb) ∧
      tcb.withoutLinks = (carvedTcb childId dom core).withoutLinks ∧
      tcb.tid = SeLe4n.ThreadId.ofObjId childId ∧
      tcb.threadState = .Inactive ∧ tcb.ipcState = .ready ∧
      tcb.priority = SeLe4n.Priority.ofNat 0 ∧
      tcb.maxControlledPriority = SeLe4n.Priority.ofNat 0 ∧
      tcb.domain = dom ∧ tcb.cpuAffinity = some core ∧
      tcb.schedContextBinding = .unbound ∧ tcb.boundNotification = none ∧
      tcb.runCoreCode = SeLe4n.Kernel.Concurrency.numCores ∧ tcb.pendingMessage = none ∧
      tcb.spaceCells = Vector.replicate 5 none := by
  obtain ⟨_, _, _, _, _, _, _, _, hW, -⟩ :=
    untypedRetypeObject_ok_carved src dst childId (.tcb dom core) st st' hObjInv hIdFresh hStep
  cases hO : st'.objects[childId]? with
  | none => rw [hO] at hW; cases hW
  | some o =>
    rw [hO] at hW
    cases o <;> simp [CarveRequest.object, KernelObject.withoutLinks] at hW
    rename_i tcb
    refine ⟨tcb, rfl, hW, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.tid) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.threadState) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.ipcState) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.priority) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.maxControlledPriority) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.domain) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.cpuAffinity) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.schedContextBinding) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.boundNotification) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.runCoreCode) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.pendingMessage) hW
    · exact (TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.spaceCells) hW).trans
        (Vector.toArray_inj.mp (CapArray.view_empty 5 _))

/-- A carved thread is queued on no core. -/
theorem untypedRetypeObject_ok_tcb_notQueued
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst (.tcb dom core) st = .ok ((), st'))
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    st'.queuedOn c (SeLe4n.ThreadId.ofObjId childId) = false := by
  obtain ⟨tcb, hO, -, -, -, -, -, -, -, -, -, -, hRc, -⟩ :=
    untypedRetypeObject_ok_tcb src dst childId dom core st st' hObjInv hIdFresh hStep
  unfold SystemState.queuedOn SystemState.getTcb?
  rw [SeLe4n.ThreadId.toObjId_ofObjId, hO]
  simp [hRc]

/-- **A carved endpoint** is idle: its ring is empty. -/
theorem untypedRetypeObject_ok_endpoint
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst .endpoint st = .ok ((), st')) :
    st'.objects[childId]? = some (.endpoint (({} : Endpoint))) ∧
      ({} : Endpoint).waitHeadCode = 0 := by
  obtain ⟨_, _, _, _, _, _, _, hAt, -, -⟩ :=
    untypedRetypeObject_ok_carved src dst childId .endpoint st st' hObjInv hIdFresh hStep
  exact ⟨hAt (by intro _ h; simp [CarveRequest.object] at h)
    (by intro _ h; simp [CarveRequest.object] at h), rfl⟩

/-- **A carved notification** is idle: no thread waits on it and no badge is
pending. -/
theorem untypedRetypeObject_ok_notification
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst .notification st = .ok ((), st')) :
    st'.objects[childId]? = some (.notification { state := .idle }) := by
  obtain ⟨_, _, _, _, _, _, _, hAt, -, -⟩ :=
    untypedRetypeObject_ok_carved src dst childId .notification st st' hObjInv hIdFresh hStep
  exact hAt (by intro _ h; simp [CarveRequest.object] at h)
    (by intro _ h; simp [CarveRequest.object] at h)

/-- **A carved CNode** has `2 ^ radixBits` slots, every one empty (WS-SX SX2: a
CNode holds no guard; the capability to it does). -/
theorem untypedRetypeObject_ok_cnode
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (r : Nat) (hr : r ≤ maxCSpaceDepth)
    (st st' : SystemState) (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst (.cnode r hr) st = .ok ((), st')) :
    ∃ cn : CNode, st'.objects[childId]? = some (.cnode cn) ∧
      cn.withoutLinks = (carvedCNode r).withoutLinks ∧
      cn.radixWidth = (carvedCNode r).radixWidth ∧
      ∀ s, cn.lookup s = (carvedCNode r).lookup s := by
  obtain ⟨_, _, _, _, _, _, _, _, hW, -⟩ :=
    untypedRetypeObject_ok_carved src dst childId (.cnode r hr) st st' hObjInv hIdFresh hStep
  cases hO : st'.objects[childId]? with
  | none => rw [hO] at hW; cases hW
  | some o =>
    rw [hO] at hW
    cases o <;> simp [CarveRequest.object, KernelObject.withoutLinks] at hW
    rename_i cn
    exact ⟨cn, rfl, hW, CNode.proj_eq_of_withoutLinks_eq CNode.radixWidth hW,
      fun s => CNode.proj_eq_of_withoutLinks_eq (fun c => c.lookup s) hW⟩

/-- **A carved reply** answers no caller and is linked to no other reply. -/
theorem untypedRetypeObject_ok_reply
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst .reply st = .ok ((), st')) :
    st'.objects[childId]? =
        some (.reply (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId))) ∧
      (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId)).caller = none ∧
      (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId)).prev = none ∧
      (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId)).next = none := by
  obtain ⟨_, _, _, _, _, _, _, hAt, -, -⟩ :=
    untypedRetypeObject_ok_carved src dst childId .reply st st' hObjInv hIdFresh hStep
  exact ⟨hAt (by intro _ h; simp [CarveRequest.object] at h)
    (by intro _ h; simp [CarveRequest.object] at h), rfl, rfl, rfl⟩

/-- **A carved scheduling context** is bound to no thread and has a zero budget:
seL4's `createObject` leaves a scheduling context unconfigured until
`seL4_SchedControl_Configure`. -/
theorem untypedRetypeObject_ok_schedContext
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (b : Nat) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst (.schedContext b) st = .ok ((), st')) :
    st'.objects[childId]? = some (.schedContext
        (SeLe4n.Kernel.SchedContext.empty (SeLe4n.SchedContextId.ofObjId childId))) ∧
      (SeLe4n.Kernel.SchedContext.empty (SeLe4n.SchedContextId.ofObjId childId)).boundThread
        = none ∧
      (SeLe4n.Kernel.SchedContext.empty (SeLe4n.SchedContextId.ofObjId childId)).budget
        = SeLe4n.Kernel.Budget.zero := by
  obtain ⟨_, _, _, _, _, _, _, hAt, -, -⟩ :=
    untypedRetypeObject_ok_carved src dst childId (.schedContext b) st st' hObjInv hIdFresh hStep
  exact ⟨hAt (by intro _ h; simp [CarveRequest.object] at h)
    (by intro _ h; simp [CarveRequest.object] at h), rfl, rfl⟩

end SeLe4n.Kernel
