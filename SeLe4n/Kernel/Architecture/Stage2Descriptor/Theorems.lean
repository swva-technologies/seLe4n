-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.Stage2Descriptor.Spec

/-!
# The stage-2 descriptor's round trip (WS-VZ VZ3.1)

`stage2Descriptor_roundTrip`: decoding the word a stage-2 descriptor encodes
to, at a level where that descriptor may stand, gives the descriptor back,
for every attribute combination and every address the descriptor's address
field can hold.
-/

namespace SeLe4n.Kernel.Architecture.Stage2

open SeLe4n
open SeLe4n.Kernel.Architecture

/-- An address the descriptor's address field holds exactly: 4 KiB aligned
and below 2^48 (bits 47:12 only). -/
def Stage2Descriptor.addressesFit : Stage2Descriptor → Prop
  | .invalid => True
  | .table next => next.word &&& tableAddrMask = next.word
  | .block out _ => out.word &&& outputAddrMask = out.word
  | .page out _ => out.word &&& outputAddrMask = out.word

/-- The levels a descriptor may stand at with the 4 KiB granule: a table
above level 3, a block at level 1 or 2, a page at level 3. -/
def Stage2Descriptor.fitsLevel : Stage2Descriptor → PageTableLevel → Prop
  | .invalid, _ => True
  | .table _, level => level ≠ .l3
  | .block _ _, level => level = .l1 ∨ level = .l2
  | .page _ _, level => level = .l3

private theorem and_or_distrib (a b c : UInt64) :
    (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply UInt64.toBitVec_inj.mp; simp [BitVec.and_or_distrib_right]

/-- Every attribute word lies inside the attribute mask, outside the address
field and outside the type bits, and decodes back to its fields. -/
private theorem encodeStage2Attributes_facts (a : Stage2Attributes) :
    encodeStage2Attributes a &&& stage2AttributeMask = encodeStage2Attributes a ∧
    encodeStage2Attributes a &&& outputAddrMask = 0 ∧
    encodeStage2Attributes a &&& 0b11 = 0 ∧
    decodeStage2AttributeBits (encodeStage2Attributes a) = a := by
  obtain ⟨m, ac, sh, af, xn, ct⟩ := a
  cases ac <;> cases sh <;> cases af <;> cases xn <;> cases ct <;>
  first
  | (cases m with
     | device t => cases t <;> exact ⟨rfl, rfl, rfl, rfl⟩
     | normal o i => cases o <;> cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩)

/-- A word confined to the address field has no bit in the attribute mask
or in the type bits. -/
private theorem addressWord_facts (w : UInt64) (h : w &&& outputAddrMask = w) :
    w &&& stage2AttributeMask = 0 ∧ w &&& 0b11 = 0 := by
  constructor
  · rw [← h, UInt64.and_assoc]; exact UInt64.and_zero
  · rw [← h, UInt64.and_assoc]; exact UInt64.and_zero

/-- An address word read back through `PAddr.ofNat` is its address. -/
private theorem paddr_ofNat_word (p : PAddr) : PAddr.ofNat p.word.toNat = p :=
  PAddr.ofNat_toNat p

/-- The shared core of the block and page cases: the word `w ||| e ||| t`
with `w` an address, `e` an attribute word and `t` the type bits reads back
its type bits, its address and its attributes. -/
private theorem leafWord_fields (w : UInt64) (a : Stage2Attributes) (t : UInt64)
    (hw : w &&& outputAddrMask = w) (ht : t &&& 0b11 = t)
    (htm : t &&& outputAddrMask = 0) (hta : t &&& stage2AttributeMask = 0) :
    (w ||| encodeStage2Attributes a ||| t) &&& 0b11 = t ∧
    (w ||| encodeStage2Attributes a ||| t) &&& outputAddrMask = w ∧
    decodeStage2Attributes (w ||| encodeStage2Attributes a ||| t) = a := by
  obtain ⟨hEm, hEo, hEt, hEd⟩ := encodeStage2Attributes_facts a
  obtain ⟨hWm, hWt⟩ := addressWord_facts w hw
  refine ⟨?_, ?_, ?_⟩
  · rw [and_or_distrib, and_or_distrib, hWt, hEt, ht]; simp
  · rw [and_or_distrib, and_or_distrib, hw, hEo, htm]; simp
  · unfold decodeStage2Attributes
    rw [and_or_distrib, and_or_distrib, hWm, hEm, hta]; simpa using hEd

/-- **The stage-2 descriptor round trip.**  Decoding the word a descriptor
encodes to, at a level where it may stand, gives the descriptor back: the
table, block and page forms, every attribute combination, and every address
the address field holds. -/
theorem stage2Descriptor_roundTrip (d : Stage2Descriptor) (level : PageTableLevel)
    (hAddr : d.addressesFit) (hLevel : d.fitsLevel level) :
    uint64ToStage2Descriptor (stage2DescriptorToUInt64 d) level = d := by
  cases d with
  | invalid => rfl
  | table next =>
    simp only [Stage2Descriptor.addressesFit] at hAddr
    simp only [Stage2Descriptor.fitsLevel] at hLevel
    have hZero : next.word &&& (tableAddrMask &&& 0b11) = 0 := by
      rw [show tableAddrMask &&& 0b11 = 0 from rfl]; exact UInt64.and_zero
    have hType : (next.word &&& tableAddrMask ||| 0b11) &&& 0b11 = 0b11 := by
      rw [and_or_distrib, UInt64.and_assoc, hZero]; rfl
    have hAddrRead : (next.word &&& tableAddrMask ||| 0b11) &&& tableAddrMask = next.word := by
      rw [and_or_distrib, UInt64.and_assoc,
        show tableAddrMask &&& tableAddrMask = tableAddrMask from rfl, hAddr,
        show (0b11 : UInt64) &&& tableAddrMask = 0 from rfl]
      simp
    show uint64ToStage2Descriptor (next.word &&& tableAddrMask ||| 0b11) level = _
    simp only [uint64ToStage2Descriptor, hType]
    cases level with
    | l3 => exact absurd rfl hLevel
    | _ => simp [hAddrRead, paddr_ofNat_word]
  | block out a =>
    simp only [Stage2Descriptor.addressesFit] at hAddr
    simp only [Stage2Descriptor.fitsLevel] at hLevel
    obtain ⟨hT, hO, hA⟩ := leafWord_fields out.word a 0b01 hAddr rfl rfl rfl
    show uint64ToStage2Descriptor
      (out.word &&& outputAddrMask ||| encodeStage2Attributes a ||| 0b01) level = _
    rw [hAddr]
    simp only [uint64ToStage2Descriptor, hT]
    rcases hLevel with rfl | rfl <;> simp [hO, hA, paddr_ofNat_word]
  | page out a =>
    simp only [Stage2Descriptor.addressesFit] at hAddr
    simp only [Stage2Descriptor.fitsLevel] at hLevel
    obtain ⟨hT, hO, hA⟩ := leafWord_fields out.word a 0b11 hAddr rfl rfl rfl
    show uint64ToStage2Descriptor
      (out.word &&& outputAddrMask ||| encodeStage2Attributes a ||| 0b11) level = _
    rw [hAddr]
    subst hLevel
    simp only [uint64ToStage2Descriptor, hT]
    simp [hO, hA, paddr_ofNat_word]

end SeLe4n.Kernel.Architecture.Stage2
