-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Model.Object.Capability

/-!
# A capability as machine words

A CNode slot holds its capability as eight machine words, as seL4's `cte_t`
holds a `cap_t` in two (ours records a mapping, a free index and a guard beside
the target).  Word 0 is the head: the target's constructor plus one, so an
all-zero slot is empty, with the rights, the guard's width, the two flags and
the mapping's ASID packed above it.  Words 1 to 6 are the target's word, the
badge, the mapping's address and epoch, the free index and the guard.  Word 7
is unused and keeps the slot a power of two.

The codec is exact: every capability is read back from its words
(`Capability.ofSlotWords_words`), with no bound on any field.
-/

namespace SeLe4n.Model

/-- The base-two logarithm of a slot's word count. -/
def capSlotLog : Nat := 3

namespace CapTarget

/-- The target's constructor as a word (`CapTarget.tag`). -/
@[inline] def tagWord : CapTarget → UInt64
  | .object _ => 0
  | .replyCap _ => 1
  | .auditTrail _ => 2
  | .schedControl _ => 3
  | .irqControl _ => 4
  | .irqHandler _ => 5
  | .serviceRegistry _ => 6
  | .asidControl _ => 7
  | .asidPool _ => 8

theorem tagWord_toNat (t : CapTarget) : t.tagWord.toNat = t.tag := by cases t <;> rfl

theorem tag_lt (t : CapTarget) : t.tag < 9 := by cases t <;> simp [tag]

/-- The target of constructor word `k` carrying word `w`, the inverse of
`tagWord` and `word`; a `k` past the last constructor names an IRQ handler. -/
@[inline] def ofTagWords (k w : UInt64) : CapTarget :=
  if k = 0 then .object ⟨w⟩
  else if k = 1 then .replyCap ⟨w⟩
  else if k = 2 then .auditTrail w
  else if k = 3 then .schedControl w
  else if k = 4 then .irqControl w
  else if k = 6 then .serviceRegistry w
  else if k = 7 then .asidControl w
  else if k = 8 then .asidPool ⟨w⟩
  else .irqHandler w

@[simp] theorem ofTagWords_tagWord_word (t : CapTarget) :
    ofTagWords t.tagWord t.word = t := by
  cases t <;> rfl

end CapTarget

namespace Capability

/-- One bit for a flag. -/
@[inline] def flagWord (b : Bool) : UInt64 := if b then 1 else 0

/-- **A slot's head word**: bits 0 to 7 the target's constructor plus one, 8 to
15 the rights, 16 to 23 the guard's width, bit 24 `badged`, bit 25 `mapped` and
bits 32 to 47 the mapping's ASID.  Never zero. -/
@[inline] def headWord (tag : UInt64) (rights guardSize : UInt8) (badged mapped : Bool)
    (asid : UInt16) : UInt64 :=
  (tag + 1) + (rights.toUInt64 <<< (8 : UInt64)) + (guardSize.toUInt64 <<< (16 : UInt64)) + (flagWord badged <<< (24 : UInt64))
    + (flagWord mapped <<< (25 : UInt64)) + (asid.toUInt64 <<< (32 : UInt64))

theorem flagWord_toNat (b : Bool) : (flagWord b).toNat = b.toNat := by cases b <;> rfl

theorem headWord_toNat {tag : UInt64} (hTag : tag.toNat < 9) (rights guardSize : UInt8)
    (badged mapped : Bool) (asid : UInt16) :
    (headWord tag rights guardSize badged mapped asid).toNat =
      tag.toNat + 1 + 2 ^ 8 * rights.toNat + 2 ^ 16 * guardSize.toNat + 2 ^ 24 * badged.toNat
        + 2 ^ 25 * mapped.toNat + 2 ^ 32 * asid.toNat := by
  have h1 := rights.toNat_lt
  have h2 := guardSize.toNat_lt
  have h3 := asid.toNat_lt
  have h4 : badged.toNat ≤ 1 := Bool.toNat_le badged
  have h5 : mapped.toNat ≤ 1 := Bool.toNat_le mapped
  simp only [headWord, UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    UInt16.toNat_toUInt64, flagWord_toNat, Nat.shiftLeft_eq]
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e24 : (24 : UInt64).toNat = 24 := rfl
  have e25 : (25 : UInt64).toNat = 25 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have e1 : (1 : UInt64).toNat = 1 := rfl
  rw [e8, e16, e24, e25, e32, e1]
  simp only [show 2 ^ (8 % 64) = 256 from rfl, show 2 ^ (16 % 64) = 65536 from rfl,
    show 2 ^ (24 % 64) = 16777216 from rfl, show 2 ^ (25 % 64) = 33554432 from rfl,
    show 2 ^ (32 % 64) = 4294967296 from rfl]
  omega

/-- The head's constructor word. -/
@[inline] def headTag (h : UInt64) : UInt64 := (h &&& 255) - 1
/-- The head's rights. -/
@[inline] def headRights (h : UInt64) : UInt8 := (h >>> 8).toUInt8
/-- The head's guard width. -/
@[inline] def headGuardSize (h : UInt64) : UInt8 := (h >>> 16).toUInt8
/-- The head's `badged` flag. -/
@[inline] def headBadged (h : UInt64) : Bool := (h >>> 24) &&& 1 != 0
/-- The head's `mapped` flag. -/
@[inline] def headMapped (h : UInt64) : Bool := (h >>> 25) &&& 1 != 0
/-- The head's mapping ASID. -/
@[inline] def headAsid (h : UInt64) : UInt16 := (h >>> 32).toUInt16

theorem and_mask_toNat (w : UInt64) (n : Nat) (m : UInt64) (hm : m.toNat = 2 ^ n - 1) :
    (w &&& m).toNat = w.toNat % 2 ^ n := by
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

section
variable {tag : UInt64} (hTag : tag.toNat < 9) (r g : UInt8) (b m : Bool) (a : UInt16)
include hTag

theorem headWord_ne_zero : headWord tag r g b m a ≠ 0 := by
  intro h
  have := congrArg UInt64.toNat h
  rw [headWord_toNat hTag] at this
  simp at this

theorem headTag_headWord : headTag (headWord tag r g b m a) = tag := by
  apply UInt64.toNat_inj.mp
  have hAnd := and_mask_toNat (headWord tag r g b m a) 8 255 rfl
  rw [headWord_toNat hTag] at hAnd
  have hV : (headWord tag r g b m a &&& 255).toNat = tag.toNat + 1 := by omega
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have hLe : (1 : UInt64) ≤ headWord tag r g b m a &&& 255 := by
    rw [UInt64.le_iff_toNat_le, hV]; omega
  rw [headTag, UInt64.toNat_sub_of_le _ _ hLe, hV, e1]
  omega

theorem headRights_headWord : headRights (headWord tag r g b m a) = r := by
  apply UInt8.toNat_inj.mp
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have := r.toNat_lt
  rw [headRights, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, headWord_toNat hTag, e8,
    Nat.shiftRight_eq_div_pow]
  simp only [show 2 ^ (8 % 64) = 256 from rfl]
  omega

theorem headGuardSize_headWord : headGuardSize (headWord tag r g b m a) = g := by
  apply UInt8.toNat_inj.mp
  have e : (16 : UInt64).toNat = 16 := rfl
  have := r.toNat_lt
  have := g.toNat_lt
  rw [headGuardSize, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, headWord_toNat hTag, e,
    Nat.shiftRight_eq_div_pow]
  simp only [show 2 ^ (16 % 64) = 65536 from rfl]
  omega

theorem headAsid_headWord : headAsid (headWord tag r g b m a) = a := by
  apply UInt16.toNat_inj.mp
  have e : (32 : UInt64).toNat = 32 := rfl
  have := r.toNat_lt
  have := g.toNat_lt
  have := a.toNat_lt
  have := Bool.toNat_le b
  have := Bool.toNat_le m
  rw [headAsid, UInt64.toNat_toUInt16, UInt64.toNat_shiftRight, headWord_toNat hTag, e,
    Nat.shiftRight_eq_div_pow]
  simp only [show 2 ^ (32 % 64) = 4294967296 from rfl]
  omega

theorem headBadged_headWord : headBadged (headWord tag r g b m a) = b := by
  have e : (24 : UInt64).toNat = 24 := rfl
  have := r.toNat_lt
  have := g.toNat_lt
  have hAnd := and_mask_toNat (headWord tag r g b m a >>> 24) 1 1 rfl
  rw [UInt64.toNat_shiftRight, headWord_toNat hTag, e, Nat.shiftRight_eq_div_pow] at hAnd
  simp only [show 2 ^ (24 % 64) = 16777216 from rfl] at hAnd
  have hV : (headWord tag r g b m a >>> 24 &&& 1).toNat = b.toNat := by
    have := Bool.toNat_le b
    omega
  cases b with
  | false => simp [headBadged, UInt64.toNat_inj.mp (hV.trans (rfl : _ = (0 : UInt64).toNat))]
  | true => simp [headBadged, UInt64.toNat_inj.mp (hV.trans (rfl : _ = (1 : UInt64).toNat))]

theorem headMapped_headWord : headMapped (headWord tag r g b m a) = m := by
  have e : (25 : UInt64).toNat = 25 := rfl
  have := r.toNat_lt
  have := g.toNat_lt
  have := Bool.toNat_le b
  have hAnd := and_mask_toNat (headWord tag r g b m a >>> 25) 1 1 rfl
  rw [UInt64.toNat_shiftRight, headWord_toNat hTag, e, Nat.shiftRight_eq_div_pow] at hAnd
  simp only [show 2 ^ (25 % 64) = 33554432 from rfl] at hAnd
  have hV : (headWord tag r g b m a >>> 25 &&& 1).toNat = m.toNat := by
    have := Bool.toNat_le m
    omega
  cases m with
  | false => simp [headMapped, UInt64.toNat_inj.mp (hV.trans (rfl : _ = (0 : UInt64).toNat))]
  | true => simp [headMapped, UInt64.toNat_inj.mp (hV.trans (rfl : _ = (1 : UInt64).toNat))]

end

/-- A capability's head word. -/
@[inline] def head (c : Capability) : UInt64 :=
  headWord c.target.tagWord c.rights.word c.cnodeGuardSize c.badged c.mapped c.mapAsid.word

/-- **The capability a slot's words hold**: none where the head is zero. -/
@[inline] def ofSlotWords (head target badge vaddr epoch free guard : UInt64) :
    Option Capability :=
  if head = 0 then none
  else some
    { target := CapTarget.ofTagWords (headTag head) target
      rights := .ofByte (headRights head)
      badgeWord := SeLe4n.Badge.ofWord badge
      badged := headBadged head
      mapAsid := ⟨headAsid head⟩
      mapVaddr := SeLe4n.VAddr.ofWord vaddr
      mapEpoch := epoch
      mapped := headMapped head
      freeIndexWord := free
      cnodeGuard := guard
      cnodeGuardSize := headGuardSize head }

theorem head_ne_zero (c : Capability) : c.head ≠ 0 :=
  headWord_ne_zero (by rw [CapTarget.tagWord_toNat]; exact CapTarget.tag_lt _) _ _ _ _ _

/-- **A capability is read back from its words.** -/
theorem ofSlotWords_words (c : Capability) :
    ofSlotWords c.head c.target.word c.badgeWord.word c.mapVaddr.word c.mapEpoch
      c.freeIndexWord c.cnodeGuard = some c := by
  have hT : c.target.tagWord.toNat < 9 := by
    rw [CapTarget.tagWord_toNat]; exact CapTarget.tag_lt _
  rw [ofSlotWords, if_neg c.head_ne_zero]
  simp only [head, headTag_headWord hT, headRights_headWord hT, headGuardSize_headWord hT,
    headBadged_headWord hT, headMapped_headWord hT, headAsid_headWord hT,
    CapTarget.ofTagWords_tagWord_word, AccessRightSet.ofByte_word]
  rfl

/-- An empty slot's words hold no capability. -/
@[simp] theorem ofSlotWords_zero (t b v e f g : UInt64) : ofSlotWords 0 t b v e f g = none := rfl

end Capability

end SeLe4n.Model
