-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Prelude

/-!
# Times and amounts of time as machine words

Every time the kernel reads or keeps — the clock, a refill's release, a
budget, a period — is a machine word of ticks.  The three operations here are
the arithmetic it does on them.  A sum that does not fit is held at the word's
greatest value, so every order between times holds with no bound assumed, and a
sum that fits is exact.
-/

namespace SeLe4n

/-- **The sum of two times or amounts**, held at the word's greatest value when
it does not fit.  seL4-MCS adds its `ticks_t` words the same way under the
bound its proofs carry (`valid_machine_time`); holding the sum at the bound
keeps every order the scheduler reads true with no bound at all, and a sum that
fits is exact (`timeAdd_toNat`). -/
@[inline] def timeAdd (a b : UInt64) : UInt64 :=
  if a + b < a then 0xFFFFFFFFFFFFFFFF else a + b

/-- **The difference of two times or amounts**, 0 when the second is the
greater. -/
@[inline] def timeSub (a b : UInt64) : UInt64 :=
  if b ≤ a then a - b else 0

theorem timeAdd_toNat (a b : UInt64) :
    (timeAdd a b).toNat = min (a.toNat + b.toNat) (2 ^ 64 - 1) := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  unfold timeAdd
  split
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at h
    show 0xFFFFFFFFFFFFFFFF = _
    omega
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at h
    rw [UInt64.toNat_add]
    omega

theorem timeAdd_toNat_of_lt {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (timeAdd a b).toNat = a.toNat + b.toNat := by
  rw [timeAdd_toNat]; omega

theorem timeSub_toNat (a b : UInt64) : (timeSub a b).toNat = a.toNat - b.toNat := by
  unfold timeSub
  split
  · rename_i h; exact UInt64.toNat_sub_of_le _ _ h
  · rename_i h
    rw [UInt64.le_iff_toNat_le] at h
    show 0 = _
    omega

/-- The lesser of two words. -/
@[inline] def timeMin (a b : UInt64) : UInt64 := if a ≤ b then a else b

theorem timeMin_toNat (a b : UInt64) : (timeMin a b).toNat = min a.toNat b.toNat := by
  unfold timeMin
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega

/-! ## The compiled forms: no branch

Each of the three chooses between two words.  Compiled as a branch inside a
record update, the choice splits the update in two, the record is shared at the
join and the write allocates a copy of it.  The compiled forms choose with a
mask, so an update that reads them is one straight line and writes in place. -/

/-- One of two words, chosen by `c` without a branch. -/
@[inline] def wordChoose (c : Bool) (a b : UInt64) : UInt64 :=
  (a &&& (0 - c.toUInt64)) ||| (b &&& (c.toUInt64 - 1))

theorem wordChoose_eq (c : Bool) (a b : UInt64) : wordChoose c a b = if c then a else b := by
  unfold wordChoose
  cases c
  · show (a &&& 0) ||| (b &&& 0xFFFFFFFFFFFFFFFF) = b
    rw [UInt64.and_zero, UInt64.zero_or]
    exact UInt64.and_neg_one
  · show (a &&& 0xFFFFFFFFFFFFFFFF) ||| (b &&& 0) = a
    rw [UInt64.and_zero, UInt64.or_zero]
    exact UInt64.and_neg_one

/-- The compiled `timeAdd`. -/
@[inline] def timeAddImpl (a b : UInt64) : UInt64 :=
  (a + b) ||| (0 - (decide (a + b < a)).toUInt64)

@[csimp] theorem timeAdd_eq_impl : @timeAdd = @timeAddImpl := by
  funext a b
  unfold timeAdd timeAddImpl
  by_cases h : a + b < a
  · rw [ite_eq_left h, decide_eq_true h]
    exact (UInt64.or_neg_one (a := a + b)).symm
  · rw [ite_eq_right h, decide_eq_false h]
    exact (UInt64.or_zero (a := a + b)).symm

/-- The compiled `timeSub`. -/
@[inline] def timeSubImpl (a b : UInt64) : UInt64 :=
  (a - b) &&& (0 - (decide (b ≤ a)).toUInt64)

@[csimp] theorem timeSub_eq_impl : @timeSub = @timeSubImpl := by
  funext a b
  unfold timeSub timeSubImpl
  by_cases h : b ≤ a
  · rw [ite_eq_left h, decide_eq_true h]
    exact (UInt64.and_neg_one (a := a - b)).symm
  · rw [ite_eq_right h, decide_eq_false h]
    exact (UInt64.and_zero (a := a - b)).symm

/-- The compiled `timeMin`. -/
@[inline] def timeMinImpl (a b : UInt64) : UInt64 := wordChoose (decide (a ≤ b)) a b

@[csimp] theorem timeMin_eq_impl : @timeMin = @timeMinImpl := by
  funext a b
  unfold timeMin timeMinImpl
  rw [wordChoose_eq]
  by_cases h : a ≤ b <;> simp [h]

end SeLe4n
