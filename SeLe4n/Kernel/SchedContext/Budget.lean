-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.SchedContext.Types

/-! # The refill engine — seL4-MCS's sporadic-server refills

A scheduling context's budget is held as seL4-MCS holds it (`sc_refills`), as a
list of refills, each an amount released at a time:

- the **head**, the refill being consumed: `budgetRemaining` is its amount and
  `periodStart` its release time, present while the amount is positive;
- the **pending** refills behind it (`SchedContext.replenishments`, held in the
  context's own fields), each released at its `eligibleAt`.

A context whose head is used up holds `budgetRemaining = 0`, and its next refill
is the first pending one; the release queue holds it at that refill's time
(`SchedContext.releaseKey?`) and the drain makes it the head when it is released
(`releaseReadyHead`, seL4's `awaken`).

The operations, each seL4-MCS's (WS-ZA ZA6.4):

- `refillNew` (`refill_new`) and `refillUpdate` (`refill_update`): configure,
  head-only — the budget in one refill, or the head kept and trimmed to it;
- `refillBudgetCheck` (`refill_budget_check`) with `scheduleUsed`
  (`schedule_used`): the charge — the used amount scheduled one period after its
  head's release, merged into the last refill when it overlaps or when the
  refills are at capacity, so no budget is dropped;
- `refillUnblockCheck` (`refill_unblock_check`): a ready head is moved to the
  charge's start and the refills it overlaps merged into it;
- `releaseReadyHead`: a used-up head is replaced by the first pending refill once
  that is released.

Every operation keeps the context's total: the head plus the pending refills
equals the configured budget (`Invariant/Defs.lean`, `refillsConserved`), and a
context never runs more than its budget in any window of one period
(`refill_window_bound`).
-/

namespace SeLe4n.Kernel

-- ============================================================================
-- Budget exhaustion and the refill sum
-- ============================================================================

/-- Sum the budget amounts of all replenishment entries. -/
def sumReplenishments : List ReplenishmentEntry → Nat
  | [] => 0
  | r :: rs => r.amount.val + sumReplenishments rs

theorem sumReplenishments_nil : sumReplenishments [] = 0 := rfl

theorem sumReplenishments_cons (r : ReplenishmentEntry)
    (rs : List ReplenishmentEntry) :
    sumReplenishments (r :: rs) = r.amount.val + sumReplenishments rs := rfl

theorem sumReplenishments_append (l₁ l₂ : List ReplenishmentEntry) :
    sumReplenishments (l₁ ++ l₂) = sumReplenishments l₁ + sumReplenishments l₂ := by
  induction l₁ with
  | nil => simp [sumReplenishments]
  | cons r rs ih => simp only [List.cons_append, sumReplenishments, ih]; omega

-- ============================================================================
-- The pending refills' storage: slot readers and writers
-- ============================================================================

/-- WS-ZA ZA6.3: a slot's amount, read as its field. -/
@[inline] def SchedContext.tailSlotAmount (sc : SchedContext) : Nat → UInt64
  | 0 => sc.refillSlot1Amount | 1 => sc.refillSlot2Amount | 2 => sc.refillSlot3Amount
  | 3 => sc.refillSlot4Amount | 4 => sc.refillSlot5Amount | 5 => sc.refillSlot6Amount
  | 6 => sc.refillSlot7Amount | _ => 0

/-- WS-ZA ZA6.3: a slot's release time, read as its field. -/
@[inline] def SchedContext.tailSlotEligibleAt (sc : SchedContext) : Nat → UInt64
  | 0 => sc.refillSlot1EligibleAt | 1 => sc.refillSlot2EligibleAt | 2 => sc.refillSlot3EligibleAt
  | 3 => sc.refillSlot4EligibleAt | 4 => sc.refillSlot5EligibleAt | 5 => sc.refillSlot6EligibleAt
  | 6 => sc.refillSlot7EligibleAt | _ => 0

theorem SchedContext.tailSlot_eq (sc : SchedContext) (i : Nat) :
    sc.tailSlot i = { amount := ⟨sc.tailSlotAmount i⟩, eligibleAt := sc.tailSlotEligibleAt i } := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

/-- WS-ZA ZA6.3: a tail slot's field after a write of `v` into slot `i`: `v` in
slot `k = i`, its old value `old` in every other. -/
noncomputable def tailSlotWrite (old k i v : UInt64) : UInt64 := if k = i then v else old

/-- WS-ZA ZA6.3: a refill of `amount` released at `eligibleAt` written into tail
slot `n`, the pending count set to `n + 1`, as one straight-line record update
over every slot (`tailSlotWrite`). -/
noncomputable def SchedContext.appendTailRecord (sc : SchedContext) (n amount eligibleAt : UInt64) :
    SchedContext :=
  { sc with
    refillSlot1Amount := tailSlotWrite sc.refillSlot1Amount 0 n amount
    refillSlot1EligibleAt := tailSlotWrite sc.refillSlot1EligibleAt 0 n eligibleAt
    refillSlot2Amount := tailSlotWrite sc.refillSlot2Amount 1 n amount
    refillSlot2EligibleAt := tailSlotWrite sc.refillSlot2EligibleAt 1 n eligibleAt
    refillSlot3Amount := tailSlotWrite sc.refillSlot3Amount 2 n amount
    refillSlot3EligibleAt := tailSlotWrite sc.refillSlot3EligibleAt 2 n eligibleAt
    refillSlot4Amount := tailSlotWrite sc.refillSlot4Amount 3 n amount
    refillSlot4EligibleAt := tailSlotWrite sc.refillSlot4EligibleAt 3 n eligibleAt
    refillSlot5Amount := tailSlotWrite sc.refillSlot5Amount 4 n amount
    refillSlot5EligibleAt := tailSlotWrite sc.refillSlot5EligibleAt 4 n eligibleAt
    refillSlot6Amount := tailSlotWrite sc.refillSlot6Amount 5 n amount
    refillSlot6EligibleAt := tailSlotWrite sc.refillSlot6EligibleAt 5 n eligibleAt
    refillSlot7Amount := tailSlotWrite sc.refillSlot7Amount 6 n amount
    refillSlot7EligibleAt := tailSlotWrite sc.refillSlot7EligibleAt 6 n eligibleAt
    refillTailCount := n + 1 }

theorem SchedContext.appendTailRecord_tailSlot (sc : SchedContext) (n a t : UInt64) (j : Nat) :
    (sc.appendTailRecord n a t).tailSlot j =
      if j = n.toNat ∧ j < refillTailCapacity then { amount := ⟨a⟩, eligibleAt := t } else sc.tailSlot j := by
  unfold refillTailCapacity maxReplenishments
  have key : ∀ (k : Nat), k < 7 → (sc.appendTailRecord n a t).tailSlot k =
      if k = n.toNat then { amount := ⟨a⟩, eligibleAt := t } else sc.tailSlot k := by
    intro k hk
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
      simp only [SchedContext.appendTailRecord, SchedContext.tailSlot, tailSlotWrite,
        ← UInt64.toNat_inj, UInt64.reduceToNat]
      split <;> rfl
  by_cases hj : j < 7
  · rw [key j hj]; by_cases h : j = n.toNat
    · subst h; simp [hj]
    · simp [h]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 7 := ⟨j - 7, by omega⟩
    simp only [SchedContext.tailSlot]
    rw [ite_eq_right (by omega)]

/-- WS-ZA ZA6.4: the number of slots in use behind the first pending refill, a
word. -/
@[inline] def SchedContext.tailUsedWord (sc : SchedContext) : UInt64 :=
  timeMin sc.refillTailCount refillTailCapacityWord

/-- The number of slots in use behind the first pending refill. -/
noncomputable def SchedContext.tailUsed (sc : SchedContext) : Nat := sc.tailUsedWord.toNat

theorem SchedContext.tailUsed_eq (sc : SchedContext) :
    sc.tailUsed = min sc.refillTailCount.toNat refillTailCapacity := by
  unfold SchedContext.tailUsed SchedContext.tailUsedWord
  rw [timeMin_toNat, refillTailCapacityWord_toNat]

theorem SchedContext.tailUsed_le (sc : SchedContext) : sc.tailUsed ≤ refillTailCapacity := by
  rw [sc.tailUsed_eq]; exact Nat.min_le_right _ _

theorem SchedContext.tailUsedWord_eq_zero_iff (sc : SchedContext) :
    sc.tailUsedWord = 0 ↔ sc.tailUsed = 0 := UInt64.toNat_inj.symm

theorem SchedContext.tailUsedWord_pos_iff (sc : SchedContext) :
    0 < sc.tailUsedWord ↔ 0 < sc.tailUsed := UInt64.lt_iff_toNat_lt

theorem SchedContext.tailUsedWord_lt_iff (sc : SchedContext) :
    sc.tailUsedWord < refillTailCapacityWord ↔ sc.tailUsed < refillTailCapacity :=
  UInt64.lt_iff_toNat_lt

theorem SchedContext.tailUsedWord_pred (sc : SchedContext) (h : sc.tailUsed ≠ 0) :
    (sc.tailUsedWord - 1).toNat = sc.tailUsed - 1 := by
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact Nat.one_le_iff_ne_zero.mpr h)]
  rfl

theorem SchedContext.refillTail_eq_tailUsed (sc : SchedContext) :
    sc.refillTail = (List.range sc.tailUsed).map sc.tailSlot := by
  rw [sc.tailUsed_eq]; rfl

/-- The tail read through slots that agree below `k`. -/
theorem refillTail_congr {sc sc' : SchedContext} {k : Nat}
    (hk : sc.tailUsed = k) (hk' : sc'.tailUsed = k)
    (h : ∀ j, j < k → sc'.tailSlot j = sc.tailSlot j) : sc'.refillTail = sc.refillTail := by
  rw [SchedContext.refillTail_eq_tailUsed, SchedContext.refillTail_eq_tailUsed, hk, hk']
  apply List.ext_getElem (by simp)
  intro j h1 _
  simp only [List.getElem_map, List.getElem_range]
  exact h j (by simpa using h1)

-- ============================================================================
-- The pending refills' edits, each a record update of the context's fields
-- ============================================================================

/-- WS-ZA ZA6.4: the pending refills dropped (seL4's list truncated to its head). -/
@[inline] def SchedContext.refillClear (sc : SchedContext) : SchedContext :=
  { sc with refillHeadPresent := false, refillTailCount := 0 }

/-- WS-ZA ZA6.4: a refill of `a` released at `t` added behind the pending ones
(seL4's `refill_add_tail`): the first pending refill's fields when there is
none, the next slot otherwise.  The storage holds `maxReplenishments`; a caller
adds one only below that (`refillPush_replenishments`). -/
noncomputable def SchedContext.refillPush (sc : SchedContext) (a t : UInt64) : SchedContext :=
  if sc.refillHeadPresent then
    if sc.tailUsedWord < refillTailCapacityWord then sc.appendTailRecord sc.tailUsedWord a t else sc
  else
    { sc with
      refillHeadPresent := true
      refillHeadAmount := a
      refillHeadEligibleAt := t
      refillTailCount := 0 }

/-- WS-ZA ZA6.4: the last pending refill rewritten as `a` released at `t` (seL4's
`refill_tail` written in place). -/
noncomputable def SchedContext.refillSetLast (sc : SchedContext) (a t : UInt64) : SchedContext :=
  if sc.refillHeadPresent then
    if sc.tailUsedWord = 0 then
      { sc with refillHeadAmount := a, refillHeadEligibleAt := t, refillTailCount := 0 }
    else sc.appendTailRecord (sc.tailUsedWord - 1) a t
  else sc

/-- WS-ZA ZA6.4: the first pending refill taken off (seL4's `refill_pop_head`):
the slots move up one, as one straight-line record update. -/
@[inline] def SchedContext.refillPop (sc : SchedContext) : SchedContext :=
  if sc.refillHeadPresent && decide (0 < sc.tailUsedWord) then
    { sc with
      refillHeadAmount := sc.refillSlot1Amount
      refillHeadEligibleAt := sc.refillSlot1EligibleAt
      refillSlot1Amount := sc.refillSlot2Amount
      refillSlot1EligibleAt := sc.refillSlot2EligibleAt
      refillSlot2Amount := sc.refillSlot3Amount
      refillSlot2EligibleAt := sc.refillSlot3EligibleAt
      refillSlot3Amount := sc.refillSlot4Amount
      refillSlot3EligibleAt := sc.refillSlot4EligibleAt
      refillSlot4Amount := sc.refillSlot5Amount
      refillSlot4EligibleAt := sc.refillSlot5EligibleAt
      refillSlot5Amount := sc.refillSlot6Amount
      refillSlot5EligibleAt := sc.refillSlot6EligibleAt
      refillSlot6Amount := sc.refillSlot7Amount
      refillSlot6EligibleAt := sc.refillSlot7EligibleAt
      refillTailCount := sc.tailUsedWord - 1 }
  else { sc with refillHeadPresent := false, refillTailCount := 0 }

/-- WS-ZA ZA6.4: the last pending refill's amount (0 when none). -/
@[noinline] def SchedContext.lastRefillAmount (sc : SchedContext) : UInt64 :=
  if sc.tailUsedWord = 0 then sc.refillHeadAmount
  else sc.tailSlotAmount (sc.tailUsedWord - 1).toUInt8.toNat

/-- WS-ZA ZA6.4: the last pending refill's release time. -/
@[noinline] def SchedContext.lastRefillAt (sc : SchedContext) : UInt64 :=
  if sc.tailUsedWord = 0 then sc.refillHeadEligibleAt
  else sc.tailSlotEligibleAt (sc.tailUsedWord - 1).toUInt8.toNat

/-- WS-ZA ZA6.4: how many refills the context holds, its head among them (seL4's
`refill_size`). -/
@[inline] def SchedContext.refillSize (sc : SchedContext) : UInt64 :=
  (if 0 < sc.budgetRemaining.word then 1 else 0) +
    (if sc.refillHeadPresent then sc.tailUsedWord + 1 else 0)

/-- WS-ZA ZA6.4: the refills are at the context's limit (seL4's `refill_full`,
`refill_size(sc) == sc->scRefillMax`): its `refillLimit`, which a configure sets
from the `extra_refills` word. -/
@[inline] def SchedContext.refillFull (sc : SchedContext) : Bool :=
  decide (sc.refillLimit ≤ sc.refillSize)

-- ============================================================================
-- What the edits do to the pending refills
-- ============================================================================

theorem SchedContext.replenishments_eq (sc : SchedContext) :
    sc.replenishments = if sc.refillHeadPresent then
      { amount := ⟨sc.refillHeadAmount⟩, eligibleAt := sc.refillHeadEligibleAt } ::
        (List.range sc.tailUsed).map sc.tailSlot else [] := by
  rw [← sc.refillTail_eq_tailUsed]; rfl

theorem SchedContext.replenishments_length (sc : SchedContext) :
    sc.replenishments.length = if sc.refillHeadPresent then sc.tailUsed + 1 else 0 := by
  rw [SchedContext.replenishments_eq]; split <;> simp

theorem SchedContext.tailUsedWord_succ (sc : SchedContext) :
    (sc.tailUsedWord + 1).toNat = sc.tailUsed + 1 := by
  have := sc.tailUsed_le
  unfold refillTailCapacity maxReplenishments at this
  rw [UInt64.toNat_add]
  show (sc.tailUsed + 1) % 2 ^ 64 = _
  omega

/-- A pending count within the slots is the number in use. -/
theorem SchedContext.tailUsed_of_count {sc : SchedContext} {n : Nat}
    (h : sc.refillTailCount.toNat = n) (hn : n ≤ refillTailCapacity) : sc.tailUsed = n := by
  rw [sc.tailUsed_eq, h]; exact Nat.min_eq_left hn

theorem SchedContext.refillSize_eq (sc : SchedContext) :
    sc.refillSize.toNat =
      (if 0 < sc.budgetRemaining.val then 1 else 0) + sc.replenishments.length := by
  have hle := sc.tailUsed_le
  unfold refillTailCapacity maxReplenishments at hle
  have hb : 0 < sc.budgetRemaining.word ↔ 0 < sc.budgetRemaining.val := UInt64.lt_iff_toNat_lt
  rw [SchedContext.replenishments_length]
  unfold SchedContext.refillSize
  rw [UInt64.toNat_add]
  have h2 := sc.tailUsedWord_succ
  by_cases h : 0 < sc.budgetRemaining.val
  · rw [ite_eq_left h, ite_eq_left (hb.mpr h)]
    split <;> simp only [h2, UInt64.reduceToNat] <;> omega
  · rw [ite_eq_right h, ite_eq_right (mt hb.mp h)]
    split <;> simp only [h2, UInt64.reduceToNat] <;> omega

@[simp] theorem SchedContext.refillClear_replenishments (sc : SchedContext) :
    sc.refillClear.replenishments = [] := rfl

/-- The pending refills of a context holding a first one, read from its
fields: the first, then `L` when the slots in use hold `L`. -/
theorem SchedContext.replenishments_of_slots {sc : SchedContext}
    (hp : sc.refillHeadPresent = true) (L : List ReplenishmentEntry) (hlen : sc.tailUsed = L.length)
    (hslot : ∀ j (h : j < L.length), sc.tailSlot j = L[j]) :
    sc.replenishments =
      { amount := ⟨sc.refillHeadAmount⟩, eligibleAt := sc.refillHeadEligibleAt } :: L := by
  rw [SchedContext.replenishments_eq, ite_eq_left hp, hlen]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 _
  simp only [List.getElem_map, List.getElem_range]
  exact hslot j (by simpa using h1)

theorem SchedContext.refillTail_getElem (sc : SchedContext) (j : Nat)
    (h : j < sc.refillTail.length) : sc.refillTail[j] = sc.tailSlot j := by
  simp [SchedContext.refillTail]

theorem SchedContext.refillTail_length' (sc : SchedContext) :
    sc.refillTail.length = sc.tailUsed := by
  simp [SchedContext.refillTail_eq_tailUsed]

theorem SchedContext.refillPush_replenishments (sc : SchedContext) (a t : UInt64)
    (h : sc.replenishments.length < maxReplenishments) :
    (sc.refillPush a t).replenishments =
      sc.replenishments ++ [{ amount := ⟨a⟩, eligibleAt := t }] := by
  rw [SchedContext.replenishments_length] at h
  unfold SchedContext.refillPush
  by_cases hP : sc.refillHeadPresent = true
  · have hu : sc.tailUsed < refillTailCapacity := by
      rw [ite_eq_left hP] at h; unfold refillTailCapacity; omega
    rw [ite_eq_left hP, ite_eq_left (sc.tailUsedWord_lt_iff.mpr hu),
      SchedContext.replenishments_of_present hP, List.cons_append]
    have hk : (sc.appendTailRecord sc.tailUsedWord a t).tailUsed = sc.tailUsed + 1 :=
      SchedContext.tailUsed_of_count sc.tailUsedWord_succ hu
    refine SchedContext.replenishments_of_slots (sc := sc.appendTailRecord sc.tailUsedWord a t) hP
      (sc.refillTail ++ [{ amount := ⟨a⟩, eligibleAt := t }])
      (hk.trans (by simp [sc.refillTail_length'])) ?_
    intro j hj
    rw [SchedContext.appendTailRecord_tailSlot]
    simp only [List.length_append, List.length_singleton, sc.refillTail_length'] at hj
    by_cases hjn : j = sc.tailUsed
    · subst hjn; rw [ite_eq_left ⟨rfl, hu⟩]; simp [sc.refillTail_length']
    · rw [ite_eq_right (fun h => hjn h.1), List.getElem_append_left (by rw [sc.refillTail_length']; omega),
        sc.refillTail_getElem]
  · simp only [Bool.not_eq_true] at hP
    rw [ite_eq_right (by simp [hP])]
    simp [hP]

theorem SchedContext.refillSetLast_replenishments (sc : SchedContext) (a t : UInt64) :
    (sc.refillSetLast a t).replenishments =
      if sc.replenishments = [] then []
      else sc.replenishments.dropLast ++ [{ amount := ⟨a⟩, eligibleAt := t }] := by
  unfold SchedContext.refillSetLast
  by_cases hP : sc.refillHeadPresent = true
  · rw [ite_eq_left hP, SchedContext.replenishments_of_present hP,
      ite_eq_right (List.cons_ne_nil _ _)]
    by_cases h0 : sc.tailUsed = 0
    · rw [ite_eq_left (sc.tailUsedWord_eq_zero_iff.mpr h0)]
      have hT : sc.refillTail = [] := by
        rw [← List.length_eq_zero_iff, sc.refillTail_length', h0]
      rw [hT]
      simp [hP]
    · rw [ite_eq_right (mt sc.tailUsedWord_eq_zero_iff.mp h0)]
      have hpred := sc.tailUsedWord_pred h0
      have hk : (sc.appendTailRecord (sc.tailUsedWord - 1) a t).tailUsed = sc.tailUsed := by
        have := sc.tailUsed_le
        refine SchedContext.tailUsed_of_count ?_ this
        show (sc.tailUsedWord - 1 + 1).toNat = _
        rw [UInt64.sub_add_cancel]; rfl
      obtain ⟨L, e, hL⟩ : ∃ L e, sc.refillTail = L ++ [e] := by
        refine ⟨sc.refillTail.dropLast, sc.refillTail.getLast (by
          rw [← List.length_pos_iff, sc.refillTail_length']; omega), ?_⟩
        exact (List.dropLast_concat_getLast _).symm
      have hLlen : L.length + 1 = sc.tailUsed := by
        have := congrArg List.length hL; rw [sc.refillTail_length'] at this; simp at this; omega
      rw [hL, ← List.cons_append, List.dropLast_concat, List.cons_append]
      refine SchedContext.replenishments_of_slots (sc := sc.appendTailRecord (sc.tailUsedWord - 1) a t) hP
        (L ++ [{ amount := ⟨a⟩, eligibleAt := t }])
        (hk.trans (by rw [List.length_append, List.length_singleton]; omega)) ?_
      intro j hj
      simp only [List.length_append, List.length_singleton] at hj
      rw [SchedContext.appendTailRecord_tailSlot, hpred]
      by_cases hjn : j = sc.tailUsed - 1
      · rw [ite_eq_left ⟨hjn, by have := sc.tailUsed_le; omega⟩]
        have hjL : j = L.length := by omega
        subst hjL; simp
      · rw [ite_eq_right (fun h => hjn h.1), List.getElem_append_left (by omega)]
        have hj' : j < sc.refillTail.length := by rw [sc.refillTail_length']; omega
        rw [← sc.refillTail_getElem j hj']
        simp only [hL, List.getElem_append_left (show j < L.length by omega)]
  · simp only [Bool.not_eq_true] at hP
    simp [hP]

theorem SchedContext.refillPop_replenishments (sc : SchedContext) :
    sc.refillPop.replenishments = sc.replenishments.tail := by
  unfold SchedContext.refillPop
  by_cases h : sc.refillHeadPresent = true ∧ 0 < sc.tailUsed
  · obtain ⟨hP, hk⟩ := h
    rw [ite_eq_left (by simp [hP, sc.tailUsedWord_pos_iff.mpr hk]), SchedContext.replenishments_of_present hP, List.tail_cons]
    obtain ⟨k, hk'⟩ : ∃ k, sc.tailUsed = k + 1 := ⟨sc.tailUsed - 1, by omega⟩
    have hT : sc.refillTail = sc.tailSlot 0 :: (List.range k).map (fun j => sc.tailSlot (j + 1)) := by
      rw [SchedContext.refillTail_eq_tailUsed, hk', List.range_succ_eq_map]; simp
    rw [hT, sc.tailSlot_eq 0]
    refine SchedContext.replenishments_of_slots (L := (List.range k).map (fun j => sc.tailSlot (j + 1)))
      (by simp [hP]) (by
        have := sc.tailUsed_le
        refine SchedContext.tailUsed_of_count
          ((sc.tailUsedWord_pred (by omega)).trans ?_) ?_ <;>
          simp only [List.length_map, List.length_range] <;> omega) ?_
    intro j hj
    simp only [List.length_map, List.length_range] at hj
    have hj6 : j < 6 := by have := sc.tailUsed_le; unfold refillTailCapacity maxReplenishments at this; omega
    simp only [List.getElem_map, List.getElem_range]
    match j, hj6 with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  · rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq, sc.tailUsedWord_pos_iff]; exact h)]
    by_cases hP : sc.refillHeadPresent = true
    · have hk : sc.tailUsed = 0 := by
        exact Classical.byContradiction fun hc => h ⟨hP, Nat.pos_of_ne_zero hc⟩
      rw [SchedContext.replenishments_of_present hP]
      have hT : sc.refillTail = [] := by rw [← List.length_eq_zero_iff, sc.refillTail_length', hk]
      simp [hT, SchedContext.replenishments]
    · simp only [Bool.not_eq_true] at hP
      simp [SchedContext.replenishments, hP]

theorem SchedContext.lastRefill_eq (sc : SchedContext) (r : ReplenishmentEntry)
    (h : sc.replenishments.getLast? = some r) :
    r.amount.word = sc.lastRefillAmount ∧ r.eligibleAt = sc.lastRefillAt := by
  by_cases hP : sc.refillHeadPresent = true
  · rw [SchedContext.replenishments_of_present hP] at h
    unfold SchedContext.lastRefillAmount SchedContext.lastRefillAt
    by_cases h0 : sc.tailUsed = 0
    · have hT : sc.refillTail = [] := by rw [← List.length_eq_zero_iff, sc.refillTail_length', h0]
      rw [hT] at h; simp at h; subst h; simp [sc.tailUsedWord_eq_zero_iff.mpr h0]
    · have h0' := mt sc.tailUsedWord_eq_zero_iff.mp h0
      have hidx : (sc.tailUsedWord - 1).toUInt8.toNat = sc.tailUsed - 1 := by
        have hle := sc.tailUsed_le
        unfold refillTailCapacity maxReplenishments at hle
        rw [UInt64.toNat_toUInt8, sc.tailUsedWord_pred h0]; omega
      rw [ite_eq_right h0', ite_eq_right h0', hidx]
      have hne : sc.refillTail ≠ [] := by
        rw [← List.length_pos_iff, sc.refillTail_length']; omega
      rw [List.getLast?_cons, List.getLast?_eq_some_getLast hne] at h
      simp only [Option.getD_some, Option.some.injEq] at h
      subst h
      rw [List.getLast_eq_getElem, sc.refillTail_getElem, sc.tailSlot_eq]
      simp [sc.refillTail_length']
  · simp only [Bool.not_eq_true] at hP
    simp [hP] at h

/-- WS-ZA ZA6.4: a context with its pending refills erased: every field the
pending refills' edits leave alone. -/
@[inline] def SchedContext.pendingErased (sc : SchedContext) : SchedContext :=
  { sc with
    refillHeadPresent := false, refillHeadAmount := 0, refillHeadEligibleAt := 0,
    refillTailCount := 0,
    refillSlot1Amount := 0, refillSlot1EligibleAt := 0, refillSlot2Amount := 0,
    refillSlot2EligibleAt := 0, refillSlot3Amount := 0, refillSlot3EligibleAt := 0,
    refillSlot4Amount := 0, refillSlot4EligibleAt := 0, refillSlot5Amount := 0,
    refillSlot5EligibleAt := 0, refillSlot6Amount := 0, refillSlot6EligibleAt := 0,
    refillSlot7Amount := 0, refillSlot7EligibleAt := 0 }

@[simp] theorem SchedContext.refillClear_pendingErased (sc : SchedContext) :
    sc.refillClear.pendingErased = sc.pendingErased := rfl

@[simp] theorem SchedContext.appendTailRecord_pendingErased (sc : SchedContext) (n a t : UInt64) :
    (sc.appendTailRecord n a t).pendingErased = sc.pendingErased := rfl

@[simp] theorem SchedContext.refillPush_pendingErased (sc : SchedContext) (a t : UInt64) :
    (sc.refillPush a t).pendingErased = sc.pendingErased := by
  unfold SchedContext.refillPush; split
  · split <;> rfl
  · rfl

@[simp] theorem SchedContext.refillSetLast_pendingErased (sc : SchedContext) (a t : UInt64) :
    (sc.refillSetLast a t).pendingErased = sc.pendingErased := by
  unfold SchedContext.refillSetLast; split
  · split <;> rfl
  · rfl

@[simp] theorem SchedContext.refillPop_pendingErased (sc : SchedContext) :
    sc.refillPop.pendingErased = sc.pendingErased := by
  unfold SchedContext.refillPop; split <;> rfl

/-- The fields the pending refills' edits leave alone, read through the
erasure. -/
theorem SchedContext.fields_of_pendingErased {sc sc' : SchedContext}
    (h : sc'.pendingErased = sc.pendingErased) :
    sc'.scId = sc.scId ∧ sc'.budget = sc.budget ∧ sc'.period = sc.period ∧
      sc'.badge = sc.badge ∧ sc'.sporadic = sc.sporadic ∧ sc'.yieldFromCode = sc.yieldFromCode ∧
      sc'.budgetRemaining = sc.budgetRemaining ∧ sc'.periodStart = sc.periodStart ∧
      sc'.boundThreadCode = sc.boundThreadCode ∧ sc'.scReply = sc.scReply ∧
      sc'.isActive = sc.isActive ∧
      sc'.releaseNextCode = sc.releaseNextCode ∧ sc'.releaseCoreCode = sc.releaseCoreCode ∧
      sc'.releaseAt = sc.releaseAt ∧ sc'.releasePrevCode = sc.releasePrevCode := by
  have f : ∀ {α : Type} (g : SchedContext → α), (∀ s, g s.pendingErased = g s) →
      g sc' = g sc := fun g hg => by rw [← hg sc', h, hg]
  exact ⟨f (·.scId) (fun _ => rfl), f (·.budget) (fun _ => rfl), f (·.period) (fun _ => rfl),
    f (·.badge) (fun _ => rfl), f (·.sporadic) (fun _ => rfl), f (·.yieldFromCode) (fun _ => rfl),
    f (·.budgetRemaining) (fun _ => rfl), f (·.periodStart) (fun _ => rfl),
    f (·.boundThreadCode) (fun _ => rfl), f (·.scReply) (fun _ => rfl),
    f (·.isActive) (fun _ => rfl),
    f (·.releaseNextCode) (fun _ => rfl), f (·.releaseCoreCode) (fun _ => rfl),
    f (·.releaseAt) (fun _ => rfl), f (·.releasePrevCode) (fun _ => rfl)⟩

/-- The pending refills' edits leave the context's `refillMax`. -/
theorem SchedContext.refillMax_of_pendingErased {sc sc' : SchedContext}
    (h : sc'.pendingErased = sc.pendingErased) : sc'.refillMax = sc.refillMax := by
  have h1 : sc'.pendingErased.refillMax = sc'.refillMax := rfl
  have h2 : sc.pendingErased.refillMax = sc.refillMax := rfl
  rw [← h1, ← h2, h]

/-- The pending refills' edits leave the context's refill limit. -/
theorem SchedContext.refillLimit_of_pendingErased {sc sc' : SchedContext}
    (h : sc'.pendingErased = sc.pendingErased) : sc'.refillLimit = sc.refillLimit := by
  unfold SchedContext.refillLimit; rw [SchedContext.refillMax_of_pendingErased h]

/-- The refill limit as the arithmetic `omega` reads. -/
@[simp] theorem SchedContext.refillLimit_def (sc : SchedContext) :
    sc.refillLimit.toNat = min (max sc.refillMax.toNat 2) 8 := sc.refillLimit_toNat

@[simp] theorem SchedContext.refillPush_refillMax (sc : SchedContext) (a t : UInt64) :
    (sc.refillPush a t).refillMax = sc.refillMax :=
  SchedContext.refillMax_of_pendingErased (sc.refillPush_pendingErased a t)

@[simp] theorem SchedContext.refillSetLast_refillMax (sc : SchedContext) (a t : UInt64) :
    (sc.refillSetLast a t).refillMax = sc.refillMax :=
  SchedContext.refillMax_of_pendingErased (sc.refillSetLast_pendingErased a t)

@[simp] theorem SchedContext.refillPop_refillMax (sc : SchedContext) :
    sc.refillPop.refillMax = sc.refillMax :=
  SchedContext.refillMax_of_pendingErased sc.refillPop_pendingErased

-- ============================================================================
-- seL4-MCS's `schedule_used`
-- ============================================================================

/-- WS-ZA ZA6.4: seL4-MCS's `schedule_used` over the pending refills: the used
refill `u` is merged into the last pending one when it overlaps or touches it;
it is added behind the last when the refills are not at capacity; and at
capacity it is merged into the last, which moves later so the two are adjacent
(`tail.rTime = new.rTime - tail.rAmount`).  No amount is dropped. -/
noncomputable def scheduleUsedList (full : Bool) (u : ReplenishmentEntry) (P : List ReplenishmentEntry) :
    List ReplenishmentEntry :=
  match P.getLast? with
  | none => [u]
  | some l =>
    if u.eligibleAt ≤ timeAdd l.eligibleAt l.amount.word then
      P.dropLast ++ [{ amount := ⟨timeAdd l.amount.word u.amount.word⟩, eligibleAt := l.eligibleAt }]
    else if full then
      P.dropLast ++
        [{ amount := ⟨timeAdd l.amount.word u.amount.word⟩
           eligibleAt := timeSub u.eligibleAt l.amount.word }]
    else P ++ [u]

/-- WS-ZA ZA6.4: `schedule_used` on the context's own fields: `a` used, its
refill released at `t` (`scheduleUsedList`, `scheduleUsed_replenishments`). -/
noncomputable def SchedContext.scheduleUsed (sc : SchedContext) (a t : UInt64) : SchedContext :=
  if sc.refillHeadPresent then
    let la := sc.lastRefillAmount
    let lt := sc.lastRefillAt
    if t ≤ timeAdd lt la then sc.refillSetLast (timeAdd la a) lt
    else if sc.refillFull then sc.refillSetLast (timeAdd la a) (timeSub t la)
    else sc.refillPush a t
  else sc.refillPush a t

@[simp] theorem SchedContext.scheduleUsed_pendingErased (sc : SchedContext) (a t : UInt64) :
    (sc.scheduleUsed a t).pendingErased = sc.pendingErased := by
  unfold SchedContext.scheduleUsed; split
  · dsimp only; split
    · simp
    · split <;> simp
  · simp

@[simp] theorem SchedContext.scheduleUsed_refillMax (sc : SchedContext) (a t : UInt64) :
    (sc.scheduleUsed a t).refillMax = sc.refillMax :=
  SchedContext.refillMax_of_pendingErased (sc.scheduleUsed_pendingErased a t)

theorem SchedContext.scheduleUsed_replenishments (sc : SchedContext) (a t : UInt64) :
    (sc.scheduleUsed a t).replenishments =
      scheduleUsedList sc.refillFull { amount := ⟨a⟩, eligibleAt := t } sc.replenishments := by
  have hNotFull : sc.refillFull = false → sc.replenishments.length < maxReplenishments := by
    intro h
    simp only [SchedContext.refillFull, decide_eq_false_iff_not, UInt64.le_iff_toNat_le,
      SchedContext.refillSize_eq] at h
    have := sc.refillLimit_le
    omega
  unfold SchedContext.scheduleUsed scheduleUsedList
  by_cases hP : sc.refillHeadPresent = true
  · rw [ite_eq_left hP]
    have hne : sc.replenishments ≠ [] := by rw [sc.replenishments_of_present hP]; simp
    obtain ⟨l, hl⟩ : ∃ l, sc.replenishments.getLast? = some l :=
      ⟨_, List.getLast?_eq_some_getLast hne⟩
    obtain ⟨hla, hlt⟩ := sc.lastRefill_eq l hl
    rw [hl]
    dsimp only
    rw [← hla, ← hlt]
    split
    · rw [SchedContext.refillSetLast_replenishments, ite_eq_right hne]
    · split
      · rw [SchedContext.refillSetLast_replenishments, ite_eq_right hne]
      · rename_i hF
        rw [SchedContext.refillPush_replenishments _ _ _ (hNotFull (by simpa using hF))]
  · simp only [Bool.not_eq_true] at hP
    rw [ite_eq_right (by simp [hP])]
    have h0 : sc.replenishments = [] := by simp [SchedContext.replenishments, hP]
    rw [SchedContext.refillPush_replenishments _ _ _ (by rw [h0]; decide), h0]
    rfl

/-- `schedule_used` adds exactly the used amount to the pending refills, whose
sum with it fits a word. -/
theorem sumReplenishments_scheduleUsedList (full : Bool) (u : ReplenishmentEntry)
    (P : List ReplenishmentEntry) (hT : sumReplenishments P + u.amount.val < 2 ^ 64) :
    sumReplenishments (scheduleUsedList full u P) = sumReplenishments P + u.amount.val := by
  unfold scheduleUsedList
  cases hl : P.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hl; subst hl; simp [sumReplenishments]
  | some l =>
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
    rw [sumReplenishments_append] at hT
    simp only [sumReplenishments] at hT
    have hE : (timeAdd l.amount.word u.amount.word).toNat = l.amount.val + u.amount.val :=
      timeAdd_toNat_of_lt (by unfold Budget.val at hT; omega)
    dsimp only
    split
    · simp [sumReplenishments_append, sumReplenishments, hE]; omega
    · split <;> simp [sumReplenishments_append, sumReplenishments, hE] <;> omega

/-- `schedule_used` keeps every pending amount positive when the used one is. -/
theorem scheduleUsedList_pos (full : Bool) (u : ReplenishmentEntry) (P : List ReplenishmentEntry)
    (hP : ∀ r ∈ P, 0 < r.amount.val) (hu : 0 < u.amount.val) :
    ∀ r ∈ scheduleUsedList full u P, 0 < r.amount.val := by
  unfold scheduleUsedList
  cases hl : P.getLast? with
  | none => simp only [List.mem_singleton]; rintro r rfl; exact hu
  | some l =>
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
    have hE : 0 < (timeAdd l.amount.word u.amount.word).toNat := by
      unfold Budget.val at hu; rw [timeAdd_toNat]; omega
    dsimp only
    have hys : ∀ r ∈ ys, 0 < r.amount.val := fun r hr => hP r (List.mem_append_left _ hr)
    split
    · simp only [List.dropLast_concat, List.mem_append, List.mem_singleton]
      rintro r (hr | rfl)
      · exact hys r hr
      · exact hE
    · split
      · simp only [List.dropLast_concat, List.mem_append, List.mem_singleton]
        rintro r (hr | rfl)
        · exact hys r hr
        · exact hE
      · simp only [List.mem_append, List.mem_singleton]
        rintro r ((hr | hr) | rfl)
        · exact hys r hr
        · exact hP r (by simp [hr])
        · exact hu

/-- `schedule_used` adds a refill only when the refills are not at capacity. -/
theorem scheduleUsedList_length (full : Bool) (u : ReplenishmentEntry) (P : List ReplenishmentEntry) :
    (scheduleUsedList full u P).length = P.length ∨
      (full = false ∧ (scheduleUsedList full u P).length = P.length + 1) ∨
      (P = [] ∧ (scheduleUsedList full u P).length = 1) := by
  unfold scheduleUsedList
  cases hl : P.getLast? with
  | none => rw [List.getLast?_eq_none_iff] at hl; subst hl; simp
  | some l =>
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
    dsimp only
    split
    · left; simp
    · split
      · left; simp
      · rename_i hF; right; left; exact ⟨by simpa using hF, by simp⟩

-- ============================================================================
-- seL4-MCS's `refill_budget_check`, `refill_unblock_check` and the release
-- ============================================================================

/-- WS-ZA ZA6.4: seL4-MCS's `refill_budget_check`: `usage` charged against the
head refill.  A head used up is taken off (its whole amount scheduled one period
after its release, `schedule_used`) and `budgetRemaining` reads 0; a head used in
part keeps the rest, released `usage` later, and the used part is scheduled one
period after the head's release.  A charge of 0, or of a context with no head,
writes nothing.  Callers charge at most the head (the tick charges one unit to a
head of at least one; the yield charges the whole head). -/
noncomputable def SchedContext.refillBudgetCheck (sc : SchedContext) (usage : UInt64) : SchedContext :=
  let b := sc.budgetRemaining.word
  let used := timeAdd sc.periodStart sc.period.word
  if usage = 0 ∨ b = 0 then sc
  else if b ≤ usage then
    ({ sc with budgetRemaining := ⟨0⟩, isActive := false } : SchedContext).scheduleUsed b used
  else
    ({ sc with
        budgetRemaining := ⟨timeSub b usage⟩
        periodStart := timeAdd sc.periodStart usage
        isActive := true } : SchedContext).scheduleUsed usage used

/-- Whether `schedule_used` merges `a`, used, into the last pending refill: its
refill, due at `t`, overlaps the last one, or the refills are at the limit once
the head holds `head`. -/
@[noinline] def SchedContext.usedMerges (sc : SchedContext) (head t : UInt64) : Bool :=
  decide (t ≤ timeAdd sc.lastRefillAt sc.lastRefillAmount) ||
    decide (sc.refillLimit ≤ (if 0 < head then 1 else 0) + (sc.tailUsedWord + 1))

/-- The pending refill `schedule_used` writes: 0 for the first, `k` for tail slot
`k`, 8 for none (nothing used, or no slot left). -/
@[noinline] def SchedContext.usedSlot (sc : SchedContext) (head a t : UInt64) : UInt64 :=
  if a = 0 then 8
  else if sc.refillHeadPresent then
    if sc.usedMerges head t then sc.tailUsedWord
    else if sc.tailUsedWord < refillTailCapacityWord then sc.tailUsedWord + 1 else 8
  else 0

/-- The amount it holds there. -/
@[noinline] def SchedContext.usedAmount (sc : SchedContext) (head a t : UInt64) : UInt64 :=
  if sc.refillHeadPresent && sc.usedMerges head t then timeAdd sc.lastRefillAmount a else a

/-- The time it is released. -/
@[noinline] def SchedContext.usedAt (sc : SchedContext) (head t : UInt64) : UInt64 :=
  if sc.refillHeadPresent then
    if t ≤ timeAdd sc.lastRefillAt sc.lastRefillAmount then sc.lastRefillAt
    else if sc.usedMerges head t then timeSub t sc.lastRefillAmount else t
  else t

/-- The tail slots in use after it. -/
@[noinline] def SchedContext.usedCount (sc : SchedContext) (head a t : UInt64) : UInt64 :=
  if a = 0 then sc.refillTailCount
  else if sc.refillHeadPresent then
    if sc.usedMerges head t then sc.tailUsedWord
    else if sc.tailUsedWord < refillTailCapacityWord then sc.tailUsedWord + 1 else sc.refillTailCount
  else 0

/-- Whether a refill is pending after it. -/
@[noinline] def SchedContext.usedPresent (sc : SchedContext) (a : UInt64) : Bool :=
  sc.refillHeadPresent || decide (a ≠ 0)

/-- Whether the head may run after a charge of `usage`. -/
@[noinline] def SchedContext.chargedActive (sc : SchedContext) (usage : UInt64) : Bool :=
  if usage = 0 ∨ sc.budgetRemaining.word = 0 then sc.isActive
  else decide (usage < sc.budgetRemaining.word)

/-- The compiled `SchedContext.refillBudgetCheck`: the head and the one pending
refill the charge writes, as one straight-line record update, so the context is
written in place when it holds the only reference. -/
@[inline] def SchedContext.refillBudgetCheckImpl (sc : SchedContext) (usage : UInt64) :
    SchedContext :=
  let b := sc.budgetRemaining.word
  let a := timeMin b usage
  let h := timeSub b usage
  let u := timeAdd sc.periodStart sc.period.word
  let i := sc.usedSlot h a u
  let x := sc.usedAmount h a u
  let t := sc.usedAt h u
  { sc with
    budgetRemaining := ⟨h⟩
    periodStart := wordChoose (decide (b ≤ usage)) sc.periodStart (timeAdd sc.periodStart usage)
    isActive := sc.chargedActive usage
    refillHeadPresent := sc.usedPresent a
    refillHeadAmount := wordChoose (decide (i = 0)) x sc.refillHeadAmount
    refillHeadEligibleAt := wordChoose (decide (i = 0)) t sc.refillHeadEligibleAt
    refillTailCount := sc.usedCount h a u
    refillSlot1Amount := wordChoose (decide (i = 1)) x sc.refillSlot1Amount
    refillSlot1EligibleAt := wordChoose (decide (i = 1)) t sc.refillSlot1EligibleAt
    refillSlot2Amount := wordChoose (decide (i = 2)) x sc.refillSlot2Amount
    refillSlot2EligibleAt := wordChoose (decide (i = 2)) t sc.refillSlot2EligibleAt
    refillSlot3Amount := wordChoose (decide (i = 3)) x sc.refillSlot3Amount
    refillSlot3EligibleAt := wordChoose (decide (i = 3)) t sc.refillSlot3EligibleAt
    refillSlot4Amount := wordChoose (decide (i = 4)) x sc.refillSlot4Amount
    refillSlot4EligibleAt := wordChoose (decide (i = 4)) t sc.refillSlot4EligibleAt
    refillSlot5Amount := wordChoose (decide (i = 5)) x sc.refillSlot5Amount
    refillSlot5EligibleAt := wordChoose (decide (i = 5)) t sc.refillSlot5EligibleAt
    refillSlot6Amount := wordChoose (decide (i = 6)) x sc.refillSlot6Amount
    refillSlot6EligibleAt := wordChoose (decide (i = 6)) t sc.refillSlot6EligibleAt
    refillSlot7Amount := wordChoose (decide (i = 7)) x sc.refillSlot7Amount
    refillSlot7EligibleAt := wordChoose (decide (i = 7)) t sc.refillSlot7EligibleAt }

/-- The slot a write of refill `k`, counted from the first pending one, lands in
is tail slot `k - 1`. -/
theorem tailSlotWrite_eq_wordChoose (old k n v : UInt64) :
    tailSlotWrite old k n v = wordChoose (decide (n + 1 = k + 1)) v old := by
  unfold tailSlotWrite
  rw [wordChoose_eq]
  by_cases h : k = n
  · subst h; simp
  · rw [ite_eq_right h, decide_eq_false (fun h' => h (by
      rw [← UInt64.add_sub_cancel k 1, ← h', UInt64.add_sub_cancel]))]
    rfl

/-- The write `schedule_used` makes, with the head already charged: one pending
refill, or none (`usedSlot`). -/
noncomputable def SchedContext.usedWritten (sc : SchedContext) (a t : UInt64) : SchedContext :=
  let h := sc.budgetRemaining.word
  let i := sc.usedSlot h a t
  let x := sc.usedAmount h a t
  let r := sc.usedAt h t
  { sc with
    refillHeadPresent := sc.usedPresent a
    refillHeadAmount := wordChoose (decide (i = 0)) x sc.refillHeadAmount
    refillHeadEligibleAt := wordChoose (decide (i = 0)) r sc.refillHeadEligibleAt
    refillTailCount := sc.usedCount h a t
    refillSlot1Amount := wordChoose (decide (i = 1)) x sc.refillSlot1Amount
    refillSlot1EligibleAt := wordChoose (decide (i = 1)) r sc.refillSlot1EligibleAt
    refillSlot2Amount := wordChoose (decide (i = 2)) x sc.refillSlot2Amount
    refillSlot2EligibleAt := wordChoose (decide (i = 2)) r sc.refillSlot2EligibleAt
    refillSlot3Amount := wordChoose (decide (i = 3)) x sc.refillSlot3Amount
    refillSlot3EligibleAt := wordChoose (decide (i = 3)) r sc.refillSlot3EligibleAt
    refillSlot4Amount := wordChoose (decide (i = 4)) x sc.refillSlot4Amount
    refillSlot4EligibleAt := wordChoose (decide (i = 4)) r sc.refillSlot4EligibleAt
    refillSlot5Amount := wordChoose (decide (i = 5)) x sc.refillSlot5Amount
    refillSlot5EligibleAt := wordChoose (decide (i = 5)) r sc.refillSlot5EligibleAt
    refillSlot6Amount := wordChoose (decide (i = 6)) x sc.refillSlot6Amount
    refillSlot6EligibleAt := wordChoose (decide (i = 6)) r sc.refillSlot6EligibleAt
    refillSlot7Amount := wordChoose (decide (i = 7)) x sc.refillSlot7Amount
    refillSlot7EligibleAt := wordChoose (decide (i = 7)) r sc.refillSlot7EligibleAt }

/-- A write into tail slot `n` as a choice per slot. -/
theorem SchedContext.appendTailRecord_eq (sc : SchedContext) (n a t : UInt64) :
    sc.appendTailRecord n a t = { sc with
      refillTailCount := n + 1
      refillSlot1Amount := wordChoose (decide (n + 1 = 1)) a sc.refillSlot1Amount
      refillSlot1EligibleAt := wordChoose (decide (n + 1 = 1)) t sc.refillSlot1EligibleAt
      refillSlot2Amount := wordChoose (decide (n + 1 = 2)) a sc.refillSlot2Amount
      refillSlot2EligibleAt := wordChoose (decide (n + 1 = 2)) t sc.refillSlot2EligibleAt
      refillSlot3Amount := wordChoose (decide (n + 1 = 3)) a sc.refillSlot3Amount
      refillSlot3EligibleAt := wordChoose (decide (n + 1 = 3)) t sc.refillSlot3EligibleAt
      refillSlot4Amount := wordChoose (decide (n + 1 = 4)) a sc.refillSlot4Amount
      refillSlot4EligibleAt := wordChoose (decide (n + 1 = 4)) t sc.refillSlot4EligibleAt
      refillSlot5Amount := wordChoose (decide (n + 1 = 5)) a sc.refillSlot5Amount
      refillSlot5EligibleAt := wordChoose (decide (n + 1 = 5)) t sc.refillSlot5EligibleAt
      refillSlot6Amount := wordChoose (decide (n + 1 = 6)) a sc.refillSlot6Amount
      refillSlot6EligibleAt := wordChoose (decide (n + 1 = 6)) t sc.refillSlot6EligibleAt
      refillSlot7Amount := wordChoose (decide (n + 1 = 7)) a sc.refillSlot7Amount
      refillSlot7EligibleAt := wordChoose (decide (n + 1 = 7)) t sc.refillSlot7EligibleAt } := by
  unfold SchedContext.appendTailRecord
  simp only [tailSlotWrite_eq_wordChoose]
  rfl

/-- `schedule_used` of a used amount is that one write. -/
theorem SchedContext.scheduleUsed_eq_usedWritten (sc : SchedContext) (a t : UInt64) (ha : a ≠ 0) :
    sc.scheduleUsed a t = sc.usedWritten a t := by
  have h0 : sc.tailUsedWord - 1 + 1 = sc.tailUsedWord := UInt64.sub_add_cancel _ _
  have hS : sc.refillHeadPresent = true → (sc.usedMerges sc.budgetRemaining.word t =
      (decide (t ≤ timeAdd sc.lastRefillAt sc.lastRefillAmount) || sc.refillFull)) := by
    intro hp
    unfold SchedContext.usedMerges SchedContext.refillFull SchedContext.refillSize
    rw [ite_eq_left hp]
  unfold SchedContext.scheduleUsed SchedContext.usedWritten SchedContext.usedSlot
    SchedContext.usedAmount SchedContext.usedAt SchedContext.usedCount SchedContext.usedPresent
  cases hp : sc.refillHeadPresent
  · simp [ha, hp, SchedContext.refillPush, wordChoose_eq]
  · replace hS := hS hp
    have hle := sc.tailUsed_le
    have hsucc : sc.tailUsedWord < refillTailCapacityWord → sc.tailUsedWord + 1 ≠ 0 := by
      intro _ h
      have := congrArg UInt64.toNat h
      rw [sc.tailUsedWord_succ] at this
      exact absurd this (by simp)
    generalize sc.lastRefillAmount = la at *
    generalize sc.lastRefillAt = lt at *
    generalize hfull : sc.refillFull = full at *
    by_cases hO : t ≤ timeAdd lt la
    · by_cases hz : sc.tailUsedWord = 0
      · simp [ha, hp, hS, hO, hz, SchedContext.refillSetLast, wordChoose_eq]
      · simp [ha, hp, hS, hO, hz, h0, SchedContext.refillSetLast, wordChoose_eq,
          SchedContext.appendTailRecord_eq]
    · cases full
      · by_cases hc : sc.tailUsedWord < refillTailCapacityWord
        · simp [ha, hp, hS, hO, hc, hsucc hc, SchedContext.refillPush, wordChoose_eq,
            SchedContext.appendTailRecord_eq]
        · simp [ha, hp, hS, hO, hc, SchedContext.refillPush, wordChoose_eq]
          rw [← hp]
      · by_cases hz : sc.tailUsedWord = 0
        · simp [ha, hp, hS, hO, hz, SchedContext.refillSetLast, wordChoose_eq]
        · simp [ha, hp, hS, hO, hz, h0, SchedContext.refillSetLast, wordChoose_eq,
            SchedContext.appendTailRecord_eq]

/-- The compiled charge is the charge. -/
@[csimp] theorem SchedContext.refillBudgetCheck_eq_impl :
    @SchedContext.refillBudgetCheck = @SchedContext.refillBudgetCheckImpl := by
  funext sc usage
  unfold SchedContext.refillBudgetCheck
  dsimp only
  by_cases hs : usage = 0 ∨ sc.budgetRemaining.word = 0
  · rw [ite_eq_left hs]
    unfold SchedContext.refillBudgetCheckImpl SchedContext.usedSlot SchedContext.usedCount
      SchedContext.usedPresent SchedContext.chargedActive
    have hA : timeMin sc.budgetRemaining.word usage = 0 := by
      unfold timeMin
      rcases hs with h | h
      · subst h; split
        · rename_i h'; exact UInt64.le_antisymm h' (UInt64.zero_le)
        · rfl
      · rw [h, ite_eq_left UInt64.zero_le]
    have hH : timeSub sc.budgetRemaining.word usage = sc.budgetRemaining.word := by
      unfold timeSub
      rcases hs with h | h
      · subst h; rw [ite_eq_left UInt64.zero_le, UInt64.sub_zero]
      · rw [h]; split
        · rename_i h'; rw [UInt64.le_antisymm h' UInt64.zero_le]; rfl
        · rfl
    have hP : wordChoose (decide (sc.budgetRemaining.word ≤ usage)) sc.periodStart
        (timeAdd sc.periodStart usage) = sc.periodStart := by
      rw [wordChoose_eq]
      rcases hs with h | h
      · subst h
        have : timeAdd sc.periodStart 0 = sc.periodStart := by
          unfold timeAdd; simp
        rw [this]; split <;> rfl
      · rw [h, ite_eq_left (decide_eq_true UInt64.zero_le)]
    dsimp only
    rw [hA, hH, hP, ite_eq_left hs]
    simp [wordChoose_eq]
  · rw [ite_eq_right hs]
    have hu : usage ≠ 0 := fun h => hs (.inl h)
    have hb : sc.budgetRemaining.word ≠ 0 := fun h => hs (.inr h)
    by_cases hle : sc.budgetRemaining.word ≤ usage
    · rw [ite_eq_left hle, SchedContext.scheduleUsed_eq_usedWritten _ _ _ hb]
      have hA : timeMin sc.budgetRemaining.word usage = sc.budgetRemaining.word := ite_eq_left hle
      have hH : timeSub sc.budgetRemaining.word usage = 0 := by
        unfold timeSub; split
        · rename_i h'; rw [UInt64.le_antisymm hle h', UInt64.sub_self]
        · rfl
      have hC : sc.chargedActive usage = false := by
        unfold SchedContext.chargedActive
        rw [ite_eq_right hs, decide_eq_false (UInt64.not_lt.mpr hle)]
      unfold SchedContext.refillBudgetCheckImpl
      dsimp only
      rw [hA, hH, hC, decide_eq_true hle, wordChoose_eq]
      rfl
    · rw [ite_eq_right hle, SchedContext.scheduleUsed_eq_usedWritten _ _ _ hu]
      have hA : timeMin sc.budgetRemaining.word usage = usage := ite_eq_right hle
      have hC : sc.chargedActive usage = true := by
        unfold SchedContext.chargedActive
        rw [ite_eq_right hs, decide_eq_true (UInt64.not_le.mp hle)]
      unfold SchedContext.refillBudgetCheckImpl
      dsimp only
      rw [hA, hC, decide_eq_false hle, wordChoose_eq]
      rfl

/-- WS-ZA ZA6.4: one release of a used-up head: when `budgetRemaining` is 0 and
the first pending refill is released by `now`, it becomes the head (seL4-MCS's
head refill, made ready, which `awaken` releases).  Otherwise nothing changes. -/
@[inline] def SchedContext.releaseOne (sc : SchedContext) (now : UInt64) : SchedContext :=
  if sc.budgetRemaining.word = 0 ∧ sc.refillHeadPresent = true ∧ sc.refillHeadEligibleAt ≤ now then
    let a := sc.refillHeadAmount
    let t := sc.refillHeadEligibleAt
    { sc.refillPop with budgetRemaining := ⟨a⟩, periodStart := t, isActive := decide (0 < a) }
  else sc

/-- Whether a pop takes a pending refill into the head: the head is present and
a slot behind it is in use.  A scalar helper kept out of line so that the
compiled release is one straight-line record update. -/
@[noinline] def refillPopTakes (present : Bool) (count : UInt64) : Bool :=
  present && decide (0 < timeMin count refillTailCapacityWord)

/-- The slots in use behind the head after a pop that takes one. -/
@[inline] def refillPopCount (count : UInt64) : UInt64 :=
  timeMin count refillTailCapacityWord - 1

/-- One of two slot values, chosen by `c`, compiled without a branch
(`wordChoose`). -/
@[inline] def refillSlotSelect (c : Bool) (a b : UInt64) : UInt64 := wordChoose c a b

/-- The compiled `SchedContext.releaseOne`: the pop's choice is made per field
by the scalar helpers above, so the update has no branch inside it and Lean
writes the context in place when it holds the only reference (a branch inside
the update makes a join point that drops the reuse and allocates a context
on every release). -/
@[inline] def SchedContext.releaseOneImpl (sc : SchedContext) (now : UInt64) : SchedContext :=
  if sc.budgetRemaining.word = 0 ∧ sc.refillHeadPresent = true ∧ sc.refillHeadEligibleAt ≤ now then
    let a := sc.refillHeadAmount
    let t := sc.refillHeadEligibleAt
    let c := refillPopTakes sc.refillHeadPresent sc.refillTailCount
    { sc with
      refillHeadPresent := c
      refillHeadAmount := refillSlotSelect c sc.refillSlot1Amount sc.refillHeadAmount
      refillHeadEligibleAt := refillSlotSelect c sc.refillSlot1EligibleAt sc.refillHeadEligibleAt
      refillSlot1Amount := refillSlotSelect c sc.refillSlot2Amount sc.refillSlot1Amount
      refillSlot1EligibleAt := refillSlotSelect c sc.refillSlot2EligibleAt sc.refillSlot1EligibleAt
      refillSlot2Amount := refillSlotSelect c sc.refillSlot3Amount sc.refillSlot2Amount
      refillSlot2EligibleAt := refillSlotSelect c sc.refillSlot3EligibleAt sc.refillSlot2EligibleAt
      refillSlot3Amount := refillSlotSelect c sc.refillSlot4Amount sc.refillSlot3Amount
      refillSlot3EligibleAt := refillSlotSelect c sc.refillSlot4EligibleAt sc.refillSlot3EligibleAt
      refillSlot4Amount := refillSlotSelect c sc.refillSlot5Amount sc.refillSlot4Amount
      refillSlot4EligibleAt := refillSlotSelect c sc.refillSlot5EligibleAt sc.refillSlot4EligibleAt
      refillSlot5Amount := refillSlotSelect c sc.refillSlot6Amount sc.refillSlot5Amount
      refillSlot5EligibleAt := refillSlotSelect c sc.refillSlot6EligibleAt sc.refillSlot5EligibleAt
      refillSlot6Amount := refillSlotSelect c sc.refillSlot7Amount sc.refillSlot6Amount
      refillSlot6EligibleAt := refillSlotSelect c sc.refillSlot7EligibleAt sc.refillSlot6EligibleAt
      refillTailCount := refillSlotSelect c (refillPopCount sc.refillTailCount) 0
      budgetRemaining := ⟨a⟩, periodStart := t, isActive := decide (0 < a) }
  else sc

/-- The compiled release is the release. -/
@[csimp] theorem SchedContext.releaseOne_eq_impl :
    @SchedContext.releaseOne = @SchedContext.releaseOneImpl := by
  funext sc now
  unfold SchedContext.releaseOne SchedContext.releaseOneImpl SchedContext.refillPop
    refillPopTakes refillPopCount refillSlotSelect SchedContext.tailUsedWord
  simp only [wordChoose_eq]
  split
  · rename_i h
    obtain ⟨-, hP, -⟩ := h
    by_cases hc : 0 < timeMin sc.refillTailCount refillTailCapacityWord <;> simp [hP, hc]
  · rfl


-- ============================================================================
-- Round robin: seL4-MCS's two-refill branch
-- ============================================================================

/-- **A round-robin context** (seL4-MCS's `isRoundRobin`): one whose budget is
its period.  seL4 stores a period of 0 for it (`invokeSchedControl_Configure`
calls `refill_new(target, MIN_REFILLS, budget, 0)` when `budget == period`) and
tests `scPeriod == 0`; this kernel stores the period it was given, so the same
configure is read here as `budget == period`.  The two agree on every context:
configure is the only writer of either field (`configuredSchedContext`), and
every reader of the period other than this test runs on a sporadic context only
(`scheduleUsed`, through `refillBudgetCheck`; `refillUpdate`, which configure
calls only when the new budget is not the new period, `configureKeepsHead`). -/
@[inline] def SchedContext.roundRobin (sc : SchedContext) : Bool :=
  sc.budget.word == sc.period.word

/-- **seL4-MCS's round-robin charge** (`commitTime` and `chargeBudget`, the
`isRoundRobin` branch of each).  A round-robin context holds two refills, the
head being consumed and a tail holding what has been consumed, both released at
the head's release time (`maybe_add_empty_tail`), and neither is ever moved to
a later time:

- a charge less than the head (`commitTime`) moves the time charged from the
  head to the tail: `head.rAmount -= consumed; tail.rAmount += consumed`;
- a charge that uses the head up (`chargeBudget`, at the timeslice's end or a
  yield) folds the tail back into the head: `head.rAmount += tail.rAmount;
  tail.rAmount = 0`, so the context starts its next timeslice with its whole
  budget, released at once, and `endTimeslice` appends it to its run queue.

The total stays the budget and no refill is scheduled for later, so a
round-robin context is never postponed and never on a release queue.  The tail
is the first pending refill: configure leaves none (`refillNew`), the first
partial charge adds it at the head's release time, and the fold takes it off.
A tail holding nothing is no refill here (seL4 keeps it as a refill of 0, which
nothing reads: every refill operation on a round-robin context is one of these
two). -/
noncomputable def SchedContext.roundRobinCharge (sc : SchedContext) (usage : UInt64) :
    SchedContext :=
  if sc.budgetRemaining.word ≤ usage then
    let h := timeAdd sc.budgetRemaining.word
      (if sc.refillHeadPresent then sc.refillHeadAmount else 0)
    { sc.refillPop with budgetRemaining := ⟨h⟩, isActive := decide (0 < h) }
  else if usage = 0 then sc
  else if sc.refillHeadPresent then
    { sc with
      budgetRemaining := ⟨timeSub sc.budgetRemaining.word usage⟩
      refillHeadAmount := timeAdd sc.refillHeadAmount usage
      isActive := true }
  else
    { sc with
      budgetRemaining := ⟨timeSub sc.budgetRemaining.word usage⟩
      refillHeadPresent := true
      refillHeadAmount := usage
      refillHeadEligibleAt := sc.periodStart
      refillTailCount := 0
      isActive := true }

/-- The compiled `SchedContext.roundRobinCharge`: each arm is one straight-line
record update whose choices are made per field by the scalar helpers, so the
context is written in place when it holds the only reference. -/
@[inline] def SchedContext.roundRobinChargeImpl (sc : SchedContext) (usage : UInt64) :
    SchedContext :=
  let b := sc.budgetRemaining.word
  if b ≤ usage then
    let h := timeAdd b (wordChoose sc.refillHeadPresent sc.refillHeadAmount 0)
    let c := refillPopTakes sc.refillHeadPresent sc.refillTailCount
    { sc with
      refillHeadPresent := c
      refillHeadAmount := refillSlotSelect c sc.refillSlot1Amount sc.refillHeadAmount
      refillHeadEligibleAt := refillSlotSelect c sc.refillSlot1EligibleAt sc.refillHeadEligibleAt
      refillSlot1Amount := refillSlotSelect c sc.refillSlot2Amount sc.refillSlot1Amount
      refillSlot1EligibleAt := refillSlotSelect c sc.refillSlot2EligibleAt sc.refillSlot1EligibleAt
      refillSlot2Amount := refillSlotSelect c sc.refillSlot3Amount sc.refillSlot2Amount
      refillSlot2EligibleAt := refillSlotSelect c sc.refillSlot3EligibleAt sc.refillSlot2EligibleAt
      refillSlot3Amount := refillSlotSelect c sc.refillSlot4Amount sc.refillSlot3Amount
      refillSlot3EligibleAt := refillSlotSelect c sc.refillSlot4EligibleAt sc.refillSlot3EligibleAt
      refillSlot4Amount := refillSlotSelect c sc.refillSlot5Amount sc.refillSlot4Amount
      refillSlot4EligibleAt := refillSlotSelect c sc.refillSlot5EligibleAt sc.refillSlot4EligibleAt
      refillSlot5Amount := refillSlotSelect c sc.refillSlot6Amount sc.refillSlot5Amount
      refillSlot5EligibleAt := refillSlotSelect c sc.refillSlot6EligibleAt sc.refillSlot5EligibleAt
      refillSlot6Amount := refillSlotSelect c sc.refillSlot7Amount sc.refillSlot6Amount
      refillSlot6EligibleAt := refillSlotSelect c sc.refillSlot7EligibleAt sc.refillSlot6EligibleAt
      refillTailCount := refillSlotSelect c (refillPopCount sc.refillTailCount) 0
      budgetRemaining := ⟨h⟩, isActive := decide (0 < h) }
  else if usage = 0 then sc
  else
    let p := sc.refillHeadPresent
    { sc with
      budgetRemaining := ⟨timeSub b usage⟩
      refillHeadPresent := true
      refillHeadAmount := wordChoose p (timeAdd sc.refillHeadAmount usage) usage
      refillHeadEligibleAt := wordChoose p sc.refillHeadEligibleAt sc.periodStart
      refillTailCount := wordChoose p sc.refillTailCount 0
      isActive := true }

/-- The compiled round-robin charge is the charge. -/
@[csimp] theorem SchedContext.roundRobinCharge_eq_impl :
    @SchedContext.roundRobinCharge = @SchedContext.roundRobinChargeImpl := by
  funext sc usage
  unfold SchedContext.roundRobinCharge SchedContext.roundRobinChargeImpl SchedContext.refillPop
    refillPopTakes refillPopCount refillSlotSelect SchedContext.tailUsedWord
  simp only [wordChoose_eq]
  split
  · by_cases hP : sc.refillHeadPresent = true <;>
      by_cases hc : 0 < timeMin sc.refillTailCount refillTailCapacityWord <;> simp [hP, hc]
  · split
    · rfl
    · by_cases hP : sc.refillHeadPresent = true <;> simp [hP]

/-- **seL4-MCS's charge of a context's refills**: the round-robin branch for a
round-robin context, `refill_budget_check` for a sporadic one. -/
@[inline] def SchedContext.chargeRefills (sc : SchedContext) (usage : UInt64) : SchedContext :=
  if sc.roundRobin then sc.roundRobinCharge usage else sc.refillBudgetCheck usage

/-- A sporadic context's refills are charged by `refill_budget_check`. -/
theorem SchedContext.chargeRefills_of_sporadic (sc : SchedContext) (usage : UInt64)
    (h : sc.roundRobin = false) : sc.chargeRefills usage = sc.refillBudgetCheck usage := by
  unfold SchedContext.chargeRefills; rw [h]; rfl

/-- A round-robin context's refills are charged by the round-robin branch. -/
theorem SchedContext.chargeRefills_of_roundRobin (sc : SchedContext) (usage : UInt64)
    (h : sc.roundRobin = true) : sc.chargeRefills usage = sc.roundRobinCharge usage := by
  unfold SchedContext.chargeRefills; rw [h]; rfl
/-- WS-ZA ZA6.4: whether a release has a refill to take. -/
@[inline] def SchedContext.releaseDue (sc : SchedContext) (now : UInt64) : Bool :=
  sc.budgetRemaining.word == 0 && sc.refillHeadPresent && decide (sc.refillHeadEligibleAt ≤ now)

/-- WS-ZA ZA6.4: the releases of a used-up head, at most `n`: while the head is
used up and the first pending refill is released by `now`, it becomes the head. -/
noncomputable def SchedContext.releaseReadyHeadN : Nat → SchedContext → UInt64 → SchedContext
  | 0, sc, _ => sc
  | n + 1, sc, now =>
    if sc.releaseDue now then SchedContext.releaseReadyHeadN n (sc.releaseOne now) now else sc

/-- WS-ZA ZA6.4: the release of a used-up head (seL4-MCS's `awaken` of a context
whose head refill is ready): the head is replaced by the pending refills released
by `now`, one at a time, until one holds budget or none is released. -/
noncomputable def SchedContext.releaseReadyHead (sc : SchedContext) (now : UInt64) : SchedContext :=
  SchedContext.releaseReadyHeadN maxReplenishments sc now

/-- `SchedContext.releaseReadyHeadN` with its count on a byte
(`SchedContext.releaseReadyHeadW_eq`). -/
def SchedContext.releaseReadyHeadW (fuel : UInt8) (sc : SchedContext) (now : UInt64) :
    SchedContext :=
  if _h : fuel = 0 then sc else
  if sc.releaseDue now then SchedContext.releaseReadyHeadW (fuel - 1) (sc.releaseOne now) now
  else sc
  termination_by fuel.toNat
  decreasing_by
    have : fuel.toNat ≠ 0 := fun e => _h (UInt8.toNat_inj.mp e)
    rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp; omega))]
    simp only [UInt8.reduceToNat]
    omega

theorem SchedContext.releaseReadyHeadW_eq (now : UInt64) :
    ∀ (m : Nat) (fuel : UInt8) (sc : SchedContext), fuel.toNat = m →
      SchedContext.releaseReadyHeadW fuel sc now = SchedContext.releaseReadyHeadN m sc now
  | 0, fuel, sc, hf => by
    have : fuel = 0 := UInt8.toNat_inj.mp hf
    subst this
    rw [SchedContext.releaseReadyHeadW]
    rfl
  | m + 1, fuel, sc, hf => by
    have hne : fuel ≠ 0 := fun e => by subst e; simp at hf
    have hf1 : (fuel - 1).toNat = m := by
      rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp; omega))]
      simp only [UInt8.reduceToNat]; omega
    rw [SchedContext.releaseReadyHeadW, dite_eq_right hne]
    simp only [SchedContext.releaseReadyHeadN]
    split
    · exact SchedContext.releaseReadyHeadW_eq now m _ _ hf1
    · rfl

/-- `SchedContext.releaseReadyHead` as compiled: the loop counts on a byte. -/
@[inline] def SchedContext.releaseReadyHeadImpl (sc : SchedContext) (now : UInt64) :
    SchedContext :=
  SchedContext.releaseReadyHeadW 8 sc now

@[csimp] theorem SchedContext.releaseReadyHead_eq_impl :
    @SchedContext.releaseReadyHead = @SchedContext.releaseReadyHeadImpl := by
  funext sc now
  exact (SchedContext.releaseReadyHeadW_eq now maxReplenishments 8 sc rfl).symm

/-- **A property every release keeps holds after the releases.** -/
theorem SchedContext.releaseReadyHeadN_induction (Q : SchedContext → Prop) (now : UInt64)
    (hstep : ∀ s, Q s → Q (s.releaseOne now)) :
    ∀ (n : Nat) (s : SchedContext), Q s → Q (SchedContext.releaseReadyHeadN n s now)
  | 0, _, h => h
  | n + 1, s, h => by
    unfold SchedContext.releaseReadyHeadN
    split
    · exact SchedContext.releaseReadyHeadN_induction Q now hstep n _ (hstep s h)
    · exact h

/-- WS-ZA ZA6.4: `refill_unblock_check`'s merge: while the first pending refill
is released by the head's end, it joins the head (at most `n` merges). -/
noncomputable def SchedContext.mergeOverlapping : Nat → SchedContext → SchedContext
  | 0, sc => sc
  | n + 1, sc =>
    if sc.refillHeadPresent = true ∧
        sc.refillHeadEligibleAt ≤ timeAdd sc.periodStart sc.budgetRemaining.word then
      let b := timeAdd sc.budgetRemaining.word sc.refillHeadAmount
      SchedContext.mergeOverlapping n { sc.refillPop with budgetRemaining := ⟨b⟩ }
    else sc

/-- `SchedContext.mergeOverlapping` with its count on a byte
(`SchedContext.mergeOverlappingW_eq`). -/
def SchedContext.mergeOverlappingW (fuel : UInt8) (sc : SchedContext) : SchedContext :=
  if _h : fuel = 0 then sc else
  if sc.refillHeadPresent = true ∧
      sc.refillHeadEligibleAt ≤ timeAdd sc.periodStart sc.budgetRemaining.word then
    let b := timeAdd sc.budgetRemaining.word sc.refillHeadAmount
    SchedContext.mergeOverlappingW (fuel - 1) { sc.refillPop with budgetRemaining := ⟨b⟩ }
  else sc
  termination_by fuel.toNat
  decreasing_by
    have : fuel.toNat ≠ 0 := fun e => _h (UInt8.toNat_inj.mp e)
    rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp; omega))]
    simp only [UInt8.reduceToNat]
    omega

theorem SchedContext.mergeOverlappingW_eq :
    ∀ (m : Nat) (fuel : UInt8) (sc : SchedContext), fuel.toNat = m →
      SchedContext.mergeOverlappingW fuel sc = SchedContext.mergeOverlapping m sc
  | 0, fuel, sc, hf => by
    have : fuel = 0 := UInt8.toNat_inj.mp hf
    subst this
    rw [SchedContext.mergeOverlappingW]
    rfl
  | m + 1, fuel, sc, hf => by
    have hne : fuel ≠ 0 := fun e => by subst e; simp at hf
    have hf1 : (fuel - 1).toNat = m := by
      rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp; omega))]
      simp only [UInt8.reduceToNat]; omega
    rw [SchedContext.mergeOverlappingW, dite_eq_right hne]
    simp only [SchedContext.mergeOverlapping]
    split
    · exact SchedContext.mergeOverlappingW_eq m _ _ hf1
    · rfl

/-- WS-ZA ZA6.4: seL4-MCS's `refill_unblock_check`: a head released by `t` is
moved to `t`, and the pending refills it now overlaps merge into it.  A
round-robin context is left as it is (`if (isRoundRobin(sc)) return;`): its head
keeps its release time and its tail is not merged (`roundRobinCharge`). -/
noncomputable def SchedContext.refillUnblockCheck (sc : SchedContext) (t : UInt64) : SchedContext :=
  if 0 < sc.budgetRemaining.word ∧ sc.periodStart ≤ t ∧ sc.roundRobin = false then
    SchedContext.mergeOverlapping maxReplenishments { sc with periodStart := t }
  else sc

/-- Whether `refill_unblock_check` moves the head: it holds budget and starts by
`t`.  A scalar helper kept out of line so that the compiled check is one
straight-line record update. -/
@[noinline] def refillUnblockDue (budget periodStart t : UInt64) (roundRobin : Bool) : Bool :=
  decide (0 < budget ∧ periodStart ≤ t) && !roundRobin

/-- The compiled `SchedContext.refillUnblockCheck`: the head's start is chosen
by a scalar helper and the merge is always called, with no merge allowed when
the head does not move.  So the update has no branch around it or after it, and
the context is written in place when it holds the only reference (a branch makes
the context shared at the write, and the write then allocates a copy). -/
@[inline] def SchedContext.refillUnblockCheckImpl (sc : SchedContext) (t : UInt64) :
    SchedContext :=
  let c := refillUnblockDue sc.budgetRemaining.word sc.periodStart t sc.roundRobin
  let sc' := { sc with periodStart := refillSlotSelect c t sc.periodStart }
  SchedContext.mergeOverlappingW (if c then 8 else 0) sc'

/-- The compiled check is the check. -/
@[csimp] theorem SchedContext.refillUnblockCheck_eq_impl :
    @SchedContext.refillUnblockCheck = @SchedContext.refillUnblockCheckImpl := by
  funext sc t
  unfold SchedContext.refillUnblockCheck SchedContext.refillUnblockCheckImpl
    refillUnblockDue refillSlotSelect
  rw [SchedContext.mergeOverlappingW_eq _ _ _ rfl]
  simp only [wordChoose_eq, apply_ite UInt8.toNat, UInt8.reduceToNat]
  by_cases h : 0 < sc.budgetRemaining.word ∧ sc.periodStart ≤ t ∧ sc.roundRobin = false
  · rw [ite_eq_left h]
    simp [h.1, h.2.1, h.2.2]; rfl
  · rw [ite_eq_right h]
    by_cases h2 : 0 < sc.budgetRemaining.word ∧ sc.periodStart ≤ t
    · have h3 : sc.roundRobin = true := by
        cases e : sc.roundRobin
        · exact absurd ⟨h2.1, h2.2, e⟩ h
        · rfl
      simp [h3, SchedContext.mergeOverlapping]
    · simp [h2, SchedContext.mergeOverlapping]

/-- WS-ZA ZA6.4: the charge: `usage` run from `start` to `now`.  The head is
made ready at the run's start (`refill_unblock_check`, as seL4-MCS runs it when
the context is switched to), charged (`chargeRefills`: `refill_budget_check`,
or for a round-robin context the move to its tail and the fold back at the
timeslice's end), and, when used up, replaced by a pending refill released by
`now`.

WS-ZA ZA6.5: the time run, `now - start`, is added to the context's consumed
time (seL4-MCS's `chargeBudget`: `sc->scConsumed += consumed`).  It is the time
that passed, not the refill charge: the tick charges the unit it ran, `now - 1`
to `now`, and adds that unit; the yield charges the whole head from `now`
(`refill_budget_check` of the head's amount) and adds nothing, as seL4-MCS's
`handleYield` sets `scConsumed` back to the time actually consumed
(`scConsumed + ksConsumed`), and this kernel charges every unit at the tick
that ends it, so none is left uncharged at a yield. -/
@[inline] def SchedContext.chargeBudget (sc : SchedContext) (start usage now : UInt64) :
    SchedContext :=
  (((sc.refillUnblockCheck start).chargeRefills usage).releaseReadyHead now).addConsumed
    (timeSub now start)

/-- WS-ZA ZA6.4: seL4-MCS's `refill_new`: the budget in one refill, released now.
-/
@[inline] def SchedContext.refillNew (sc : SchedContext) (budget now : UInt64) : SchedContext :=
  { sc.refillClear with
    budgetRemaining := ⟨budget⟩
    periodStart := now
    isActive := decide (0 < budget) }

/-- WS-ZA ZA6.4: seL4-MCS's `refill_update`, from a head of `ha` released at
`ht`: the head alone is kept, moved to `now` when released, trimmed to the new
budget `nb` or followed by the rest of it one new period `np` later. -/
noncomputable def SchedContext.refillUpdateFrom (sc : SchedContext) (ha ht nb np now : UInt64) :
    SchedContext :=
  if ht ≤ now then
    let s : SchedContext := { sc.refillClear with
      budgetRemaining := ⟨timeMin ha nb⟩
      periodStart := now
      isActive := decide (0 < timeMin ha nb) }
    if ha < nb then s.refillPush (timeSub nb ha) (timeAdd now np) else s
  else
    let s : SchedContext := ({ sc.refillClear with
      budgetRemaining := ⟨0⟩
      periodStart := ht
      isActive := false } : SchedContext).refillPush (timeMin ha nb) ht
    if ha < nb then s.refillPush (timeSub nb ha) (timeAdd ht np) else s

/-- WS-ZA ZA6.4: seL4-MCS's `refill_update` on the context: its head is the
refill being consumed, or the first pending one when that is used up; a context
with neither takes `refill_new`. -/
noncomputable def SchedContext.refillUpdate (sc : SchedContext) (nb np now : UInt64) : SchedContext :=
  if 0 < sc.budgetRemaining.word then
    sc.refillUpdateFrom sc.budgetRemaining.word sc.periodStart nb np now
  else if sc.refillHeadPresent then
    sc.refillUpdateFrom sc.refillHeadAmount sc.refillHeadEligibleAt nb np now
  else sc.refillNew nb now

/-- The head's amount `refill_update` starts from: what the head holds, or the
first pending refill's when it is used up, or, with neither, the new budget. -/
@[noinline] def SchedContext.updateHeadAmount (sc : @& SchedContext) (nb : UInt64) : UInt64 :=
  if 0 < sc.budgetRemaining.word then sc.budgetRemaining.word
  else if sc.refillHeadPresent then sc.refillHeadAmount else nb

/-- Its release time. -/
@[noinline] def SchedContext.updateHeadAt (sc : @& SchedContext) (now : UInt64) : UInt64 :=
  if 0 < sc.budgetRemaining.word then sc.periodStart
  else if sc.refillHeadPresent then sc.refillHeadEligibleAt else now

/-- How many refills `refill_update` leaves pending: the head when it is not
released yet, and the rest of the new budget when the head falls short of it. -/
@[noinline] def updatePending (ha ht nb now : UInt64) : UInt64 :=
  (if ht ≤ now then 0 else 1) + (if ha < nb then 1 else 0)

/-- The compiled `SchedContext.refillUpdate`: the head and the at most two
pending refills it leaves, as one straight-line record update, so the context is
written in place when it holds the only reference. -/
@[inline] def SchedContext.refillUpdateImpl (sc : SchedContext) (nb np now : UInt64) :
    SchedContext :=
  let ha := sc.updateHeadAmount nb
  let ht := sc.updateHeadAt now
  let ready := decide (ht ≤ now)
  let k := updatePending ha ht nb now
  let kept := timeMin ha nb
  let rest := timeSub nb ha
  let restAt := timeAdd (wordChoose ready now ht) np
  let two := decide (k = 2)
  { sc with
    budgetRemaining := ⟨wordChoose ready kept 0⟩
    periodStart := wordChoose ready now ht
    isActive := decide (0 < wordChoose ready kept 0)
    refillHeadPresent := decide (k ≠ 0)
    refillHeadAmount :=
      wordChoose ready (wordChoose (decide (k = 0)) sc.refillHeadAmount rest) kept
    refillHeadEligibleAt :=
      wordChoose ready (wordChoose (decide (k = 0)) sc.refillHeadEligibleAt restAt) ht
    refillSlot1Amount := wordChoose two rest sc.refillSlot1Amount
    refillSlot1EligibleAt := wordChoose two restAt sc.refillSlot1EligibleAt
    refillTailCount := wordChoose two 1 0 }

theorem SchedContext.refillUpdate_eq_from (sc : SchedContext) (nb np now : UInt64) :
    sc.refillUpdate nb np now =
      sc.refillUpdateFrom (sc.updateHeadAmount nb) (sc.updateHeadAt now) nb np now := by
  unfold SchedContext.refillUpdate SchedContext.updateHeadAmount SchedContext.updateHeadAt
  split
  · rfl
  · split
    · rfl
    · unfold SchedContext.refillUpdateFrom SchedContext.refillNew
      simp [timeMin]

/-- The compiled update is the update. -/
@[csimp] theorem SchedContext.refillUpdate_eq_impl :
    @SchedContext.refillUpdate = @SchedContext.refillUpdateImpl := by
  funext sc nb np now
  rw [SchedContext.refillUpdate_eq_from]
  unfold SchedContext.refillUpdateImpl SchedContext.refillUpdateFrom updatePending
  generalize sc.updateHeadAmount nb = ha
  generalize sc.updateHeadAt now = ht
  have hc : (0 : UInt64) < refillTailCapacityWord := by decide
  by_cases hr : ht ≤ now <;> by_cases hm : ha < nb <;>
    simp [hr, hm, hc, wordChoose_eq, SchedContext.refillPush, SchedContext.refillClear,
      SchedContext.appendTailRecord_eq, SchedContext.tailUsedWord, timeMin] <;>
    exact decide_eq_decide.mpr Iff.rfl

-- ============================================================================
-- The refill operations write the refills alone
-- ============================================================================

/-- WS-ZA ZA6.4: a context with its refills erased — the head (`budgetRemaining`,
`periodStart`, `isActive`) and the pending refills: every field the refill
operations leave alone.  WS-ZA ZA6.5: and the consumed time, which the charge
adds to (`SchedContext.chargeBudget`). -/
@[inline] def SchedContext.refillsErased (sc : SchedContext) : SchedContext :=
  { sc.pendingErased with
    budgetRemaining := ⟨0⟩
    periodStart := 0
    isActive := false
    consumed := 0 }

/-- WS-ZA ZA6.5: the consumed time is erased with the refills. -/
@[simp] theorem SchedContext.addConsumed_refillsErased (sc : SchedContext) (t : UInt64) :
    (sc.addConsumed t).refillsErased = sc.refillsErased := rfl

theorem SchedContext.refillsErased_of_pendingErased {sc sc' : SchedContext}
    (h : sc'.pendingErased = sc.pendingErased) : sc'.refillsErased = sc.refillsErased := by
  unfold SchedContext.refillsErased; rw [h]

@[simp] theorem SchedContext.refillsErased_head (sc : SchedContext) (b : Budget) (t : UInt64)
    (a : Bool) :
    ({ sc with budgetRemaining := b, periodStart := t, isActive := a } : SchedContext).refillsErased =
      sc.refillsErased := rfl

/-- The fields the refill operations leave alone, read through the erasure. -/
theorem SchedContext.fields_of_refillsErased {sc sc' : SchedContext}
    (h : sc'.refillsErased = sc.refillsErased) :
    sc'.scId = sc.scId ∧ sc'.budget = sc.budget ∧ sc'.period = sc.period ∧
      sc'.badge = sc.badge ∧ sc'.sporadic = sc.sporadic ∧ sc'.yieldFromCode = sc.yieldFromCode ∧
      sc'.boundThreadCode = sc.boundThreadCode ∧ sc'.scReply = sc.scReply ∧
      sc'.releaseNextCode = sc.releaseNextCode ∧ sc'.releaseCoreCode = sc.releaseCoreCode ∧
      sc'.releaseAt = sc.releaseAt ∧ sc'.releasePrevCode = sc.releasePrevCode := by
  have f : ∀ {α : Type} (g : SchedContext → α), (∀ s, g s.refillsErased = g s) →
      g sc' = g sc := fun g hg => by rw [← hg sc', h, hg]
  exact ⟨f (·.scId) (fun _ => rfl), f (·.budget) (fun _ => rfl), f (·.period) (fun _ => rfl),
    f (·.badge) (fun _ => rfl), f (·.sporadic) (fun _ => rfl), f (·.yieldFromCode) (fun _ => rfl),
    f (·.boundThreadCode) (fun _ => rfl), f (·.scReply) (fun _ => rfl),
    f (·.releaseNextCode) (fun _ => rfl), f (·.releaseCoreCode) (fun _ => rfl),
    f (·.releaseAt) (fun _ => rfl), f (·.releasePrevCode) (fun _ => rfl)⟩

/-- The bound thread, read through the erasure. -/
theorem SchedContext.boundThread_of_refillsErased {sc sc' : SchedContext}
    (h : sc'.refillsErased = sc.refillsErased) : sc'.boundThread = sc.boundThread := by
  unfold SchedContext.boundThread
  rw [(SchedContext.fields_of_refillsErased h).2.2.2.2.2.2.1]

/-- WS-ZA ZA6.6: the yield-from code, read through the erasure. -/
theorem SchedContext.yieldFromCode_of_refillsErased {sc sc' : SchedContext}
    (h : sc'.refillsErased = sc.refillsErased) : sc'.yieldFromCode = sc.yieldFromCode := by
  have e := congrArg SchedContext.yieldFromCode h
  exact e

/-- WS-SX SX8.3: the notification code, read through the erasure. -/
theorem SchedContext.notificationCode_of_refillsErased {sc sc' : SchedContext}
    (h : sc'.refillsErased = sc.refillsErased) : sc'.notificationCode = sc.notificationCode := by
  have e := congrArg SchedContext.notificationCode h
  exact e

theorem SchedContext.scheduleUsed_refillsErased (sc : SchedContext) (a t : UInt64) :
    (sc.scheduleUsed a t).refillsErased = sc.refillsErased :=
  SchedContext.refillsErased_of_pendingErased (sc.scheduleUsed_pendingErased a t)

theorem SchedContext.refillBudgetCheck_refillsErased (sc : SchedContext) (u : UInt64) :
    (sc.refillBudgetCheck u).refillsErased = sc.refillsErased := by
  unfold SchedContext.refillBudgetCheck
  dsimp only
  split
  · rfl
  · split
    · rw [SchedContext.scheduleUsed_refillsErased]; rfl
    · rw [SchedContext.scheduleUsed_refillsErased]; rfl

theorem SchedContext.releaseOne_refillsErased (sc : SchedContext) (now : UInt64) :
    (sc.releaseOne now).refillsErased = sc.refillsErased := by
  unfold SchedContext.releaseOne
  split
  · show ({ sc.refillPop with budgetRemaining := _, periodStart := _, isActive := _ } :
      SchedContext).refillsErased = _
    rw [SchedContext.refillsErased_head]
    exact SchedContext.refillsErased_of_pendingErased (sc' := sc.refillPop) sc.refillPop_pendingErased
  · rfl

theorem SchedContext.releaseReadyHead_refillsErased (sc : SchedContext) (now : UInt64) :
    (sc.releaseReadyHead now).refillsErased = sc.refillsErased :=
  SchedContext.releaseReadyHeadN_induction (fun s => s.refillsErased = sc.refillsErased) now
    (fun s h => (s.releaseOne_refillsErased now).trans h) _ sc rfl

theorem SchedContext.mergeOverlapping_refillsErased :
    ∀ (n : Nat) (sc : SchedContext),
      (SchedContext.mergeOverlapping n sc).refillsErased = sc.refillsErased
  | 0, _ => rfl
  | n + 1, sc => by
    unfold SchedContext.mergeOverlapping
    split
    · rw [SchedContext.mergeOverlapping_refillsErased n]
      exact SchedContext.refillsErased_of_pendingErased (sc' := sc.refillPop) sc.refillPop_pendingErased
    · rfl

theorem SchedContext.refillUnblockCheck_refillsErased (sc : SchedContext) (t : UInt64) :
    (sc.refillUnblockCheck t).refillsErased = sc.refillsErased := by
  unfold SchedContext.refillUnblockCheck
  split
  · rw [SchedContext.mergeOverlapping_refillsErased]; rfl
  · rfl

/-- WS-ZA ZA6.33: **the unblock check writes no release link**: the resume's
settle reads the link it finds. -/
theorem SchedContext.refillUnblockCheck_releaseCoreCode (sc : SchedContext) (t : UInt64) :
    (sc.refillUnblockCheck t).releaseCoreCode = sc.releaseCoreCode :=
  by have h := congrArg (fun x : SchedContext => x.releaseCoreCode) (sc.refillUnblockCheck_refillsErased t)
     exact h

theorem SchedContext.refillUnblockCheck_releaseNextCode (sc : SchedContext) (t : UInt64) :
    (sc.refillUnblockCheck t).releaseNextCode = sc.releaseNextCode :=
  by have h := congrArg (fun x : SchedContext => x.releaseNextCode) (sc.refillUnblockCheck_refillsErased t)
     exact h

theorem SchedContext.refillUnblockCheck_releaseAt (sc : SchedContext) (t : UInt64) :
    (sc.refillUnblockCheck t).releaseAt = sc.releaseAt :=
  by have h := congrArg (fun x : SchedContext => x.releaseAt) (sc.refillUnblockCheck_refillsErased t)
     exact h

theorem SchedContext.refillUnblockCheck_releasePrevCode (sc : SchedContext) (t : UInt64) :
    (sc.refillUnblockCheck t).releasePrevCode = sc.releasePrevCode :=
  by have h := congrArg (fun x : SchedContext => x.releasePrevCode) (sc.refillUnblockCheck_refillsErased t)
     exact h

theorem SchedContext.refillUnblockCheck_boundThread (sc : SchedContext) (t : UInt64) :
    (sc.refillUnblockCheck t).boundThread = sc.boundThread :=
  by have h := congrArg (fun x : SchedContext => x.boundThread) (sc.refillUnblockCheck_refillsErased t)
     exact h

theorem SchedContext.roundRobinCharge_refillsErased (sc : SchedContext) (u : UInt64) :
    (sc.roundRobinCharge u).refillsErased = sc.refillsErased := by
  unfold SchedContext.roundRobinCharge
  split
  · exact (SchedContext.refillsErased_of_pendingErased (sc' := sc.refillPop)
      sc.refillPop_pendingErased :)
  · split
    · rfl
    · split <;> rfl

theorem SchedContext.chargeRefills_refillsErased (sc : SchedContext) (u : UInt64) :
    (sc.chargeRefills u).refillsErased = sc.refillsErased := by
  unfold SchedContext.chargeRefills
  split
  · exact sc.roundRobinCharge_refillsErased u
  · exact sc.refillBudgetCheck_refillsErased u

/-- **The charge writes the refills alone.** -/
theorem SchedContext.chargeBudget_refillsErased (sc : SchedContext) (start usage now : UInt64) :
    (sc.chargeBudget start usage now).refillsErased = sc.refillsErased := by
  unfold SchedContext.chargeBudget
  rw [SchedContext.addConsumed_refillsErased, SchedContext.releaseReadyHead_refillsErased, SchedContext.chargeRefills_refillsErased,
    SchedContext.refillUnblockCheck_refillsErased]

-- ============================================================================
-- WS-ZA ZA6.5: the consumed time every charge adds
-- ============================================================================

/-- The consumed time reads through the pending refills' erasure. -/
theorem SchedContext.consumed_of_pendingErased {sc sc' : SchedContext}
    (h : sc'.pendingErased = sc.pendingErased) : sc'.consumed = sc.consumed := by
  have e := congrArg (fun s : SchedContext => s.consumed) h
  exact e

theorem SchedContext.refillBudgetCheck_consumed (sc : SchedContext) (u : UInt64) :
    (sc.refillBudgetCheck u).consumed = sc.consumed := by
  unfold SchedContext.refillBudgetCheck
  dsimp only
  split
  · rfl
  · split
    · exact (SchedContext.consumed_of_pendingErased (SchedContext.scheduleUsed_pendingErased _ _ _)).trans rfl
    · exact (SchedContext.consumed_of_pendingErased (SchedContext.scheduleUsed_pendingErased _ _ _)).trans rfl

theorem SchedContext.releaseOne_consumed (sc : SchedContext) (now : UInt64) :
    (sc.releaseOne now).consumed = sc.consumed := by
  unfold SchedContext.releaseOne
  split
  · exact (SchedContext.consumed_of_pendingErased (sc' := sc.refillPop) sc.refillPop_pendingErased :)
  · rfl

theorem SchedContext.releaseReadyHead_consumed (sc : SchedContext) (now : UInt64) :
    (sc.releaseReadyHead now).consumed = sc.consumed :=
  SchedContext.releaseReadyHeadN_induction (fun s => s.consumed = sc.consumed) now
    (fun s h => (s.releaseOne_consumed now).trans h) _ sc rfl

theorem SchedContext.mergeOverlapping_consumed :
    ∀ (n : Nat) (sc : SchedContext), (SchedContext.mergeOverlapping n sc).consumed = sc.consumed
  | 0, _ => rfl
  | n + 1, sc => by
    unfold SchedContext.mergeOverlapping
    split
    · rw [SchedContext.mergeOverlapping_consumed n]
      exact (SchedContext.consumed_of_pendingErased (sc' := sc.refillPop) sc.refillPop_pendingErased :)
    · rfl

theorem SchedContext.refillUnblockCheck_consumed (sc : SchedContext) (t : UInt64) :
    (sc.refillUnblockCheck t).consumed = sc.consumed := by
  unfold SchedContext.refillUnblockCheck
  split
  · rw [SchedContext.mergeOverlapping_consumed]
  · rfl

/-- **The charge adds the time run to the consumed count** (seL4-MCS's
`chargeBudget`: `sc->scConsumed += consumed`). -/
theorem SchedContext.roundRobinCharge_consumed (sc : SchedContext) (u : UInt64) :
    (sc.roundRobinCharge u).consumed = sc.consumed := by
  unfold SchedContext.roundRobinCharge
  split
  · exact (SchedContext.consumed_of_pendingErased (sc' := sc.refillPop) sc.refillPop_pendingErased :)
  · split
    · rfl
    · split <;> rfl

theorem SchedContext.chargeRefills_consumed (sc : SchedContext) (u : UInt64) :
    (sc.chargeRefills u).consumed = sc.consumed := by
  unfold SchedContext.chargeRefills
  split
  · exact sc.roundRobinCharge_consumed u
  · exact sc.refillBudgetCheck_consumed u

theorem SchedContext.chargeBudget_consumed (sc : SchedContext) (start usage now : UInt64) :
    (sc.chargeBudget start usage now).consumed = timeAdd sc.consumed (timeSub now start) := by
  unfold SchedContext.chargeBudget SchedContext.addConsumed
  dsimp only
  rw [SchedContext.releaseReadyHead_consumed, SchedContext.chargeRefills_consumed,
    SchedContext.refillUnblockCheck_consumed]

/-- The timer tick's charge (the unit run from `now - 1`, charged by `now`) adds
that unit. -/
theorem SchedContext.chargeBudget_tick_consumed (sc : SchedContext) (now : UInt64) (h : 1 ≤ now) :
    (sc.chargeBudget (timeSub now 1) 1 now).consumed = timeAdd sc.consumed 1 := by
  rw [SchedContext.chargeBudget_consumed]
  have : timeSub now (timeSub now 1) = 1 := by (simp only [timeNat, UInt64.reduceToNat] at *; omega)
  rw [this]

/-- The yield's charge (the whole head, from `now`) adds nothing: seL4-MCS's
`handleYield` keeps the consumed count at the time actually run, and this kernel
has charged every unit run by `now` at the tick that ended it. -/
theorem SchedContext.chargeBudget_forfeit_consumed (sc : SchedContext) (usage now : UInt64) :
    (sc.chargeBudget now usage now).consumed = sc.consumed := by
  rw [SchedContext.chargeBudget_consumed, ← UInt64.toNat_inj, timeAdd_toNat, timeSub_toNat]
  have := sc.consumed.toNat_lt
  omega

theorem SchedContext.refillNew_refillsErased (sc : SchedContext) (budget now : UInt64) :
    (sc.refillNew budget now).refillsErased = sc.refillsErased := rfl

theorem SchedContext.refillUpdateFrom_refillsErased (sc : SchedContext) (ha ht nb np now : UInt64) :
    (sc.refillUpdateFrom ha ht nb np now).refillsErased = sc.refillsErased := by
  unfold SchedContext.refillUpdateFrom
  split
  · dsimp only
    split
    · rw [SchedContext.refillsErased_of_pendingErased (SchedContext.refillPush_pendingErased _ _ _)]
      rfl
    · rfl
  · dsimp only
    split
    · rw [SchedContext.refillsErased_of_pendingErased (SchedContext.refillPush_pendingErased _ _ _),
        SchedContext.refillsErased_of_pendingErased (SchedContext.refillPush_pendingErased _ _ _)]
      rfl
    · rw [SchedContext.refillsErased_of_pendingErased (SchedContext.refillPush_pendingErased _ _ _)]
      rfl

/-- **Configure's refills write the refills alone.** -/
theorem SchedContext.refillUpdate_refillsErased (sc : SchedContext) (nb np now : UInt64) :
    (sc.refillUpdate nb np now).refillsErased = sc.refillsErased := by
  unfold SchedContext.refillUpdate
  split
  · exact sc.refillUpdateFrom_refillsErased _ _ _ _ _
  · split
    · exact sc.refillUpdateFrom_refillsErased _ _ _ _ _
    · exact sc.refillNew_refillsErased _ _

-- ============================================================================
-- Conservation: the head plus the pending refills is the budget
-- ============================================================================

/-- WS-ZA ZA6.4: the context's refills in total: the head's amount and every
pending refill's.  Configure sets it to the budget and every other operation
keeps it (`Invariant/Defs.lean`, `refillsConserved`). -/
@[inline] def SchedContext.refillTotal (sc : SchedContext) : Nat :=
  sc.budgetRemaining.val + sumReplenishments sc.replenishments

/-- The pending refills' edits leave the head. -/
theorem SchedContext.budgetRemaining_of_pendingErased {sc sc' : SchedContext}
    (h : sc'.pendingErased = sc.pendingErased) : sc'.budgetRemaining = sc.budgetRemaining :=
  (SchedContext.fields_of_pendingErased h).2.2.2.2.2.2.1

theorem SchedContext.scheduleUsed_refillTotal (sc : SchedContext) (a t : UInt64)
    (hT : sc.refillTotal + a.toNat < 2 ^ 64) :
    (sc.scheduleUsed a t).refillTotal = sc.refillTotal + a.toNat := by
  unfold SchedContext.refillTotal at hT ⊢
  rw [SchedContext.budgetRemaining_of_pendingErased (sc.scheduleUsed_pendingErased a t),
    sc.scheduleUsed_replenishments, sumReplenishments_scheduleUsedList _ _ _ (by
      simp only [Budget.val_mk]; omega)]
  simp only [Budget.val_mk]; omega

theorem SchedContext.refillBudgetCheck_refillTotal (sc : SchedContext) (usage : UInt64)
    (hT : sc.refillTotal < 2 ^ 64) :
    (sc.refillBudgetCheck usage).refillTotal = sc.refillTotal := by
  unfold SchedContext.refillBudgetCheck
  dsimp only
  split
  · rfl
  · rename_i h0
    unfold SchedContext.refillTotal Budget.val at hT
    split
    · have hE : ({ sc with budgetRemaining := ⟨0⟩, isActive := false } :
          SchedContext).refillTotal + sc.budgetRemaining.word.toNat = sc.refillTotal := by
        unfold SchedContext.refillTotal Budget.val
        simp only [SchedContext.replenishments_mk_self, UInt64.reduceToNat]; omega
      rw [SchedContext.scheduleUsed_refillTotal _ _ _ (hE ▸ hT), hE]
    · rename_i hu
      have hs := timeSub_toNat sc.budgetRemaining.word usage
      rw [UInt64.le_iff_toNat_le] at hu
      have hE : ({ sc with
          budgetRemaining := ⟨timeSub sc.budgetRemaining.word usage⟩
          periodStart := timeAdd sc.periodStart usage
          isActive := true } : SchedContext).refillTotal + usage.toNat = sc.refillTotal := by
        unfold SchedContext.refillTotal Budget.val
        simp only [SchedContext.replenishments_mk_self, hs]; omega
      rw [SchedContext.scheduleUsed_refillTotal _ _ _ (hE ▸ hT), hE]

theorem SchedContext.releaseOne_refillTotal (sc : SchedContext) (now : UInt64) :
    (sc.releaseOne now).refillTotal = sc.refillTotal := by
  unfold SchedContext.releaseOne
  split
  · rename_i h
    obtain ⟨hB, hP, -⟩ := h
    unfold SchedContext.refillTotal
    show sc.refillHeadAmount.toNat + sumReplenishments sc.refillPop.replenishments = _
    rw [sc.refillPop_replenishments, sc.replenishments_of_present hP, Budget.val, hB]
    simp [sumReplenishments]
  · rfl

theorem SchedContext.releaseReadyHead_refillTotal (sc : SchedContext) (now : UInt64) :
    (sc.releaseReadyHead now).refillTotal = sc.refillTotal :=
  SchedContext.releaseReadyHeadN_induction (fun s => s.refillTotal = sc.refillTotal) now
    (fun s h => (s.releaseOne_refillTotal now).trans h) _ sc rfl

theorem SchedContext.mergeOverlapping_refillTotal :
    ∀ (n : Nat) (sc : SchedContext), sc.refillTotal < 2 ^ 64 →
      (SchedContext.mergeOverlapping n sc).refillTotal = sc.refillTotal
  | 0, _, _ => rfl
  | n + 1, sc, hT => by
    unfold SchedContext.mergeOverlapping
    split
    · rename_i h
      have hE : ({ sc.refillPop with
          budgetRemaining := ⟨timeAdd sc.budgetRemaining.word sc.refillHeadAmount⟩ } :
          SchedContext).refillTotal = sc.refillTotal := by
        unfold SchedContext.refillTotal at hT ⊢
        show (timeAdd sc.budgetRemaining.word sc.refillHeadAmount).toNat +
          sumReplenishments sc.refillPop.replenishments = _
        rw [sc.replenishments_of_present h.1] at hT ⊢
        simp only [sumReplenishments, Budget.val] at hT ⊢
        rw [sc.refillPop_replenishments, sc.replenishments_of_present h.1, List.tail_cons,
          timeAdd_toNat_of_lt (by omega)]
        omega
      exact (SchedContext.mergeOverlapping_refillTotal n _ (hE ▸ hT)).trans hE
    · rfl

theorem SchedContext.refillUnblockCheck_refillTotal (sc : SchedContext) (t : UInt64)
    (hT : sc.refillTotal < 2 ^ 64) :
    (sc.refillUnblockCheck t).refillTotal = sc.refillTotal := by
  unfold SchedContext.refillUnblockCheck
  split
  · exact SchedContext.mergeOverlapping_refillTotal _ _ hT
  · rfl

/-- WS-ZA ZA6.5: the consumed time holds no budget. -/
@[simp] theorem SchedContext.addConsumed_refillTotal (sc : SchedContext) (t : UInt64) :
    (sc.addConsumed t).refillTotal = sc.refillTotal := rfl

/-- **The charge keeps the total**, a word: what it takes off the head it
schedules as a refill, and the merges and the release move amounts between
refills. -/
theorem SchedContext.roundRobinCharge_refillTotal (sc : SchedContext) (usage : UInt64)
    (hT : sc.refillTotal < 2 ^ 64) :
    (sc.roundRobinCharge usage).refillTotal = sc.refillTotal := by
  have hb := sc.budgetRemaining.word.toNat_lt
  unfold SchedContext.roundRobinCharge
  split
  · unfold SchedContext.refillTotal at hT ⊢
    show (timeAdd sc.budgetRemaining.word
        (if sc.refillHeadPresent then sc.refillHeadAmount else 0)).toNat +
      sumReplenishments sc.refillPop.replenishments = _
    rw [sc.refillPop_replenishments]
    by_cases hP : sc.refillHeadPresent = true
    · rw [sc.replenishments_of_present hP] at hT ⊢
      simp only [ite_eq_left hP, sumReplenishments, Budget.val, List.tail_cons] at hT ⊢
      rw [timeAdd_toNat_of_lt (by omega)]
      omega
    · have hE : sc.replenishments = [] := by simp [SchedContext.replenishments, hP]
      rw [hE]
      simp only [hP, Bool.false_eq_true, ite_false, List.tail_nil, sumReplenishments, Budget.val,
        timeAdd_toNat, UInt64.reduceToNat]
      omega
  · rename_i hle
    rw [UInt64.not_le] at hle
    have hlt : usage.toNat < sc.budgetRemaining.word.toNat := UInt64.lt_iff_toNat_lt.mp hle
    split
    · rfl
    · split
      · rename_i hP
        unfold SchedContext.refillTotal at hT ⊢
        have hR : ({ sc with
            budgetRemaining := ⟨timeSub sc.budgetRemaining.word usage⟩
            refillHeadAmount := timeAdd sc.refillHeadAmount usage
            isActive := true } : SchedContext).replenishments =
            { amount := ⟨timeAdd sc.refillHeadAmount usage⟩, eligibleAt := sc.refillHeadEligibleAt } ::
              sc.refillTail := by
          simp only [SchedContext.replenishments, hP, ite_true]; rfl
        rw [hR, sc.replenishments_of_present hP]
        rw [sc.replenishments_of_present hP] at hT
        simp only [sumReplenishments, Budget.val, timeSub_toNat] at hT ⊢
        rw [timeAdd_toNat_of_lt (by omega)]
        omega
      · rename_i hP
        unfold SchedContext.refillTotal at hT ⊢
        have hR : ({ sc with
            budgetRemaining := ⟨timeSub sc.budgetRemaining.word usage⟩
            refillHeadPresent := true
            refillHeadAmount := usage
            refillHeadEligibleAt := sc.periodStart
            refillTailCount := 0
            isActive := true } : SchedContext).replenishments =
            [{ amount := ⟨usage⟩, eligibleAt := sc.periodStart }] := by
          simp [SchedContext.replenishments, SchedContext.refillTail]
        have hE : sc.replenishments = [] := by simp [SchedContext.replenishments, hP]
        rw [hR, hE]
        simp only [sumReplenishments, Budget.val, timeSub_toNat]
        omega

theorem SchedContext.chargeRefills_refillTotal (sc : SchedContext) (usage : UInt64)
    (hT : sc.refillTotal < 2 ^ 64) :
    (sc.chargeRefills usage).refillTotal = sc.refillTotal := by
  unfold SchedContext.chargeRefills
  split
  · exact sc.roundRobinCharge_refillTotal usage hT
  · exact sc.refillBudgetCheck_refillTotal usage hT

theorem SchedContext.chargeBudget_refillTotal (sc : SchedContext) (start usage now : UInt64)
    (hT : sc.refillTotal < 2 ^ 64) :
    (sc.chargeBudget start usage now).refillTotal = sc.refillTotal := by
  unfold SchedContext.chargeBudget
  rw [SchedContext.addConsumed_refillTotal, SchedContext.releaseReadyHead_refillTotal,
    SchedContext.chargeRefills_refillTotal _ _
      (by rw [SchedContext.refillUnblockCheck_refillTotal _ _ hT]; exact hT),
    SchedContext.refillUnblockCheck_refillTotal _ _ hT]

theorem SchedContext.refillNew_refillTotal (sc : SchedContext) (budget now : UInt64) :
    (sc.refillNew budget now).refillTotal = budget.toNat := by
  simp [SchedContext.refillNew, SchedContext.refillTotal, SchedContext.refillClear,
    SchedContext.replenishments, sumReplenishments]

@[simp] theorem SchedContext.refillClear_refillHeadPresent (sc : SchedContext) :
    sc.refillClear.refillHeadPresent = false := rfl

/-- A push onto no pending refill is the one pending refill. -/
theorem SchedContext.refillPush_replenishments_of_empty (s : SchedContext) (a t : UInt64)
    (h : s.refillHeadPresent = false) :
    (s.refillPush a t).replenishments = [{ amount := ⟨a⟩, eligibleAt := t }] := by
  have hc : s.replenishments = [] := by simp [SchedContext.replenishments, h]
  rw [SchedContext.refillPush_replenishments _ _ _ (by simp [hc, maxReplenishments]), hc]; rfl

/-- Two pushes onto no pending refill are the two. -/
theorem SchedContext.refillPush_refillPush_replenishments_of_empty (s : SchedContext)
    (a t a' t' : UInt64) (h : s.refillHeadPresent = false) :
    ((s.refillPush a t).refillPush a' t').replenishments =
      [{ amount := ⟨a⟩, eligibleAt := t }, { amount := ⟨a'⟩, eligibleAt := t' }] := by
  have h1 := s.refillPush_replenishments_of_empty a t h
  rw [SchedContext.refillPush_replenishments _ _ _ (by simp [h1, maxReplenishments]), h1]; rfl

theorem SchedContext.refillPush_budgetRemaining (s : SchedContext) (a t : UInt64) :
    (s.refillPush a t).budgetRemaining = s.budgetRemaining :=
  SchedContext.budgetRemaining_of_pendingErased (s.refillPush_pendingErased a t)

theorem SchedContext.refillUpdateFrom_refillTotal (sc : SchedContext) (ha ht nb np now : UInt64) :
    (sc.refillUpdateFrom ha ht nb np now).refillTotal = nb.toNat := by
  have hSub : ha < nb → (timeMin ha nb).toNat + (timeSub nb ha).toNat = nb.toNat := by
    intro h; (simp only [timeNat] at *; omega)
  have hMin : ¬ ha < nb → (timeMin ha nb).toNat = nb.toNat := by
    intro h; (simp only [timeNat] at *; omega)
  unfold SchedContext.refillUpdateFrom SchedContext.refillTotal
  split
  · dsimp only
    split <;> rename_i h
    · simp only [SchedContext.refillPush_budgetRemaining]
      rw [SchedContext.refillPush_replenishments_of_empty _ _ _ rfl]
      simp [sumReplenishments, hSub h]
    · simp [SchedContext.replenishments, sumReplenishments, hMin h]
  · dsimp only
    split <;> rename_i h
    · simp only [SchedContext.refillPush_budgetRemaining]
      rw [SchedContext.refillPush_refillPush_replenishments_of_empty _ _ _ _ _ rfl]
      simp [sumReplenishments, hSub h]
    · simp only [SchedContext.refillPush_budgetRemaining]
      rw [SchedContext.refillPush_replenishments_of_empty _ _ _ rfl]
      simp [sumReplenishments, hMin h]

theorem SchedContext.refillUpdate_refillTotal (sc : SchedContext) (nb np now : UInt64) :
    (sc.refillUpdate nb np now).refillTotal = nb.toNat := by
  unfold SchedContext.refillUpdate
  split
  · exact SchedContext.refillUpdateFrom_refillTotal ..
  · split
    · exact SchedContext.refillUpdateFrom_refillTotal ..
    · exact SchedContext.refillNew_refillTotal ..

-- ============================================================================
-- The refills stay positive and within capacity
-- ============================================================================

/-- WS-ZA ZA6.4: every pending refill holds a positive amount. -/
def SchedContext.refillsPositive (sc : SchedContext) : Prop :=
  ∀ r ∈ sc.replenishments, 0 < r.amount.val

/-- WS-ZA ZA6.4: the refills, the head among them, fit the context's limit
(seL4's `refill_size ≤ scRefillMax`), and so its storage
(`SchedContext.refillLimit_le`). -/
def SchedContext.refillsFit (sc : SchedContext) : Prop :=
  sc.refillSize.toNat ≤ sc.refillLimit.toNat

theorem SchedContext.refillsPositive_of_replenishments {sc sc' : SchedContext}
    (h : sc'.replenishments = sc.replenishments) (hp : sc.refillsPositive) : sc'.refillsPositive :=
  fun r hr => hp r (h ▸ hr)

theorem SchedContext.refillsPositive_tail {sc sc' : SchedContext}
    (h : sc'.replenishments = sc.replenishments.tail) (hp : sc.refillsPositive) :
    sc'.refillsPositive :=
  fun r hr => hp r (List.mem_of_mem_tail (h ▸ hr))

theorem SchedContext.scheduleUsed_refillsPositive (sc : SchedContext) (a t : UInt64)
    (hp : sc.refillsPositive) (ha : 0 < a.toNat) : (sc.scheduleUsed a t).refillsPositive := by
  intro r hr
  rw [sc.scheduleUsed_replenishments] at hr
  exact scheduleUsedList_pos _ { amount := ⟨a⟩, eligibleAt := t } _ hp ha r hr

theorem SchedContext.scheduleUsed_refillSize_le (sc : SchedContext) (a t : UInt64)
    (h : sc.refillSize.toNat ≤ sc.refillLimit.toNat) :
    (sc.scheduleUsed a t).refillSize.toNat ≤ (sc.scheduleUsed a t).refillLimit.toNat := by
  have hB' := SchedContext.budgetRemaining_of_pendingErased (sc.scheduleUsed_pendingErased a t)
  have hL := SchedContext.refillLimit_of_pendingErased (sc.scheduleUsed_pendingErased a t)
  have hMin := sc.minRefills_le_refillLimit
  unfold configureMinRefills at hMin
  rw [hL, SchedContext.refillSize_eq, hB', sc.scheduleUsed_replenishments]
  rw [SchedContext.refillSize_eq] at h
  rcases scheduleUsedList_length sc.refillFull { amount := ⟨a⟩, eligibleAt := t } sc.replenishments
    with h1 | ⟨hF, h1⟩ | ⟨h0, h1⟩
  · omega
  · simp only [SchedContext.refillFull, decide_eq_false_iff_not, UInt64.le_iff_toNat_le,
      SchedContext.refillSize_eq] at hF
    omega
  · rw [h1]; simp; split <;> omega

theorem SchedContext.refillBudgetCheck_refillsPositive (sc : SchedContext) (usage : UInt64)
    (hp : sc.refillsPositive) : (sc.refillBudgetCheck usage).refillsPositive := by
  unfold SchedContext.refillBudgetCheck
  dsimp only
  split
  · exact hp
  · rename_i h0
    split
    · exact SchedContext.scheduleUsed_refillsPositive _ _ _ hp (by (simp only [timeNat, UInt64.reduceToNat] at *; omega))
    · exact SchedContext.scheduleUsed_refillsPositive _ _ _ hp (by (simp only [timeNat, UInt64.reduceToNat] at *; omega))

theorem SchedContext.refillBudgetCheck_refillsFit (sc : SchedContext) (usage : UInt64)
    (hf : sc.refillsFit) : (sc.refillBudgetCheck usage).refillsFit := by
  unfold SchedContext.refillBudgetCheck SchedContext.refillsFit at *
  dsimp only
  split
  · exact hf
  · rename_i h0
    split
    · apply SchedContext.scheduleUsed_refillSize_le
      · rw [SchedContext.refillSize_eq] at hf ⊢
        simp only [SchedContext.replenishments_mk_self, SchedContext.refillLimit_def] at *; split at hf <;> simp <;> omega
    · apply SchedContext.scheduleUsed_refillSize_le
      · rw [SchedContext.refillSize_eq] at hf ⊢
        simp only [SchedContext.replenishments_mk_self] at *
        have hb : 0 < sc.budgetRemaining.val := by (simp only [timeNat, UInt64.reduceToNat] at *; omega)
        have hs : 0 < (timeSub sc.budgetRemaining.word usage).toNat := by (simp only [timeNat, UInt64.reduceToNat] at *; omega)
        rw [ite_eq_left hb] at hf; rw [Budget.val_mk, ite_eq_left hs]
        exact hf

theorem SchedContext.releaseOne_refillsPositive (sc : SchedContext) (now : UInt64)
    (hp : sc.refillsPositive) : (sc.releaseOne now).refillsPositive := by
  unfold SchedContext.releaseOne
  split
  · exact SchedContext.refillsPositive_tail (sc.refillPop_replenishments) hp
  · exact hp

theorem SchedContext.releaseReadyHead_refillsPositive (sc : SchedContext) (now : UInt64)
    (hp : sc.refillsPositive) : (sc.releaseReadyHead now).refillsPositive :=
  SchedContext.releaseReadyHeadN_induction (fun s => s.refillsPositive) now
    (fun s h => s.releaseOne_refillsPositive now h) _ sc hp

theorem SchedContext.releaseOne_refillsFit (sc : SchedContext) (now : UInt64)
    (hf : sc.refillsFit) : (sc.releaseOne now).refillsFit := by
  unfold SchedContext.releaseOne SchedContext.refillsFit at *
  split
  · rename_i h
    obtain ⟨hB, hP, -⟩ := h
    rw [SchedContext.refillSize_eq] at hf ⊢
    show _ + sc.refillPop.replenishments.length ≤ _
    rw [sc.refillPop_replenishments, sc.replenishments_of_present hP] at *
    rw [Budget.val, hB] at hf; simp at hf ⊢
    rcases Nat.eq_zero_or_pos sc.refillHeadAmount.toNat with h0 | h0 <;> simp [h0] <;> omega
  · exact hf

theorem SchedContext.releaseReadyHead_refillsFit (sc : SchedContext) (now : UInt64)
    (hf : sc.refillsFit) : (sc.releaseReadyHead now).refillsFit :=
  SchedContext.releaseReadyHeadN_induction (fun s => s.refillsFit) now
    (fun s h => s.releaseOne_refillsFit now h) _ sc hf

/-- After the release, a used-up head means the first pending refill is not yet
released: the release queue keys the context after `now`. -/
theorem SchedContext.releaseDue_iff (sc : SchedContext) (now : UInt64) :
    sc.releaseDue now = true ↔
      (sc.budgetRemaining.val = 0 ∧ sc.refillHeadPresent = true ∧ sc.refillHeadEligibleAt ≤ now) := by
  have : sc.budgetRemaining.word = 0 ↔ sc.budgetRemaining.val = 0 := UInt64.toNat_inj.symm
  simp [SchedContext.releaseDue, and_assoc, this]

/-- The release's own test, on the word. -/
theorem SchedContext.releaseDue_iff_word (sc : SchedContext) (now : UInt64) :
    sc.releaseDue now = true ↔
      (sc.budgetRemaining.word = 0 ∧ sc.refillHeadPresent = true ∧
        sc.refillHeadEligibleAt ≤ now) := by
  simp [SchedContext.releaseDue, and_assoc]

theorem SchedContext.releaseOne_replenishments_of_due (sc : SchedContext) (now : UInt64)
    (h : sc.releaseDue now = true) : (sc.releaseOne now).replenishments = sc.replenishments.tail := by
  unfold SchedContext.releaseOne
  rw [ite_eq_left ((sc.releaseDue_iff_word now).mp h)]
  exact sc.refillPop_replenishments

/-- **After the releases, a used-up head means the first pending refill is not
yet released**: the release queue keys the context after `now`. -/
theorem SchedContext.releaseReadyHeadN_pending_after (now : UInt64) :
    ∀ (n : Nat) (s : SchedContext), s.replenishments.length ≤ n →
      (SchedContext.releaseReadyHeadN n s now).budgetRemaining.val = 0 →
      (SchedContext.releaseReadyHeadN n s now).refillHeadPresent = true →
      now < (SchedContext.releaseReadyHeadN n s now).refillHeadEligibleAt
  | 0, s, hl, _, hP => by
    rw [SchedContext.replenishments_length] at hl
    simp only [SchedContext.releaseReadyHeadN] at hP ⊢
    rw [ite_eq_left hP] at hl; omega
  | n + 1, s, hl, hB, hP => by
    unfold SchedContext.releaseReadyHeadN at *
    split at hB
    · rename_i hd
      rw [ite_eq_left hd] at hP ⊢
      refine SchedContext.releaseReadyHeadN_pending_after now n _ ?_ hB hP
      rw [s.releaseOne_replenishments_of_due now hd, List.length_tail]; omega
    · rename_i hd
      rw [ite_eq_right hd] at hP ⊢
      exact UInt64.not_le.mp fun hle => hd ((s.releaseDue_iff now).mpr ⟨hB, hP, hle⟩)

theorem SchedContext.releaseReadyHead_pending_after (sc : SchedContext) (now : UInt64)
    (hB : (sc.releaseReadyHead now).budgetRemaining.val = 0)
    (hP : (sc.releaseReadyHead now).refillHeadPresent = true) :
    now < (sc.releaseReadyHead now).refillHeadEligibleAt :=
  SchedContext.releaseReadyHeadN_pending_after now _ sc sc.replenishments_length_le hB hP

theorem SchedContext.mergeOverlapping_refillsPositive :
    ∀ (n : Nat) (sc : SchedContext), sc.refillsPositive →
      (SchedContext.mergeOverlapping n sc).refillsPositive
  | 0, _, hp => hp
  | n + 1, sc, hp => by
    unfold SchedContext.mergeOverlapping
    split
    · exact SchedContext.mergeOverlapping_refillsPositive n _
        (SchedContext.refillsPositive_tail (sc.refillPop_replenishments) hp)
    · exact hp

theorem SchedContext.mergeOverlapping_refillsFit :
    ∀ (n : Nat) (sc : SchedContext), 0 < sc.budgetRemaining.val → sc.refillsFit →
      (SchedContext.mergeOverlapping n sc).refillsFit ∧
        0 < (SchedContext.mergeOverlapping n sc).budgetRemaining.val
  | 0, _, hB, hf => ⟨hf, hB⟩
  | n + 1, sc, hB, hf => by
    unfold SchedContext.mergeOverlapping
    split
    · rename_i h
      have hs : 0 < (timeAdd sc.budgetRemaining.word sc.refillHeadAmount).toNat := by (simp only [timeNat] at *; omega)
      refine SchedContext.mergeOverlapping_refillsFit n _ hs ?_
      unfold SchedContext.refillsFit at hf ⊢
      rw [SchedContext.refillSize_eq] at hf ⊢
      show _ + sc.refillPop.replenishments.length ≤ _
      rw [sc.refillPop_replenishments, sc.replenishments_of_present h.1] at *
      simp [hB, hs] at hf ⊢; omega
    · exact ⟨hf, hB⟩

theorem SchedContext.refillUnblockCheck_refillsPositive (sc : SchedContext) (t : UInt64)
    (hp : sc.refillsPositive) : (sc.refillUnblockCheck t).refillsPositive := by
  unfold SchedContext.refillUnblockCheck
  split
  · exact SchedContext.mergeOverlapping_refillsPositive _ _ hp
  · exact hp

theorem SchedContext.refillUnblockCheck_refillsFit (sc : SchedContext) (t : UInt64)
    (hf : sc.refillsFit) : (sc.refillUnblockCheck t).refillsFit := by
  unfold SchedContext.refillUnblockCheck
  split
  · rename_i h
    exact (SchedContext.mergeOverlapping_refillsFit _ { sc with periodStart := t }
      (UInt64.lt_iff_toNat_lt.mp h.1) hf).1
  · exact hf

theorem SchedContext.roundRobinCharge_refillsPositive (sc : SchedContext) (usage : UInt64)
    (hp : sc.refillsPositive) : (sc.roundRobinCharge usage).refillsPositive := by
  unfold SchedContext.roundRobinCharge
  split
  · exact SchedContext.refillsPositive_tail (sc.refillPop_replenishments) hp
  · split
    · exact hp
    · rename_i hu
      split
      · rename_i hP
        intro r hr
        have hR : ({ sc with
            budgetRemaining := ⟨timeSub sc.budgetRemaining.word usage⟩
            refillHeadAmount := timeAdd sc.refillHeadAmount usage
            isActive := true } : SchedContext).replenishments =
            { amount := ⟨timeAdd sc.refillHeadAmount usage⟩, eligibleAt := sc.refillHeadEligibleAt } ::
              sc.refillTail := by
          simp only [SchedContext.replenishments, hP, ite_true]; rfl
        rw [hR] at hr
        rcases List.mem_cons.mp hr with rfl | hr
        · have : 0 < usage.toNat := by
            rcases Nat.eq_zero_or_pos usage.toNat with h | h
            · exact absurd (UInt64.toNat_inj.mp (h.trans rfl)) hu
            · exact h
          show 0 < (timeAdd sc.refillHeadAmount usage).toNat
          rw [timeAdd_toNat]; omega
        · exact hp r (by rw [sc.replenishments_of_present hP]; exact List.mem_cons_of_mem _ hr)
      · intro r hr
        have hR : ({ sc with
            budgetRemaining := ⟨timeSub sc.budgetRemaining.word usage⟩
            refillHeadPresent := true
            refillHeadAmount := usage
            refillHeadEligibleAt := sc.periodStart
            refillTailCount := 0
            isActive := true } : SchedContext).replenishments =
            [{ amount := ⟨usage⟩, eligibleAt := sc.periodStart }] := by
          simp [SchedContext.replenishments, SchedContext.refillTail]
        rw [hR, List.mem_singleton] at hr
        subst hr
        show 0 < usage.toNat
        rcases Nat.eq_zero_or_pos usage.toNat with h | h
        · exact absurd (UInt64.toNat_inj.mp (h.trans rfl)) hu
        · exact h

theorem SchedContext.roundRobinCharge_refillsFit (sc : SchedContext) (usage : UInt64)
    (hf : sc.refillsFit) : (sc.roundRobinCharge usage).refillsFit := by
  unfold SchedContext.refillsFit at *
  have hL : configureMinRefills ≤ sc.refillLimit.toNat := by
    rw [SchedContext.refillLimit_toNat]; unfold maxReplenishments configureMinRefills; omega
  unfold SchedContext.roundRobinCharge
  split
  · rw [SchedContext.refillSize_eq] at hf ⊢
    show _ + sc.refillPop.replenishments.length ≤ _
    rw [sc.refillPop_replenishments]
    have hlim : ({ sc.refillPop with
        budgetRemaining := ⟨timeAdd sc.budgetRemaining.word
          (if sc.refillHeadPresent then sc.refillHeadAmount else 0)⟩,
        isActive := decide (0 < timeAdd sc.budgetRemaining.word
          (if sc.refillHeadPresent then sc.refillHeadAmount else 0)) } :
        SchedContext).refillLimit = sc.refillLimit :=
      SchedContext.refillLimit_of_pendingErased (sc' := sc.refillPop) sc.refillPop_pendingErased
    rw [hlim]
    have hite : ∀ (q : Prop) [Decidable q], (if q then (1 : Nat) else 0) ≤ 1 :=
      fun q _ => by split <;> omega
    apply Nat.le_trans (Nat.add_le_add_right (hite _) _)
    by_cases hP : sc.refillHeadPresent = true
    · rw [sc.replenishments_of_present hP] at hf ⊢
      simp only [List.length_cons, List.tail_cons] at hf ⊢
      split at hf <;> omega
    · have hE : sc.replenishments = [] := by simp [SchedContext.replenishments, hP]
      rw [hE]
      unfold configureMinRefills at hL
      simp only [List.tail_nil, List.length_nil, Nat.add_zero]
      omega
  · rename_i hle
    have hlt : usage.toNat < sc.budgetRemaining.word.toNat :=
      UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hle)
    have h1 : 0 < (⟨timeSub sc.budgetRemaining.word usage⟩ : Budget).val := by
      show 0 < (timeSub _ _).toNat
      rw [timeSub_toNat]; omega
    have h2 : 0 < sc.budgetRemaining.val := by
      show 0 < sc.budgetRemaining.word.toNat; omega
    split
    · exact hf
    · split
      · rename_i hP
        rw [SchedContext.refillSize_eq] at hf ⊢
        have hR : ({ sc with
            budgetRemaining := ⟨timeSub sc.budgetRemaining.word usage⟩
            refillHeadAmount := timeAdd sc.refillHeadAmount usage
            isActive := true } : SchedContext).replenishments.length =
            sc.replenishments.length := by
          simp only [SchedContext.replenishments, hP, ite_true, List.length_cons]; rfl
        rw [hR]
        show (if 0 < (⟨timeSub sc.budgetRemaining.word usage⟩ : Budget).val then 1 else 0) + _ ≤
          sc.refillLimit.toNat
        rw [ite_eq_left h1]; rw [ite_eq_left h2] at hf; exact hf
      · rw [SchedContext.refillSize_eq]
        have hR : ({ sc with
            budgetRemaining := ⟨timeSub sc.budgetRemaining.word usage⟩
            refillHeadPresent := true
            refillHeadAmount := usage
            refillHeadEligibleAt := sc.periodStart
            refillTailCount := 0
            isActive := true } : SchedContext).replenishments.length = 1 := by
          simp [SchedContext.replenishments, SchedContext.refillTail]
        rw [hR]
        show (if 0 < (⟨timeSub sc.budgetRemaining.word usage⟩ : Budget).val then 1 else 0) + 1 ≤
          sc.refillLimit.toNat
        rw [ite_eq_left h1]
        unfold configureMinRefills at hL
        omega

theorem SchedContext.chargeRefills_refillsPositive (sc : SchedContext) (usage : UInt64)
    (hp : sc.refillsPositive) : (sc.chargeRefills usage).refillsPositive := by
  unfold SchedContext.chargeRefills
  split
  · exact sc.roundRobinCharge_refillsPositive usage hp
  · exact sc.refillBudgetCheck_refillsPositive usage hp

theorem SchedContext.chargeRefills_refillsFit (sc : SchedContext) (usage : UInt64)
    (hf : sc.refillsFit) : (sc.chargeRefills usage).refillsFit := by
  unfold SchedContext.chargeRefills
  split
  · exact sc.roundRobinCharge_refillsFit usage hf
  · exact sc.refillBudgetCheck_refillsFit usage hf

theorem SchedContext.chargeBudget_refillsPositive (sc : SchedContext) (start usage now : UInt64)
    (hp : sc.refillsPositive) : (sc.chargeBudget start usage now).refillsPositive :=
  SchedContext.releaseReadyHead_refillsPositive _ _
    (SchedContext.chargeRefills_refillsPositive _ _
      (SchedContext.refillUnblockCheck_refillsPositive _ _ hp))

/-- The consumed time takes no refill slot. -/
theorem SchedContext.addConsumed_refillsFit_iff (sc : SchedContext) (t : UInt64) :
    (sc.addConsumed t).refillsFit ↔ sc.refillsFit := Iff.rfl

theorem SchedContext.chargeBudget_refillsFit (sc : SchedContext) (start usage now : UInt64)
    (hf : sc.refillsFit) : (sc.chargeBudget start usage now).refillsFit := by
  unfold SchedContext.chargeBudget
  exact (SchedContext.addConsumed_refillsFit_iff _ _).mpr
    (SchedContext.releaseReadyHead_refillsFit _ _
      (SchedContext.chargeRefills_refillsFit _ _
        (SchedContext.refillUnblockCheck_refillsFit _ _ hf)))

-- ============================================================================
-- The sliding window: a context runs at most its budget in any period
-- ============================================================================

/-! A refill of `a` released at `t` is `a` units of time the context may run,
the `k`-th of them from `t + k` on.  `refillTokens x r` counts the units of `r`
released before `x`; `SchedContext.tokensBefore sc x` counts the head's (from
`periodStart`) and every pending refill's.  Each charged unit takes the head's
first unit and schedules it again one period after that unit's release
(`refill_budget_check`); the merges and the head's move to the charge's start
only release units later.  So over a window `[w, w + period)` the units run plus
the units still released before the window's end never grow, and they start at
most at the budget (`refill_window_bound`). -/

/-- The units of refill `r` released before `x`. -/
@[inline] def refillTokens (x : Nat) (r : ReplenishmentEntry) : Nat :=
  min r.amount.val (x - r.eligibleAt.toNat)

/-- The units of the refills `P` released before `x`. -/
noncomputable def refillsTokens (x : Nat) : List ReplenishmentEntry → Nat
  | [] => 0
  | r :: rs => refillTokens x r + refillsTokens x rs

theorem refillsTokens_append (x : Nat) (l₁ l₂ : List ReplenishmentEntry) :
    refillsTokens x (l₁ ++ l₂) = refillsTokens x l₁ + refillsTokens x l₂ := by
  induction l₁ with
  | nil => simp [refillsTokens]
  | cons r rs ih => simp only [List.cons_append, refillsTokens, ih]; omega

/-- The context's units released before `x`: its head's, from `periodStart`,
and every pending refill's. -/
noncomputable def SchedContext.tokensBefore (sc : SchedContext) (x : Nat) : Nat :=
  min sc.budgetRemaining.val (x - sc.periodStart.toNat) + refillsTokens x sc.replenishments

/-- Every unit is a unit of the total. -/
theorem refillsTokens_le_sum (x : Nat) :
    ∀ P : List ReplenishmentEntry, refillsTokens x P ≤ sumReplenishments P
  | [] => Nat.le_refl _
  | r :: rs => by
    have := refillsTokens_le_sum x rs
    simp only [refillsTokens, sumReplenishments, refillTokens]; omega

theorem SchedContext.tokensBefore_le_refillTotal (sc : SchedContext) (x : Nat) :
    sc.tokensBefore x ≤ sc.refillTotal := by
  have := refillsTokens_le_sum x sc.replenishments
  unfold SchedContext.tokensBefore SchedContext.refillTotal; omega

/-! A time held at the word's greatest value releases its units no earlier than
the time it stands for, as every window that ends within the clock's word sees
it: `x - min t (2 ^ 64 - 1) = x - t` for every `x < 2 ^ 64`. -/

/-- `schedule_used` releases no unit earlier than adding the used refill as it
is would. -/
theorem refillsTokens_scheduleUsedList (x : Nat) (full : Bool) (u : ReplenishmentEntry)
    (P : List ReplenishmentEntry) :
    refillsTokens x (scheduleUsedList full u P) ≤ refillsTokens x P + refillTokens x u := by
  unfold scheduleUsedList
  cases hl : P.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hl; subst hl; simp [refillsTokens]
  | some l =>
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
    dsimp only
    split
    · rename_i h
      simp only [List.dropLast_concat, refillsTokens_append, refillsTokens, refillTokens]
      (simp only [timeNat] at *; omega)
    · rename_i h
      split
      · have := u.eligibleAt.toNat_lt
        simp only [List.dropLast_concat, refillsTokens_append, refillsTokens, refillTokens]
        (simp only [timeNat] at *; omega)
      · simp only [refillsTokens_append, refillsTokens]; omega

theorem SchedContext.scheduleUsed_tokensBefore (sc : SchedContext) (a t : UInt64) (x : Nat) :
    (sc.scheduleUsed a t).tokensBefore x ≤
      sc.tokensBefore x + min a.toNat (x - t.toNat) := by
  obtain ⟨-, -, -, -, -, -, hB, hT, -⟩ := SchedContext.fields_of_pendingErased
    (sc.scheduleUsed_pendingErased a t)
  unfold SchedContext.tokensBefore
  rw [hB, hT, sc.scheduleUsed_replenishments]
  have := refillsTokens_scheduleUsedList x sc.refillFull { amount := ⟨a⟩, eligibleAt := t }
    sc.replenishments
  simp only [refillTokens, Budget.val_mk] at this; omega

/-- The arithmetic of a partial charge: `u` units off a head of `b` released at
`p`, scheduled again at `q`, the sums held at `m`. -/
private theorem partialCharge_tokens {A R b u p q x m : Nat} (hx : x ≤ m) (hu : u < b)
    (h : A ≤ min (b - u) (x - min (p + u) m) + R + min u (x - min q m)) :
    A + min (min u b) (x - p) ≤ min b (x - p) + R + min (min u b) (x - q) := by
  omega

/-- **One charge of `u` against a head released at `periodStart`**: the units it
takes off the head before `x` are rescheduled one period later. -/
theorem SchedContext.refillBudgetCheck_tokensBefore (sc : SchedContext) (u : UInt64) (x : Nat)
    (hx : x < 2 ^ 64) :
    (sc.refillBudgetCheck u).tokensBefore x +
        min (min u.toNat sc.budgetRemaining.val) (x - sc.periodStart.toNat) ≤
      sc.tokensBefore x +
        min (min u.toNat sc.budgetRemaining.val)
          (x - (sc.periodStart.toNat + sc.period.val)) := by
  unfold SchedContext.refillBudgetCheck
  dsimp only
  split
  · rename_i h0
    rcases h0 with h0 | h0 <;> simp [h0, Budget.val]
  · rename_i h0
    split
    · rename_i hle
      have := SchedContext.scheduleUsed_tokensBefore
        ({ sc with budgetRemaining := ⟨0⟩, isActive := false } : SchedContext)
        sc.budgetRemaining.word (timeAdd sc.periodStart sc.period.word) x
      have hr : ({ sc with budgetRemaining := ⟨0⟩, isActive := false } : SchedContext).replenishments =
          sc.replenishments := rfl
      generalize SchedContext.scheduleUsed _ _ _ = S at this ⊢
      unfold SchedContext.tokensBefore at this ⊢
      rw [hr] at this
      clear hr
      dsimp only at this
      (simp only [timeNat, UInt64.reduceToNat] at *; omega)
    · rename_i hle
      have := SchedContext.scheduleUsed_tokensBefore
        ({ sc with
            budgetRemaining := ⟨timeSub sc.budgetRemaining.word u⟩
            periodStart := timeAdd sc.periodStart u
            isActive := true } : SchedContext)
        u (timeAdd sc.periodStart sc.period.word) x
      have hr : ({ sc with
            budgetRemaining := ⟨timeSub sc.budgetRemaining.word u⟩
            periodStart := timeAdd sc.periodStart u
            isActive := true } : SchedContext).replenishments = sc.replenishments := rfl
      generalize SchedContext.scheduleUsed _ _ _ = S at this ⊢
      unfold SchedContext.tokensBefore at this ⊢
      rw [hr] at this
      clear hr
      simp only [Budget.val_mk, timeAdd_toNat, timeSub_toNat] at this
      exact partialCharge_tokens (by omega) (by (simp only [timeNat, UInt64.reduceToNat] at *; omega)) this

/-- The release moves the first pending refill to the head: the same units. -/
theorem SchedContext.releaseOne_tokensBefore (sc : SchedContext) (now : UInt64) (x : Nat) :
    (sc.releaseOne now).tokensBefore x = sc.tokensBefore x := by
  unfold SchedContext.releaseOne
  split
  · rename_i h
    obtain ⟨hB, hP, -⟩ := h
    unfold SchedContext.tokensBefore
    show min sc.refillHeadAmount.toNat (x - sc.refillHeadEligibleAt.toNat) +
      refillsTokens x sc.refillPop.replenishments = _
    rw [sc.refillPop_replenishments, sc.replenishments_of_present hP, Budget.val, hB]
    simp [refillsTokens, refillTokens]
  · rfl

theorem SchedContext.releaseReadyHead_tokensBefore (sc : SchedContext) (now : UInt64) (x : Nat) :
    (sc.releaseReadyHead now).tokensBefore x = sc.tokensBefore x :=
  SchedContext.releaseReadyHeadN_induction (fun s => s.tokensBefore x = sc.tokensBefore x) now
    (fun s h => (s.releaseOne_tokensBefore now x).trans h) _ sc rfl

theorem SchedContext.mergeOverlapping_tokensBefore :
    ∀ (n : Nat) (sc : SchedContext) (x : Nat),
      (SchedContext.mergeOverlapping n sc).tokensBefore x ≤ sc.tokensBefore x
  | 0, _, _ => Nat.le_refl _
  | n + 1, sc, x => by
    unfold SchedContext.mergeOverlapping
    split
    · rename_i h
      refine Nat.le_trans (SchedContext.mergeOverlapping_tokensBefore n _ x) ?_
      unfold SchedContext.tokensBefore
      show min (timeAdd sc.budgetRemaining.word sc.refillHeadAmount).toNat
          (x - sc.refillPop.periodStart.toNat) +
        refillsTokens x sc.refillPop.replenishments ≤ _
      obtain ⟨-, -, -, -, -, -, -, hT, -⟩ := SchedContext.fields_of_pendingErased
        sc.refillPop_pendingErased
      rw [hT, sc.refillPop_replenishments, sc.replenishments_of_present h.1]
      have := h.2
      simp only [List.tail_cons, refillsTokens, refillTokens]
      (simp only [timeNat] at *; omega)
    · exact Nat.le_refl _

theorem SchedContext.refillUnblockCheck_tokensBefore (sc : SchedContext) (t : UInt64) (x : Nat) :
    (sc.refillUnblockCheck t).tokensBefore x ≤ sc.tokensBefore x := by
  unfold SchedContext.refillUnblockCheck
  split
  · rename_i h
    refine Nat.le_trans (SchedContext.mergeOverlapping_tokensBefore _ _ x) ?_
    unfold SchedContext.tokensBefore
    simp only [SchedContext.replenishments_mk_self]
    have := h.2.1; (simp only [timeNat, UInt64.reduceToNat] at *; omega)
  · exact Nat.le_refl _

/-- The merge keeps the head's release, the period and the budget, and only
adds to the head. -/
theorem SchedContext.mergeOverlapping_fields :
    ∀ (n : Nat) (sc : SchedContext),
      (SchedContext.mergeOverlapping n sc).periodStart = sc.periodStart ∧
        (SchedContext.mergeOverlapping n sc).period = sc.period ∧
        (SchedContext.mergeOverlapping n sc).budget = sc.budget ∧
        sc.budgetRemaining.val ≤ (SchedContext.mergeOverlapping n sc).budgetRemaining.val
  | 0, _ => ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  | n + 1, sc => by
    unfold SchedContext.mergeOverlapping
    split
    · obtain ⟨h1, h2, h3, h4⟩ := SchedContext.mergeOverlapping_fields n
        { sc.refillPop with
          budgetRemaining := ⟨timeAdd sc.budgetRemaining.word sc.refillHeadAmount⟩ }
      obtain ⟨-, hb, hp, -, -, -, -, hT, -⟩ := SchedContext.fields_of_pendingErased
        sc.refillPop_pendingErased
      refine ⟨h1.trans hT, h2.trans hp, h3.trans hb, Nat.le_trans ?_ h4⟩
      show sc.budgetRemaining.val ≤ (timeAdd sc.budgetRemaining.word sc.refillHeadAmount).toNat
      have := sc.budgetRemaining.val_lt
      (simp only [timeNat] at *; omega)
    · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩

/-- A head made ready at `t` is released at `t`, and only grows. -/
theorem SchedContext.refillUnblockCheck_head (sc : SchedContext) (t : UInt64)
    (hB : 0 < sc.budgetRemaining.val) (hT : sc.periodStart ≤ t) (hR : sc.roundRobin = false) :
    (sc.refillUnblockCheck t).periodStart = t ∧ (sc.refillUnblockCheck t).period = sc.period ∧
      (sc.refillUnblockCheck t).budget = sc.budget ∧
      sc.budgetRemaining.val ≤ (sc.refillUnblockCheck t).budgetRemaining.val := by
  unfold SchedContext.refillUnblockCheck
  rw [ite_eq_left ⟨UInt64.lt_iff_toNat_lt.mpr hB, hT, hR⟩]
  exact SchedContext.mergeOverlapping_fields _ { sc with periodStart := t }

/-- WS-ZA ZA6.33: the check runs only on a head with budget, which it only
grows, so whether the context has budget does not change. -/
theorem SchedContext.refillUnblockCheck_budgetPositive (sc : SchedContext) (t : UInt64) :
    (sc.refillUnblockCheck t).budgetRemaining.isPositive = sc.budgetRemaining.isPositive := by
  unfold SchedContext.refillUnblockCheck
  split
  · rename_i h
    obtain ⟨-, -, -, h4⟩ := SchedContext.mergeOverlapping_fields maxReplenishments
      { sc with periodStart := t }
    have h4' : sc.budgetRemaining.val ≤
        (SchedContext.mergeOverlapping maxReplenishments
          { sc with periodStart := t }).budgetRemaining.val := h4
    simp only [Budget.isPositive, decide_eq_decide]
    (simp only [timeNat, UInt64.reduceToNat] at *; omega)
  · rfl

theorem SchedContext.refillUnblockCheck_period (sc : SchedContext) (t : UInt64) :
    (sc.refillUnblockCheck t).period = sc.period ∧ (sc.refillUnblockCheck t).budget = sc.budget := by
  unfold SchedContext.refillUnblockCheck
  split
  · obtain ⟨-, h2, h3, -⟩ := SchedContext.mergeOverlapping_fields _ { sc with periodStart := t }
    exact ⟨h2, h3⟩
  · exact ⟨rfl, rfl⟩

theorem SchedContext.scheduleUsed_head (sc : SchedContext) (a t : UInt64) :
    (sc.scheduleUsed a t).budgetRemaining = sc.budgetRemaining ∧
      (sc.scheduleUsed a t).periodStart = sc.periodStart ∧
      (sc.scheduleUsed a t).period = sc.period ∧ (sc.scheduleUsed a t).budget = sc.budget := by
  obtain ⟨-, hb, hp, -, -, -, hB, hT, -⟩ := SchedContext.fields_of_pendingErased
    (sc.scheduleUsed_pendingErased a t)
  exact ⟨hB, hT, hp, hb⟩

theorem SchedContext.refillBudgetCheck_period (sc : SchedContext) (u : UInt64) :
    (sc.refillBudgetCheck u).period = sc.period ∧ (sc.refillBudgetCheck u).budget = sc.budget := by
  unfold SchedContext.refillBudgetCheck
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split
    · obtain ⟨-, -, h1, h2⟩ := SchedContext.scheduleUsed_head
        ({ sc with budgetRemaining := ⟨0⟩, isActive := false } : SchedContext) _ _
      exact ⟨h1, h2⟩
    · obtain ⟨-, -, h1, h2⟩ := SchedContext.scheduleUsed_head
        ({ sc with
            budgetRemaining := ⟨timeSub sc.budgetRemaining.word u⟩
            periodStart := timeAdd sc.periodStart u
            isActive := true } : SchedContext) _ _
      exact ⟨h1, h2⟩

theorem SchedContext.releaseOne_period (sc : SchedContext) (now : UInt64) :
    (sc.releaseOne now).period = sc.period ∧ (sc.releaseOne now).budget = sc.budget := by
  unfold SchedContext.releaseOne
  split
  · obtain ⟨-, hb, hp, -⟩ := SchedContext.fields_of_pendingErased sc.refillPop_pendingErased
    exact ⟨hp, hb⟩
  · exact ⟨rfl, rfl⟩

theorem SchedContext.releaseReadyHead_period (sc : SchedContext) (now : UInt64) :
    (sc.releaseReadyHead now).period = sc.period ∧ (sc.releaseReadyHead now).budget = sc.budget :=
  SchedContext.releaseReadyHeadN_induction (fun s => s.period = sc.period ∧ s.budget = sc.budget) now
    (fun s h => ⟨(s.releaseOne_period now).1.trans h.1, (s.releaseOne_period now).2.trans h.2⟩)
    _ sc ⟨rfl, rfl⟩

/-- **The charge keeps the period and the budget.** -/
theorem SchedContext.roundRobinCharge_period (sc : SchedContext) (u : UInt64) :
    (sc.roundRobinCharge u).period = sc.period ∧ (sc.roundRobinCharge u).budget = sc.budget := by
  unfold SchedContext.roundRobinCharge
  split
  · obtain ⟨-, hb, hp, -⟩ := SchedContext.fields_of_pendingErased sc.refillPop_pendingErased
    exact ⟨hp, hb⟩
  · split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩

theorem SchedContext.chargeRefills_period (sc : SchedContext) (u : UInt64) :
    (sc.chargeRefills u).period = sc.period ∧ (sc.chargeRefills u).budget = sc.budget := by
  unfold SchedContext.chargeRefills
  split
  · exact sc.roundRobinCharge_period u
  · exact sc.refillBudgetCheck_period u

/-- A charge leaves whether the context is round robin. -/
theorem SchedContext.chargeRefills_roundRobin (sc : SchedContext) (u : UInt64) :
    (sc.chargeRefills u).roundRobin = sc.roundRobin := by
  unfold SchedContext.roundRobin
  rw [(sc.chargeRefills_period u).1, (sc.chargeRefills_period u).2]

/-- The unblock check leaves whether the context is round robin. -/
theorem SchedContext.refillUnblockCheck_roundRobin (sc : SchedContext) (t : UInt64) :
    (sc.refillUnblockCheck t).roundRobin = sc.roundRobin := by
  unfold SchedContext.roundRobin
  rw [(sc.refillUnblockCheck_period t).1, (sc.refillUnblockCheck_period t).2]

/-- **The unblock check leaves a round-robin context alone.** -/
theorem SchedContext.refillUnblockCheck_of_roundRobin (sc : SchedContext) (t : UInt64)
    (h : sc.roundRobin = true) : sc.refillUnblockCheck t = sc := by
  unfold SchedContext.refillUnblockCheck
  rw [ite_eq_right]
  rintro ⟨-, -, h'⟩
  rw [h] at h'; cases h'

/-- A round-robin charge less than the head leaves the rest of it (`commitTime`). -/
theorem SchedContext.roundRobinCharge_partial (sc : SchedContext) (u : UInt64)
    (hu : 0 < u) (h : u < sc.budgetRemaining.word) :
    (sc.roundRobinCharge u).budgetRemaining.val = sc.budgetRemaining.val - u.toNat := by
  unfold SchedContext.roundRobinCharge
  rw [ite_eq_right (UInt64.not_le.mpr h), ite_eq_right (fun e => by subst e; exact absurd hu (by decide))]
  split <;> exact timeSub_toNat _ _

/-- **A round-robin charge that uses the head up gives the context its whole
budget back** (`chargeBudget`'s fold): the head holds the head and the tail,
which together are the context's refills. -/
theorem SchedContext.roundRobinCharge_spent (sc : SchedContext) (u : UInt64)
    (hT : sc.refillTotal < 2 ^ 64) (h : sc.budgetRemaining.word ≤ u) :
    (sc.roundRobinCharge u).budgetRemaining.val = sc.refillTotal -
      sumReplenishments sc.replenishments.tail := by
  have hb := sc.budgetRemaining.word.toNat_lt
  unfold SchedContext.roundRobinCharge
  rw [ite_eq_left h]
  unfold SchedContext.refillTotal at hT ⊢
  show (timeAdd sc.budgetRemaining.word
      (if sc.refillHeadPresent then sc.refillHeadAmount else 0)).toNat = _
  by_cases hP : sc.refillHeadPresent = true
  · rw [sc.replenishments_of_present hP] at hT ⊢
    simp only [ite_eq_left hP, sumReplenishments, Budget.val, List.tail_cons] at hT ⊢
    rw [timeAdd_toNat_of_lt (by omega)]
    omega
  · have hE : sc.replenishments = [] := by simp [SchedContext.replenishments, hP]
    rw [hE]
    simp only [hP, Bool.false_eq_true, ite_false, List.tail_nil, sumReplenishments, Budget.val,
      timeAdd_toNat, UInt64.reduceToNat]
    omega

theorem SchedContext.chargeBudget_period (sc : SchedContext) (start usage now : UInt64) :
    (sc.chargeBudget start usage now).period = sc.period ∧
      (sc.chargeBudget start usage now).budget = sc.budget := by
  unfold SchedContext.chargeBudget
  obtain ⟨a1, a2⟩ := SchedContext.releaseReadyHead_period
    ((sc.refillUnblockCheck start).chargeRefills usage) now
  obtain ⟨b1, b2⟩ := SchedContext.chargeRefills_period (sc.refillUnblockCheck start) usage
  obtain ⟨c1, c2⟩ := SchedContext.refillUnblockCheck_period sc start
  exact ⟨a1.trans (b1.trans c1), a2.trans (b2.trans c2)⟩

/-- WS-ZA ZA6.5: the consumed time releases no unit. -/
@[simp] theorem SchedContext.addConsumed_tokensBefore (sc : SchedContext) (t : UInt64) (x : Nat) :
    (sc.addConsumed t).tokensBefore x = sc.tokensBefore x := rfl

/-- **No charge releases a unit earlier.** -/
theorem SchedContext.chargeBudget_tokensBefore (sc : SchedContext) (start usage now : UInt64) (x : Nat)
    (hx : x < 2 ^ 64) (hSp : sc.roundRobin = false) :
    (sc.chargeBudget start usage now).tokensBefore x ≤ sc.tokensBefore x := by
  unfold SchedContext.chargeBudget
  rw [SchedContext.addConsumed_tokensBefore, SchedContext.releaseReadyHead_tokensBefore,
    SchedContext.chargeRefills_of_sporadic _ _
      (by rw [SchedContext.refillUnblockCheck_roundRobin]; exact hSp)]
  have h1 := SchedContext.refillUnblockCheck_tokensBefore sc start x
  have h2 := SchedContext.refillBudgetCheck_tokensBefore (sc.refillUnblockCheck start) usage x hx
  omega

/-- **A unit run at `τ` from a ready head**: its unit before `x` is released
again one period later. -/
theorem SchedContext.chargeBudget_run_tokensBefore (sc : SchedContext) (τ : UInt64) (x : Nat)
    (hx : x < 2 ^ 64) (hB : 0 < sc.budgetRemaining.val) (hT : sc.periodStart ≤ τ)
    (hSp : sc.roundRobin = false) :
    (sc.chargeBudget τ 1 (timeAdd τ 1)).tokensBefore x + min 1 (x - τ.toNat) ≤
      sc.tokensBefore x + min 1 (x - (τ.toNat + sc.period.val)) := by
  unfold SchedContext.chargeBudget
  rw [SchedContext.addConsumed_tokensBefore, SchedContext.releaseReadyHead_tokensBefore,
    SchedContext.chargeRefills_of_sporadic _ _
      (by rw [SchedContext.refillUnblockCheck_roundRobin]; exact hSp)]
  obtain ⟨hT1, hP1, -, hB1⟩ := SchedContext.refillUnblockCheck_head sc τ hB hT hSp
  have h1 := SchedContext.refillUnblockCheck_tokensBefore sc τ x
  have h2 := SchedContext.refillBudgetCheck_tokensBefore (sc.refillUnblockCheck τ) 1 x hx
  rw [hT1, hP1, show UInt64.toNat 1 = 1 from rfl,
    Nat.min_eq_left (show 1 ≤ (sc.refillUnblockCheck τ).budgetRemaining.val by omega)] at h2
  omega

/-- The release leaves a ready head ready, or makes one ready by `now`. -/
theorem SchedContext.releaseOne_ready (sc : SchedContext) (now c : UInt64)
    (h : 0 < sc.budgetRemaining.val → sc.periodStart ≤ c) (hc : c ≤ now) :
    0 < (sc.releaseOne now).budgetRemaining.val →
      (sc.releaseOne now).periodStart ≤ now := by
  unfold SchedContext.releaseOne
  split
  · rename_i hh; intro _; exact hh.2.2
  · intro hB; exact UInt64.le_trans (h hB) hc

theorem SchedContext.releaseReadyHead_ready (sc : SchedContext) (now c : UInt64)
    (h : 0 < sc.budgetRemaining.val → sc.periodStart ≤ c) (hc : c ≤ now) :
    0 < (sc.releaseReadyHead now).budgetRemaining.val →
      (sc.releaseReadyHead now).periodStart ≤ now := by
  have key : ∀ (n : Nat) (s : SchedContext), (0 < s.budgetRemaining.val → s.periodStart ≤ now) →
      0 < (SchedContext.releaseReadyHeadN n s now).budgetRemaining.val →
        (SchedContext.releaseReadyHeadN n s now).periodStart ≤ now :=
    SchedContext.releaseReadyHeadN_induction
      (fun s => 0 < s.budgetRemaining.val → s.periodStart ≤ now) now
      (fun s hs => s.releaseOne_ready now now hs (UInt64.le_refl _))
  exact key _ sc (fun hB => UInt64.le_trans (h hB) hc)

theorem SchedContext.refillBudgetCheck_ready (sc : SchedContext) (u : UInt64) :
    0 < (sc.refillBudgetCheck u).budgetRemaining.val →
      (sc.refillBudgetCheck u).periodStart ≤ timeAdd sc.periodStart u := by
  unfold SchedContext.refillBudgetCheck
  dsimp only
  split
  · intro _
    have := sc.periodStart.toNat_lt
    (simp only [timeNat, UInt64.reduceToNat] at *; omega)
  · split
    · rw [(SchedContext.scheduleUsed_head _ _ _).1]; intro h; simp at h
    · rw [(SchedContext.scheduleUsed_head _ _ _).2.1]; intro _; exact UInt64.le_refl _

theorem SchedContext.refillBudgetCheck_spent (sc : SchedContext) (u : UInt64)
    (h : sc.budgetRemaining.word ≤ u) : (sc.refillBudgetCheck u).budgetRemaining.val = 0 := by
  unfold SchedContext.refillBudgetCheck
  dsimp only
  split
  · rename_i h0; (simp only [timeNat, UInt64.reduceToNat] at *; omega)
  · rw [(SchedContext.scheduleUsed_head _ _ _).1]; rfl

/-- WS-ZA ZA6.4: what happens to a context between two configures: a unit run
from `τ` (the timer tick's charge at `τ + 1`, `chargeBudget τ 1 (timeAdd τ 1)`), the
head forfeited at `t` (the yield's charge, `chargeBudget t budget t`), and the
release of a used-up head at `t` (the drain's, `releaseReadyHead t`). -/
inductive RefillEvent where
  | run (τ : UInt64)
  | forfeit (t : UInt64)
  | release (t : UInt64)

/-- When the event starts. -/
noncomputable def RefillEvent.start : RefillEvent → UInt64
  | .run τ => τ
  | .forfeit t => t
  | .release t => t

/-- When the event ends: a run takes one unit. -/
noncomputable def RefillEvent.finish : RefillEvent → UInt64
  | .run τ => timeAdd τ 1
  | .forfeit t => t
  | .release t => t

/-- The context after the event. -/
noncomputable def RefillEvent.apply (sc : SchedContext) : RefillEvent → SchedContext
  | .run τ => sc.chargeBudget τ 1 (timeAdd τ 1)
  | .forfeit t => sc.chargeBudget t sc.budget.word t
  | .release t => sc.releaseReadyHead t

/-- The units the event runs in the window `[w, w + period)`: one for a run
of a context holding budget that starts inside it. -/
noncomputable def RefillEvent.runIn (sc : SchedContext) (w : Nat) : RefillEvent → Nat
  | .run τ => if 0 < sc.budgetRemaining.val ∧ w ≤ τ.toNat ∧ τ.toNat < w + sc.period.val then 1
    else 0
  | .forfeit _ => 0
  | .release _ => 0

/-- The units a sequence of events runs in the window `[w, w + period)`. -/
noncomputable def refillWindowRuns (w : Nat) : SchedContext → List RefillEvent → Nat
  | _, [] => 0
  | sc, e :: es => e.runIn sc w + refillWindowRuns w (e.apply sc) es

/-- Events in time order from `c`: each starts no earlier than the last ended,
and ends no earlier than it started (the clock does not run past its word inside
a run, seL4's `valid_machine_time`). -/
def refillEventsOrdered : UInt64 → List RefillEvent → Prop
  | _, [] => True
  | c, e :: es => c ≤ e.start ∧ e.start ≤ e.finish ∧ refillEventsOrdered e.finish es

/-- An event leaves the period and the budget. -/
theorem RefillEvent.apply_period (sc : SchedContext) (e : RefillEvent) :
    (e.apply sc).period = sc.period ∧ (e.apply sc).budget = sc.budget := by
  cases e with
  | run τ => exact SchedContext.chargeBudget_period sc τ 1 (timeAdd τ 1)
  | forfeit t => exact SchedContext.chargeBudget_period sc t sc.budget.word t
  | release t => exact SchedContext.releaseReadyHead_period sc t

/-- An event leaves whether the context is round robin. -/
theorem RefillEvent.apply_roundRobin (sc : SchedContext) (e : RefillEvent) :
    (e.apply sc).roundRobin = sc.roundRobin := by
  unfold SchedContext.roundRobin
  rw [(e.apply_period sc).1, (e.apply_period sc).2]

/-- One event: what it runs in the window and the units it leaves released
before the window's end are at most the units released before it; and it keeps
the total, the budget, the period and a ready head. -/
theorem RefillEvent.step (sc : SchedContext) (e : RefillEvent) (w : Nat) (c : UInt64)
    (hw : w + sc.period.val < 2 ^ 64) (hSp : sc.roundRobin = false)
    (hTot : sc.refillTotal = sc.budget.val)
    (hReady : 0 < sc.budgetRemaining.val → sc.periodStart ≤ c) (hc : c ≤ e.start) :
    e.runIn sc w + (e.apply sc).tokensBefore (w + sc.period.val) ≤
        sc.tokensBefore (w + sc.period.val) ∧
      (e.apply sc).refillTotal = (e.apply sc).budget.val ∧
      (e.apply sc).period = sc.period ∧
      (0 < (e.apply sc).budgetRemaining.val → (e.apply sc).periodStart ≤ e.finish) := by
  have hTlt : sc.refillTotal < 2 ^ 64 := hTot ▸ sc.budget.val_lt
  cases e with
  | run τ =>
    simp only [RefillEvent.apply, RefillEvent.runIn, RefillEvent.start, RefillEvent.finish] at hc ⊢
    obtain ⟨hp, hb⟩ := SchedContext.chargeBudget_period sc τ 1 (timeAdd τ 1)
    refine ⟨?_, by rw [SchedContext.chargeBudget_refillTotal _ _ _ _ hTlt, hb, hTot], hp, ?_⟩
    · by_cases hB : 0 < sc.budgetRemaining.val
      · have := SchedContext.chargeBudget_run_tokensBefore sc τ (w + sc.period.val) hw hB
          (UInt64.le_trans (hReady hB) hc) hSp
        split
        · rename_i hi; omega
        · rename_i hi
          have : ¬ (w ≤ τ.toNat ∧ τ.toNat < w + sc.period.val) := fun h => hi ⟨hB, h⟩
          by_cases hτ : τ.toNat < w <;> omega
      · rw [ite_eq_right (fun h => hB h.1), Nat.zero_add]
        exact SchedContext.chargeBudget_tokensBefore _ _ _ _ _ hw hSp
    · unfold SchedContext.chargeBudget
      rw [SchedContext.chargeRefills_of_sporadic _ _
        (by rw [SchedContext.refillUnblockCheck_roundRobin]; exact hSp)]
      apply SchedContext.releaseReadyHead_ready _ _ (timeAdd τ 1) _ (UInt64.le_refl _)
      intro hB2
      refine UInt64.le_trans (SchedContext.refillBudgetCheck_ready _ 1 hB2) ?_
      by_cases hB : 0 < sc.budgetRemaining.val
      · rw [(SchedContext.refillUnblockCheck_head sc τ hB (UInt64.le_trans (hReady hB) hc) hSp).1]
        exact UInt64.le_refl _
      · have h0 : sc.budgetRemaining.val = 0 := by omega
        have hu : sc.refillUnblockCheck τ = sc := by
          unfold SchedContext.refillUnblockCheck
          rw [ite_eq_right]
          rintro ⟨h, -⟩
          exact hB (UInt64.lt_iff_toNat_lt.mp h)
        rw [hu] at hB2 ⊢
        rw [SchedContext.refillBudgetCheck_spent _ _ (by (simp only [timeNat, UInt64.reduceToNat] at *; omega))] at hB2
        exact absurd hB2 (by decide)
  | forfeit t =>
    simp only [RefillEvent.apply, RefillEvent.runIn, RefillEvent.start, RefillEvent.finish] at hc ⊢
    obtain ⟨hp, hb⟩ := SchedContext.chargeBudget_period sc t sc.budget.word t
    refine ⟨by rw [Nat.zero_add]; exact SchedContext.chargeBudget_tokensBefore _ _ _ _ _ hw hSp,
      by rw [SchedContext.chargeBudget_refillTotal _ _ _ _ hTlt, hb, hTot], hp, ?_⟩
    unfold SchedContext.chargeBudget
    rw [SchedContext.chargeRefills_of_sporadic _ _
      (by rw [SchedContext.refillUnblockCheck_roundRobin]; exact hSp)]
    apply SchedContext.releaseReadyHead_ready _ _ t _ (UInt64.le_refl _)
    intro hB2
    have hle : (sc.refillUnblockCheck t).budgetRemaining.word ≤ sc.budget.word := by
      have := SchedContext.refillUnblockCheck_refillTotal sc t hTlt
      unfold SchedContext.refillTotal at this hTot; rw [UInt64.le_iff_toNat_le]
      show (sc.refillUnblockCheck t).budgetRemaining.val ≤ sc.budget.val; omega
    rw [SchedContext.refillBudgetCheck_spent _ _ hle] at hB2
    exact absurd hB2 (by decide)
  | release t =>
    simp only [RefillEvent.apply, RefillEvent.runIn, RefillEvent.start, RefillEvent.finish] at hc ⊢
    obtain ⟨hp, hb⟩ := SchedContext.releaseReadyHead_period sc t
    refine ⟨by rw [Nat.zero_add, SchedContext.releaseReadyHead_tokensBefore]; exact Nat.le_refl _,
      by rw [SchedContext.releaseReadyHead_refillTotal, hb, hTot], hp,
      SchedContext.releaseReadyHead_ready _ _ c hReady hc⟩

theorem refillWindowRuns_le_tokens (w : Nat) :
    ∀ (es : List RefillEvent) (sc : SchedContext) (c : UInt64),
      w + sc.period.val < 2 ^ 64 → sc.roundRobin = false →
      sc.refillTotal = sc.budget.val → (0 < sc.budgetRemaining.val → sc.periodStart ≤ c) →
      refillEventsOrdered c es →
      refillWindowRuns w sc es ≤ sc.tokensBefore (w + sc.period.val)
  | [], _, _, _, _, _, _, _ => Nat.zero_le _
  | e :: es, sc, c, hw, hSp, hTot, hReady, hOrd => by
    obtain ⟨hc, -, hOrd'⟩ := hOrd
    obtain ⟨h1, h2, h3, h4⟩ := RefillEvent.step sc e w c hw hSp hTot hReady hc
    have ih := refillWindowRuns_le_tokens w es (e.apply sc) e.finish (h3 ▸ hw)
      ((e.apply_roundRobin sc).trans hSp) h2 h4 hOrd'
    rw [h3] at ih
    simp only [refillWindowRuns]; omega

/-- **The units run in a window are at most the window's length**: each run
takes one unit of time and the events are in time order, so the runs inside
`[w, w + period)` that start no earlier than `c` number at most the time left in
it after `c`. -/
theorem refillWindowRuns_le_window (w : Nat) :
    ∀ (es : List RefillEvent) (sc : SchedContext) (c : UInt64),
      w + sc.period.val < 2 ^ 64 → refillEventsOrdered c es →
      refillWindowRuns w sc es ≤ (w + sc.period.val) - max w c.toNat
  | [], _, _, _, _ => Nat.zero_le _
  | e :: es, sc, c, hw, hOrd => by
    obtain ⟨hc, hse, hOrd'⟩ := hOrd
    have hP := (e.apply_period sc).1
    have ih := refillWindowRuns_le_window w es (e.apply sc) e.finish (hP ▸ hw) hOrd'
    rw [hP] at ih
    have hcs : c.toNat ≤ e.start.toNat := UInt64.le_iff_toNat_le.mp hc
    have hsf : e.start.toNat ≤ e.finish.toNat := UInt64.le_iff_toNat_le.mp hse
    simp only [refillWindowRuns]
    cases e with
    | run τ =>
      simp only [RefillEvent.runIn, RefillEvent.start, RefillEvent.finish] at hcs hsf ih ⊢
      split
      · rename_i hi
        have hf : (timeAdd τ 1).toNat = τ.toNat + 1 :=
          timeAdd_toNat_of_lt (by simp only [UInt64.reduceToNat]; omega)
        rw [hf] at ih
        omega
      · omega
    | forfeit t =>
      simp only [RefillEvent.runIn, RefillEvent.start, RefillEvent.finish] at hcs hsf ih ⊢
      omega
    | release t =>
      simp only [RefillEvent.runIn, RefillEvent.start, RefillEvent.finish] at hcs hsf ih ⊢
      omega

/-- **WS-ZA ZA6.4 — a context never runs more than its budget in any window of
one period.**  From a context whose refills total its budget and whose head is
ready by `c`, over any time-ordered sequence of runs, forfeits and releases
after `c` (everything that happens to a context between two configures), the
units it runs in any window `[w, w + period)` number at most its budget.  This
is seL4-MCS's sliding-window guarantee for sporadic servers, and the
charging's whole point: the refills hold the budget once (conservation), each
charged unit is scheduled again one period after its release, and nothing is
released earlier than that.  The window ends within the clock's word (`hw`),
which seL4's own model of time assumes as `valid_machine_time`.  A round-robin
context, whose budget is its period, takes its whole budget back at each
timeslice's end (`roundRobinCharge`), so for it the bound is the window's own
length: one unit run per unit of time (`refillWindowRuns_le_window`). -/
theorem refill_window_bound (sc : SchedContext) (es : List RefillEvent) (w : Nat) (c : UInt64)
    (hw : w + sc.period.val < 2 ^ 64)
    (hTot : sc.refillTotal = sc.budget.val)
    (hReady : 0 < sc.budgetRemaining.val → sc.periodStart ≤ c)
    (hOrd : refillEventsOrdered c es) :
    refillWindowRuns w sc es ≤ sc.budget.val := by
  cases hR : sc.roundRobin
  · exact Nat.le_trans (refillWindowRuns_le_tokens w es sc c hw hR hTot hReady hOrd)
      (hTot ▸ sc.tokensBefore_le_refillTotal _)
  · have hBP : sc.budget.val = sc.period.val := by
      unfold SchedContext.roundRobin at hR
      exact congrArg UInt64.toNat (beq_iff_eq.mp hR)
    have := refillWindowRuns_le_window w es sc c hw hOrd
    omega

-- ============================================================================
-- The timer tick's charge
-- ============================================================================

/-- WS-ZA ZA6.4: whether the tick's charge of one unit run from `start` uses the
head up: it holds at most the unit and `refill_unblock_check` merges no pending
refill holding budget into it (seL4-MCS ends the timeslice when the charged
head no longer holds the next unit, `refill_sufficient`).  A round-robin
context merges nothing (`refillUnblockCheck`), so its tick uses the head up
exactly when the head holds at most the unit.  Read off the context's fields, so
no context is built to decide it. -/
@[inline] def SchedContext.tickExhausts (sc : SchedContext) (start : UInt64) : Bool :=
  decide (sc.budgetRemaining.word ≤ 1) &&
    !(!sc.roundRobin && decide (0 < sc.budgetRemaining.word) && decide (sc.periodStart ≤ start) &&
      sc.refillHeadPresent && decide (sc.refillHeadEligibleAt ≤ timeAdd start sc.budgetRemaining.word) &&
      decide (0 < sc.refillHeadAmount))

/-- Nothing due, nothing released. -/
theorem SchedContext.releaseReadyHead_of_not_due (sc : SchedContext) (now : UInt64)
    (h : sc.releaseDue now = false) : sc.releaseReadyHead now = sc := by
  show SchedContext.releaseReadyHeadN 8 sc now = sc
  unfold SchedContext.releaseReadyHeadN
  rw [h]; rfl

/-- A head holding budget is not released again. -/
theorem SchedContext.releaseReadyHead_of_pos (sc : SchedContext) (now : UInt64)
    (h : 0 < sc.budgetRemaining.val) : sc.releaseReadyHead now = sc := by
  have hd : sc.releaseDue now = false := by
    cases e : sc.releaseDue now with
    | false => rfl
    | true => have := ((sc.releaseDue_iff now).mp e).1; omega
  show SchedContext.releaseReadyHeadN 8 sc now = sc
  unfold SchedContext.releaseReadyHeadN
  rw [hd]; rfl

/-- A charge less than the head leaves the rest of it. -/
theorem SchedContext.refillBudgetCheck_partial (sc : SchedContext) (u : UInt64)
    (hu : 0 < u) (h : u < sc.budgetRemaining.word) :
    (sc.refillBudgetCheck u).budgetRemaining.val = sc.budgetRemaining.val - u.toNat := by
  unfold SchedContext.refillBudgetCheck
  dsimp only
  rw [ite_eq_right (by (simp only [timeNat, UInt64.reduceToNat] at *; omega)), ite_eq_right (by (simp only [timeNat, UInt64.reduceToNat] at *; omega)), (SchedContext.scheduleUsed_head _ _ _).1]
  exact timeSub_toNat _ _

/-- **A tick that does not exhaust charges a head holding budget.** -/
theorem SchedContext.tickExhausts_false_pos (sc : SchedContext) (start : UInt64)
    (h : sc.tickExhausts start = false) : 0 < sc.budgetRemaining.val := by
  unfold SchedContext.tickExhausts at h
  by_cases hB : sc.budgetRemaining.word ≤ 1
  · simp only [hB, decide_true, Bool.true_and, Bool.not_eq_false', Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact UInt64.lt_iff_toNat_lt.mp h.1.1.1.1.2
  · (simp only [timeNat, UInt64.reduceToNat] at *; omega)

/-- **A tick that does not use the head up leaves it holding budget**: the
context is not exhausted, so it is placed on no release queue. -/
theorem SchedContext.chargeBudget_tick_pos (sc : SchedContext) (start now : UInt64)
    (h : sc.tickExhausts start = false) :
    0 < (sc.chargeBudget start 1 now).budgetRemaining.val := by
  cases hR : sc.roundRobin
  · have hu : 1 < (sc.refillUnblockCheck start).budgetRemaining.val := by
      unfold SchedContext.tickExhausts at h
      by_cases hB : sc.budgetRemaining.word ≤ 1
      · simp only [hB, hR, decide_true, Bool.true_and, Bool.not_false, Bool.not_eq_false',
          Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨hB0, hT⟩, hP⟩, hE⟩, hA⟩ := h
        unfold SchedContext.refillUnblockCheck
        rw [ite_eq_left ⟨hB0, hT, hR⟩]
        show 1 < (SchedContext.mergeOverlapping 8 { sc with periodStart := start }).budgetRemaining.val
        unfold SchedContext.mergeOverlapping
        rw [ite_eq_left ⟨hP, hE⟩]
        have := (SchedContext.mergeOverlapping_fields 7
          { ({ sc with periodStart := start } : SchedContext).refillPop with
            budgetRemaining := ⟨timeAdd sc.budgetRemaining.word sc.refillHeadAmount⟩ }).2.2.2
        exact Nat.lt_of_lt_of_le (show 1 < (timeAdd sc.budgetRemaining.word sc.refillHeadAmount).toNat by
          clear this; (simp only [timeNat, UInt64.reduceToNat] at *; omega)) this
      · by_cases hc : 0 < sc.budgetRemaining.word ∧ sc.periodStart ≤ start
        · exact Nat.lt_of_lt_of_le (by (simp only [timeNat, UInt64.reduceToNat] at *; omega))
            (sc.refillUnblockCheck_head start (UInt64.lt_iff_toNat_lt.mp hc.1) hc.2 hR).2.2.2
        · unfold SchedContext.refillUnblockCheck
          rw [ite_eq_right (fun h' => hc ⟨h'.1, h'.2.1⟩)]
          (simp only [timeNat, UInt64.reduceToNat] at *; omega)
    have hu' : 1 < (sc.refillUnblockCheck start).budgetRemaining.word := UInt64.lt_iff_toNat_lt.mpr hu
    unfold SchedContext.chargeBudget
    rw [SchedContext.chargeRefills_of_sporadic _ _
      (by rw [SchedContext.refillUnblockCheck_roundRobin]; exact hR)]
    show 0 < (SchedContext.releaseReadyHead _ _).budgetRemaining.val
    rw [SchedContext.releaseReadyHead_of_pos _ _ (by
      rw [SchedContext.refillBudgetCheck_partial _ 1 (by decide) hu']; show 0 < _ - 1; omega),
      SchedContext.refillBudgetCheck_partial _ 1 (by decide) hu']
    show 0 < _ - 1; omega
  · have hu : 1 < sc.budgetRemaining.word := by
      unfold SchedContext.tickExhausts at h
      rw [hR] at h
      simp only [Bool.not_true, Bool.false_and, Bool.not_false, Bool.and_true,
        decide_eq_false_iff_not] at h
      exact UInt64.not_le.mp h
    unfold SchedContext.chargeBudget
    rw [SchedContext.refillUnblockCheck_of_roundRobin _ _ hR,
      SchedContext.chargeRefills_of_roundRobin _ _ hR]
    show 0 < (SchedContext.releaseReadyHead _ _).budgetRemaining.val
    have hp := sc.roundRobinCharge_partial 1 (by decide) hu
    have hu2 := UInt64.lt_iff_toNat_lt.mp hu
    simp only [Budget.val, UInt64.reduceToNat] at hp hu2
    rw [SchedContext.releaseReadyHead_of_pos _ _ (by simp only [Budget.val]; omega)]
    simp only [Budget.val]; omega


-- ============================================================================
-- Configure's refills
-- ============================================================================

theorem SchedContext.refillNew_replenishments (sc : SchedContext) (budget now : UInt64) :
    (sc.refillNew budget now).replenishments = [] := by
  simp [SchedContext.refillNew, SchedContext.replenishments, SchedContext.refillClear]

theorem SchedContext.refillNew_budgetRemaining (sc : SchedContext) (budget now : UInt64) :
    (sc.refillNew budget now).budgetRemaining = ⟨budget⟩ ∧ (sc.refillNew budget now).periodStart = now :=
  ⟨rfl, rfl⟩

/-- The refills `refill_update` leaves, as a list: the head kept (made ready at
`now` when released, trimmed to `nb`), and the rest of `nb` one period on. -/
theorem SchedContext.refillUpdateFrom_parts (sc : SchedContext) (ha ht nb np now : UInt64) :
    let s := sc.refillUpdateFrom ha ht nb np now
    (ht ≤ now → s.budgetRemaining = ⟨timeMin ha nb⟩ ∧ s.periodStart = now ∧
        s.replenishments = (if ha < nb then [{ amount := ⟨timeSub nb ha⟩, eligibleAt := timeAdd now np }] else [])) ∧
      (¬ ht ≤ now → s.budgetRemaining = ⟨0⟩ ∧
        s.replenishments = { amount := ⟨timeMin ha nb⟩, eligibleAt := ht } ::
          (if ha < nb then [{ amount := ⟨timeSub nb ha⟩, eligibleAt := timeAdd ht np }] else [])) := by
  intro s
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [s, SchedContext.refillUpdateFrom, ite_eq_left h]
    split
    · refine ⟨by simp [SchedContext.refillPush_budgetRemaining],
        (SchedContext.fields_of_pendingErased (SchedContext.refillPush_pendingErased _ _ _)).2.2.2.2.2.2.2.1, ?_⟩
      rw [SchedContext.refillPush_replenishments_of_empty _ _ _ rfl]
    · exact ⟨rfl, rfl, by simp [SchedContext.replenishments]⟩
  · simp only [s, SchedContext.refillUpdateFrom, ite_eq_right h]
    split
    · refine ⟨by simp [SchedContext.refillPush_budgetRemaining], ?_⟩
      rw [SchedContext.refillPush_refillPush_replenishments_of_empty _ _ _ _ _ rfl]
    · exact ⟨by simp [SchedContext.refillPush_budgetRemaining],
        SchedContext.refillPush_replenishments_of_empty _ _ _ rfl⟩

theorem SchedContext.refillUpdateFrom_refillsPositive (sc : SchedContext) (ha ht nb np now : UInt64)
    (ha0 : 0 < ha) (hnb : 0 < nb) : (sc.refillUpdateFrom ha ht nb np now).refillsPositive := by
  obtain ⟨h1, h2⟩ := SchedContext.refillUpdateFrom_parts sc ha ht nb np now
  intro r hr
  by_cases h : ht ≤ now
  · rw [(h1 h).2.2] at hr; split at hr
    · simp at hr; subst hr; simp only; (simp only [timeNat, UInt64.reduceToNat] at *; omega)
    · simp at hr
  · rw [(h2 h).2] at hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · simp only; (simp only [timeNat, UInt64.reduceToNat] at *; omega)
    · split at hr
      · simp at hr; subst hr; simp only; (simp only [timeNat, UInt64.reduceToNat] at *; omega)
      · simp at hr

theorem SchedContext.refillUpdateFrom_refillsFit (sc : SchedContext) (ha ht nb np now : UInt64) :
    (sc.refillUpdateFrom ha ht nb np now).refillsFit := by
  obtain ⟨h1, h2⟩ := SchedContext.refillUpdateFrom_parts sc ha ht nb np now
  unfold SchedContext.refillsFit
  rw [SchedContext.refillSize_eq]
  have hl : ∀ (b : Prop) [Decidable b] (e : ReplenishmentEntry),
      (if b then [e] else ([] : List ReplenishmentEntry)).length ≤ 1 := by
    intro b _ e; split <;> simp
  by_cases h : ht ≤ now
  · rw [(h1 h).2.2]
    have := hl (ha < nb) { amount := ⟨timeSub nb ha⟩, eligibleAt := timeAdd now np }
    have := (sc.refillUpdateFrom ha ht nb np now).minRefills_le_refillLimit
    unfold configureMinRefills at this; split <;> omega
  · rw [(h2 h).1, (h2 h).2]
    have := hl (ha < nb) { amount := ⟨timeSub nb ha⟩, eligibleAt := timeAdd ht np }
    have := (sc.refillUpdateFrom ha ht nb np now).minRefills_le_refillLimit
    unfold configureMinRefills at this
    simp only [List.length_cons, Budget.val_mk, UInt64.reduceToNat, Nat.lt_irrefl, ite_false]; omega

/-- After `refill_update`, a used-up head means its refill is not yet released,
and a head holding budget is released by `now`. -/
theorem SchedContext.refillUpdateFrom_ready (sc : SchedContext) (ha ht nb np now : UInt64)
    (ha0 : 0 < ha) (hnb : 0 < nb) :
    let s := sc.refillUpdateFrom ha ht nb np now
    (0 < s.budgetRemaining.val → s.periodStart ≤ now) ∧
      (s.budgetRemaining.val = 0 → ∀ r, s.replenishments.head? = some r → now < r.eligibleAt) := by
  intro s
  obtain ⟨h1, h2⟩ := SchedContext.refillUpdateFrom_parts sc ha ht nb np now
  by_cases h : ht ≤ now
  · obtain ⟨hB, hT, -⟩ := h1 h
    refine ⟨fun _ => by simp only [s, hT]; exact UInt64.le_refl _, fun h0 => ?_⟩
    simp only [s] at h0; rw [hB] at h0; (simp only [timeNat, UInt64.reduceToNat] at *; omega)
  · obtain ⟨hB, hR⟩ := h2 h
    refine ⟨fun hp => by simp only [s] at hp; rw [hB] at hp; exact absurd hp (by decide), fun _ r hr => ?_⟩
    simp only [s] at hr; rw [hR] at hr; simp at hr; subst hr; simp only; (simp only [timeNat, UInt64.reduceToNat] at *; omega)

/-! WS-ZA ZA6.6: the refill operations keep the context's
end of the yield link. -/

@[simp] theorem SchedContext.releaseReadyHead_yieldFromCode (sc : SchedContext) (now : UInt64) :
    (sc.releaseReadyHead now).yieldFromCode = sc.yieldFromCode :=
  SchedContext.yieldFromCode_of_refillsErased (sc.releaseReadyHead_refillsErased now)

@[simp] theorem SchedContext.releaseOne_yieldFromCode (sc : SchedContext) (now : UInt64) :
    (sc.releaseOne now).yieldFromCode = sc.yieldFromCode :=
  SchedContext.yieldFromCode_of_refillsErased (sc.releaseOne_refillsErased now)

@[simp] theorem SchedContext.refillNew_yieldFromCode (sc : SchedContext) (b now : UInt64) :
    (sc.refillNew b now).yieldFromCode = sc.yieldFromCode :=
  SchedContext.yieldFromCode_of_refillsErased (sc.refillNew_refillsErased b now)

@[simp] theorem SchedContext.refillUpdate_yieldFromCode (sc : SchedContext) (nb np now : UInt64) :
    (sc.refillUpdate nb np now).yieldFromCode = sc.yieldFromCode :=
  SchedContext.yieldFromCode_of_refillsErased (sc.refillUpdate_refillsErased nb np now)

@[simp] theorem SchedContext.refillBudgetCheck_yieldFromCode (sc : SchedContext) (u : UInt64) :
    (sc.refillBudgetCheck u).yieldFromCode = sc.yieldFromCode :=
  SchedContext.yieldFromCode_of_refillsErased (sc.refillBudgetCheck_refillsErased u)

@[simp] theorem SchedContext.refillUnblockCheck_yieldFromCode (sc : SchedContext) (t : UInt64) :
    (sc.refillUnblockCheck t).yieldFromCode = sc.yieldFromCode :=
  SchedContext.yieldFromCode_of_refillsErased (sc.refillUnblockCheck_refillsErased t)

@[simp] theorem SchedContext.chargeBudget_yieldFromCode (sc : SchedContext) (a u now : UInt64) :
    (sc.chargeBudget a u now).yieldFromCode = sc.yieldFromCode :=
  SchedContext.yieldFromCode_of_refillsErased (sc.chargeBudget_refillsErased a u now)

/-! WS-SX SX8.3: the refill operations keep the context's end of the
notification link. -/

@[simp] theorem SchedContext.releaseReadyHead_notificationCode (sc : SchedContext) (now : UInt64) :
    (sc.releaseReadyHead now).notificationCode = sc.notificationCode :=
  SchedContext.notificationCode_of_refillsErased (sc.releaseReadyHead_refillsErased now)

@[simp] theorem SchedContext.releaseOne_notificationCode (sc : SchedContext) (now : UInt64) :
    (sc.releaseOne now).notificationCode = sc.notificationCode :=
  SchedContext.notificationCode_of_refillsErased (sc.releaseOne_refillsErased now)

@[simp] theorem SchedContext.refillNew_notificationCode (sc : SchedContext) (b now : UInt64) :
    (sc.refillNew b now).notificationCode = sc.notificationCode :=
  SchedContext.notificationCode_of_refillsErased (sc.refillNew_refillsErased b now)

@[simp] theorem SchedContext.refillUpdate_notificationCode (sc : SchedContext) (nb np now : UInt64) :
    (sc.refillUpdate nb np now).notificationCode = sc.notificationCode :=
  SchedContext.notificationCode_of_refillsErased (sc.refillUpdate_refillsErased nb np now)

@[simp] theorem SchedContext.refillBudgetCheck_notificationCode (sc : SchedContext) (u : UInt64) :
    (sc.refillBudgetCheck u).notificationCode = sc.notificationCode :=
  SchedContext.notificationCode_of_refillsErased (sc.refillBudgetCheck_refillsErased u)

@[simp] theorem SchedContext.refillUnblockCheck_notificationCode (sc : SchedContext) (t : UInt64) :
    (sc.refillUnblockCheck t).notificationCode = sc.notificationCode :=
  SchedContext.notificationCode_of_refillsErased (sc.refillUnblockCheck_refillsErased t)

@[simp] theorem SchedContext.chargeBudget_notificationCode (sc : SchedContext) (a u now : UInt64) :
    (sc.chargeBudget a u now).notificationCode = sc.notificationCode :=
  SchedContext.notificationCode_of_refillsErased (sc.chargeBudget_refillsErased a u now)

/-- WS-ZA ZA6.3: the budget spend's record (the charge) writes none of the
context's release-queue fields. -/
theorem spendRecord_release (sc : SchedContext) (start ticks now : UInt64) :
    (sc.chargeBudget start ticks now).releaseNextCode = sc.releaseNextCode ∧
      (sc.chargeBudget start ticks now).releaseCoreCode = sc.releaseCoreCode ∧
      (sc.chargeBudget start ticks now).releaseAt = sc.releaseAt ∧
      (sc.chargeBudget start ticks now).releasePrevCode = sc.releasePrevCode := by
  obtain ⟨-, -, -, -, -, -, -, -, hR⟩ :=
    SchedContext.fields_of_refillsErased (sc.chargeBudget_refillsErased start ticks now)
  exact hR

/-- WS-ZA ZA6.3: the drain's refill record (the release) writes none of the
context's release-queue fields. -/
theorem refillRecord_release (sc : SchedContext) (now : UInt64) :
    (sc.releaseReadyHead now).releaseNextCode = sc.releaseNextCode ∧
      (sc.releaseReadyHead now).releaseCoreCode = sc.releaseCoreCode ∧
      (sc.releaseReadyHead now).releaseAt = sc.releaseAt ∧
      (sc.releaseReadyHead now).releasePrevCode = sc.releasePrevCode := by
  obtain ⟨-, -, -, -, -, -, -, -, hR⟩ :=
    SchedContext.fields_of_refillsErased (sc.releaseReadyHead_refillsErased now)
  exact hR

end SeLe4n.Kernel
