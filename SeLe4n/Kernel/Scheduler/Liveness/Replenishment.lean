-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Scheduler.Liveness.TimerTick

namespace SeLe4n.Kernel.Liveness

open SeLe4n.Model

-- ============================================================================
-- D5-E: Replenishment bound
-- ============================================================================

/-- D5-E: a charge schedules the used part of the head one period after the
head's release (seL4-MCS's `refill_budget_check` handing `schedule_used` the
refill released at `rTime + period`). -/
theorem refillBudgetCheck_schedules_used_one_period_on
    (sc : SchedContext) (usage : UInt64)
    (hU : 0 < usage) (hB : 0 < sc.budgetRemaining.val) :
    ∃ s : SchedContext, sc.refillBudgetCheck usage =
      s.scheduleUsed (timeMin sc.budgetRemaining.word usage)
        (timeAdd sc.periodStart sc.period.word) := by
  unfold SchedContext.refillBudgetCheck
  dsimp only
  have h0 : ¬ (usage = 0 ∨ sc.budgetRemaining.word = 0) := by
    rintro (e | e)
    · subst e; exact absurd hU (UInt64.lt_irrefl _)
    · rw [(Budget.word_eq_zero_iff _).mp e] at hB; exact absurd hB (Nat.lt_irrefl _)
  rw [ite_eq_right h0]
  split
  · rename_i h
    exact ⟨_, by unfold timeMin; rw [ite_eq_left h]⟩
  · rename_i h
    have hm : timeMin sc.budgetRemaining.word usage = usage := by
      unfold timeMin; exact ite_eq_right h
    rw [hm]
    exact ⟨_, rfl⟩

/-- D5-E: the release of a used-up head never lowers the head's budget. -/
theorem releaseReadyHead_budget_ge (sc : SchedContext) (now : UInt64) :
    (sc.releaseReadyHead now).budgetRemaining.val ≥ sc.budgetRemaining.val := by
  have key : ∀ (n : Nat) (s : SchedContext),
      (SchedContext.releaseReadyHeadN n s now).budgetRemaining.val ≥ s.budgetRemaining.val := by
    intro n
    induction n with
    | zero => intro s; exact Nat.le_refl _
    | succ n ih =>
      intro s
      unfold SchedContext.releaseReadyHeadN
      split
      · rename_i hDue
        have h0 : s.budgetRemaining.val = 0 := by
          simp only [SchedContext.releaseDue, Bool.and_eq_true, beq_iff_eq] at hDue
          exact (Budget.word_eq_zero_iff _).mp hDue.1.1
        omega
      · exact Nat.le_refl _
  exact key _ sc

/-- D5-E: a charge conserves the context's refills: the head and the pending
refills always sum to the same total (`chargeBudget_refillTotal`), so the head
never exceeds that total. -/
theorem chargeBudget_head_le_refillTotal (sc : SchedContext) (start usage now : UInt64)
    (hT : sc.refillTotal < 2 ^ 64) :
    (sc.chargeBudget start usage now).budgetRemaining.val ≤ sc.refillTotal := by
  rw [← sc.chargeBudget_refillTotal start usage now hT]
  unfold SchedContext.refillTotal
  omega

/-- D5-E: a refill released one period after the head it was used from leaves
a dead time of exactly one period: the maximum delay before the context regains
that budget. -/
theorem replenishment_within_period
    (exhaustionTime : UInt64) (period : Period) (eligibleAt : UInt64)
    (hFits : exhaustionTime.toNat + period.val < 2 ^ 64)
    (hEligible : eligibleAt = timeAdd exhaustionTime period.word) :
    eligibleAt.toNat - exhaustionTime.toNat = period.val := by
  subst hEligible
  rw [timeAdd_toNat_of_lt hFits]
  exact Nat.add_sub_cancel_left ..

/-- D5-E: a charge keeps the pending refills within the context's refill limit
(seL4-MCS's `scRefillMax`, set by the configure's `extra_refills`), and so
within their capacity. -/
theorem scheduleUsed_bounded (sc : SchedContext) (a t : UInt64)
    (h : sc.refillSize ≤ sc.refillLimit) :
    (sc.scheduleUsed a t).refillSize ≤ sc.refillLimit ∧
      (sc.scheduleUsed a t).refillSize.toNat ≤ maxReplenishments := by
  have h1 := sc.scheduleUsed_refillSize_le a t h
  have hL := SchedContext.refillLimit_of_pendingErased (sc.scheduleUsed_pendingErased a t)
  rw [hL] at h1
  exact ⟨h1, Nat.le_trans (UInt64.le_iff_toNat_le.mp h1) sc.refillLimit_le⟩

end SeLe4n.Kernel.Liveness
