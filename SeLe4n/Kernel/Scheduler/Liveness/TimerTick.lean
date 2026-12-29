-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Scheduler.Liveness.TraceModel

namespace SeLe4n.Kernel.Liveness

open SeLe4n.Model

-- ============================================================================
-- D5-D: Timer-tick budget monotonicity
-- ============================================================================

/-- D5-D: the tick's charge holds the refills' total (WS-ZA ZA6.4,
`SchedContext.chargeBudget_refillTotal`): what the head loses is scheduled again,
so the context's budget is neither lost nor gained by a tick. -/
theorem chargeBudget_tick_refillTotal (sc : SchedContext) (start now : UInt64)
    (hT : sc.refillTotal < 2 ^ 64) :
    (sc.chargeBudget start 1 now).refillTotal = sc.refillTotal :=
  sc.chargeBudget_refillTotal start 1 now hT

-- ============================================================================
-- D5-F: Time-slice preemption bound
-- ============================================================================

/-- D5-F: Combined preemption bound — for any thread, preemption occurs within
`min(timeSlice, budgetRemaining)` ticks for bound threads, or `timeSlice` ticks
for unbound threads. This is the per-thread preemption interval bound. -/
noncomputable def maxPreemptionInterval (tcb : TCB) (sc? : Option SchedContext) : Nat :=
  match tcb.schedContextBinding, sc? with
  | .unbound, _ => tcb.timeSlice.toNat
  | .bound _, some sc | .donated _ _, some sc =>
    Nat.min tcb.timeSlice.toNat sc.budgetRemaining.val
  | _, none => tcb.timeSlice.toNat

/-- D5-F: `maxPreemptionInterval` for unbound threads equals `timeSlice`. -/
theorem maxPreemptionInterval_unbound (tcb : TCB) (sc? : Option SchedContext)
    (h : tcb.schedContextBinding = .unbound) :
    maxPreemptionInterval tcb sc? = tcb.timeSlice.toNat := by
  simp [maxPreemptionInterval, h]

/-- D5-F: `maxPreemptionInterval` for bound threads with known SchedContext
equals `min(timeSlice, budgetRemaining)`. -/
theorem maxPreemptionInterval_bound (tcb : TCB) (sc : SchedContext)
    (scId : SchedContextId)
    (h : tcb.schedContextBinding = .bound scId) :
    maxPreemptionInterval tcb (some sc) =
    Nat.min tcb.timeSlice.toNat sc.budgetRemaining.val := by
  simp [maxPreemptionInterval, h]

/-- D5-F: `maxPreemptionInterval` is positive when both timeSlice and budget
are positive. Required for WCRT progress argument. -/
theorem maxPreemptionInterval_pos (tcb : TCB) (sc? : Option SchedContext)
    (hTs : tcb.timeSlice > 0)
    (hBudget : ∀ sc, sc? = some sc → sc.budgetRemaining.val > 0) :
    maxPreemptionInterval tcb sc? > 0 := by
  have hTs : tcb.timeSlice.toNat > 0 := UInt64.lt_iff_toNat_lt.mp hTs
  simp only [maxPreemptionInterval]
  match h : tcb.schedContextBinding, sc? with
  | .unbound, _ => exact hTs
  | .bound _, some sc => exact Nat.lt_min.mpr ⟨hTs, hBudget sc rfl⟩
  | .donated _ _, some sc => exact Nat.lt_min.mpr ⟨hTs, hBudget sc rfl⟩
  | .bound _, none => exact hTs
  | .donated _ _, none => exact hTs

end SeLe4n.Kernel.Liveness
