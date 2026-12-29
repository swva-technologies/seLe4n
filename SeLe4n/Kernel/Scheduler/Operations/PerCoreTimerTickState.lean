-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Scheduler.Operations.PerCoreTickCbsPreservation

/-!
# The timer tick's state forms

The per-core timer tick (`perCoreTimerTickStep`, `perCoreTimerTickStepWithClockAdvance`)
is total, as seL4's `timerTick` is (WS-ZA ZA6.2): its scheduling points — the
dispatch (`scheduleEffectiveOnCore_eq_state`), the local reschedule
(`handleRescheduleSgiOnCore_eq_state`) and the domain accounting
(`scheduleDomainOnCore_eq_state`) — never refuse, and a current thread or a
bound context the store does not hold is charged nothing.  So the compiled step
(`perCoreTimerTickStepWithClockAdvanceImpl`,
`perCoreTimerTickStepWithClockAdvance_eq_impl`) keeps no pre-state: it reads the
reschedule flags before the tick, writes the state in place, and reads the clock
flag off the pre-state before the tick (`tickMovesClock`).  The tick's own compiled
form, the drain's (`processReplenishmentsDueOnCore_eq_impl`), is registered in `Core.lean` ahead of `timerTickOnCore`, since a `@[csimp]`
reaches only code compiled after it.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (numCores CoreId SgiKind bootCoreId)

/-- The dispatch leaves the clock where it was. -/
theorem scheduleEffectiveOnCoreState_machine_timer (st : SystemState) (c : CoreId) :
    (scheduleEffectiveOnCoreState st c).machine.timer = st.machine.timer :=
  scheduleEffectiveOnCore_machine_timer st c _ (scheduleEffectiveOnCore_eq_state st c)

-- ============================================================================
-- §2  The domain accounting never refuses
-- ============================================================================

/-- The domain accounting leaves the clock where it was. -/
theorem scheduleDomainOnCoreState_machine_timer (st : SystemState) (c : CoreId) :
    (scheduleDomainOnCoreState st c).machine.timer = st.machine.timer := by
  unfold scheduleDomainOnCoreState
  split
  · rfl
  · split
    · rw [scheduleEffectiveOnCoreState_machine_timer,
        switchDomainOnCore_machine st c _ (switchDomainOnCore_eq_state st c)]
    · rfl

-- ============================================================================
-- §3  The step
-- ============================================================================

theorem tickClockedState_machine_timer (st : SystemState) (c : CoreId) :
    (tickClockedState st c).machine.timer =
      if c = bootCoreId then timeAdd st.machine.timer 1 else st.machine.timer := by
  unfold tickClockedState; split
  · exact tick_timer_succ st.machine
  · rfl

/-- The step's commit moves the clock exactly as the clock advance does. -/
theorem perCoreTimerTickPost_machine_timer (st : SystemState) (c : CoreId) :
    (perCoreTimerTickPost st c).machine.timer =
      if c = bootCoreId then timeAdd st.machine.timer 1 else st.machine.timer := by
  unfold perCoreTimerTickPost
  rw [scheduleDomainOnCoreState_machine_timer, timerTickOnCore_machine_timer_eq,
    tickClockedState_machine_timer]

/-- One more tick moves the clock unless it stands at its last word. -/
theorem timeAdd_one_bne (t : UInt64) :
    (timeAdd t 1 != t) = (t != 0xFFFFFFFFFFFFFFFF) := by
  have ht := t.toNat_lt
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, bne_iff_ne, Ne, Ne, ← UInt64.toNat_inj, ← UInt64.toNat_inj, timeAdd_toNat]
  show ¬ min (t.toNat + 1) (2 ^ 64 - 1) = t.toNat ↔ ¬ t.toNat = 18446744073709551615
  omega

/-- Whether core `c`'s tick advances the shared clock: the boot core's does,
until the clock stands at its last word.  Out of line, so the pre-state is read
before the tick writes it in place. -/
@[noinline] def tickMovesClock (st : SystemState) (c : CoreId) : Bool :=
  decide (c = bootCoreId) && st.machine.timer != 0xFFFFFFFFFFFFFFFF

/-- WS-ZA ZA6.1/ZA6.2: the compiled `perCoreTimerTickStepWithClockAdvance`.  The
tick never refuses, so no pre-state is kept for a refusal: the step snapshots the
flags (`reschedulePendingSnapshot`, a call the compiler does not sink), runs the
tick and the domain accounting over the state in place, and reads the clock flag
off the pre-state before the tick (`tickMovesClock`) instead of comparing two
states.
The core's number is tested and read on the word (`wordLtNat`,
`wordToNatSmall`), so no number is built from the full-width word.
Proven equal (`perCoreTimerTickStepWithClockAdvance_eq_impl`). -/
@[inline] def perCoreTimerTickStepWithClockAdvanceImpl (st : SystemState) (coreId : UInt64) :
    (PerCoreFlags × Bool) × SystemState :=
  if hc : wordLtNat coreId numCores = true then
    let c : CoreId := ⟨wordToNatSmall coreId, by
      have := (wordLtNat_iff _ _).mp hc
      rw [wordToNatSmall_eq (by have := SeLe4n.Kernel.Concurrency.numCores_lt_word32; omega)]; exact this⟩
    let pending0 := reschedulePendingSnapshot st
    let moves := tickMovesClock st c
    let st' := perCoreTimerTickPost st c
    ((pending0.raised st'.scheduler.reschedulePending, moves), st')
  else ((PerCoreFlags.none, false), st)

@[csimp] theorem perCoreTimerTickStepWithClockAdvance_eq_impl :
    @perCoreTimerTickStepWithClockAdvance = @perCoreTimerTickStepWithClockAdvanceImpl := by
  funext st coreId
  unfold perCoreTimerTickStepWithClockAdvance perCoreTimerTickStepWithClockAdvanceImpl
  by_cases hc : coreId.toNat < numCores
  · have hw : wordLtNat coreId numCores = true := (wordLtNat_iff _ _).mpr hc
    have hs : wordToNatSmall coreId = coreId.toNat :=
      wordToNatSmall_eq (by have := SeLe4n.Kernel.Concurrency.numCores_lt_word32; omega)
    rw [dite_eq_left hw, perCoreTimerTickStep_valid_core st coreId hc]
    simp only [hs]
    simp only [perCoreTimerTickPost_machine_timer, reschedulePendingSnapshot,
      tickMovesClock]
    by_cases hb : (⟨coreId.toNat, hc⟩ : CoreId) = bootCoreId
    · have hMax := timeAdd_one_bne st.machine.timer
      simp [hb, hMax]
    · simp [hb]
  · rw [dite_eq_right (fun h => hc ((wordLtNat_iff _ _).mp h)),
      perCoreTimerTickStep_invalid_core st coreId hc]
    simp

end SeLe4n.Kernel
