-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.KernelKept.Part8

/-! # Hand-proved scheduling steps that keep the ledger

The release-queue drain, by induction on its fuel, and the reschedule and
scheduling-point states, whose record updates the generic tactic does not
finish (the latter read off `scheduleEffectiveOnCore_eq_state`). -/
namespace SeLe4n.Kernel.LedgerKept
open SeLe4n.Model SeLe4n.Kernel SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency (CoreId)

@[simp] theorem drainDueOnCore_physicalWrites (c : CoreId) (now : UInt64) (f : Nat) (st : SystemState) :
    (SeLe4n.Kernel.drainDueOnCore c now f st).physicalWrites = st.physicalWrites := by
  induction f generalizing st with
  | zero => rfl
  | succ f ih =>
    unfold SeLe4n.Kernel.drainDueOnCore; dsimp only
    split
    · rfl
    split
    · rw [ih]; simp
    · rfl

@[simp] theorem drainDueOnCore_physicalWritesDrained (c : CoreId) (now : UInt64) (f : Nat) (st : SystemState) :
    (SeLe4n.Kernel.drainDueOnCore c now f st).physicalWritesDrained = st.physicalWritesDrained := by
  induction f generalizing st with
  | zero => rfl
  | succ f ih =>
    unfold SeLe4n.Kernel.drainDueOnCore; dsimp only
    split
    · rfl
    split
    · rw [ih]; simp
    · rfl

@[simp] theorem rescheduleNoCandidateOnCore_physicalWrites (st : SystemState) (c : CoreId) :
    (SeLe4n.Kernel.rescheduleNoCandidateOnCore st c).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.rescheduleNoCandidateOnCore
  split <;> simp only [parkUnfundedHeadOnCore_physicalWrites, dropCurrentOnCore_physicalWrites]

@[simp] theorem rescheduleNoCandidateOnCore_physicalWritesDrained (st : SystemState) (c : CoreId) :
    (SeLe4n.Kernel.rescheduleNoCandidateOnCore st c).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.rescheduleNoCandidateOnCore
  split <;> simp only [parkUnfundedHeadOnCore_physicalWritesDrained, dropCurrentOnCore_physicalWritesDrained]

@[simp] theorem scheduleEffectiveOnCoreState_physicalWrites (st : SystemState) (c : CoreId) :
    (SeLe4n.Kernel.scheduleEffectiveOnCoreState st c).physicalWrites = st.physicalWrites :=
  scheduleEffectiveOnCore_physicalWrites (SeLe4n.Kernel.scheduleEffectiveOnCore_eq_state st c)

@[simp] theorem scheduleEffectiveOnCoreState_physicalWritesDrained (st : SystemState) (c : CoreId) :
    (SeLe4n.Kernel.scheduleEffectiveOnCoreState st c).physicalWritesDrained = st.physicalWritesDrained :=
  scheduleEffectiveOnCore_physicalWritesDrained (SeLe4n.Kernel.scheduleEffectiveOnCore_eq_state st c)

@[simp] theorem handleRescheduleOnCoreState_physicalWrites (st : SystemState) (c : CoreId) :
    (SeLe4n.Kernel.handleRescheduleOnCoreState st c).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.handleRescheduleOnCoreState; dsimp only
  split
  · simp
  split
  · split
    · split
      · show (SeLe4n.Kernel.restoreIncomingContextOnCoreUnlessCurrent _ c _).physicalWrites = _
        simp
      · simp
    · simp
  · simp

@[simp] theorem handleRescheduleOnCoreState_physicalWritesDrained (st : SystemState) (c : CoreId) :
    (SeLe4n.Kernel.handleRescheduleOnCoreState st c).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.handleRescheduleOnCoreState; dsimp only
  split
  · simp
  split
  · split
    · split
      · show (SeLe4n.Kernel.restoreIncomingContextOnCoreUnlessCurrent _ c _).physicalWritesDrained = _
        simp
      · simp
    · simp
  · simp

end SeLe4n.Kernel.LedgerKept
