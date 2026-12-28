-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.KernelKept.Tail0

/-! # The timer tick, the yield and the release drain keep the ledger

The scheduling steps above the release-queue drain (`drainDueOnCore`, proved
by induction on its fuel in `Tail0.lean`, with the reschedule states):
the replenishment pass, the pending reschedule, the tick charge, the timer
tick, the yield and its dispatch arm. -/

namespace SeLe4n.Kernel.LedgerKept
open SeLe4n.Model SeLe4n.Kernel SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency (CoreId)

set_option maxHeartbeats 600000 in
@[simp] theorem processReplenishmentsDueOnCore_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.processReplenishmentsDueOnCore st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.processReplenishmentsDueOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem processReplenishmentsDueOnCore_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.processReplenishmentsDueOnCore st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.processReplenishmentsDueOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem rescheduleIfPendingOnCore_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.rescheduleIfPendingOnCore st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.rescheduleIfPendingOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem rescheduleIfPendingOnCore_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.rescheduleIfPendingOnCore st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.rescheduleIfPendingOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem timerTickChargeCurrentOnCore_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.timerTickChargeCurrentOnCore st a1 a2).1.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.timerTickChargeCurrentOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem timerTickChargeCurrentOnCore_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.timerTickChargeCurrentOnCore st a1 a2).1.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.timerTickChargeCurrentOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem timerTickOnCore_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.timerTickOnCore st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.timerTickOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem timerTickOnCore_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.timerTickOnCore st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.timerTickOnCore; ledger_pure

set_option maxHeartbeats 600000 in
theorem yieldOnCore_physicalWrites {st st' : SystemState} {a1}
    (h : SeLe4n.Kernel.yieldOnCore st a1 = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.yieldOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (yieldOnCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem yieldOnCore_physicalWritesDrained {st st' : SystemState} {a1}
    (h : SeLe4n.Kernel.yieldOnCore st a1 = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.yieldOnCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (yieldOnCore_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem dispatchYield_physicalWrites {st st' : SystemState} {a0 r0}
    (h : SeLe4n.Kernel.dispatchYield a0 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.dispatchYield at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (dispatchYield_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem dispatchYield_physicalWritesDrained {st st' : SystemState} {a0 r0}
    (h : SeLe4n.Kernel.dispatchYield a0 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.dispatchYield at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (dispatchYield_physicalWritesDrained (by assumption)) ?_)

end SeLe4n.Kernel.LedgerKept
