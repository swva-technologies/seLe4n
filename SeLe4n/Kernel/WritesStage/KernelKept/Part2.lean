-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.KernelKept.Part1

/-! # Kernel steps that record no physical write, part 2

Continues `KernelKept/Part1.lean`; see `KernelKept/Part1.lean`. -/

namespace SeLe4n.Kernel.LedgerKept
open SeLe4n.Model SeLe4n.Kernel SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency (CoreId)

set_option maxHeartbeats 600000 in
@[simp] theorem replenishOnCore_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.replenishOnCore st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.replenishOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem replenishOnCore_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.replenishOnCore st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.replenishOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem spendBudgetOnCore_physicalWrites (st : SystemState) (a1 a2 a3 a4 a5 a6 a7) :
    (SeLe4n.Kernel.spendBudgetOnCore st a1 a2 a3 a4 a5 a6 a7).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.spendBudgetOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem spendBudgetOnCore_physicalWritesDrained (st : SystemState) (a1 a2 a3 a4 a5 a6 a7) :
    (SeLe4n.Kernel.spendBudgetOnCore st a1 a2 a3 a4 a5 a6 a7).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.spendBudgetOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cancelYieldFrom_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.cancelYieldFrom st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cancelYieldFrom; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cancelYieldFrom_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.cancelYieldFrom st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cancelYieldFrom; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cancelYieldTo_physicalWrites (st : SystemState) (a1) :
    (SeLe4n.Kernel.cancelYieldTo st a1).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.cancelYieldTo; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem cancelYieldTo_physicalWritesDrained (st : SystemState) (a1) :
    (SeLe4n.Kernel.cancelYieldTo st a1).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.cancelYieldTo; ledger_pure

-- SKIP clearStashStage ['MISSING']

set_option maxHeartbeats 600000 in
theorem clearWokenReceiverStash_physicalWrites {st st' : SystemState} {a0 r0}
    (h : SeLe4n.Kernel.clearWokenReceiverStash a0 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.clearWokenReceiverStash at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (clearWokenReceiverStash_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem clearWokenReceiverStash_physicalWritesDrained {st st' : SystemState} {a0 r0}
    (h : SeLe4n.Kernel.clearWokenReceiverStash a0 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.clearWokenReceiverStash at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (clearWokenReceiverStash_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
@[simp] theorem schedContextBindPerform_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.SchedContextOps.schedContextBindPerform st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextBindPerform; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem schedContextBindPerform_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.SchedContextOps.schedContextBindPerform st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.SchedContextOps.schedContextBindPerform; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem maybeDonateSchedContext_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.maybeDonateSchedContext st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.maybeDonateSchedContext; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem maybeDonateSchedContext_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.maybeDonateSchedContext st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.maybeDonateSchedContext; ledger_pure

end SeLe4n.Kernel.LedgerKept
