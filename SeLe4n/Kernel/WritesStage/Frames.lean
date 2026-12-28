-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.Message
import SeLe4n.Kernel.IPC.Invariant.CancelAllFrame

/-! # Whole-state frames append nothing

The frame relations the scheduler and IPC proofs already carry say that a step
rewrites at most a few named components and leaves every other one as it was;
the ledger is never among the named ones, so every such step appends nothing. -/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

namespace WritesStage

variable {P : PhysicalWrite → Prop} {k : Nat} {st st' : SystemState}

/-- A step that rewrites at most the object store and the scheduler appends
nothing. -/
theorem of_onlyObjectsSchedulerDiffer (h : SystemState.onlyObjectsSchedulerDiffer st' st) :
    WritesStage P k st st' := by
  have e := h.eq
  exact of_ledger_eq (by rw [e]) (by rw [e])

/-- A step that rewrites at most the object store, the scheduler and the cores'
owner and residency records appends nothing. -/
theorem of_onlyObjectsSchedulerCoreHoldsDiffer (h : onlyObjectsSchedulerCoreHoldsDiffer st' st) :
    WritesStage P k st st' :=
  of_ledger_eq (by rw [h]) (by rw [h])

end WritesStage

end SeLe4n.Kernel
