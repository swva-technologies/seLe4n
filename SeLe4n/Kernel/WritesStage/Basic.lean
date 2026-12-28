-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.HardwareTables

/-! # The physical writes a step appends

`SystemState.pendingPhysicalWrites` is the ghost list of the writes a commit owes
the hardware, in record order; the exit hands it to the HAL and drains it.  A
`WritesStage P k` is a step that appends at most `k` writes to that list, each
satisfying `P`, and changes nothing else about it.  Stages compose
(`WritesStage.trans`, the counts adding), so a kernel entry's statement is the
composition of its steps'.

Two uses share the one family: with `P` true the count bounds the ledger a
commit fills (the buffer provisioned at boot holds `ledgerCapacity` entries),
and with `P` a confinement predicate read at the entry's start state it says
where every write lands.  `P` is fixed across the steps of an entry: a
predicate that reads a state reads the entry's start state, closed over by the
caller.

A step that records nothing keeps the ledger and its drained flag
(`WritesStage.of_ledger_eq`); a recording step appends exactly the list it
records (`WritesStage.recordPhysicalWrites`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

/-- **A step that appends at most `k` physical writes, each satisfying `P`**:
the writes owed after the step are those owed before it followed by the
appended ones. -/
def WritesStage (P : PhysicalWrite → Prop) (k : Nat) (st st' : SystemState) : Prop :=
  ∃ ws : List PhysicalWrite, st'.pendingPhysicalWrites = st.pendingPhysicalWrites ++ ws ∧
    ws.length ≤ k ∧ ∀ w ∈ ws, P w

namespace WritesStage

variable {P : PhysicalWrite → Prop} {k k' : Nat} {st st' st'' : SystemState}

/-- **The frame**: a step that keeps the ledger and its drained flag appends
nothing. -/
theorem of_ledger_eq (hL : st'.physicalWrites = st.physicalWrites)
    (hD : st'.physicalWritesDrained = st.physicalWritesDrained) : WritesStage P k st st' :=
  ⟨[], by simp [SystemState.pendingPhysicalWrites, hL, hD], Nat.zero_le _, by simp⟩

/-- A step that keeps the owed list appends nothing. -/
theorem of_pending_eq (h : st'.pendingPhysicalWrites = st.pendingPhysicalWrites) :
    WritesStage P k st st' :=
  ⟨[], by simp [h], Nat.zero_le _, by simp⟩

end WritesStage

end SeLe4n.Kernel
