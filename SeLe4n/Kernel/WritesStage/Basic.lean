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

/-- A step that leaves the state as it was appends nothing. -/
theorem refl (P : PhysicalWrite → Prop) (k : Nat) (st : SystemState) : WritesStage P k st st :=
  ⟨[], by simp, Nat.zero_le _, by simp⟩

/-- **Stages compose**: the appended writes are the first step's then the
second's, and their counts add. -/
theorem trans (h₁ : WritesStage P k st st') (h₂ : WritesStage P k' st' st'') :
    WritesStage P (k + k') st st'' := by
  obtain ⟨ws₁, e₁, l₁, p₁⟩ := h₁
  obtain ⟨ws₂, e₂, l₂, p₂⟩ := h₂
  refine ⟨ws₁ ++ ws₂, by rw [e₂, e₁, List.append_assoc], ?_, ?_⟩
  · rw [List.length_append]; omega
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact p₁ w hw
    · exact p₂ w hw

/-- A bound that holds holds for any larger count. -/
theorem mono (h : WritesStage P k st st') (hk : k ≤ k') : WritesStage P k' st st' := by
  obtain ⟨ws, e, l, p⟩ := h
  exact ⟨ws, e, Nat.le_trans l hk, p⟩

/-- A stage whose writes satisfy `P` is a stage for anything `P` implies. -/
theorem weaken {Q : PhysicalWrite → Prop} (h : WritesStage P k st st') (hPQ : ∀ w, P w → Q w) :
    WritesStage Q k st st' := by
  obtain ⟨ws, e, l, p⟩ := h
  exact ⟨ws, e, l, fun w hw => hPQ w (p w hw)⟩

/-- **The frame**: a step that keeps the ledger and its drained flag appends
nothing. -/
theorem of_ledger_eq (hL : st'.physicalWrites = st.physicalWrites)
    (hD : st'.physicalWritesDrained = st.physicalWritesDrained) : WritesStage P k st st' :=
  ⟨[], by simp [SystemState.pendingPhysicalWrites, hL, hD], Nat.zero_le _, by simp⟩

/-- A step that keeps the owed list appends nothing. -/
theorem of_pending_eq (h : st'.pendingPhysicalWrites = st.pendingPhysicalWrites) :
    WritesStage P k st st' :=
  ⟨[], by simp [h], Nat.zero_le _, by simp⟩

/-- An equal state is the same stage. -/
theorem of_eq (h : st' = st) : WritesStage P k st st' := h ▸ refl P k st

/-- **Recording a list appends that list.** -/
theorem recordPhysicalWrites (st : SystemState) (ws : List PhysicalWrite)
    (hLen : ws.length ≤ k) (hP : ∀ w ∈ ws, P w) :
    WritesStage P k st (Architecture.recordPhysicalWrites st ws) :=
  ⟨ws, Architecture.recordPhysicalWrites_pending st ws, hLen, hP⟩

end WritesStage

end SeLe4n.Kernel
