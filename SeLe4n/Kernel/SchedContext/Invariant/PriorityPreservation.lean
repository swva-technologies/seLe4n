-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.SchedContext.PriorityManagement

/-! # D2-G/H/I/J: Priority Management Preservation Theorems

Transport lemmas, frame preservation, and authority non-escalation proofs
for the steps of `setPriorityOnCore` and `setMCPriorityOnCore`.
-/

namespace SeLe4n.Kernel.SchedContext.PriorityManagement

open SeLe4n
open SeLe4n.Model
open SeLe4n.Kernel

-- ============================================================================
-- Transport lemmas — updatePrioritySource
-- ============================================================================

theorem updatePrioritySource_scheduler_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (newPrio : SeLe4n.Priority) :
    (updatePrioritySource st tid tcb newPrio).scheduler = st.scheduler := by
  obtain ⟨_, h⟩ := updatePrioritySource_only_modifies_objects st tid tcb newPrio
  rw [h]

theorem updatePrioritySource_lifecycle_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (newPrio : SeLe4n.Priority) :
    (updatePrioritySource st tid tcb newPrio).lifecycle = st.lifecycle := by
  obtain ⟨_, h⟩ := updatePrioritySource_only_modifies_objects st tid tcb newPrio
  rw [h]

-- ============================================================================
-- Transport lemmas — updatePrioritySource (additional fields)
-- ============================================================================

theorem updatePrioritySource_irqSignalLines_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (newPrio : SeLe4n.Priority) :
    (updatePrioritySource st tid tcb newPrio).irqSignalLines = st.irqSignalLines := by
  obtain ⟨_, h⟩ := updatePrioritySource_only_modifies_objects st tid tcb newPrio
  rw [h]

theorem updatePrioritySource_machine_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (newPrio : SeLe4n.Priority) :
    (updatePrioritySource st tid tcb newPrio).machine = st.machine := by
  obtain ⟨_, h⟩ := updatePrioritySource_only_modifies_objects st tid tcb newPrio
  rw [h]

theorem updatePrioritySource_objectIndex_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (newPrio : SeLe4n.Priority) :
    (updatePrioritySource st tid tcb newPrio).objectIndex = st.objectIndex := by
  obtain ⟨_, h⟩ := updatePrioritySource_only_modifies_objects st tid tcb newPrio
  rw [h]

end SeLe4n.Kernel.SchedContext.PriorityManagement
