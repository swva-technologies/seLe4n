-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.IntermediateState
import SeLe4n.Kernel.Scheduler.RunQueueLinkFrame
import SeLe4n.Kernel.InformationFlow.TaintPropagation

/-!
# Q3-B: Builder Operations — Invariant-Preserving State Construction

Builder operations apply targeted state mutations to an `IntermediateState`,
each carrying forward all four invariant witnesses. These are the only
sanctioned way to construct a non-empty `IntermediateState` during boot.

Each operation is a pure function `IntermediateState → IntermediateState`.
-/

namespace SeLe4n.Model.Builder

open SeLe4n.Kernel.RobinHood
open SeLe4n.Kernel.Concurrency (bootCoreId)
open SeLe4n.Model

-- ============================================================================
-- Helper: allTablesInvExtK decomposition/recomposition
-- ============================================================================

-- The named projections of `allTablesInvExtK` live beside it
-- (`SystemState.allTablesInvExtK.objects`,
-- `.objectTypes`, `.objectIndexSet`), so no proof here
-- counts conjuncts: a table added to or removed from the bundle shifts no
-- reader (WS-ZA ZA5.9 removed the service registry's, the registry being the
-- endpoints' records since; WS-SX SX53.3 part 3.7.4.2 the interface
-- registry's, the registry being a sorted array that carries its own order).

-- ============================================================================
-- Q3-B.4: createObject — simplified boot-time object creation
-- ============================================================================

/-- Q3-B + T2-K (M-BLD-1): Insert a kernel object into the builder state
during boot.

This is a simplified builder-phase operation that inserts the object into the
store, updates lifecycle `objectTypes` metadata, and maintains `objectIndex`
and `objectIndexSet` for consistency with runtime `storeObject` semantics.
Like the runtime `storeObject`, it binds no ASID (VSpace ASID registration is
separate).

Every CNode keeps its slots unique by construction (`perObjectSlotsInvariant_holds`),
so the insert needs no precondition. -/
def createObject (ist : IntermediateState)
    (id : SeLe4n.ObjId) (obj : KernelObject) : IntermediateState where
  state := {
    ist.state with
      objects := ist.state.objects.insert id obj
      -- T2-K / WS-UC UC2: the ghost bookkeeping, written as `storeObject` writes it
      objectIndexGhost :=
        if (ist.state.getObject? id).isSome then ist.state.objectIndexGhost
        else SeLe4n.Erased.mk (id :: ist.state.objectIndex)
      objectIndexSetGhost :=
        if (ist.state.getObject? id).isSome then ist.state.objectIndexSetGhost
        else SeLe4n.Erased.mk (ist.state.objectIndexSet.insert id)
      lifecycle :=
        if storeKeepsKind ist.state id obj.objectType then ist.state.lifecycle
        else { objectTypesGhost :=
          SeLe4n.Erased.mk (ist.state.lifecycle.objectTypes.insert id obj.objectType) }
  }
  hAllTables := ObjectStore.invExtK_insert _ _ _ ist.hAllTables.objects
  hPerObjectSlots := perObjectSlotsInvariant_holds _
  hLifecycleConsistent := by
    obtain ⟨st', hS⟩ := storeObject_isOk ist.state id obj
    have h := storeObject_preserves_bookkeepingAgreesUnbounded _ _ _ _ ist.hLifecycleConsistent
      ist.hAllTables.objects.1 hS
    unfold storeObject at hS; cases hS
    exact ⟨h.index, h.nodup, h.indexSet, h.types, ⟨h.presized.objectsBootSized⟩⟩

end SeLe4n.Model.Builder
