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
noncomputable def createObject (ist : IntermediateState)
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

/-- **The state `createObject` builds, as the compiled boot builds it.**  Every
read of `st` comes before the insert, so the insert takes the last reference to
the state and writes the object table in place.  The specification's body reads
`st` after the insert (its ghost fields' conditions), which left the table shared
at the insert and copied the whole boot-sized table once per boot object.  The
three arms are `storeObjectImpl`'s: a store that keeps the index and the types
writes the object table alone, a new object's store writes one table at a time
(`storeFresh`), and a store over a present id that changes its kind records the
kind after the insert (`withKindRecorded`, its condition read first). -/
def createObjectState (st : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject) :
    SystemState :=
  if storeLeavesIndexAndTypes st id obj.objectType then withObjectInserted st id obj
  else if storeIsFresh st id then storeFresh st id obj
  else
    let keeps := storeKeepsKind st id obj.objectType
    withKindRecorded (withObjectInserted st id obj) keeps id obj.objectType

/-- `createObjectState` is the state `createObject` builds. -/
theorem createObjectState_eq (ist : IntermediateState) (id : SeLe4n.ObjId) (obj : KernelObject) :
    createObjectState ist.state id obj = (createObject ist id obj).state := by
  have hGet : ist.state.getObject? id = ist.state.objects[id]? := rfl
  unfold createObjectState createObject
  simp only [hGet]
  by_cases h : storeLeavesIndexAndTypes ist.state id obj.objectType = true
  · rw [ite_eq_left h]
    simp only [storeLeavesIndexAndTypes, Bool.and_eq_true] at h
    obtain ⟨-, hKind⟩ := h
    have hKind' := hKind
    unfold storeKeepsKind at hKind'
    cases hO : ist.state.objects[id]? with
    | none => rw [hO] at hKind'; cases hKind'
    | some old => simp only [hKind, Option.isSome_some, ↓reduceIte]; rfl
  · rw [ite_eq_right h]
    by_cases hF : storeIsFresh ist.state id = true
    · rw [ite_eq_left hF]
      simp only [storeIsFresh, Option.isNone_iff_eq_none] at hF
      have hKK : storeKeepsKind ist.state id obj.objectType = false := by
        unfold storeKeepsKind; rw [hF]
      simp only [hF, hKK, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rfl
    · rw [ite_eq_right hF]
      simp only [storeIsFresh, Option.isNone_iff_eq_none] at hF
      obtain ⟨old, hO⟩ := Option.ne_none_iff_exists'.1 hF
      simp only [hO, Option.isSome_some, ↓reduceIte]
      rfl

/-- **The compiled `createObject`**: `createObjectState`, with the builder's
invariant witnesses carried over from the specification through
`createObjectState_eq`. -/
def createObjectImpl (ist : IntermediateState) (id : SeLe4n.ObjId) (obj : KernelObject) :
    IntermediateState where
  state := createObjectState ist.state id obj
  hAllTables := (createObjectState_eq ist id obj) ▸ (createObject ist id obj).hAllTables
  hPerObjectSlots := (createObjectState_eq ist id obj) ▸ (createObject ist id obj).hPerObjectSlots
  hLifecycleConsistent :=
    (createObjectState_eq ist id obj) ▸ (createObject ist id obj).hLifecycleConsistent

@[csimp] theorem createObject_eq_impl : @createObject = @createObjectImpl := by
  funext ist id obj
  have h := createObjectState_eq ist id obj
  cases hC : createObject ist id obj
  simp only [createObjectImpl]
  rw [hC] at h
  subst h
  rfl

end SeLe4n.Model.Builder
