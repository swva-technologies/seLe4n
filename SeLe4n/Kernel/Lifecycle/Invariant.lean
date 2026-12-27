-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Operations
import SeLe4n.Kernel.Lifecycle.Operations.UntypedRegionReset
import SeLe4n.Kernel.Lifecycle.Invariant.SuspendPreservation

/-!
# Lifecycle Invariant Preservation Proofs

This module contains invariant definitions and preservation theorems for the
lifecycle (object retype) subsystem: the identity/aliasing invariant over the
object-type metadata, the untyped-memory invariants, and their preservation
through retype and scrub.

## Proof scope qualification (F-16)

**Substantive preservation theorems** (high assurance — prove invariant preservation
over *changed* state after a *successful* operation):
- `untypedStage_preserves_lifecycleInvariantBundle`
- `untypedStage_preserves_untypedMemoryInvariant`

## `v0.35.78`: the capability-reference family is retired

Until `v0.35.78` this module carried a second layer — `lifecycleCapabilityRefExact`,
`lifecycleCapabilityRefObjectTargetBacked`, `lifecycleCapabilityRefReplyCapBacked`,
`lifecycleCapabilityRefObjectTargetTypeAligned`,
`lifecycleCapabilityRefNoTypeAliasConflict`, and the bundles
`lifecycleCapabilityReferenceInvariant`, `lifecycleStaleReferenceExclusionInvariant`
and `lifecycleIdentityStaleReferenceInvariant` built over them — every one stated
through `SystemState.lookupCapabilityRefMeta`, the "lifecycle metadata view" of a
capability slot's target.  That reader was *defined* as
`(lookupSlotCap st ref).map Capability.target`, a read of the object store, so
each predicate in the layer was a tautology (exactness: `x = x`; backing: a slot
that resolves resolves; type alignment and alias-freedom: instances of
`objectTypeMetadataConsistent` and of the determinism of a lookup) and every
theorem *about* the layer consumed no hypothesis.  The table the reader was named
for (`LifecycleMetadata.capabilityRefs`) is retired with it — see
`Model/State.lean` — and the one substantive fact the layer had restated,
reply-cap backing, is owned where it always was: the capability layer's
step-preserved `replyCapPointsToValidReply`.  The lifecycle bundle is therefore
its identity/aliasing layer, and a conjunct added to it is one this module can
preserve rather than one it can only restate.

All theorems in this module are substantive: they prove invariant preservation
over state modified by successful retype operations. There are no error-case
preservation theorems in this module.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- M4-A step-3 identity invariant: lifecycle object-type metadata exactly tracks
object-store identity typing for each object id. -/
def lifecycleIdentityTypeExact (st : SystemState) : Prop :=
  SystemState.objectTypeMetadataConsistent st

/-- Identity/aliasing bundle used by lifecycle proofs before capability-reference composition.

AN4-B (H-03): the previous formulation conjoined
`lifecycleIdentityNoTypeAliasConflict` (a tautology derivable from
`lifecycleIdentityTypeExact` — the same deterministic lookup cannot return
two different values). The redundant predicate has been removed; the bundle
is now a bare alias for `lifecycleIdentityTypeExact`. Legacy destructures
should project `hIdAlias` directly as the identity witness. -/
abbrev lifecycleIdentityAliasingInvariant (st : SystemState) : Prop :=
  lifecycleIdentityTypeExact st

/-- Full lifecycle invariant bundle for M4-A step-3.  Since `v0.35.78` it is the
identity/aliasing layer alone — the capability-reference layer it was conjoined
with was a family of tautologies (see the module docstring) — and it keeps its
name as the lifecycle subsystem's bundle: `proofLayerInvariantBundle` names
it, and a conjunct the subsystem earns joins it here. -/
def lifecycleInvariantBundle (st : SystemState) : Prop :=
  lifecycleIdentityAliasingInvariant st

-- AN4-B (H-03): `lifecycleIdentityNoTypeAliasConflict_of_exact` was the
-- implication witness bridging `lifecycleIdentityTypeExact` to the deleted
-- `lifecycleIdentityNoTypeAliasConflict` predicate. Because the redundant
-- predicate has been removed, the implication's target has disappeared and the
-- theorem is no longer needed. Proof-chain consumers now reason directly from
-- `lifecycleIdentityTypeExact`.

-- ============================================================================
-- WS-F2 / WS-ZA ZA5.4 part 13: Untyped Memory Model Invariants
-- ============================================================================

/-- WS-ZA ZA5.4 part 13: **free-index invariant** — every capability naming an
untyped holds a free index within the untyped's region.  The index is the
capability's (`Capability.freeIndex`, seL4's `capFreeIndex`), so the invariant
is stated over the slots that hold capabilities (`SystemState.slotCapAt`), as
seL4's `untyped_inc` is. -/
def untypedFreeIndexInvariant (st : SystemState) : Prop :=
  ∀ (r : SlotRef) (cap : Capability) (oid : SeLe4n.ObjId) (ut : UntypedObject),
    st.slotCapAt r = some cap → cap.target = .object oid →
    st.objects[oid]? = some (KernelObject.untyped ut) →
    ut.freeIndexValid cap.freeIndex

/-- WS-F2 / WS-ZA ZA5.4 part 13: **children-bounds invariant** — every child
carved from an untyped (`CarveRecords.kids`) lies below the free index of every capability naming
it, so a carve at a capability's index lands on memory nothing carved holds. -/
def untypedChildrenBoundsInvariant (st : SystemState) : Prop :=
  ∀ (r : SlotRef) (cap : Capability) (oid : SeLe4n.ObjId) (ut : UntypedObject),
    st.slotCapAt r = some cap → cap.target = .object oid →
    st.objects[oid]? = some (KernelObject.untyped ut) →
    UntypedChild.Below (st.cdt.carves.kids oid) cap.freeIndex

/-- WS-ZA ZA5.4 part 13: **sole-carver invariant** — of two slots naming one
untyped, one holds a full capability (its index at the region's end), so at most
one capability can carve from an untyped.  It is what a derivation keeps by
setting its untyped source full (seL4's `setUntypedCapAsFull`), and what makes
a carve through one capability unable to overlap a carve through another. -/
def untypedSoleCarverInvariant (st : SystemState) : Prop :=
  ∀ (r₁ r₂ : SlotRef) (cap₁ cap₂ : Capability) (oid : SeLe4n.ObjId) (ut : UntypedObject),
    r₁ ≠ r₂ → st.slotCapAt r₁ = some cap₁ → st.slotCapAt r₂ = some cap₂ →
    cap₁.target = .object oid → cap₂.target = .object oid →
    st.objects[oid]? = some (KernelObject.untyped ut) →
    cap₁.freeIndex = ut.regionSize ∨ cap₂.freeIndex = ut.regionSize

/-- WS-F2: Untyped children non-overlap invariant — no two child allocations
within the same untyped region overlap in their address ranges. -/
def untypedChildrenNonOverlapInvariant (st : SystemState) : Prop :=
  ∀ oid : SeLe4n.ObjId, UntypedChild.NonOverlap (st.cdt.carves.kids oid)

/-- WS-F2: Untyped children unique-id invariant — children within each untyped
have distinct object identities. -/
def untypedChildrenUniqueIdsInvariant (st : SystemState) : Prop :=
  ∀ oid : SeLe4n.ObjId, UntypedChild.UniqueIds (st.cdt.carves.kids oid)

/-- WS-F2: Combined untyped memory well-formedness invariant. -/
def untypedMemoryInvariant (st : SystemState) : Prop :=
  untypedFreeIndexInvariant st ∧
  untypedChildrenBoundsInvariant st ∧
  untypedSoleCarverInvariant st ∧
  untypedChildrenNonOverlapInvariant st ∧
  untypedChildrenUniqueIdsInvariant st

/-- WS-F2: The default (empty) state satisfies the untyped memory invariant
because it holds no untyped and records no carve. -/
theorem default_systemState_untypedMemoryInvariant :
    untypedMemoryInvariant (default : SystemState) := by
  have hNone : ∀ oid : SeLe4n.ObjId, (default : SystemState).objects[oid]? = none :=
    SystemState.default_objects_getElem?
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ oid _ _ _ hObj; rw [hNone] at hObj; cases hObj
  · intro _ _ oid _ _ _ hObj; rw [hNone] at hObj; cases hObj
  · intro _ _ _ _ oid _ _ _ _ _ _ hObj; rw [hNone] at hObj; cases hObj
  · intro oid
    show UntypedChild.NonOverlap (CapDerivationTree.empty.carves.kids oid)
    rw [CapDerivationTree.empty_carves]; exact UntypedChild.nonOverlap_nil
  · intro oid
    show UntypedChild.UniqueIds (CapDerivationTree.empty.carves.kids oid)
    rw [CapDerivationTree.empty_carves]; exact UntypedChild.uniqueIds_nil

/-- A successful `cspaceLookupSlot` is a slot lookup that found the capability. -/
theorem cspaceLookupSlot_ok_lookupSlotCap {st st' : SystemState} {addr : CSpaceAddr}
    {cap : Capability} (h : cspaceLookupSlot addr st = .ok (cap, st')) :
    SystemState.lookupSlotCap st addr = some cap := by
  unfold cspaceLookupSlot at h
  cases hq : SystemState.lookupSlotCap st addr with
  | none => rw [hq] at h; exfalso; revert h; dsimp only; split <;> simp
  | some c =>
    rw [hq] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.1]

/-- A free-index write preserves the object-type metadata. -/
theorem setCapFreeIndex_preserves_objectTypeMetadataConsistent {st : SystemState}
    {addr : CSpaceAddr} {idx : Nat} (h : SystemState.objectTypeMetadataConsistent st)
    (hInv : st.objects.invExt) :
    SystemState.objectTypeMetadataConsistent (setCapFreeIndex st addr idx) := by
  cases hO : st.objects[addr.cnode]? with
  | some o =>
    cases o with
    | cnode cn =>
      exact storeObject_preserves_objectTypeMetadataConsistent _ _ _ _ h hInv
        (setCapFreeIndex_eq_storeObject hO)
    | _ => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]; exact h
  | none => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]; exact h

/-- WS-F2: The carve's untyped stage (`UntypedStage`) preserves lifecycle metadata consistency.
The child's store and the free-index write maintain metadata. -/
theorem untypedStage_preserves_objectTypeMetadataConsistent
    (st st' : SystemState)
    (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject)
    (allocSize : Nat)
    (hMeta : SystemState.objectTypeMetadataConsistent st)
    (hObjInv : st.objects.invExt)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    SystemState.objectTypeMetadataConsistent st' := by
  rcases untypedStage_ok_decompose st st' authority untypedId childId newObj allocSize hStep with
    ⟨_ut, _cap, stCh, _hObj, _hNotDev, _hAllocSz, _hLookup, _hAuth, _hAlloc, hStoreChild, rfl⟩
  have hMetaCh := storeObject_preserves_objectTypeMetadataConsistent st stCh childId newObj
    hMeta hObjInv hStoreChild
  exact setCapFreeIndex_preserves_objectTypeMetadataConsistent hMetaCh
    (storeObject_preserves_objects_invExt _ _ _ _ hObjInv hStoreChild)

/-- WS-F2: The carve's untyped stage (`UntypedStage`) preserves the full lifecycle invariant bundle. -/
theorem untypedStage_preserves_lifecycleInvariantBundle
    (st st' : SystemState)
    (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject)
    (allocSize : Nat)
    (hInv : lifecycleInvariantBundle st)
    (hObjInv : st.objects.invExt)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    lifecycleInvariantBundle st' :=
  untypedStage_preserves_objectTypeMetadataConsistent
    st st' authority untypedId childId newObj allocSize hInv hObjInv hStep

/-- WS-ZA ZA5.4 parts 36 and 41: **a capability to an untyped whose slot has no
derivation child is its untyped's sole carver** — every *other* capability to
the untyped is full.  It lies on one descent with the childless slot
(`TreeShapeOver.chainLinear`), not below it (the slot has no child), so above it,
and a capability that is not full has no capability to its untyped below it
(`TreeShapeOver.notFullLeaf`).  The reset and the carve that resets both read it. -/
theorem untypedOthersFull_of_childless {st : SystemState} {src : SlotRef} {cap : Capability}
    {u0 : SeLe4n.ObjId} {ut0 : UntypedObject}
    (hFI : untypedFreeIndexInvariant st) (hShape : SystemState.CapTreeShape st)
    (hSlot : st.slotCapAt src = some cap) (hT : cap.target = .object u0)
    (hU0 : st.objects[u0]? = some (KernelObject.untyped ut0))
    (hNil : st.cdt.childrenOf src = []) :
    ∀ r c, r ≠ src → st.slotCapAt r = some c → c.target = .object u0 →
      c.freeIndex = ut0.regionSize := by
  have hU : st.getUntyped? u0 = some ut0 := (SystemState.getUntyped?_eq_some_iff st u0 ut0).mpr hU0
  intro r c hNe hP hTc
  refine Classical.byContradiction fun hNF => ?_
  have hlt : c.freeIndex < ut0.regionSize :=
    Nat.lt_of_le_of_ne (hFI r c u0 ut0 hP hTc hU0) hNF
  have hUr : SystemState.untypedCapAt st.slotCapAt st.getUntyped? r u0 :=
    ⟨c, hP, hTc, by rw [hU]; simp⟩
  have hUs : SystemState.untypedCapAt st.slotCapAt st.getUntyped? src u0 :=
    ⟨cap, hSlot, hT, by rw [hU]; simp⟩
  rcases hShape.chainLinear u0 r _ hUr hUs with e | e | e
  · exact hNe e
  · exact hShape.notFullLeaf r c u0 ut0 id hP hTc hU hlt _ e hUs
  · exact CapDerivationTree.CdtChildReachable.not_of_childless hNil e

/-- WS-ZA ZA5.4 part 41: **a reset hands no memory out twice** — an untyped
whose capability has no derivation child, in an id range with no stranded object
(`retypeResetAdmitted`), has nothing carved out of it: every object it records
that some slot names lies below the capability in the tree
(`TreeShapeOver.lost_of_leaf`), and every one no slot names has its range marked
(`carvesPooled.not_lost`). -/
theorem kids_nil_of_reset {st : SystemState} {src : SlotRef} {u : SeLe4n.ObjId}
    (hShape : SystemState.CapTreeShape st)
    (hPools : carvesPooled st.cdt.carves st.idPools fun _ => False)
    (hSrc : SystemState.untypedCapAt st.slotCapAt st.getUntyped? src u)
    (hNil : st.cdt.childrenOf src = []) (hS : strandedAt st.idPools u = false) :
    st.cdt.carves.kids u = [] :=
  CarveRecords.kids_eq_nil_of_not_recordsChild fun _ hx =>
    hPools.not_lost hS hx (hShape.lost_of_leaf hSrc hNil hx)

/-- WS-H2/B-5: Across the carve's untyped stage, `childId ≠ untypedId`: the
child id is fresh (`carveIdFresh`) and the untyped's id holds the untyped. -/
theorem untypedStage_ok_childId_ne
    (st st' : SystemState)
    (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject)
    (allocSize : Nat)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    childId ≠ untypedId := by
  obtain ⟨_, _, _, hUt, _, ⟨hF, _⟩, _⟩ := hStep
  intro h
  rw [h] at hF
  rw [SystemState.getObject?_eq_getElem] at hUt
  rw [hF] at hUt; cases hUt

/-- WS-F2 / WS-ZA ZA5.4 part 13: The carve's untyped stage (`UntypedStage`) with
its child recorded preserves the untyped memory invariant.  The carve starts at
an index below which no child lies, so the new child overlaps none; the
authority's index is advanced past it; and every other capability naming the
untyped is full, so the new child lies below its index too.  Part 41: through a
slot with a derivation child the carve starts at the authority's own index —
every child lies below it (`untypedChildrenBoundsInvariant`), and the others are
full by `untypedSoleCarverInvariant`, since the authority's index is below the
region's end; through a slot with none it starts at 0 over an untyped nothing is
carved out of (`kids_nil_of_reset`), and the others are full because the slot has
no child (`untypedOthersFull_of_childless`).  The new object holds no capability
(`hNewSlots`) and no capability names its id yet (`hChildUnnamed`), so it is
named by no capability after the carve; its id was empty, so nothing records it
(`TreeShapeOver.childLive`). -/
theorem untypedStage_preserves_untypedMemoryInvariant
    (st st' : SystemState)
    (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject)
    (allocSize : Nat)
    (hInv : untypedMemoryInvariant st)
    (hNewSlots : ∀ s, newObj.slotCap s = none)
    (hChildUnnamed : ∀ r cap, st.slotCapAt r = some cap → cap.target ≠ .object childId)
    (hObjInv : st.objects.invExt)
    (hShape : SystemState.CapTreeShape st) (hLinks : LinksAgree st.slotLinkAt st.cdt)
    (hPools : carvesPooled st.cdt.carves st.idPools fun _ => False)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    ∃ ut cap, st.objects[untypedId]? = some (.untyped ut) ∧
      st.slotCapAt authority = some cap ∧
      untypedMemoryInvariant (st'.recordCarve untypedId
        ⟨childId, alignedCarveIndex newObj.objectType allocSize ut
          (retypeFreeIndex st authority cap), allocSize⟩) := by
  have hNe := untypedStage_ok_childId_ne st st' authority untypedId childId newObj allocSize hStep
  have hIrq := untypedStage_childId_notIrqNode authority untypedId childId newObj allocSize
    st st' hStep
  have hResetOk := untypedStage_ok_resetAdmitted st st' authority untypedId childId newObj
    allocSize hStep
  rcases hInv with ⟨hFI, hCB, hSC, hNO, hUI⟩
  have hFreshId := untypedStage_childId_fresh authority untypedId childId newObj allocSize
    st st' hStep
  rcases untypedStage_ok_decompose st st' authority untypedId childId newObj allocSize hStep with
    ⟨ut, cap, stCh, hObj, _hNotDev, _hAllocSz, hLookup, hAuth, hAlloc, hStoreChild, rfl⟩
  have hObjInvCh := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hStoreChild
  -- The authority slot and its capability.
  obtain ⟨cnA, hObjA, hLkA⟩ := SystemState.lookupSlotCap_cnode (cspaceLookupSlot_ok_lookupSlotCap hLookup)
  have hSlotA : st.slotCapAt authority = some cap := by
    rw [SystemState.slotCapAt_of_object hObjA]; exact hLkA
  have hTgt : cap.target = .object untypedId := by
    unfold lifecycleRetypeAuthority at hAuth
    simpa using hAuth
  refine ⟨ut, cap, hObj, hSlotA, ?_⟩
  -- Nothing records the child: every recorded object is in the store.
  have hFresh : ∀ v, ¬ CarveRecords.recordsChild st.cdt.carves v childId := fun v hv => by
    obtain ⟨hP, hN⟩ := hShape.childLive v childId hv
    simp only [SystemState.objectPresent] at hP
    cases hO : st.objects[childId]? with
    | none => simp_all
    | some o => rw [hO] at hFreshId; cases hFreshId
  -- WS-ZA ZA5.4 part 14: the carve is at the index it starts from rounded up;
  -- part 41: that index is the capability's own or, through a childless slot, 0.
  have hLeIdx := le_alignedCarveIndex newObj.objectType allocSize ut
    (retypeFreeIndex st authority cap)
  generalize hBaseDef : retypeFreeIndex st authority cap = base at hAlloc hLeIdx ⊢
  generalize hIdxDef : alignedCarveIndex newObj.objectType allocSize ut base = idx
    at hAlloc hLeIdx ⊢
  have hCan := hAlloc
  simp only [UntypedObject.canAllocate, Bool.and_eq_true, decide_eq_true_eq] at hCan
  obtain ⟨utR, hObjR, hReset⟩ := hResetOk
  rw [hObj] at hObjR; cases hObjR
  -- Below the start no child lies, and every other capability to the untyped is full.
  have hStart : UntypedChild.Below (st.cdt.carves.kids untypedId) base ∧
      ∀ r c, r ≠ authority → st.slotCapAt r = some c →
      c.target = .object untypedId → c.freeIndex = ut.regionSize := by
    rcases retypeFreeIndex_cases (cap := cap) hReset with ⟨_, hB⟩ | ⟨hC, hE, hB⟩
    · rw [hB] at hBaseDef; subst hBaseDef
      have hIdxNe : cap.freeIndex ≠ ut.regionSize := by omega
      refine ⟨hCB authority cap untypedId ut hSlotA hTgt hObj, fun r c hNeR hP hTc => ?_⟩
      rcases hSC authority r cap c untypedId ut (Ne.symm hNeR) hSlotA hP hTgt hTc hObj with h | h
      · exact absurd h hIdxNe
      · exact h
    · have hNil : st.cdt.childrenOf authority = [] := by
        rw [hasCdtChildren_eq_tree hLinks] at hC; simpa using hC
      refine ⟨?_, untypedOthersFull_of_childless hFI hShape hSlotA hTgt hObj hNil⟩
      rw [kids_nil_of_reset hShape hPools ⟨cap, hSlotA, hTgt, by
        rw [(SystemState.getUntyped?_eq_some_iff st untypedId ut).mpr hObj]; simp⟩ hNil hE]
      exact UntypedChild.below_nil _
  obtain ⟨hBelow, hFull⟩ := hStart
  have hCBA := hBelow.mono hLeIdx
  have hNeAU : authority.cnode ≠ untypedId := by
    intro h; rw [h, hObj] at hObjA; cases hObjA
  have hNeAC : authority.cnode ≠ childId := by
    intro h; rw [← h, hObjA] at hFreshId; cases hFreshId
  have hObjACh : stCh.objects[authority.cnode]? = some (.cnode cnA) := by
    rw [storeObject_objects_ne _ _ _ _ _ hNeAC hObjInv hStoreChild, hObjA]
  -- Where an untyped of the post-state came from.
  have resolve : ∀ oid u,
      (setCapFreeIndex stCh authority (idx + allocSize)).objects[oid]? =
        some (.untyped u) →
      (oid = childId ∧ newObj = .untyped u) ∨
      (oid ≠ childId ∧ st.objects[oid]? = some (.untyped u)) := by
    intro oid u hPost
    by_cases hA : oid = authority.cnode
    · rw [hA, setCapFreeIndex_objects_self hObjInvCh hObjACh] at hPost; cases hPost
    rw [setCapFreeIndex_objects_ne hObjInvCh hA] at hPost
    by_cases hC : oid = childId
    · left; rw [hC, storeObject_objects_eq _ _ _ _ hObjInv hStoreChild] at hPost
      cases hPost; exact ⟨hC, rfl⟩
    · right
      exact ⟨hC, by rwa [storeObject_objects_ne _ _ _ _ _ hC hObjInv hStoreChild] at hPost⟩
  -- Where a capability of the post-state came from.
  have slots : ∀ r c,
      (setCapFreeIndex stCh authority (idx + allocSize)).slotCapAt r = some c →
      (r = authority ∧ c = cap.withFreeIndex (idx + allocSize)) ∨
      (r ≠ authority ∧ st.slotCapAt r = some c) := by
    intro r c hR
    by_cases hA : r.cnode = authority.cnode
    · have hO' := setCapFreeIndex_objects_self (idx := idx + allocSize) hObjInvCh hObjACh
      rw [← hA] at hO'
      rw [SystemState.slotCapAt_of_object hO'] at hR
      simp only [KernelObject.slotCap] at hR
      by_cases hS : r.slot = authority.slot
      · left
        have hr : r = authority := by
          rw [← SlotRef.mk_cnode_slot r, ← SlotRef.mk_cnode_slot authority, hA, hS]
        rw [hS, CNode.setFreeIndex_of_lookup hLkA,
          CNode.lookup_insert_eq _ _ _ (CNode.slotsUnique_holds _)
            (CNode.slotAddressable_of_lookup _ _ _ hLkA)] at hR
        cases hR; exact ⟨hr, rfl⟩
      · right
        rw [CNode.lookup_setFreeIndex_ne _ _ (Ne.symm hS)] at hR
        refine ⟨fun h => hS (h ▸ rfl), ?_⟩
        rw [SystemState.slotCapAt_of_object (hA ▸ hObjA)]; exact hR
    · right
      refine ⟨fun h => hA (h ▸ rfl), ?_⟩
      unfold SystemState.slotCapAt SystemState.getObject? at hR ⊢
      rw [setCapFreeIndex_objects_ne hObjInvCh hA] at hR
      by_cases hC : r.cnode = childId
      · rw [hC, storeObject_objects_eq _ _ _ _ hObjInv hStoreChild] at hR
        simp [hNewSlots] at hR
      rwa [storeObject_objects_ne _ _ _ _ _ hC hObjInv hStoreChild] at hR
  -- The advanced capability names the untyped.
  have hTgtA : ∀ oid, (cap.withFreeIndex (idx + allocSize)).target = .object oid →
      oid = untypedId := by
    intro oid h; rw [Capability.withFreeIndex_target, hTgt] at h; cases h; rfl
  -- No capability of the post-state names the child.
  have hNotChild : ∀ r c, (setCapFreeIndex stCh authority (idx + allocSize)).slotCapAt r
      = some c → c.target ≠ .object childId := by
    intro r c hR hT
    rcases slots r c hR with ⟨_, rfl⟩ | ⟨_, hPre⟩
    · exact hNe (hTgtA _ hT)
    · exact hChildUnnamed r c hPre hT
  have hFreeA : (cap.withFreeIndex (idx + allocSize)).freeIndex = idx + allocSize :=
    Capability.withFreeIndex_freeIndex_of_lt _ (Nat.lt_of_le_of_lt hCan.2 ut.regionSize_lt)
  -- The records after the stage: the untyped's gain the child.
  have hCdt : (setCapFreeIndex stCh authority (idx + allocSize)).cdt.carves = st.cdt.carves := by
    rw [setCapFreeIndex_cdt, storeObject_cdt_eq _ _ _ _ hStoreChild]
  have hKids : ∀ oid, ((setCapFreeIndex stCh authority (idx + allocSize)).recordCarve untypedId
      ⟨childId, idx, allocSize⟩).cdt.carves.kids oid =
      if oid = untypedId then ⟨childId, idx, allocSize⟩ :: st.cdt.carves.kids untypedId
      else st.cdt.carves.kids oid := by
    intro oid
    show (((setCapFreeIndex stCh authority (idx + allocSize)).cdt.withCarves
      (·.record untypedId ⟨childId, idx, allocSize⟩)).carves).kids oid = _
    rw [CapDerivationTree.withCarves_carves, hCdt]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- untypedFreeIndexInvariant
    intro r c oid u hR hT hO
    rcases resolve oid u hO with ⟨hC, _⟩ | ⟨_, hPre⟩
    · exact absurd (hC ▸ hT) (hNotChild r c hR)
    · rcases slots r c hR with ⟨_, rfl⟩ | ⟨_, hPre'⟩
      · obtain rfl := hTgtA _ hT
        rw [hObj] at hPre; cases hPre
        unfold UntypedObject.freeIndexValid; rw [hFreeA]; exact hCan.2
      · exact hFI r c oid u hPre' hT hPre
  · -- untypedChildrenBoundsInvariant
    intro r c oid u hR hT hO
    rw [hKids]
    rcases resolve oid u hO with ⟨hC, _⟩ | ⟨_, hPre⟩
    · exact absurd (hC ▸ hT) (hNotChild r c hR)
    · rcases slots r c hR with ⟨_, rfl⟩ | ⟨hNeA, hPre'⟩
      · obtain rfl := hTgtA _ hT
        rw [ite_eq_left rfl, hFreeA]
        exact (hCBA.mono (Nat.le_add_right _ _)).cons (Nat.le_refl _)
      · by_cases hU : oid = untypedId
        · subst hU
          rw [hObj] at hPre; cases hPre
          rw [ite_eq_left rfl]
          refine (hCB r c oid ut hPre' hT hObj).cons ?_
          rw [hFull r c hNeA hPre' hT]; exact hCan.2
        · rw [ite_eq_right hU]; exact hCB r c oid u hPre' hT hPre
  · -- untypedSoleCarverInvariant
    intro r₁ r₂ c₁ c₂ oid u hNe12 h1 h2 t1 t2 hO
    rcases resolve oid u hO with ⟨hC, _⟩ | ⟨_, hPre⟩
    · exact absurd (hC ▸ t1) (hNotChild r₁ c₁ h1)
    · rcases slots r₁ c₁ h1 with ⟨hr₁, rfl⟩ | ⟨hNe₁, hP₁⟩ <;>
        rcases slots r₂ c₂ h2 with ⟨hr₂, rfl⟩ | ⟨hNe₂, hP₂⟩
      · exact absurd (hr₁.trans hr₂.symm) hNe12
      · obtain rfl := hTgtA _ t1
        rw [hObj] at hPre; cases hPre
        exact Or.inr (hFull r₂ c₂ hNe₂ hP₂ t2)
      · obtain rfl := hTgtA _ t2
        rw [hObj] at hPre; cases hPre
        exact Or.inl (hFull r₁ c₁ hNe₁ hP₁ t1)
      · exact hSC r₁ r₂ c₁ c₂ oid u hNe12 hP₁ hP₂ t1 t2 hPre
  · -- untypedChildrenNonOverlapInvariant
    intro oid
    rw [hKids]
    split
    · exact (hNO untypedId).cons hCBA
    · exact hNO oid
  · -- untypedChildrenUniqueIdsInvariant
    intro oid
    rw [hKids]
    split
    · exact (hUI untypedId).cons fun c hc e => hFresh untypedId ⟨c, hc, e⟩
    · exact hUI oid

/-- WS-ZA ZA5.4 part 36: **a state whose untypeds are pristine satisfies the
untyped memory invariant** — every capability naming an untyped is at index 0,
no untyped records a child, and no untyped is named from two slots.  It is what
a boot leaves (`bootFromPlatformCheckedStartedFor_untypedMemoryInvariant`). -/
theorem untypedMemoryInvariant_of_pristine {st : SystemState}
    (hIdx : ∀ r c, st.slotCapAt r = some c → c.freeIndex = 0)
    (hUncarved : ∀ u, st.cdt.carves.kids u = [])
    (hUnique : ∀ u r r', SystemState.untypedCapAt st.slotCapAt st.getUntyped? r u →
      SystemState.untypedCapAt st.slotCapAt st.getUntyped? r' u → r = r') :
    untypedMemoryInvariant st := by
  have hU : ∀ (oid : SeLe4n.ObjId) (u : UntypedObject),
      st.objects[oid]? = some (KernelObject.untyped u) → st.getUntyped? oid = some u :=
    fun oid u h => (SystemState.getUntyped?_eq_some_iff st oid u).mpr h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r c oid u hR _ _
    unfold UntypedObject.freeIndexValid; rw [hIdx r c hR]; exact Nat.zero_le _
  · intro r c oid u _ _ _; rw [hUncarved]; exact UntypedChild.below_nil _
  · intro r₁ r₂ c₁ c₂ oid u hNe h1 h2 t1 t2 hO
    exact absurd (hUnique oid r₁ r₂ ⟨c₁, h1, t1, by rw [hU oid u hO]; simp⟩
      ⟨c₂, h2, t2, by rw [hU oid u hO]; simp⟩) hNe
  · intro oid; rw [hUncarved]; exact UntypedChild.nonOverlap_nil
  · intro oid; rw [hUncarved]; exact UntypedChild.uniqueIds_nil

-- ============================================================================
-- S6-D: Memory scrubbing preserves lifecycle invariants
-- ============================================================================

-- ============================================================================
-- WS-UC UC8: the carve keeps the regions cleared
-- ============================================================================

/-- **A carve's untyped stage keeps the regions cleared**, when it carves at or
past the capability's free index (`hIdx`: the capability has a derivation
child, or its reset has run and left the index at `0`).  It writes no memory,
names no object but the fresh child, which no capability names yet, and moves
the capability's free index up past the carve. -/
theorem untypedStage_preserves_untypedRegionsCleared
    (st st' : SystemState) (authority : CSpaceAddr) (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject) (allocSize : Nat)
    (hObjInv : st.objects.invExt)
    (hNewSlots : ∀ s, newObj.slotCap s = none)
    (hChildUnnamed : ∀ r cap, st.slotCapAt r = some cap → cap.target ≠ .object childId)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st')
    (hIdx : ∀ cap ut, SystemState.lookupSlotCap st authority = some cap →
      st.objects[untypedId]? = some (.untyped ut) →
      cap.freeIndex ≤ alignedCarveIndex newObj.objectType allocSize ut
        (retypeFreeIndex st authority cap))
    (hC : untypedRegionsCleared st) : untypedRegionsCleared st' := by
  rcases untypedStage_ok_decompose st st' authority untypedId childId newObj allocSize hStep with
    ⟨ut, cap, stCh, hObj, _hNotDev, _hAllocSz, hLookup, _hAuth, hAlloc, hStoreChild, rfl⟩
  have hObjInvCh := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hStoreChild
  have hLk := cspaceLookupSlot_ok_lookupSlotCap hLookup
  obtain ⟨cnA, hObjA, hLkA⟩ := SystemState.lookupSlotCap_cnode hLk
  have hSlotA : st.slotCapAt authority = some cap := by
    rw [SystemState.slotCapAt_of_object hObjA]; exact hLkA
  generalize hI : alignedCarveIndex newObj.objectType allocSize ut
    (retypeFreeIndex st authority cap) = idx at hAlloc
  have hLe : cap.freeIndex ≤ idx := hI ▸ hIdx cap ut hLk hObj
  have hFreshId := untypedStage_childId_fresh authority untypedId childId newObj allocSize
    st _ hStep
  have hNeAC : authority.cnode ≠ childId := by
    intro h; rw [← h, hObjA] at hFreshId; cases hFreshId
  have hObjACh : stCh.objects[authority.cnode]? = some (.cnode cnA) := by
    rw [storeObject_objects_ne _ _ _ _ _ hNeAC hObjInv hStoreChild]; exact hObjA
  have slots : ∀ r c,
      (setCapFreeIndex stCh authority (idx + allocSize)).slotCapAt r = some c →
      (r = authority ∧ c = cap.withFreeIndex (idx + allocSize)) ∨
      (r ≠ authority ∧ st.slotCapAt r = some c) := by
    intro r c hR
    by_cases hA : r.cnode = authority.cnode
    · have hO' := setCapFreeIndex_objects_self (idx := idx + allocSize) hObjInvCh hObjACh
      rw [← hA] at hO'
      rw [SystemState.slotCapAt_of_object hO'] at hR
      simp only [KernelObject.slotCap] at hR
      by_cases hS : r.slot = authority.slot
      · left
        have hr : r = authority := by
          rw [← SlotRef.mk_cnode_slot r, ← SlotRef.mk_cnode_slot authority, hA, hS]
        rw [hS, CNode.setFreeIndex_of_lookup hLkA,
          CNode.lookup_insert_eq _ _ _ (CNode.slotsUnique_holds _)
            (CNode.slotAddressable_of_lookup _ _ _ hLkA)] at hR
        cases hR; exact ⟨hr, rfl⟩
      · right
        rw [CNode.lookup_setFreeIndex_ne _ _ (Ne.symm hS)] at hR
        refine ⟨fun h => hS (h ▸ rfl), ?_⟩
        rw [SystemState.slotCapAt_of_object (hA ▸ hObjA)]; exact hR
    · right
      refine ⟨fun h => hA (h ▸ rfl), ?_⟩
      unfold SystemState.slotCapAt SystemState.getObject? at hR ⊢
      rw [setCapFreeIndex_objects_ne hObjInvCh hA] at hR
      by_cases hC : r.cnode = childId
      · rw [hC, storeObject_objects_eq _ _ _ _ hObjInv hStoreChild] at hR
        simp [hNewSlots] at hR
      rwa [storeObject_objects_ne _ _ _ _ _ hC hObjInv hStoreChild] at hR
  have hTgt : cap.target = .object untypedId := by
    unfold lifecycleRetypeAuthority at _hAuth
    simpa using _hAuth
  have hNeUC : untypedId ≠ childId := by
    intro h; rw [← h, hObj] at hFreshId; cases hFreshId
  refine untypedRegionsCleared_of_capsKept ?_ ?_ hC
  · intro a; right
    rw [setCapFreeIndex_machine, storeObject_machine_eq _ _ _ _ hStoreChild]
  · intro r c oid u hR hT hU
    rcases slots r c hR with ⟨_, hc⟩ | ⟨_, hPre⟩
    · subst hc
      rw [Capability.withFreeIndex_target, hTgt] at hT
      cases hT
      have hNeA : untypedId ≠ authority.cnode := by
        intro h; rw [h, hObjA] at hObj; cases hObj
      rw [setCapFreeIndex_objects_ne hObjInvCh hNeA,
        storeObject_objects_ne _ _ _ _ _ hNeUC hObjInv hStoreChild] at hU
      refine ⟨authority, cap, hSlotA, hTgt, hU, ?_⟩
      have hFit : idx + allocSize ≤ ut.regionSize := by
        unfold UntypedObject.canAllocate at hAlloc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hAlloc; exact hAlloc.2
      rw [Capability.withFreeIndex_freeIndex_of_lt _
        (Nat.lt_of_le_of_lt hFit ut.regionSize_lt)]
      omega
    · have hNeC : oid ≠ childId := fun h => hChildUnnamed r c hPre (h ▸ hT)
      have hNeA : oid ≠ authority.cnode := by
        intro h; rw [h, setCapFreeIndex_objects_self hObjInvCh hObjACh] at hU; cases hU
      rw [setCapFreeIndex_objects_ne hObjInvCh hNeA,
        storeObject_objects_ne _ _ _ _ _ hNeC hObjInv hStoreChild] at hU
      exact ⟨r, c, hPre, hT, hU, Nat.le_refl _⟩

end SeLe4n.Kernel
