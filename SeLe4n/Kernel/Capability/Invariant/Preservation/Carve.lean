-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Capability.Invariant.Preservation.ThreadSpaceCopy
import SeLe4n.Kernel.Lifecycle.Operations.ScrubAndUntyped

/-!
The capability bundle across the untyped carve (WS-ZA ZA5.4 part 17).

The carve (`untypedRetypeObject`) makes two object writes: the carved object at
an id that held nothing, and the invoked capability's free index (an in-place
rewrite of an occupied slot that keeps its target).  The carved object holds no
capability and no derivation link, and a carved CNode resolves at most
`maxCSpaceDepth` bits (its request carries the bound), so storing it moves no slot, no link and no tree node
(`storeObject_absent_preserves_capabilityBundleOffLinks`).

`untypedRetypeObject` adds a scrub of machine memory, which the bundle does not
read, and the insert of the new capability into the empty destination with its
edge under the invoked slot (`cdtAddChild src dst .retype`), which is a copy's:
the source holds a capability, so the tree names it, and the destination was
empty, so it did not (`cdt_addEdge_after_insert`, `treeShape_addEdge_after_fresh`).
Last, the untyped records the carved object (`SystemState.recordCarve`), a
record only the proofs read (`capabilityInvariantBundle_recordCarve`).

The untyped facts (WS-ZA ZA5.4 part 19) the carve keeps by its order.  The
invoked capability was not full (`canAllocate` asks for room), so by (b) nothing
below it names its untyped (`untypedStage_authority_leaf`), and the free-index
write only raises the index.  The new capability names an object no slot named
and no untyped recorded.  When the record is made that capability alone names the
object, and it lies below the invoked slot, so below every capability to the
untyped (`untypedStage_fresh_child`, `TreeShapeOver.carveRecord`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **Storing an object that holds no capability and no derivation link at an id
that held nothing keeps the capability bundle less its shape.**  Every slot
reads and every link reads as before (the new object's slots are empty, and an
absent object's read as empty), the tree is untouched, and no capability names
the id, so no capability's geometry reads the new object. -/
theorem storeObject_absent_preserves_capabilityBundleOffLinks
    {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (h : capabilityBundleOffLinks st) (hLinksAgree : cdtLinksAgree st)
    (hAbsent : st.objects[k]? = none)
    (hStore : storeObject k o st = .ok ((), st'))
    (hLinks : ∀ s f, o.linkAt s f = none)
    (hUnnamed : ∀ (oid : SeLe4n.ObjId) (o' : KernelObject) (slot : SeLe4n.Slot) (cap : Capability),
      st.objects[oid]? = some o' → o'.slotCap slot = some cap → cap.target ≠ .object k)
    (hCaps : ∀ s, o.slotCap s = none) (hK0 : k.word ≠ 0) :
    capabilityBundleOffLinks st' ∧ cdtLinksAgree st' := by
  obtain ⟨_, hComp, hAcyc, hDep, hObjInv, hRCPV⟩ := h
  have hCdt := storeObject_cdt_eq st st' k o hStore
  have hSelf := storeObject_objects_eq st st' k o hObjInv hStore
  have hNe : ∀ oid, oid ≠ k → st'.objects[oid]? = st.objects[oid]? :=
    fun oid hn => storeObject_objects_ne st st' k oid o hn hObjInv hStore
  have hLinkAt : st'.slotLinkAt = st.slotLinkAt := funext fun r => funext fun f => by
    rw [SystemState.slotLinkAt_def, SystemState.slotLinkAt_def]
    by_cases e : r.cnode = k
    · rw [e, hSelf, hAbsent]; exact hLinks r.slot f
    · rw [hNe _ e]
  refine ⟨⟨cspaceLookupSound_holds st', ?_, cdtAcyclicity_of_cdt_eq st st' hAcyc hCdt, ?_,
    storeObject_preserves_objects_invExt st st' k o hObjInv hStore, ?_⟩,
    ⟨by rw [hCdt, hLinkAt]; exact hLinksAgree.1, fun r ⟨o', ho, hs⟩ => by
      by_cases e : r.cnode = k
      · rw [e]; exact hK0
      · rw [hNe _ e] at ho; exact hLinksAgree.2 r ⟨o', ho, hs⟩⟩⟩
  · intro ref hM
    rw [hCdt] at hM
    obtain ⟨o0, hO, hL⟩ := hComp ref hM
    have e : ref.cnode ≠ k := fun e => by rw [e, hAbsent] at hO; cases hO
    exact ⟨o0, by rw [hNe _ e]; exact hO, hL⟩
  · intro oid o' slot cap hO hL
    have e : oid ≠ k := fun e => by
      rw [e, hSelf] at hO; cases hO; rw [hCaps] at hL; cases hL
    rw [hNe _ e] at hO
    have hG := hDep oid o' slot cap hO hL
    refine ⟨hG.1, fun id cn' hT hC => ?_⟩
    have e' : id ≠ k := fun e' => hUnnamed oid o' slot cap hO hL (e' ▸ hT)
    exact hG.2 id cn' hT (by unfold SystemState.getCNode? at hC ⊢; rw [hNe _ e'] at hC; exact hC)
  · intro oid o' slot cap hO hL
    have e : oid ≠ k := fun e => by
      rw [e, hSelf] at hO; cases hO; rw [hCaps] at hL; cases hL
    rw [hNe _ e] at hO
    refine capTargetKindBackedAt_mono (fun rid hR => ?_) _
      (hRCPV oid o' slot cap hO hL)
    unfold SystemState.getReply? at hR ⊢
    by_cases e' : rid.toObjId = k
    · rw [e', hAbsent] at hR; exact absurd rfl hR
    · rw [hNe _ e']; exact hR

/-- Storing an object holding no capability at an id that held nothing keeps
every slot's capability. -/
theorem storeObject_absent_slotCapAt {st st' : SystemState} {k : SeLe4n.ObjId}
    {o : KernelObject} (hObjInv : st.objects.invExt) (hAbsent : st.objects[k]? = none)
    (hStore : storeObject k o st = .ok ((), st')) (hCaps : ∀ s, o.slotCap s = none)
    (r : SlotRef) : st'.slotCapAt r = st.slotCapAt r := by
  rw [SystemState.slotCapAt_storeObject hObjInv hStore]
  split
  · next h => rw [hCaps, SystemState.slotCapAt_eq_bind, h, hAbsent]; rfl
  · rfl

/-- **Recording a carved object keeps the capability bundle**: only the tree's
shape reads the carve records.  The recorder `u` holds a capability in `src`,
the object is one no untyped records and that records nothing, and every slot
naming it lies strictly below every capability to `u`. -/
theorem capabilityInvariantBundle_recordCarve {st : SystemState} {u : SeLe4n.ObjId}
    {ch : UntypedChild} {src : SlotRef} (h : capabilityInvariantBundle st)
    (hSrc : SystemState.untypedCapAt st.slotCapAt st.getUntyped? src u)
    (hNew : ∀ v, ¬ CarveRecords.recordsChild st.cdt.carves v ch.objId)
    (hK : ∀ y, ¬ CarveRecords.recordsChild st.cdt.carves ch.objId y) (hne : u ≠ ch.objId)
    (hP : st.objectPresent ch.objId)
    (hNode : isIrqNodeObjId InterruptLineSet.capacity ch.objId = false)
    (hNm : ∃ r, SystemState.namesAt st.slotCapAt r ch.objId)
    (hBelow : ∀ p r, SystemState.untypedCapAt st.slotCapAt st.getUntyped? p u →
      SystemState.namesAt st.slotCapAt r ch.objId →
      CapDerivationTree.CdtChildReachable st.cdt p r) :
    capabilityInvariantBundle (st.recordCarve u ch) := by
  obtain ⟨-, hComp, hAcyc, hDep, hObj, hKind, hLinks, hShape⟩ := h
  exact ⟨cspaceLookupSound_holds _, hComp, hAcyc, hDep, hObj, hKind,
    ⟨CapDerivationTree.linksAgree_withCarves.mpr hLinks.1, hLinks.2⟩,
    SystemState.TreeShapeOver.carveRecord hShape hSrc hNew hK hne hP hNode hNm hBelow⟩

/-- The carve's child id held no object. -/
theorem untypedStage_child_absent
    (st st' : SystemState) (authority : CSpaceAddr) (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject) (allocSize : Nat)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    st.objects[childId]? = none := by
  have hFresh := untypedStage_childId_fresh authority untypedId childId newObj allocSize
    st st' hStep
  cases h : st.objects[childId]? with
  | none => rfl
  | some _ => rw [h] at hFresh; simp at hFresh

/-- **Nothing knows an object the store does not hold**: no slot names it, no
untyped records it and it records nothing. -/
theorem absent_object_unknown {st : SystemState} {k : SeLe4n.ObjId}
    (hShape : SystemState.CapTreeShape st) (hAbsent : st.objects[k]? = none) :
    (∀ r, ¬ SystemState.namesAt st.slotCapAt r k) ∧
      (∀ v, ¬ CarveRecords.recordsChild st.cdt.carves v k) ∧
      (∀ y, ¬ CarveRecords.recordsChild st.cdt.carves k y) :=
  ⟨fun r hr => (hShape.live r k hr).1 hAbsent, fun v hv => (hShape.childLive v k hv).1.1 hAbsent,
    fun y hy => hShape.recorderLive k y hy (by
      rw [SystemState.getUntyped?_eq_bind, hAbsent]; rfl)⟩

/-- **The carved object's store keeps the tree's shape**: it lands at an id
nothing knows (`absent_object_unknown`), and holds no capability. -/
theorem storeObject_absent_preserves_treeShape
    {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hShape : SystemState.CapTreeShape st) (hObjInv : st.objects.invExt)
    (hAbsent : st.objects[k]? = none)
    (hStore : storeObject k o st = .ok ((), st'))
    (hCaps : ∀ s, o.slotCap s = none) : SystemState.CapTreeShape st' := by
  obtain ⟨hw, hR, hK⟩ := absent_object_unknown hShape hAbsent
  have hCap : st'.slotCapAt = st.slotCapAt :=
    funext fun r => storeObject_absent_slotCapAt hObjInv hAbsent hStore hCaps r
  show SystemState.TreeShapeOver st'.cdt st'.slotCapAt st'.objectPresent st'.getUntyped?
    (fun _ => False)
  rw [storeObject_cdt_eq _ _ _ _ hStore, hCap]
  exact SystemState.TreeShapeOver.offObject hShape (w := k)
    (fun v hv => by
      rw [SystemState.getUntyped?_eq_bind, SystemState.getUntyped?_eq_bind,
        storeObject_objects_ne _ _ _ _ _ hv hObjInv hStore])
    (fun o' _ hp => SystemState.objectPresent_storeObject hObjInv hStore o' hp) hw hR hK

/-- WS-ZA ZA5.4 part 41: **before a carve no capability to the authority's untyped
lies below the authority.**  Through a slot with a derivation child the carve
starts at the authority's own index, so the authority was not full (the carve
fit after it) and has no capability to its untyped below it
(`TreeShapeOver.notFullLeaf`); through a slot with none, the carve resets and
the slot has no descendant at all. -/
theorem untypedStage_authority_noUntypedBelow
    (st st' : SystemState) (authority : CSpaceAddr) (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject) (allocSize : Nat) (hInv : capabilityInvariantBundle st)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    ∀ r, CapDerivationTree.CdtChildReachable st.cdt authority r →
      ¬ SystemState.untypedCapAt st.slotCapAt st.getUntyped? r untypedId := by
  have hObjInv := hInv.2.2.2.2.1
  obtain ⟨ut, cap, _, _, hUt, _, _, _, hAuth, hCan, hPreA, hLkA, _, _, _, _, _⟩ :=
    untypedStage_ok_stores st st' authority untypedId childId _ _ hObjInv hStep
  obtain ⟨utR, hUtR, hReset⟩ := untypedStage_ok_resetAdmitted st st' authority untypedId
    childId newObj allocSize hStep
  rw [hUt] at hUtR; cases hUtR
  intro r hr hru
  rcases retypeFreeIndex_cases (cap := cap) hReset with ⟨_, hB⟩ | ⟨hC, _, _⟩
  · have hT : cap.target = .object untypedId := by
      unfold lifecycleRetypeAuthority at hAuth; simpa using hAuth
    have hLe := le_alignedCarveIndex newObj.objectType allocSize ut
      (retypeFreeIndex st authority cap)
    rw [hB] at hCan hLe
    have hNotFull : cap.freeIndex < ut.regionSize := by
      simp [UntypedObject.canAllocate] at hCan; omega
    have hSrc : st.slotCapAt authority = some cap :=
      (SystemState.slotCapAt_of_object hPreA).trans hLkA
    have hUtSt : st.getUntyped? untypedId = some ut := by
      rw [SystemState.getUntyped?_eq_bind, hUt]; rfl
    exact hInv.treeShape.notFullLeaf authority cap _ ut id hSrc hT hUtSt hNotFull r hr hru
  · have hNil : st.cdt.childrenOf authority = [] := by
      rw [hasCdtChildren_eq_tree hInv.2.2.2.2.2.2.1.1] at hC; simpa using hC
    exact CapDerivationTree.CdtChildReachable.not_of_childless hNil hr

/-- **The carve's untyped stage (`UntypedStage`) preserves the capability bundle** when the object it
carves holds no capability and no link: the object lands at an id that held nothing
(the child id is fresh, `carveIdFresh`), and the authority's free index is rewritten in its
occupied slot, its target kept.  The authority was not full (the carve fit), so
it had no strict descendant to its untyped, and a lower index owes (b) nothing
more (WS-ZA ZA5.4 part 19). -/
theorem untypedStage_preserves_capabilityInvariantBundle
    (st st' : SystemState) (authority : CSpaceAddr) (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject) (allocSize : Nat)
    (hInv : capabilityInvariantBundle st)
    (hCaps : ∀ s, newObj.slotCap s = none) (hLinks : ∀ s f, newObj.linkAt s f = none)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    capabilityInvariantBundle st' := by
  have hObjInv := hInv.2.2.2.2.1
  have hChild := untypedStage_child_absent st st' authority untypedId childId newObj allocSize hStep
  obtain ⟨ut, cap, stCh, cn, hUt, _, _, _, hAuth, _, _, hLkA, _, _, hStCh, hOCh, hStIdx⟩ :=
    untypedStage_ok_stores st st' authority untypedId childId _ _ hObjInv hStep
  have hOff : capabilityBundleOffLinks st :=
    ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, hObjInv, hInv.2.2.2.2.2.1⟩
  obtain ⟨hBCh, hLCh⟩ := storeObject_absent_preserves_capabilityBundleOffLinks hOff
    hInv.linksAgree hChild hStCh hLinks
    (fun oid o' slot c hO hL hT =>
      capabilityInvariantBundle_objectCapsBacked hInv oid o' slot c childId hO hL hT hChild) hCaps
    (untypedStage_childId_ne_zero authority untypedId childId newObj allocSize st st' hStep)
  have hShapeCh := storeObject_absent_preserves_treeShape hInv.treeShape hObjInv hChild hStCh hCaps
  have hT : cap.target = .object untypedId := by
    unfold lifecycleRetypeAuthority at hAuth; simpa using hAuth
  have hUtSt : st.getUntyped? untypedId = some ut := by
    rw [SystemState.getUntyped?_eq_bind, hUt]; rfl
  have hBelow := untypedStage_authority_noUntypedBelow st st' authority untypedId childId
    newObj allocSize hInv hStep
  refine storeObject_capRewrite_restores_capabilityInvariantBundle stCh st' authority cn cap _
    hBCh hLCh hShapeCh (fun _ _ h => h) hOCh hLkA (Capability.withFreeIndex_target _ _)
    (fun u _ ht _ _ r hr hru => ?_) hStIdx
  rw [Capability.withFreeIndex_target, hT] at ht
  cases ht
  rw [storeObject_cdt_eq _ _ _ _ hStCh] at hr
  obtain ⟨c, hc, hct, -⟩ := hru
  rw [storeObject_absent_slotCapAt hObjInv hChild hStCh hCaps] at hc
  exact hBelow r hr ⟨c, hc, hct, by rw [hUtSt]; exact Option.some_ne_none _⟩

/-- **What a carve does to the tree and the slots**: the tree is kept, and every
slot holds the capability it held, but for the authority's, whose free index
alone moved, so every capability keeps its target. -/
theorem untypedStage_slots
    (st st' : SystemState) (authority : CSpaceAddr) (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject) (allocSize : Nat) (hObjInv : st.objects.invExt)
    (hCaps : ∀ s, newObj.slotCap s = none)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    st'.cdt = st.cdt ∧
      ∀ r c', st'.slotCapAt r = some c' → ∃ c, st.slotCapAt r = some c ∧ c'.target = c.target := by
  have hChild := untypedStage_child_absent st st' authority untypedId childId newObj allocSize hStep
  obtain ⟨ut, cap, stCh, cn, _, _, _, _, _, _, hPreA, hLkA, _, _, hStCh, hOCh, hStIdx⟩ :=
    untypedStage_ok_stores st st' authority untypedId childId _ _ hObjInv hStep
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hStCh
  refine ⟨(storeObject_cdt_eq _ _ _ _ hStIdx).trans (storeObject_cdt_eq _ _ _ _ hStCh),
    fun r c' hc' => ?_⟩
  by_cases e : r = authority
  · rw [e] at hc' ⊢
    rw [SystemState.slotCapAt_of_object (storeObject_objects_eq _ _ _ _ hInvCh hStIdx)] at hc'
    have hL := CNode.lookup_insert_eq cn authority.slot
      (cap.withFreeIndex (alignedCarveIndex newObj.objectType allocSize ut (retypeFreeIndex st authority cap) +
        allocSize)) (CNode.slotsUnique_holds _) (CNode.slotAddressable_of_lookup _ _ _ hLkA)
    cases Option.some.inj (hc'.symm.trans hL)
    exact ⟨cap, (SystemState.slotCapAt_of_object hPreA).trans hLkA,
      Capability.withFreeIndex_target _ _⟩
  · rw [SystemState.slotCapAt_storeObject_ne hInvCh hOCh hStIdx
      (fun s' hs => CNode.lookup_insert_ne cn authority.slot s' _ (Ne.symm hs)
        (CNode.slotsUnique_holds _)) r e,
      storeObject_absent_slotCapAt hObjInv hChild hStCh hCaps] at hc'
    exact ⟨c', hc', rfl⟩

/-- **The carve's authority still holds an untyped capability to its untyped**:
the authority's capability keeps its target, and the untyped is not written. -/
theorem untypedStage_authority_untyped
    (st st' : SystemState) (authority : CSpaceAddr) (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject) (allocSize : Nat) (hObjInv : st.objects.invExt)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    SystemState.untypedCapAt st'.slotCapAt st'.getUntyped? authority untypedId := by
  have hChild := untypedStage_child_absent st st' authority untypedId childId newObj allocSize hStep
  obtain ⟨ut, cap, stCh, cn, hUt, _, _, _, hAuth, _, _, hLkA, hAU, _, hStCh, _, hStIdx⟩ :=
    untypedStage_ok_stores st st' authority untypedId childId _ _
      hObjInv hStep
  have hNe : untypedId ≠ childId := by
    intro h; rw [h, hChild] at hUt; cases hUt
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hStCh
  have hT : cap.target = .object untypedId := by
    unfold lifecycleRetypeAuthority at hAuth; simpa using hAuth
  refine ⟨cap.withFreeIndex (alignedCarveIndex newObj.objectType allocSize ut (retypeFreeIndex st authority cap) +
    allocSize), ?_, (Capability.withFreeIndex_target _ _).trans hT, ?_⟩
  · rw [SystemState.slotCapAt_of_object (storeObject_objects_eq _ _ _ _ hInvCh hStIdx)]
    exact CNode.lookup_insert_eq cn authority.slot _ (CNode.slotsUnique_holds _)
      (CNode.slotAddressable_of_lookup _ _ _ hLkA)
  · rw [SystemState.getUntyped?_eq_bind,
      storeObject_objects_ne _ _ _ _ _ (Ne.symm hAU) hInvCh hStIdx,
      storeObject_objects_ne _ _ _ _ _ hNe hObjInv hStCh, hUt]
    simp [KernelObject.untyped?]

/-- **After a carve the authority has no strict descendant holding a
capability to its untyped**: the carve keeps the tree and every slot's target,
and before it the authority was not full. -/
theorem untypedStage_authority_leaf
    (st st' : SystemState) (authority : CSpaceAddr) (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject) (allocSize : Nat) (hInv : capabilityInvariantBundle st)
    (hCaps : ∀ s, newObj.slotCap s = none)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    ∀ u, SystemState.untypedCapAt st'.slotCapAt st'.getUntyped? authority u →
      ∀ r, CapDerivationTree.CdtChildReachable st'.cdt authority r →
        ¬ SystemState.untypedCapAt st'.slotCapAt st'.getUntyped? r u := by
  have hObjInv := hInv.2.2.2.2.1
  obtain ⟨hCdt, hBack⟩ := untypedStage_slots st st' authority untypedId childId newObj allocSize
    hObjInv hCaps hStep
  obtain ⟨ut, _, _, _, hUt, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    untypedStage_ok_stores st st' authority untypedId childId _ _ hObjInv hStep
  have hBelow := untypedStage_authority_noUntypedBelow st st' authority untypedId childId
    newObj allocSize hInv hStep
  intro u hu r hr hru
  obtain ⟨ca, hca, hcat, -⟩ := hu
  obtain ⟨cb, hcb, hcbt, -⟩ := untypedStage_authority_untyped st st' authority untypedId childId
    newObj allocSize hObjInv hStep
  rw [hca] at hcb; cases hcb
  rw [hcat] at hcbt; cases hcbt
  obtain ⟨c, hc, hct, -⟩ := hru
  obtain ⟨d, hd, hdt⟩ := hBack _ _ hc
  rw [hCdt] at hr
  exact hBelow r hr ⟨d, hd, hdt ▸ hct, by
    rw [SystemState.getUntyped?_eq_bind, hUt]; exact Option.some_ne_none _⟩

/-- **What a carve owes its new capability's place**: every capability to the
carve's untyped is the authority or lies above it, so once the new capability is
derived from the authority it lies below them all.  The capabilities to one
untyped form one chain (`TreeShapeOver.chainLinear`), and the authority, not full
before the carve, ends it. -/
theorem untypedStage_fresh_child
    (st st' : SystemState) (authority : CSpaceAddr) (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject) (allocSize : Nat)
    (hInv : capabilityInvariantBundle st)
    (hCaps : ∀ s, newObj.slotCap s = none) (hLinks : ∀ s f, newObj.linkAt s f = none)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    ∀ p, SystemState.untypedCapAt st'.slotCapAt st'.getUntyped? p untypedId →
      p = authority ∨ CapDerivationTree.CdtChildReachable st'.cdt p authority := by
  intro p hp
  have hSrcU := untypedStage_authority_untyped st st' authority untypedId childId newObj
    allocSize hInv.2.2.2.2.1 hStep
  rcases (untypedStage_preserves_capabilityInvariantBundle st st' authority untypedId
    childId newObj allocSize hInv hCaps hLinks hStep).treeShape.chainLinear _ p authority hp hSrcU
    with e | e | e
  · exact .inl e
  · exact .inr e
  · exact absurd hp (untypedStage_authority_leaf st st' authority untypedId childId newObj
      allocSize hInv hCaps hStep untypedId hSrcU p e)

/-- A carve leaves the carved object at its id. -/
theorem untypedStage_child_object
    (st st' : SystemState) (authority : CSpaceAddr) (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject) (allocSize : Nat) (hObjInv : st.objects.invExt)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    st'.objects[childId]? = some newObj := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hAC, hStCh, _, hStIdx⟩ :=
    untypedStage_ok_stores st st' authority untypedId childId _ _
      hObjInv hStep
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hStCh
  rw [storeObject_objects_ne _ _ _ _ _ (Ne.symm hAC) hInvCh hStIdx,
    storeObject_objects_eq _ _ _ _ hObjInv hStCh]

/-- A carved CNode's radix is at most a word's 64 bits: its request bounds it
(`CarveRequest.cnode`). -/
theorem CarveRequest.object_radix_le (childId : SeLe4n.ObjId)
    (ut : UntypedObject) (idx : Nat) (req : CarveRequest) :
    ∀ cn, req.object childId ut idx = .cnode cn → cn.radixWidth ≤ 64 := by
  intro cn hO
  cases req <;> simp only [CarveRequest.object, KernelObject.cnode.injEq, reduceCtorEq] at hO
  case cnode r hr => subst hO; exact Nat.le_trans (CNode.radixWidth_le _) (by decide)

/-- **A carve names nothing new in the slots, and its object is in the store**:
the carved object holds no capability, and the free-index write keeps the invoked
capability's target. -/
theorem untypedStage_namesAt
    (st st' : SystemState) (authority : CSpaceAddr) (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject) (allocSize : Nat) (hObjInv : st.objects.invExt)
    (hCaps : ∀ s, newObj.slotCap s = none)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    (∀ r o, SystemState.namesAt st'.slotCapAt r o → SystemState.namesAt st.slotCapAt r o) ∧
      st'.objectPresent childId := by
  refine ⟨fun r o ⟨c', hc', ho⟩ => ?_, ?_, fun hN => ?_⟩
  · obtain ⟨c, hc, ht⟩ := (untypedStage_slots st st' authority untypedId childId newObj allocSize
      hObjInv hCaps hStep).2 r c' hc'
    exact ⟨c, hc, (Capability.namedObject_of_target ht).symm.trans ho⟩
  · rw [untypedStage_child_object st st' authority untypedId childId newObj allocSize hObjInv hStep]
    exact Option.some_ne_none _
  · rw [untypedStage_childId_notIrqNode _ _ _ _ _ _ _ hStep] at hN; cases hN

/-- After a carve the authority's slot still holds a capability: its free index
was advanced in place. -/
theorem untypedStage_lookupSlotCap_authority
    (st st' : SystemState) (authority : CSpaceAddr) (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject) (allocSize : Nat) (hObjInv : st.objects.invExt)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    (SystemState.lookupSlotCap st' authority).isSome := by
  obtain ⟨_, _, _, cn, _, _, _, _, _, _, _, hLkA, _, _, hStCh, _, hStIdx⟩ :=
    untypedStage_ok_stores st st' authority untypedId childId _ _ hObjInv hStep
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hStCh
  have hO := storeObject_objects_eq _ _ _ _ hInvCh hStIdx
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp
    (CNode.lookup_insert_ne_none cn authority.slot authority.slot _ (by rw [hLkA]; simp))
  rw [(cspaceLookupSound_holds st').1 _ _ _ _ hO hc]; rfl

/-- A carved object holds no capability: a carved CNode's slots and a carved
thread's space slots are empty, and no other kind has slots. -/
theorem CarveRequest.object_slotCap (childId : SeLe4n.ObjId) (ut : UntypedObject)
    (idx : Nat) (req : CarveRequest) (s : SeLe4n.Slot) :
    (req.object childId ut idx).slotCap s = none := by
  cases req
  case tcb dom core =>
    simp only [CarveRequest.object, KernelObject.slotCap, TCB.spaceSlotCap, carvedTcb]
    split
    · next h =>
      have h5 : s.toNat < 5 := h
      rcases (by omega : s.toNat = 0 ∨ s.toNat = 1 ∨ s.toNat = 2 ∨ s.toNat = 3 ∨ s.toNat = 4) with
        e | e | e | e | e <;> simp [e]
    · rfl
  all_goals
    simp [CarveRequest.object, KernelObject.slotCap, carvedCNode,
      CNode.lookup, CNode.slots_ofSlots, slotListGet_nil]

/-- A carved object holds no derivation link: every link word of a carved CNode
and of a carved thread's space slots is 0. -/
theorem CarveRequest.object_linkAt (childId : SeLe4n.ObjId) (ut : UntypedObject)
    (idx : Nat) (req : CarveRequest) (s : SeLe4n.Slot) (f : LinkField) :
    (req.object childId ut idx).linkAt s f = none := by
  cases req
  case cnode r _ =>
    exact CNode.linkAt_of_linksClear (by simp [CNode.linksClear, carvedCNode, CNode.ofSlots]) s f
  case tcb dom core =>
    exact TCB.spaceLinkAt_of_spaceLinksClear
      (by simp [TCB.spaceLinksClear, carvedTcb, WordArray.zerosW_eq 320 (n := 40) (count := 320) WordArray.fits_320 rfl]) s f
  all_goals rfl

/-- **The untyped carve preserves the capability bundle** (WS-ZA ZA5.4 part 17),
all eight conjuncts: the carve itself (`untypedStage_preserves_capabilityInvariantBundle`,
over a carved object that holds no capability and no link), a scrub of machine
memory, the install of the new capability into the empty destination, and its
edge under the invoked slot, `cdtAddChild src dst .retype`, as a copy's, and the
untyped's record of the carved object.  The
invoked slot still holds its capability after the carve, so the tree names it and
the new child lands right after it in the preorder; the destination was empty, so
the tree did not name it and the edge closes no cycle. -/
theorem untypedRetypeObject_preserves_capabilityInvariantBundle
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (req : CarveRequest)
    (st st' : SystemState) (hInv : capabilityInvariantBundle st)
    (hIdFresh : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    capabilityInvariantBundle st' := by
  obtain ⟨utCap, untypedId, ut, st1, st2, _, _, hUt0, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv.2.2.2.2.1 hIdFresh hStep
  have hInv1 := untypedStage_preserves_capabilityInvariantBundle st st1 src untypedId
    childId _ _ hInv (CarveRequest.object_slotCap _ _ _ req)
    (CarveRequest.object_linkAt _ _ _ req) hRt
  have hLeaf1 := untypedStage_authority_leaf st st1 src untypedId childId _ _ hInv
    (CarveRequest.object_slotCap _ _ _ req) hRt
  have hAbove1 := untypedStage_fresh_child st st1 src untypedId childId _ _ hInv
    (CarveRequest.object_slotCap _ _ _ req) (CarveRequest.object_linkAt _ _ _ req) hRt
  have hSrcU1 := untypedStage_authority_untyped st st1 src untypedId childId _ _
    hInv.2.2.2.2.1 hRt
  have hChild := untypedStage_child_absent st st1 src untypedId childId _ _ hRt
  obtain ⟨hUnnamed, hUnrec, hNoKid⟩ := absent_object_unknown hInv.treeShape hChild
  have hSrc1 := untypedStage_lookupSlotCap_authority st st1 src untypedId childId _ _
    hInv.2.2.2.2.1 hRt
  have hObjZ := CarveRequest.scrub_objects st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap)) req
  have hCdtZ := CarveRequest.scrub_cdt st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap)) req
  have hInvZ := capabilityInvariantBundle_of_objects_and_cdt_eq hInv1 hObjZ hCdtZ
  have hSrc : (SystemState.lookupSlotCap (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap)))
      src).isSome := by
    unfold SystemState.lookupSlotCap SystemState.lookupCNode at hSrc1 ⊢
    simpa only [SystemState.getObject?, hObjZ] using hSrc1
  have hObjInvZ := hInvZ.2.2.2.2.1
  have hBundle2 := cspaceInsertSlot_preserves_capabilityBundleOffCoverage _ st2 dst _
    hInvZ.offCoverage (by
      rw [CarveRequest.capability_eq]
      rcases CarveRequest.target_cases childId req with h | h <;> rw [h] <;> trivial)
    (cnodeCapGeometryAt_of_noGuard (by rw [CarveRequest.capability_eq]; rfl)
      (by rw [CarveRequest.capability_eq]; rfl) fun id cn hT hC => by
        rw [CarveRequest.capability_eq, Capability.of_target] at hT
        rcases CarveRequest.target_cases childId req with h | h <;> rw [h] at hT <;> cases hT
        rw [SystemState.getCNode?_eq_some_iff, hObjZ,
          untypedStage_child_object st st1 src untypedId childId _ _ hInv.2.2.2.2.1 hRt] at hC
        exact CarveRequest.object_radix_le childId ut _ req cn (Option.some.inj hC))
    hIns
  have hCdt := cdt_addEdge_after_insert _ st2 src dst _ .retype hInvZ.2.1 hInvZ.2.2.1 hObjInvZ
    hSrc hIns hInvZ.linksAgree
  -- The carved object's id held nothing, so no slot named it (`live`), and the
  -- carve names nothing new: the new capability is the only slot naming it.
  have hCdt1 := (untypedStage_slots st st1 src untypedId childId _ _ hInv.2.2.2.2.1
    (CarveRequest.object_slotCap _ _ _ req) hRt).1
  obtain ⟨hNm1, hPres1⟩ := untypedStage_namesAt st st1 src untypedId childId _ _
    hInv.2.2.2.2.1 (CarveRequest.object_slotCap _ _ _ req) hRt
  have hCapZ : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).slotCapAt =
      st1.slotCapAt := funext fun r => by
    rw [SystemState.slotCapAt_eq_bind, SystemState.slotCapAt_eq_bind, hObjZ]
  have hUtZ : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).getUntyped? =
      st1.getUntyped? := funext fun o => by
    rw [SystemState.getUntyped?_eq_bind, SystemState.getUntyped?_eq_bind, hObjZ]
  have hPresZ : ∀ {o}, st1.objectPresent o →
      (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).objectPresent o :=
    fun h => ⟨by rw [hObjZ]; exact h.1,
      SystemState.irqNodeIssued_of_lines (SystemState.irqSignalLines_of_cdt hCdtZ) _ h.2⟩
  have hShape := treeShape_addEdge_after_fresh _ st2 src dst _ .retype hInvZ.treeShape
    hInvZ.2.1 hObjInvZ hSrc hIns (by rw [hCapZ, hUtZ, hCdtZ]; exact hLeaf1)
    ⟨untypedId, by
      rw [hCapZ, hUtZ]
      exact hSrcU1⟩
    (fun u hu hU => by
      rw [CarveRequest.capability_eq] at hu ⊢
      rcases CarveRequest.target_cases childId req with h | h
      · simp only [h, Capability.namedObject, Capability.of_target, Option.some.injEq] at hu ⊢
        rw [hu]
      · -- A pool capability names the carved pool, which is no untyped.
        simp only [h, Capability.namedObject, Capability.of_target, Option.some.injEq] at hu
        subst hu
        refine absurd ?_ hU
        rw [SystemState.getUntyped?_eq_bind, hObjZ,
          untypedStage_child_object st st1 src untypedId childId _ _ hInv.2.2.2.2.1 hRt]
        exact CarveRequest.object_untyped?_of_asidPool childId ut _ h) fun o ho => by
      rw [CarveRequest.capability_eq] at ho
      have ho' : childId = o := by
        rcases CarveRequest.target_cases childId req with h | h <;>
          simpa only [h, Capability.namedObject, Capability.of_target, Option.some.injEq] using ho
      subst ho'
      refine ⟨fun r hr => ?_, cspaceInsertSlot_objectPresent hObjInvZ hIns _ (hPresZ hPres1),
        fun t ht => ?_, ?_⟩
      · rw [hCapZ] at hr
        exact hUnnamed r (hNm1 r _ hr)
      · rw [hCdtZ, hCdt1] at ht
        obtain ⟨v, hv⟩ := ht.last
        exact absurd hv (hUnrec v)
      · rw [hCdtZ, hCdt1]; exact hNoKid
  rcases hBundle2 with ⟨⟨_, _, _, hDepth2, hObjInv2, hRCPV2⟩, -, -⟩
  have hObjFinal : ({ st2 with cdt := st2.cdt.addEdge src dst .retype }).objects = st2.objects := rfl
  have hBundle3 := capabilityInvariantBundle_of_linkReach
    ⟨cspaceLookupSound_holds _, hCdt.1, hCdt.2.1,
      cnodeCapGeometry_of_objects_eq st2 _ hDepth2 hObjFinal, hObjFinal ▸ hObjInv2,
      capTargetKindBacked_of_objects_eq hObjFinal hRCPV2⟩
    (SystemState.cdtAddChild_reach st2 src dst .retype) hObjInv2 hCdt.2.2 hShape
  -- The untyped records the carved object: its one name is the destination's
  -- capability, which the edge put below every capability to the untyped.
  have hFr := SystemState.SlotTreeFrame.of_linkReach
    (SystemState.cdtAddChild_reach st2 src dst .retype) hObjInv2
  have hCdt2 : st2.cdt = st.cdt :=
    (cspaceInsertSlot_cdt_eq _ st2 dst _ hIns).trans (hCdtZ.trans hCdt1)
  have hCap3 : ∀ r, r ≠ dst → (st2.cdtAddChild src dst .retype).slotCapAt r = st1.slotCapAt r :=
    fun r hr => (hFr.slotCapAt r).trans (show st2.slotCapAt r = st1.slotCapAt r from
      (cspaceInsertSlot_slotCapAt_ne hObjInvZ hIns r hr).trans (congrFun hCapZ r))
  have hDst3 : (st2.cdtAddChild src dst .retype).slotCapAt dst = some (req.capability childId) :=
    (hFr.slotCapAt dst).trans (show st2.slotCapAt dst = _ from
      cspaceInsertSlot_slotCapAt_self hObjInvZ hIns)
  have hUt3 : (st2.cdtAddChild src dst .retype).getUntyped? = st1.getUntyped? :=
    hFr.untyped.trans (show st2.getUntyped? = st1.getUntyped? from
      (cspaceInsertSlot_getUntyped? hObjInvZ hIns).trans hUtZ)
  have hNamed : (req.capability childId).namedObject = some childId := by
    rw [CarveRequest.capability_eq]
    rcases CarveRequest.target_cases childId req with h | h <;>
      simp only [h, Capability.namedObject, Capability.of_target]
  have hSrcNe : src ≠ dst := fun e => by
    obtain ⟨cn, hGet, -, hEmpty, -⟩ := cspaceInsertSlot_ok_decompose _ st2 dst _ hIns
    have h0 := (SystemState.slotCapAt_of_object
      ((SystemState.getCNode?_eq_some_iff _ dst.cnode cn).mp hGet)).trans hEmpty
    rw [hCapZ, ← e] at h0
    obtain ⟨c, hc, -⟩ := hSrcU1
    rw [h0] at hc; cases hc
  have hneU : untypedId ≠ childId := fun e => by
    rw [e, SystemState.getUntyped?_eq_bind, hChild] at hUt0; cases hUt0
  have hEdge : dst ∈ (st2.cdt.addEdge src dst .retype).childrenOf src := by
    rw [CapDerivationTree.childrenOf_addEdge, ite_eq_left rfl]; exact List.mem_cons_self
  refine capabilityInvariantBundle_recordCarve hBundle3 (src := src) ?_ ?_ ?_ hneU ?_
    (untypedStage_childId_notIrqNode _ _ _ _ _ _ _ hRt) ⟨dst, _, hDst3, hNamed⟩ ?_
  · rw [hUt3]; exact (SystemState.untypedCapAt_of_eq (hCap3 src hSrcNe)).mpr hSrcU1
  · rw [SystemState.cdtAddChild_cdt, CapDerivationTree.addEdge_carves, hCdt2]; exact hUnrec
  · rw [SystemState.cdtAddChild_cdt, CapDerivationTree.addEdge_carves, hCdt2]; exact hNoKid
  · exact hFr.present _ (cspaceInsertSlot_objectPresent hObjInvZ hIns _ (hPresZ hPres1))
  · intro p r hp hr
    have er : r = dst := Classical.byContradiction fun hr' =>
      hUnnamed r (hNm1 r _ ((SystemState.namesAt_of_eq (hCap3 r hr')).mp hr))
    have ep : p ≠ dst := fun e => by
      obtain ⟨c, hc, ht, -⟩ := hp
      rw [e, hDst3] at hc; cases hc
      rw [Capability.namedObject, ht] at hNamed
      exact hneU (Option.some.inj hNamed)
    rw [hUt3] at hp
    rw [SystemState.cdtAddChild_cdt, er]
    rcases hAbove1 p ((SystemState.untypedCapAt_of_eq (hCap3 p ep)).mp hp) with e | h
    · rw [e]; exact .child hEdge
    · rw [hCdt1, ← hCdt2] at h
      exact .trans (h.addEdge src dst .retype) hEdge

end SeLe4n.Kernel
