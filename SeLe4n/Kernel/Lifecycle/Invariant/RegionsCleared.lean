-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Lifecycle.Invariant
import SeLe4n.Kernel.Lifecycle.Operations.RetypeReset
import SeLe4n.Kernel.Capability.Invariant.Preservation

/-!
# What a retype hands out is zero

WS-UC UC8.  `untypedRegionsCleared` says every RAM untyped's region is zero
from each capability's free index up.  This module carries it across a whole
retype invocation, the reset (run to the end or stopped at a preemption point)
and every carve of the window, and reads off what it is for: a frame or a child
untyped a retype makes holds only zero bytes, whatever the region held before,
so no domain reads what another left in memory it used
(`untypedRetypeInvoke_newFramesZero`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- A range zeroed leaves every byte zero or as it was. -/
theorem zeroMemoryRange_zero_or_kept (ms : SeLe4n.MachineState) (base : SeLe4n.PAddr) (n : Nat)
    (a : SeLe4n.PAddr) :
    (SeLe4n.zeroMemoryRange ms base n).memory a = 0 ∨
      (SeLe4n.zeroMemoryRange ms base n).memory a = ms.memory a := by
  by_cases h : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + n
  · exact .inl (SeLe4n.zeroMemoryRange_establishes_memoryZeroed ms base n a h.1 h.2)
  · exact .inr (SeLe4n.zeroMemoryRange_frame ms base n a h)

/-- **A carve's scrub only clears bytes.** -/
theorem CarveRequest.scrub_memory_zero_or_kept (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) (a : SeLe4n.PAddr) :
    (req.scrub st ut idx).machine.memory a = 0 ∨
      (req.scrub st ut idx).machine.memory a = st.machine.memory a := by
  cases req <;> simp only [CarveRequest.scrub, carveZeroFrame, or_true] <;> (try split) <;>
    (try simp only [or_true]) <;> exact zeroMemoryRange_zero_or_kept _ _ _ a

/-- An object a link write leaves that is neither a CNode nor a thread is the
object that was there. -/
theorem objectAgreesOffDerivationLinksAt_back {st st' : SystemState}
    {oid : SeLe4n.ObjId} {o : KernelObject}
    (h : SystemState.objectAgreesOffDerivationLinksAt st' st oid)
    (hO : st'.objects[oid]? = some o) (hC : ∀ cn, o ≠ .cnode cn) (hT : ∀ t, o ≠ .tcb t) :
    st.objects[oid]? = some o := by
  rcases h with e | ⟨_, cn', _, hb, _⟩ | ⟨_, t', _, hb, _⟩
  · rw [← e]; exact hO
  · rw [hb] at hO; cases hO; exact absurd rfl (hC cn')
  · rw [hb] at hO; cases hO; exact absurd rfl (hT t')

/-- An object a store of a CNode over a CNode leaves that is no CNode is the
object that was there. -/
theorem storeObject_back_of_cnode {st st' : SystemState} {k oid : SeLe4n.ObjId}
    {cn : CNode} {o : KernelObject} (hInv : st.objects.invExt)
    (hS : storeObject k (.cnode cn) st = .ok ((), st'))
    (hO : st'.objects[oid]? = some o) (hC : ∀ cn, o ≠ .cnode cn) :
    st.objects[oid]? = some o := by
  by_cases hk : oid = k
  · subst hk; rw [storeObject_objects_eq _ _ _ _ hInv hS] at hO; cases hO
    exact absurd rfl (hC cn)
  · rw [← storeObject_objects_ne _ _ _ _ _ hk hInv hS]; exact hO

/-- **What a carve writes, read back for its memory, its objects and its
capabilities**: the bytes it changes it clears; every frame or untyped it
leaves is the new object or one that was there; every capability it leaves is
the destination's new capability, the invoked capability with its free index
moved past the carve, or one that was there.  The carve starts at
`retypeFreeIndex` rounded up to its boundary and fits the region. -/
theorem untypedRetypeObject_anatomy {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st st' : SystemState} (hInv : st.objects.invExt)
    (hF : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    ∃ (utCap : Capability) (U : SeLe4n.ObjId) (ut : UntypedObject),
      SystemState.lookupSlotCap st src = some utCap ∧ utCap.target = .object U ∧
      st.objects[U]? = some (.untyped ut) ∧
      ut.canAllocate (req.carveIndex ut (retypeFreeIndex st src utCap)) req.size = true ∧
      (∀ a, st'.machine.memory a = 0 ∨ st'.machine.memory a = st.machine.memory a) ∧
      (∀ oid o, st'.objects[oid]? = some o → (∀ cn, o ≠ .cnode cn) → (∀ t, o ≠ .tcb t) →
        (oid = childId ∧ o = req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))) ∨
          st.objects[oid]? = some o) ∧
      (∀ r c, st'.slotCapAt r = some c →
        (r = dst ∧ c = req.capability childId) ∨
        (r = src ∧ c = utCap.withFreeIndex
          (req.carveIndex ut (retypeFreeIndex st src utCap) + req.size)) ∨
        st.slotCapAt r = some c) ∧
      (dst.cnode.word ≠ 0 → hasCdtChildren st' src = true) := by
  obtain ⟨utCap, U, ut, st1, st2, hLkS, hTgt, hUt, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hF hStep
  obtain ⟨ut', cap', stCh, cn, hObjU, -, -, hLk', -, hAlloc, hObjA, hLkA, -, hNeAC, hStCh,
    hObjACh, hStIdx⟩ := untypedStage_ok_stores st st1 src U childId _ _ hInv hRt
  have hL := cspaceLookupSlot_ok_lookupSlotCap hLkS
  obtain rfl : utCap = cap' :=
    Option.some.inj (hL.symm.trans (cspaceLookupSlot_ok_lookupSlotCap hLk'))
  have hUo := (SystemState.getUntyped?_eq_some_iff st U ut).mp hUt
  rw [hUo] at hObjU; cases hObjU
  rw [CarveRequest.object_objectType] at hAlloc hStIdx
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hInv hStCh
  have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInvCh hStIdx
  change ut.canAllocate (req.carveIndex ut (retypeFreeIndex st src utCap)) req.size = true at hAlloc
  have hObjZ := CarveRequest.scrub_objects st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap)) req
  have hInvZ : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).objects.invExt := by rw [hObjZ]; exact hInv1
  obtain ⟨cnD, hGetD, -, -, hStD⟩ := cspaceInsertSlot_ok_decompose _ st2 dst _ hIns
  have hObjD := (SystemState.getCNode?_eq_some_iff _ dst.cnode cnD).mp hGetD
  have hInv2 := storeObject_preserves_objects_invExt _ _ _ _ hInvZ hStD
  have hReach := SystemState.cdtAddChild_reach st2 src dst .retype
  have hAg := hReach.agree hInv2
  have hFr := SystemState.SlotTreeFrame.of_linkReach hReach hInv2
  refine ⟨utCap, U, ut, hL, hTgt, hUo, hAlloc, ?_, ?_, ?_, ?_⟩
  · intro a
    show (st2.cdtAddChild src dst .retype).machine.memory a = 0 ∨
      (st2.cdtAddChild src dst .retype).machine.memory a = st.machine.memory a
    rw [SystemState.cdtAddChild_machine, storeObject_machine_eq _ _ _ _ hStD]
    have h1 : st1.machine = st.machine := by
      rw [storeObject_machine_eq _ _ _ _ hStIdx, storeObject_machine_eq _ _ _ _ hStCh]
    rw [← h1]; exact CarveRequest.scrub_memory_zero_or_kept st1 ut _ req a
  · intro oid o hO hC hT
    have h2 : st2.objects[oid]? = some o := objectAgreesOffDerivationLinksAt_back (hAg oid) hO hC hT
    have hZ : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).objects[oid]? = some o := storeObject_back_of_cnode hInvZ hStD h2 hC
    rw [hObjZ] at hZ
    have hCh : stCh.objects[oid]? = some o := storeObject_back_of_cnode hInvCh hStIdx hZ hC
    by_cases hk : oid = childId
    · subst hk; rw [storeObject_objects_eq _ _ _ _ hInv hStCh] at hCh; cases hCh
      exact .inl ⟨rfl, rfl⟩
    · rw [storeObject_objects_ne _ _ _ _ _ hk hInv hStCh] at hCh; exact .inr hCh
  · intro r c hR
    have hR2 : st2.slotCapAt r = some c := (hFr.slotCapAt r).symm.trans hR
    by_cases hD : r = dst
    · subst hD; rw [cspaceInsertSlot_slotCapAt_self hInvZ hIns] at hR2; cases hR2
      exact .inl ⟨rfl, rfl⟩
    rw [cspaceInsertSlot_slotCapAt_ne hInvZ hIns r hD] at hR2
    have hZ : st1.slotCapAt r = some c := by
      unfold SystemState.slotCapAt SystemState.getObject? at hR2 ⊢; rwa [hObjZ] at hR2
    by_cases hA : r.cnode = src.cnode
    · rw [SystemState.slotCapAt_of_object (hA ▸ storeObject_objects_eq _ _ _ _ hInvCh hStIdx)] at hZ
      simp only [KernelObject.slotCap] at hZ
      by_cases hS : r.slot = src.slot
      · have hr : r = src := by
          rw [← SlotRef.mk_cnode_slot r, ← SlotRef.mk_cnode_slot src, hA, hS]
        rw [hS, CNode.lookup_insert_eq _ _ _ (CNode.slotsUnique_holds _)
          (CNode.slotAddressable_of_lookup _ _ _ hLkA)] at hZ
        cases hZ; exact .inr (.inl ⟨hr, rfl⟩)
      · rw [CNode.lookup_insert_ne _ _ _ _ (Ne.symm hS) (CNode.slotsUnique_holds _)] at hZ
        refine .inr (.inr ?_)
        rw [SystemState.slotCapAt_of_object (hA ▸ hObjA)]; exact hZ
    · refine .inr (.inr ?_)
      unfold SystemState.slotCapAt SystemState.getObject? at hZ ⊢
      rw [storeObject_objects_ne _ _ _ _ _ hA hInvCh hStIdx] at hZ
      by_cases hC : r.cnode = childId
      · rw [hC, storeObject_objects_eq _ _ _ _ hInv hStCh] at hZ
        simp [CarveRequest.object_slotCap] at hZ
      rwa [storeObject_objects_ne _ _ _ _ _ hC hInv hStCh] at hZ
  · intro hD0
    show hasCdtChildren (st2.cdtAddChild src dst .retype) src = true
    refine hasCdtChildren_cdtAddChild hInv2 (SystemState.slotInObject_of_slotCapAt ?_) dst hD0 .retype
    by_cases hD : src = dst
    · rw [hD, cspaceInsertSlot_slotCapAt_self hInvZ hIns]; simp
    rw [cspaceInsertSlot_slotCapAt_ne hInvZ hIns src hD]
    unfold SystemState.slotCapAt SystemState.getObject?
    rw [hObjZ, storeObject_objects_eq _ _ _ _ hInvCh hStIdx]
    simp only [KernelObject.slotCap]
    rw [CNode.lookup_insert_eq _ _ _ (CNode.slotsUnique_holds _)
      (CNode.slotAddressable_of_lookup _ _ _ hLkA)]
    simp

/-- **A carve through `src` starts at or past its capability's free index**:
the slot holds no capability whose free index lies above the index the next
carve through it starts from (`retypeFreeIndex`).  A retype's reset leaves it
(the index is `0`, or the capability has a derivation child and the carve
starts at its index), and every carve through the slot keeps it (the carve
leaves a derivation child). -/
def untypedRetypeStartsAtIndex (st : SystemState) (src : CSpaceAddr) : Prop :=
  ∀ cap, SystemState.lookupSlotCap st src = some cap → cap.freeIndex ≤ retypeFreeIndex st src cap

/-- The untyped a carve request makes is the next child of the region. -/
theorem CarveRequest.object_eq_untyped {childId : SeLe4n.ObjId} {ut u : UntypedObject} {idx : Nat}
    {req : CarveRequest} (h : req.object childId ut idx = .untyped u) :
    ∃ b, req = .untyped b ∧ u = untypedNextChild ut idx b := by
  cases req <;> simp only [CarveRequest.object, KernelObject.untyped.injEq, reduceCtorEq] at h
  exact ⟨_, rfl, h.symm⟩

/-- **The next child of a region that fits lies inside it**: its base is the
region's base plus the index, its size `2 ^ b`, and it ends inside the address
space. -/
theorem untypedNextChild_placed {ut : UntypedObject} {idx b : Nat}
    (hNW : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64) (hA : idx + 2 ^ b ≤ ut.regionSize) :
    (untypedNextChild ut idx b).regionBase.toNat = ut.regionBase.toNat + idx ∧
      (untypedNextChild ut idx b).regionSize = 2 ^ b := by
  have hb : b < 64 := by
    have := ut.regionSize_lt
    rcases Nat.lt_or_ge b 64 with hb | hb
    · exact hb
    · have : 2 ^ 64 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
      omega
  have hP : 0 < 2 ^ b := Nat.two_pow_pos b
  refine ⟨?_, untypedNextChild_regionSize ut idx hb⟩
  simp only [untypedNextChild, SeLe4n.PAddr.ofWord_add_toUInt64]
  exact SeLe4n.PAddr.toNat_ofNat _ (by omega)

/-- **A carve keeps every region cleared and every region inside the address
space**, when it starts at or past its capability's free index
(`untypedRetypeStartsAtIndex`): the bytes it hands out lay above that index,
so they were zero, and a child untyped it makes is zero throughout. -/
theorem untypedRetypeObject_preserves_regions {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st st' : SystemState} (hB : capabilityInvariantBundle st)
    (hF : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st'))
    (hFit : untypedRegionsFit st) (hS : untypedRetypeStartsAtIndex st src)
    (hC : untypedRegionsCleared st) :
    untypedRegionsCleared st' ∧ untypedRegionsFit st' := by
  have hInv : st.objects.invExt := hB.2.2.2.2.1
  obtain ⟨utCap, U, ut, hL, hT, hU, hAlloc, hMem, hObj, hCaps, -⟩ :=
    untypedRetypeObject_anatomy hInv hF hStep
  have hBk := capabilityInvariantBundle_objectCapsBacked hB
  have hNW := hFit U ut hU
  have hi : utCap.freeIndex ≤ req.carveIndex ut (retypeFreeIndex st src utCap) :=
    Nat.le_trans (hS utCap hL) (le_alignedCarveIndex _ _ _ _)
  have hA : req.carveIndex ut (retypeFreeIndex st src utCap) + req.size ≤ ut.regionSize := by
    unfold UntypedObject.canAllocate at hAlloc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAlloc; exact hAlloc.2
  obtain ⟨cnA, hObjA, hLkA⟩ := SystemState.lookupSlotCap_cnode hL
  have hSlotA : st.slotCapAt src = some utCap := by
    rw [SystemState.slotCapAt_of_object hObjA]; exact hLkA
  have hNotUt : ∀ u, ¬ (st.objects[childId]? = some (.untyped u)) := fun u h => by
    rw [hF.1] at h; cases h
  have hObjU : ∀ oid u, st'.objects[oid]? = some (.untyped u) →
      (oid = childId ∧ KernelObject.untyped u =
        req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))) ∨
        st.objects[oid]? = some (.untyped u) :=
    fun oid u h => hObj oid _ h (fun _ e => by cases e) (fun _ e => by cases e)
  refine ⟨?_, ?_⟩
  · intro r c oid u hR hTc hUo hD
    rcases hCaps r c hR with ⟨-, rfl⟩ | ⟨-, rfl⟩ | hPre
    · -- The destination's capability names the carved object.
      rw [CarveRequest.capability_eq, Capability.of_target] at hTc
      have hOid : oid = childId := by
        rcases CarveRequest.target_cases childId req with h | h <;> rw [h] at hTc <;> cases hTc
        rfl
      subst hOid
      rcases hObjU _ u hUo with ⟨-, hE⟩ | hPre
      · obtain ⟨b, hReq, rfl⟩ := CarveRequest.object_eq_untyped hE.symm
        have hA' : req.carveIndex ut (retypeFreeIndex st src utCap) + 2 ^ b ≤ ut.regionSize := by
          have hSz : req.size = 2 ^ b := by rw [hReq]; rfl
          rw [← hSz]; exact hA
        obtain ⟨hBase, hSize⟩ := untypedNextChild_placed hNW hA'
        have hDev : ut.isDevice = false := hD
        have hZero := hC src utCap U ut hSlotA hT hU hDev
        intro a h1 h2
        rw [hBase] at h1; rw [hBase, hSize] at h2
        rcases hMem a with h0 | hk
        · exact h0
        · rw [hk]; exact hZero a (by omega) (by omega)
      · exact absurd hPre (hNotUt u)
    · -- The invoked capability, its free index past the carve.
      rw [Capability.withFreeIndex_target, hT] at hTc
      have hOid : oid = U := by cases hTc; rfl
      subst hOid
      rcases hObjU _ u hUo with ⟨hE, -⟩ | hPre
      · rw [hE, hF.1] at hU; cases hU
      rw [hU] at hPre; cases hPre
      have hZero := hC src utCap oid ut hSlotA hT hU hD
      rw [Capability.withFreeIndex_freeIndex_of_lt _ (by have := ut.regionSize_lt; omega)]
      intro a h1 h2
      rcases hMem a with h0 | hk
      · exact h0
      · rw [hk]; exact hZero a (by omega) h2
    · rcases hObjU _ u hUo with ⟨rfl, -⟩ | hPre'
      · exact absurd hF.1 (hBk.slotCapAt hPre hTc)
      · exact untypedRegionZeroFrom_of_clears hMem (hC r c oid u hPre hTc hPre' hD)
  · intro oid u hUo
    rcases hObjU _ u hUo with ⟨-, hE⟩ | hPre
    · obtain ⟨b, hReq, rfl⟩ := CarveRequest.object_eq_untyped hE.symm
      have hA' : req.carveIndex ut (retypeFreeIndex st src utCap) + 2 ^ b ≤ ut.regionSize := by
        have hSz : req.size = 2 ^ b := by rw [hReq]; rfl
        rw [← hSz]; exact hA
      obtain ⟨hBase, hSize⟩ := untypedNextChild_placed hNW hA'
      rw [hBase, hSize]; omega
    · exact hFit oid u hPre

/-- **A carve through `src` leaves the next carve through it starting at its
capability's index**: the carve gives the slot a derivation child. -/
theorem untypedRetypeObject_startsAtIndex {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st st' : SystemState} (hInv : st.objects.invExt)
    (hF : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st'))
    (hD0 : dst.cnode.word ≠ 0) : untypedRetypeStartsAtIndex st' src := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hCh⟩ := untypedRetypeObject_anatomy hInv hF hStep
  intro cap _
  rw [retypeFreeIndex_eq_ite, hCh hD0]
  simp only [↓reduceIte, Nat.le_refl]

/-- **A reset that owes nothing more leaves the carve starting at its
capability's index**: the capability has a derivation child, or its free index
is `0`. -/
theorem untypedRetypeStartsAtIndex_of_not_pending {src : CSpaceAddr} {st : SystemState}
    (h : untypedResetPending src st = false) : untypedRetypeStartsAtIndex st src := by
  intro cap hL
  unfold untypedResetPending at h
  rw [hL] at h
  rw [retypeFreeIndex_eq_ite]
  cases hc : hasCdtChildren st src
  · rw [hc] at h
    simp only [Bool.not_false, Bool.true_and, bne_eq_false_iff_eq] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.le_zero, Capability.freeIndex, h,
      UInt64.toNat_zero]
  · simp only [↓reduceIte, Nat.le_refl]

/-- **The reset's writes keep every region inside the address space**: a chunk
writes no object, and a free index lowered rewrites a CNode. -/
theorem RetypeResetKeeps.untypedRegionsFit (src : CSpaceAddr) :
    RetypeResetKeeps src (fun s => s.objects.invExt ∧ untypedRegionsFit s) :=
  ⟨fun _ _ hP => hP, fun cn _ _ _ _ hO _ _ _ _ hP => by
    refine ⟨setCapFreeIndex_preserves_objects_invExt hP.1, fun oid u hU => ?_⟩
    have hNe : oid ≠ src.cnode := by
      intro h; rw [h, setCapFreeIndex_objects_self hP.1 hO] at hU; cases hU
    rw [setCapFreeIndex_objects_ne hP.1 hNe] at hU
    exact hP.2 oid u hU⟩

/-- **A chain of carves through one slot keeps every region cleared and inside
the address space**, from a state where the first carve starts at or past its
capability's index: each carve keeps the capability bundle and leaves the next
starting at its capability's index. -/
theorem RetypeCarveChain.preserves_regions {src : CSpaceAddr} {req : CarveRequest}
    {st st' : SystemState}
    (h : RetypeCarveChain src req st st') :
    capabilityInvariantBundle st → untypedRegionsFit st → untypedRetypeStartsAtIndex st src →
      untypedRegionsCleared st → untypedRegionsCleared st' ∧ untypedRegionsFit st' := by
  induction h with
  | done _ => exact fun _ hFit _ hC => ⟨hC, hFit⟩
  | carve dst childId hF hDst hStep _ ih =>
    intro hB hFit hS hC
    obtain ⟨hC1, hFit1⟩ := untypedRetypeObject_preserves_regions hB hF hStep hFit hS hC
    exact ih (untypedRetypeObject_preserves_capabilityInvariantBundle _ _ _ _ _ _ hB hF hStep)
      hFit1 (untypedRetypeObject_startsAtIndex hB.2.2.2.2.1 hF hStep hDst) hC1

/-- WS-UC UC8: **the reset's writes keep the capability bundle**: a chunk's
clearing writes no object and no tree, and the free index it lowers is a
capability's with no derivation child (the links agree with the tree, so the
tree gives it none), which leaves no derived capability behind it. -/
theorem RetypeResetKeeps.capabilityInvariantBundle (src : CSpaceAddr) :
    RetypeResetKeeps src capabilityInvariantBundle :=
  ⟨fun _ _ hP => capabilityInvariantBundle_of_objects_and_cdt_eq hP rfl rfl,
    fun cn cap _ _ idx hO hL _ _ hNC hP =>
      setCapFreeIndex_preserves_capabilityInvariantBundle _ _ cn cap idx hP hO hL
        (fun _ _ _ hr _ => by
          have hE := hasCdtChildren_eq_tree hP.2.2.2.2.2.2.1.1 src
          rw [hNC] at hE
          exact CapDerivationTree.CdtChildReachable.not_of_childless (by simpa using hE.symm) hr)⟩

/-- **WS-UC UC8: a retype invocation keeps every RAM untyped's region cleared
from each capability's free index, and every region inside the address
space**, whether its reset stopped at a preemption point (nothing is carved,
`untypedRetypeReset_preserves_untypedRegionsCleared`) or finished and the
window carved (the reset leaves the first carve starting at its capability's
index, `untypedRetypeStartsAtIndex_of_not_pending`, and every carve keeps it,
`RetypeCarveChain.preserves_regions`). -/
theorem untypedRetypeInvoke_preserves_untypedRegionsCleared {src dst : CSpaceAddr}
    {req : CarveRequest} {count : Nat} {st st' : SystemState}
    (hB : capabilityInvariantBundle st) (hR : st.retypeReady) (hFit : untypedRegionsFit st)
    (hC : untypedRegionsCleared st)
    (h : untypedRetypeInvoke src dst req count st = .ok ((), st')) :
    untypedRegionsCleared st' ∧ untypedRegionsFit st' := by
  have hS := untypedRetypeReset_steps src st hR.objectsInv
  have hC1 := untypedRetypeReset_preserves_untypedRegionsCleared src st hR.objectsInv hFit hC
  have hFit1 := (hS.preserves (RetypeResetKeeps.untypedRegionsFit src) ⟨hR.objectsInv, hFit⟩).2
  obtain ⟨hW, ⟨-, rfl⟩ | ⟨hP, rfl⟩⟩ := untypedRetypeInvoke_ok h
  · exact ⟨hC1, hFit1⟩
  · have hR1 := hS.preserves (RetypeResetKeeps.retypeReady src) hR
    have hB1 := hS.preserves (RetypeResetKeeps.capabilityInvariantBundle src) hB
    obtain ⟨s1, hChain, hE⟩ :=
      untypedRetypeWindowResult_chain hR1 ((hS.refusal hR.objectsInv).trans hW)
    rw [hE]
    exact hChain.preserves_regions hB1 hFit1 (untypedRetypeStartsAtIndex_of_not_pending hP) hC1


/-- **Every byte of frame `f`'s page is zero** in memory `m`. -/
def frameZeroed (m : SeLe4n.GhostMemory) (f : FrameObject) : Prop :=
  ∀ a : SeLe4n.PAddr, f.base.toNat ≤ a.toNat → a.toNat < f.base.toNat + SeLe4n.pageBytes → m a = 0

/-- **What a step makes of frames, read against the state before it**: every
byte it changes it clears, and every RAM frame it leaves is the frame that was
at its id, or zero throughout.  Reflexive and transitive, so a chain of steps
that each satisfy it satisfies it. -/
def NewFramesZeroed (st st' : SystemState) : Prop :=
  (∀ a, st'.machine.memory a = 0 ∨ st'.machine.memory a = st.machine.memory a) ∧
  (∀ (oid : SeLe4n.ObjId) (f : FrameObject), st'.objects[oid]? = some (KernelObject.frame f) →
    f.isDevice = false →
      st.objects[oid]? = some (KernelObject.frame f) ∨ frameZeroed st'.machine.memory f)

theorem NewFramesZeroed.refl (st : SystemState) : NewFramesZeroed st st :=
  ⟨fun _ => .inr rfl, fun _ _ h _ => .inl h⟩

theorem NewFramesZeroed.trans {s₁ s₂ s₃ : SystemState} (h₁ : NewFramesZeroed s₁ s₂)
    (h₂ : NewFramesZeroed s₂ s₃) : NewFramesZeroed s₁ s₃ := by
  refine ⟨fun a => ?_, fun oid f h hD => ?_⟩
  · rcases h₂.1 a with e | e
    · exact .inl e
    · rw [e]; exact h₁.1 a
  · rcases h₂.2 oid f h hD with h2 | hz
    · rcases h₁.2 oid f h2 hD with h1 | hz
      · exact .inl h1
      · refine .inr fun a e1 e2 => ?_
        rcases h₂.1 a with e | e
        · exact e
        · rw [e]; exact hz a e1 e2
    · exact .inr hz

/-- The frame a carve request makes is the next frame of the region. -/
theorem CarveRequest.object_eq_frame {childId : SeLe4n.ObjId} {ut : UntypedObject} {idx : Nat}
    {f : FrameObject} {req : CarveRequest} (h : req.object childId ut idx = .frame f) :
    req = .frame ∧ f = untypedNextFrame ut idx := by
  cases req <;> simp only [CarveRequest.object, KernelObject.frame.injEq, reduceCtorEq] at h
  exact ⟨rfl, h.symm⟩

/-- **WS-UC UC8: a carve hands out only zero bytes as a frame**: a RAM frame it
makes lies in the region above its capability's free index, which the regions'
clearing says is zero, and the carve itself only clears bytes.  Rests on the
region's clearing, not on the carve's own scrub. -/
theorem untypedRetypeObject_newFramesZeroed {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st st' : SystemState} (hInv : st.objects.invExt)
    (hF : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st'))
    (hFit : untypedRegionsFit st) (hS : untypedRetypeStartsAtIndex st src)
    (hC : untypedRegionsCleared st) : NewFramesZeroed st st' := by
  obtain ⟨utCap, U, ut, hL, hT, hU, hAlloc, hMem, hObj, -, -⟩ :=
    untypedRetypeObject_anatomy hInv hF hStep
  have hFr : ∀ (oid : SeLe4n.ObjId) (f : FrameObject), st'.objects[oid]? = some (KernelObject.frame f) →
      (oid = childId ∧ KernelObject.frame f =
        req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))) ∨
        st.objects[oid]? = some (KernelObject.frame f) :=
    fun oid f h => hObj oid _ h (fun _ e => by cases e) (fun _ e => by cases e)
  refine ⟨hMem, fun oid f h hD => ?_⟩
  · rcases hFr oid f h with ⟨-, hE⟩ | e
    · refine .inr ?_
      obtain ⟨hReq, rfl⟩ := CarveRequest.object_eq_frame hE.symm
      have hi : utCap.freeIndex ≤ req.carveIndex ut (retypeFreeIndex st src utCap) :=
        Nat.le_trans (hS utCap hL) (le_alignedCarveIndex _ _ _ _)
      have hA : req.carveIndex ut (retypeFreeIndex st src utCap) + SeLe4n.pageBytes ≤
          ut.regionSize := by
        unfold UntypedObject.canAllocate at hAlloc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hAlloc
        have hSz : req.size = SeLe4n.pageBytes := by rw [hReq]; rfl
        rw [← hSz]; exact hAlloc.2
      have hNW := hFit U ut hU
      have hBase : (untypedNextFrame ut (req.carveIndex ut (retypeFreeIndex st src utCap))).base.toNat =
          ut.regionBase.toNat + req.carveIndex ut (retypeFreeIndex st src utCap) := by
        have hPg : 0 < SeLe4n.pageBytes := by decide
        simp only [untypedNextFrame, SeLe4n.PAddr.ofWord_add_toUInt64]
        exact SeLe4n.PAddr.toNat_ofNat _ (by omega)
      obtain ⟨cnA, hObjA, hLkA⟩ := SystemState.lookupSlotCap_cnode hL
      have hSlotA : st.slotCapAt src = some utCap := by
        rw [SystemState.slotCapAt_of_object hObjA]; exact hLkA
      have hZero := hC src utCap U ut hSlotA hT hU hD
      intro a h1 h2
      rw [hBase] at h1 h2
      rcases hMem a with h0 | hk
      · exact h0
      · rw [hk]; exact hZero a (by omega) (by omega)
    · exact .inl e

/-- **A chain of carves through one slot makes only zeroed RAM frames**, from a
state where the first carve starts at or past its capability's index. -/
theorem RetypeCarveChain.newFramesZeroed {src : CSpaceAddr} {req : CarveRequest}
    {st st' : SystemState}
    (h : RetypeCarveChain src req st st') :
    capabilityInvariantBundle st → untypedRegionsFit st → untypedRetypeStartsAtIndex st src →
      untypedRegionsCleared st → NewFramesZeroed st st' := by
  induction h with
  | done s => exact fun _ _ _ _ => NewFramesZeroed.refl s
  | carve dst childId hF hDst hStep _ ih =>
    intro hB hFit hS hC
    obtain ⟨hC1, hFit1⟩ := untypedRetypeObject_preserves_regions hB hF hStep hFit hS hC
    exact (untypedRetypeObject_newFramesZeroed hB.2.2.2.2.1 hF hStep hFit hS hC).trans
      (ih (untypedRetypeObject_preserves_capabilityInvariantBundle _ _ _ _ _ _ hB hF hStep)
        hFit1 (untypedRetypeObject_startsAtIndex hB.2.2.2.2.1 hF hStep hDst) hC1)

/-- A chunk's clearing only clears bytes. -/
theorem untypedResetClear_memory_zero_or_kept (ut : UntypedObject) (fi : UInt64)
    (st : SystemState) (a : SeLe4n.PAddr) :
    (untypedResetClear ut fi st).machine.memory a = 0 ∨
      (untypedResetClear ut fi st).machine.memory a = st.machine.memory a := by
  unfold untypedResetClear
  simp only [SystemState.recordPhysicalWrite]
  exact zeroMemoryRange_zero_or_kept _ _ _ a

/-- A chunk's clearing makes no frame and only clears bytes. -/
theorem untypedResetClear_newFramesZeroed (ut : UntypedObject) (fi : UInt64) (st : SystemState) :
    NewFramesZeroed st (untypedResetClear ut fi st) := by
  have hO : (untypedResetClear ut fi st).objects = st.objects := rfl
  refine ⟨untypedResetClear_memory_zero_or_kept ut fi st, fun _ _ e _ => ?_⟩
  rw [hO] at e; exact .inl e

/-- A free-index write makes no frame and writes no byte. -/
theorem setCapFreeIndex_newFramesZeroed {st : SystemState} {a : CSpaceAddr} {cn : CNode}
    (idx : Nat) (hInv : st.objects.invExt) (hO : st.objects[a.cnode]? = some (.cnode cn)) :
    NewFramesZeroed st (setCapFreeIndex st a idx) := by
  have hNe : ∀ (oid : SeLe4n.ObjId) (f : FrameObject), (setCapFreeIndex st a idx).objects[oid]? = some (KernelObject.frame f) →
      oid ≠ a.cnode := fun oid f e h => by
    rw [h, setCapFreeIndex_objects_self (idx := idx) hInv hO] at e; cases e
  refine ⟨fun _ => .inr (by rw [setCapFreeIndex_machine]), fun oid f e _ => .inl ?_⟩
  rw [← setCapFreeIndex_objects_ne hInv (hNe oid f e)]; exact e

/-- **The reset's writes make no frame and only clear bytes.** -/
theorem RetypeResetSteps.newFramesZeroed {src : CSpaceAddr} {st st' : SystemState}
    (h : RetypeResetSteps src st st') (hInv : st.objects.invExt) : NewFramesZeroed st st' := by
  have K : RetypeResetKeeps src (fun s => s.objects.invExt ∧ NewFramesZeroed st s) :=
    ⟨fun ut fi hP => ⟨hP.1, hP.2.trans (untypedResetClear_newFramesZeroed ut fi _)⟩,
      fun _ _ _ _ idx hO _ _ _ _ hP => ⟨setCapFreeIndex_preserves_objects_invExt hP.1,
        hP.2.trans (setCapFreeIndex_newFramesZeroed idx hP.1 hO)⟩⟩
  exact (h.preserves K ⟨hInv, NewFramesZeroed.refl st⟩).2

/-- **WS-UC UC8: a retype hands out no stale data.**  Every RAM frame a
successful retype invocation makes reads zero over its whole page, whatever
the region held before: another domain's data in memory it used and gave back
is not visible to the domain the frame goes to.  It rests on the regions'
clearing (`untypedRegionsCleared`), which the boot establishes
(`bootFromPlatformCheckedStartedFor_untypedRegionsCleared`) and every retype
keeps (`untypedRetypeInvoke_preserves_untypedRegionsCleared`), including one
whose reset stopped partway; not on the carve's own scrub. -/
theorem untypedRetypeInvoke_newFramesZeroed {src dst : CSpaceAddr}
    {req : CarveRequest} {count : Nat} {st st' : SystemState}
    (hB : capabilityInvariantBundle st) (hR : st.retypeReady) (hFit : untypedRegionsFit st)
    (hC : untypedRegionsCleared st)
    (h : untypedRetypeInvoke src dst req count st = .ok ((), st')) :
    ∀ (oid : SeLe4n.ObjId) (f : FrameObject), st'.objects[oid]? = some (KernelObject.frame f) → st.objects[oid]? = none →
      f.isDevice = false → frameZeroed st'.machine.memory f := by
  have hS := untypedRetypeReset_steps src st hR.objectsInv
  have hN0 := hS.newFramesZeroed hR.objectsInv
  suffices hN : NewFramesZeroed st st' by
    intro oid f hO hN0 hD
    rcases hN.2 oid f hO hD with e | hz
    · rw [hN0] at e; cases e
    · exact hz
  obtain ⟨hW, ⟨-, rfl⟩ | ⟨hP, rfl⟩⟩ := untypedRetypeInvoke_ok h
  · exact hN0
  · have hC1 := untypedRetypeReset_preserves_untypedRegionsCleared src st hR.objectsInv hFit hC
    have hFit1 := (hS.preserves (RetypeResetKeeps.untypedRegionsFit src) ⟨hR.objectsInv, hFit⟩).2
    have hR1 := hS.preserves (RetypeResetKeeps.retypeReady src) hR
    have hB1 := hS.preserves (RetypeResetKeeps.capabilityInvariantBundle src) hB
    obtain ⟨s1, hChain, hE⟩ :=
      untypedRetypeWindowResult_chain hR1 ((hS.refusal hR.objectsInv).trans hW)
    rw [hE]
    exact hN0.trans (hChain.newFramesZeroed hB1 hFit1
      (untypedRetypeStartsAtIndex_of_not_pending hP) hC1)

end SeLe4n.Kernel
