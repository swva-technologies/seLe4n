-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Capability.Invariant.Preservation.SetSpaceMappingRecords

/-! # The capability arms keep the bookkeeping in agreement

WS-UC UC2: the object index, its set and the type table are ghosts that agree
with the object table (`SystemState.bookkeepingAgrees`).  Every capability
write is a store (`storeObject_preserves_bookkeepingAgrees`), a derivation-link
write (`linkReach.bookkeepingAgrees`) or an erase
(`withObjectErased_preserves_bookkeepingAgrees`), so each operation keeps the
agreement on a state whose object table is well formed.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-! ### Slot writes -/

theorem cspaceInsertSlot_preserves_bookkeepingAgrees {addr : CSpaceAddr} {cap : Capability}
    {st st' : SystemState} (hInv : st.objects.invExt) (hB : st.bookkeepingAgrees)
    (h : cspaceInsertSlot addr cap st = .ok ((), st')) : st'.bookkeepingAgrees := by
  obtain ⟨cn, hCn, _, _, hS⟩ := cspaceInsertSlot_ok_decompose st st' addr cap h
  exact storeObject_preserves_bookkeepingAgrees_of_some hB hInv hS
    ((SystemState.getCNode?_eq_some_iff st _ cn).mp hCn)

theorem setCapFreeIndex_preserves_bookkeepingAgrees {st : SystemState} {addr : CSpaceAddr}
    {idx : Nat} (hInv : st.objects.invExt) (hB : st.bookkeepingAgrees) :
    (setCapFreeIndex st addr idx).bookkeepingAgrees := by
  cases hO : st.objects[addr.cnode]? with
  | none => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]; exact hB
  | some o =>
    cases o with
    | cnode cn =>
      exact storeObject_preserves_bookkeepingAgrees_of_some hB hInv
        (setCapFreeIndex_eq_storeObject (idx := idx) hO) hO
    | _ => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]; exact hB

theorem untypedSourceSetFull_preserves_bookkeepingAgrees {st : SystemState} {src : CSpaceAddr}
    {cap : Capability} (hInv : st.objects.invExt) (hB : st.bookkeepingAgrees) :
    (untypedSourceSetFull st src cap).bookkeepingAgrees :=
  untypedSourceSetFull_of (P := SystemState.bookkeepingAgrees) hB
    fun _ => setCapFreeIndex_preserves_bookkeepingAgrees hInv hB

theorem cdtAddChild_preserves_bookkeepingAgrees {q : SeLe4n.ObjId → Prop} {st : SystemState}
    {p c : SlotRef} {op : DerivationOp} (hInv : st.objects.invExt)
    (hB : st.bookkeepingAgreesBut q) : (st.cdtAddChild p c op).bookkeepingAgreesBut q :=
  (SystemState.cdtAddChild_reach st p c op).bookkeepingAgrees hInv
    (hB.of_objects_ghosts rfl ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩)

/-! ### The writes of a carve, before its window draws its id

A window's carve stores its object at an id still free in its pool, which the
window draws once its carves are made; between the two, the agreement holds
(`SystemState.bookkeepingAgreesUnbounded`), and the window's draw restores the
count (`untypedRetypeWindowResult_preserves_bookkeepingAgrees`). -/

theorem cspaceInsertSlot_preserves_bookkeepingAgreesUnbounded {addr : CSpaceAddr}
    {cap : Capability} {st st' : SystemState} (hInv : st.objects.invExt)
    (hB : st.bookkeepingAgreesUnbounded) (h : cspaceInsertSlot addr cap st = .ok ((), st')) :
    st'.bookkeepingAgreesUnbounded := by
  obtain ⟨_, _, _, _, hS⟩ := cspaceInsertSlot_ok_decompose st st' addr cap h
  exact storeObject_preserves_bookkeepingAgreesUnbounded _ _ _ _ hB hInv hS

theorem setCapFreeIndex_preserves_bookkeepingAgreesUnbounded {st : SystemState}
    {addr : CSpaceAddr} {idx : Nat} (hInv : st.objects.invExt)
    (hB : st.bookkeepingAgreesUnbounded) :
    (setCapFreeIndex st addr idx).bookkeepingAgreesUnbounded := by
  cases hO : st.objects[addr.cnode]? with
  | none => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]; exact hB
  | some o =>
    cases o with
    | cnode cn =>
      exact storeObject_preserves_bookkeepingAgreesUnbounded _ _ _ _ hB hInv
        (setCapFreeIndex_eq_storeObject (idx := idx) hO)
    | _ => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]; exact hB

theorem cdtAddChild_preserves_bookkeepingAgreesUnbounded {st : SystemState} {p c : SlotRef}
    {op : DerivationOp} (hInv : st.objects.invExt) (hB : st.bookkeepingAgreesUnbounded) :
    (st.cdtAddChild p c op).bookkeepingAgreesUnbounded :=
  (SystemState.cdtAddChild_reach st p c op).bookkeepingAgreesUnbounded hInv
    (hB.of_kept (.of_objects_eq rfl rfl rfl rfl))

theorem cdtMove_preserves_bookkeepingAgrees {st : SystemState} {old new : SlotRef}
    (hInv : st.objects.invExt) (hB : st.bookkeepingAgrees) :
    (st.cdtMove old new).bookkeepingAgrees :=
  (SystemState.cdtMove_reach st old new).bookkeepingAgrees hInv
    (hB.of_objects_ghosts rfl ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩)

theorem cspaceDeleteSlotCore_preserves_bookkeepingAgrees {addr : CSpaceAddr}
    {st st' : SystemState} (hInv : st.objects.invExt) (hB : st.bookkeepingAgrees)
    (h : cspaceDeleteSlotCore addr st = .ok ((), st')) : st'.bookkeepingAgrees := by
  obtain ⟨_, hO, _, hS⟩ := cspaceDeleteSlotCore_ok h
  exact storeObject_preserves_bookkeepingAgrees_of_some hB hInv hS hO

/-- **The agreement after a step that rewrites the derivation tree and marks a
range stranded at most**: given the new carve records agree with the new pools,
the objects excused changing with them. -/
theorem _root_.SeLe4n.Model.SystemState.bookkeepingAgreesBut.of_carves
    {p q : SeLe4n.ObjId → Prop} {st : SystemState} (h : st.bookkeepingAgreesBut p)
    {cdt : CapDerivationTree} {pools : Array ObjIdPool}
    (hP : pools = st.idPools ∨ ∃ x, pools = strandObjId st.idPools x)
    (hC : carvesPooled cdt.carves pools q) :
    ({ st with cdt := cdt, idPools := pools } : SystemState).bookkeepingAgreesBut q where
  toUnbounded := ⟨h.index, h.nodup, h.indexSet, h.types, ⟨h.presized.objectsBootSized⟩⟩
  poolsFresh := by
    rcases hP with rfl | ⟨x, rfl⟩
    · exact h.poolsFresh
    · intro k P hk y hy
      have e := strandObjId_free st.idPools x k
      rw [show (strandObjId st.idPools x)[k]? = some P from hk] at e
      cases hq : st.idPools[k]? with
      | none => rw [hq] at e; cases e
      | some Q =>
        rw [hq] at e
        exact h.poolsFresh k Q hq y (Option.some.inj e ▸ hy)
  poolsPlaced := by
    rcases hP with rfl | ⟨x, rfl⟩
    · exact h.poolsPlaced
    · exact h.poolsPlaced.of_extent (strandObjId_extent _ x)
  poolsCounted := by
    rcases hP with rfl | ⟨x, rfl⟩
    · exact h.poolsCounted
    · show st.objectIndex.length + idPoolsFreeCount (strandObjId st.idPools x) ≤ maxObjects
      rw [strandObjId_freeCount]; exact h.poolsCounted
  indexBounded := h.indexBounded
  carvesPooled := hC

/-- **Marking an object lost keeps the agreement**, that object excused. -/
theorem loseCarve_preserves_bookkeepingAgrees {st : SystemState} (named : UInt64)
    (hB : st.bookkeepingAgrees) : (st.loseCarve named).bookkeepingAgreesBut (· = ⟨named⟩) :=
  hB.of_carves (.inl rfl) (by
    show carvesPooled (st.cdt.withCarves (·.lose _)).carves _ _
    rw [CapDerivationTree.withCarves_carves]
    have hL := hB.carvesPooled.lose (· = (⟨named⟩ : SeLe4n.ObjId))
    exact ⟨hL.pooled, fun u x hr hl => (hL.stranded u x hr hl).imp (·.resolve_left id) id⟩)

/-- **An object no range holds needs no excuse**: no untyped records it. -/
theorem _root_.SeLe4n.Model.SystemState.bookkeepingAgreesBut.excused
    {st : SystemState} {x : SeLe4n.ObjId} (h : st.bookkeepingAgreesBut (· = x))
    (hx : poolIndexOf? st.idPools x = none) : st.bookkeepingAgrees :=
  h.of_carves (cdt := st.cdt) (.inl rfl) ⟨h.carvesPooled.pooled, fun u y hy hl =>
    .inr ((h.carvesPooled.stranded u y hy hl).resolve_left fun e => by
      subst e
      obtain ⟨k, -, hk⟩ := h.carvesPooled.pooled u y hy
      rw [hx] at hk; cases hk)⟩

/-- No range holds an id outside every placed range. -/
theorem poolIndexOf?_none_of_placed {pools : Array ObjIdPool} (h : idPoolsPlaced pools)
    {x : SeLe4n.ObjId}
    (hx : x.toNat = 0 ∨ isIrqNodeObjId InterruptLineSet.capacity x = true) :
    poolIndexOf? pools x = none := by
  unfold poolIndexOf?
  rw [Array.findIdx?_eq_none_iff]
  intro P hP
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hP
  obtain ⟨h0, hN⟩ := h.clear k _ (Array.getElem?_eq_getElem hk)
  cases hH : (pools[k]).holds x with
  | false => rfl
  | true =>
    simp only [ObjIdPool.holds, Bool.and_eq_true, decide_eq_true_eq] at hH
    rcases hx with hx | hx
    · omega
    · rw [hN x hH.1 hH.2] at hx; cases hx

/-- The delete: the slot emptied, its object marked lost when it was the last to
name it, then its derivation node spliced out. -/
theorem cspaceDeleteSlot_preserves_bookkeepingAgrees {addr : CSpaceAddr}
    {st st' : SystemState} (hInv : st.objects.invExt) (hB : st.bookkeepingAgrees)
    (h : cspaceDeleteSlot addr st = .ok ((), st')) :
    st'.objects.invExt ∧
      st'.bookkeepingAgreesBut (· = ⟨st.slotFinalObject addr.cnode addr.slot⟩) := by
  obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  obtain ⟨_, _, _, hS⟩ := cspaceDeleteSlotCore_ok hC
  have hIC := storeObject_preserves_objects_invExt _ _ _ _ hInv hS
  exact ⟨(spliceDeletedCdtNode_reach _ addr).invExt hIC,
    (spliceDeletedCdtNode_reach _ addr).bookkeepingAgrees hIC
      ((loseCarve_preserves_bookkeepingAgrees _
        (cspaceDeleteSlotCore_preserves_bookkeepingAgrees hInv hB hC)).of_objects_ghosts rfl
        ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩)⟩

theorem cspaceCopy_preserves_bookkeepingAgrees {src dst : CSpaceAddr} {mask : AccessRightSet} {st st' : SystemState}
    (hInv : st.objects.invExt) (hB : st.bookkeepingAgrees)
    (h : cspaceCopy src dst mask st = .ok ((), st')) : st'.bookkeepingAgrees := by
  obtain ⟨cap, st2, -, -, hIns, -, rfl⟩ := cspaceCopy_ok_decompose h
  have hI2 := cspaceInsertSlot_objects_invExt hInv hIns
  exact untypedSourceSetFull_preserves_bookkeepingAgrees
    ((SystemState.cdtAddChild_reach st2 src dst .copy).invExt hI2)
    (cdtAddChild_preserves_bookkeepingAgrees hI2
      (cspaceInsertSlot_preserves_bookkeepingAgrees hInv hB hIns))

theorem cspaceMintWithCdt_preserves_bookkeepingAgrees {src dst : CSpaceAddr}
    {rights : AccessRightSet} {badge : Option SeLe4n.Badge} {st st' : SystemState}
    (hInv : st.objects.invExt) (hB : st.bookkeepingAgrees)
    (h : cspaceMintWithCdt src dst rights badge st = .ok ((), st')) :
    st'.bookkeepingAgrees := by
  unfold cspaceMintWithCdt at h
  cases hM : cspaceMint src dst rights badge st with
  | error e => rw [hM] at h; cases h
  | ok pr =>
    obtain ⟨⟨⟩, st1⟩ := pr
    rw [hM] at h
    obtain ⟨-, child, -, hIns, -⟩ := cspaceMint_ok_decompose src dst rights badge st st1 hM
    have hI1 := cspaceInsertSlot_objects_invExt hInv hIns
    have hB1 := cspaceInsertSlot_preserves_bookkeepingAgrees hInv hB hIns
    simp only at h
    split at h
    · split at h
      · cases h
      · cases h
        exact untypedSourceSetFull_preserves_bookkeepingAgrees
          ((SystemState.cdtAddChild_reach st1 src dst .mint).invExt hI1)
          (cdtAddChild_preserves_bookkeepingAgrees hI1 hB1)
    · cases h
      exact cdtAddChild_preserves_bookkeepingAgrees hI1 hB1

/-- The move: the capability inserted at the destination, the source emptied,
then the derivation node moved. -/
theorem cspaceMove_preserves_bookkeepingAgrees {src dst : CSpaceAddr} {st st' : SystemState}
    (hInv : st.objects.invExt) (hB : st.bookkeepingAgrees)
    (h : cspaceMove src dst st = .ok ((), st')) : st'.bookkeepingAgrees := by
  unfold cspaceMove at h
  by_cases hSelf : src = dst
  · simp [hSelf] at h
  simp only [hSelf, ↓reduceIte] at h
  cases hSrc : cspaceLookupSlot src st with
  | error e => rw [hSrc] at h; cases h
  | ok pair =>
    obtain ⟨cap, st1⟩ := pair
    have hSt1 : st1 = st := cspaceLookupSlot_state_eq st st1 src cap hSrc
    subst hSt1
    rw [hSrc] at h
    simp only at h
    cases hNN : cap.toNonNull? with
    | none => rw [hNN] at h; cases h
    | some capNN =>
      rw [hNN] at h
      simp only at h
      cases hIns : cspaceInsertSlot dst capNN.val st1 with
      | error e => rw [hIns] at h; cases h
      | ok pr2 =>
        obtain ⟨⟨⟩, st2⟩ := pr2
        rw [hIns] at h
        simp only at h
        cases hDel : cspaceDeleteSlotCore src st2 with
        | error e => rw [hDel] at h; cases h
        | ok pr3 =>
          obtain ⟨⟨⟩, st3⟩ := pr3
          rw [hDel] at h
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
          subst h
          have hI2 := cspaceInsertSlot_objects_invExt hInv hIns
          have hB3 := cspaceDeleteSlotCore_preserves_bookkeepingAgrees hI2
            (cspaceInsertSlot_preserves_bookkeepingAgrees hInv hB hIns) hDel
          obtain ⟨o, -, -, hS3⟩ := cspaceDeleteSlotCore_ok hDel
          exact cdtMove_preserves_bookkeepingAgrees
            (storeObject_preserves_objects_invExt _ _ _ _ hI2 hS3) hB3

theorem mintReplyCapWithCdt_preserves_bookkeepingAgrees {src dst : CSpaceAddr}
    {st st' : SystemState} (hInv : st.objects.invExt) (hB : st.bookkeepingAgrees)
    (h : mintReplyCapWithCdt src dst st = .ok ((), st')) : st'.bookkeepingAgrees := by
  unfold mintReplyCapWithCdt at h
  cases hM : mintReplyCap src dst st with
  | error e => rw [hM] at h; cases h
  | ok pr =>
    obtain ⟨⟨⟩, st1⟩ := pr
    rw [hM] at h
    cases h
    unfold mintReplyCap at hM
    cases hLk : cspaceLookupSlot src st with
    | error e => rw [hLk] at hM; cases hM
    | ok pair =>
      obtain ⟨parent, st0⟩ := pair
      have hSt0 : st0 = st := cspaceLookupSlot_state_eq st st0 src parent hLk
      subst hSt0
      rw [hLk] at hM
      simp only at hM
      split at hM
      · split at hM
        · exact cdtAddChild_preserves_bookkeepingAgrees (cspaceInsertSlot_objects_invExt hInv hM)
            (cspaceInsertSlot_preserves_bookkeepingAgrees hInv hB hM)
        · cases hM
      · cases hM


/-! ### The finalisation's teardown -/

/-- A step that writes roots as roots, tables as tables and none of the ghosts
keeps the agreement. -/
theorem _root_.SeLe4n.Model.SystemState.bookkeepingAgreesBut.of_vspaceObjectOnlyWrite
    {p : SeLe4n.ObjId → Prop} {st st' : SystemState} (h : st.bookkeepingAgreesBut p)
    (hW : vspaceObjectOnlyWrite st st')
    (hG : SystemState.ghostsKept st' st) : st'.bookkeepingAgreesBut p :=
  h.of_kept ⟨hG.index, hG.indexSet, hG.types, fun x => by
    rcases hW x with e | ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩ | ⟨_, _, hr, hr', -⟩
    · rw [e]
    · rw [hr, hr']; rfl
    · rw [hr, hr']; rfl, hG.objectsCapacity, hG.pools⟩

/-- WS-SX SX53.2 part 8: **an ASID entry write moves no bookkeeping**: it
rewrites at most one pool object, as a pool. -/
theorem withAsidEntry_bookkeepingKept (st : SystemState) (a : SeLe4n.ASID) (w : UInt64) :
    SystemState.BookkeepingKept (st.withAsidEntry a w) st := by
  have hE := SystemState.withAsidEntry_eq_objects st a w
  refine ⟨by rw [hE], by rw [hE], by rw [hE], fun x => ?_,
    by rw [SystemState.withAsidEntry_objects_capacity]; exact Nat.le_refl _,
    ⟨by rw [hE], by rw [hE]⟩⟩
  rcases SystemState.withAsidEntry_objects st a w x with e | ⟨⟨p, hp⟩, ⟨p', hp'⟩⟩
  · rw [e]
  · rw [hp, hp']; rfl

/-- A store over an object of the same kind moves no ghost. -/
theorem storeObjectState_ghostsKept {id : SeLe4n.ObjId} {obj old : KernelObject}
    {st : SystemState} (hOld : st.objects[id]? = some old) (hK : old.objectType = obj.objectType)
    (hNP : obj.objectType ≠ .asidPool := by not_asid_pool) :
    SystemState.ghostsKept (storeObjectState id obj st) st :=
  .storeObject_sameKind (storeObject_eq_storeObjectState id obj st) hOld hK hNP

/-- One page's unmap writes the root the ASID resolves to, as a root, and its
leaf table, as a table. -/
theorem unmapPageState_ghostsKept (ec : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (st : SystemState) :
    SystemState.ghostsKept (unmapPageState ec asid vaddr st) st := by
  unfold unmapPageState
  split
  · exact .refl _
  · next rootId root hR =>
    split
    · exact .refl _
    · next _ =>
      have hO := (Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hR).2.1
      have hG : SystemState.ghostsKept (storeObjectState rootId (.vspaceRoot (root.unmapPage vaddr))
          (Architecture.recordPhysicalWrites st (Architecture.descriptorStore? st rootId vaddr 0).toList))
          st :=
        (storeObjectState_ghostsKept (old := .vspaceRoot root) (obj := .vspaceRoot (root.unmapPage vaddr))
          (st := Architecture.recordPhysicalWrites st (Architecture.descriptorStore? st rootId vaddr 0).toList)
          (by rw [Architecture.recordPhysicalWrites_objects]; exact hO) rfl).trans ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩
      have hG := (writeSlotEntryState_ghostsKept rootId 4 (Architecture.leafEntryIndex vaddr) 0 0 _).trans hG
      dsimp only
      generalize Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr) 0 0 _ = X at hG ⊢
      split <;> exact ⟨hG.index, hG.indexSet, hG.types, hG.objectsCapacity, hG.pools, hG.asidPools,
        hG.asidPoolObjects⟩

theorem unmapLivePagesState_ghostsKept (ec : Concurrency.CoreId) :
    ∀ (ps : List MappedPage) (st : SystemState),
      SystemState.ghostsKept (unmapLivePagesState ec ps st) st
  | [], _ => .refl _
  | p :: rest, st => by
    unfold unmapLivePagesState
    split
    · exact (unmapLivePagesState_ghostsKept ec rest _).trans (unmapPageState_ghostsKept ..)
    · exact unmapLivePagesState_ghostsKept ec rest st

/-- The detach's ledger and ASID flush move no ghost. -/
theorem performDetachWrites_ghostsKept (st : SystemState) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    SystemState.ghostsKept (Architecture.performDetachWrites st root inst table) st := by
  unfold Architecture.performDetachWrites
  rw [Architecture.detachIcacheBroadcast_eq_with]
  split
  · rw [Architecture.tlbInvalidateAsidBroadcast_eq_with]
    exact ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩

theorem detachPageTablesState_ghostsKept :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState),
      SystemState.ghostsKept (detachPageTablesState os st) st
  | [], _ => .refl _
  | o :: rest, st => by
    unfold detachPageTablesState
    split
    · exact detachPageTablesState_ghostsKept rest st
    · next root hR =>
      have hO := (SystemState.getVSpaceRoot?_eq_some_iff st o.2.root root).mp hR
      exact ((detachPageTablesState_ghostsKept rest _).trans
        (writeSlotEntryState_ghostsKept _ _ _ _ _ _)).trans
        ((storeObjectState_ghostsKept (old := .vspaceRoot root)
          (obj := .vspaceRoot (root.withoutSubtree o.2))
          (st := Architecture.performDetachWrites st root o.2 o.1)
          (by rw [Architecture.performDetachWrites_objects]; exact hO) rfl).trans
          (performDetachWrites_ghostsKept st root o.2 o.1))

/-- **The teardown keeps the agreement**: it writes roots as roots, tables as
tables and no ghost. -/
theorem finaliseDestroyedCapabilities_preserves_bookkeepingAgrees (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) {p : SeLe4n.ObjId → Prop}
    {st st' : SystemState} (hInv : st.objects.invExt) (hB : st.bookkeepingAgreesBut p)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    st'.objects.invExt ∧ st'.bookkeepingAgreesBut p := by
  obtain ⟨hI', -, -, -, hV⟩ := finaliseDestroyedCapabilities_slots ec _ _ st st' hInv h
  have hG : SystemState.ghostsKept st' st := by
    rw [finaliseDestroyedCapabilities_eq_ok_state] at h
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    unfold finaliseDestroyedCapabilitiesState
    exact (unmapLivePagesState_ghostsKept ec _ _).trans (detachPageTablesState_ghostsKept _ _)
  exact ⟨hI', hB.of_vspaceObjectOnlyWrite hV hG⟩

/-- **The slot delete writes no id pool**: it empties the slot and splices its
derivation node out. -/
theorem cspaceDeleteSlot_idPools {addr : CSpaceAddr} {st st' : SystemState}
    (h : cspaceDeleteSlot addr st = .ok ((), st')) : st'.idPools = st.idPools := by
  obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  obtain ⟨_, _, _, hS⟩ := cspaceDeleteSlotCore_ok hC
  unfold spliceDeletedCdtNode; rw [SystemState.cdtSplice_fields]
  exact (storeObject_idPools hS : stC.idPools = st.idPools)

/-- WS-SX SX53.2 part 5: **the slot delete writes no ASID pool**. -/
theorem cspaceDeleteSlot_asidPools {addr : CSpaceAddr} {st st' : SystemState}
    (h : cspaceDeleteSlot addr st = .ok ((), st')) : st'.asidPools = st.asidPools := by
  obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  obtain ⟨_, _, _, hS⟩ := cspaceDeleteSlotCore_ok hC
  unfold spliceDeletedCdtNode; rw [SystemState.cdtSplice_fields]
  exact (SeLe4n.Model.storeObject_asidPools hS : stC.asidPools = st.asidPools)

/-- **The page teardown writes no id pool.** -/
theorem finaliseDestroyedCapabilities_idPools (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) {st st' : SystemState}
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    st'.idPools = st.idPools := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  unfold finaliseDestroyedCapabilitiesState
  exact ((unmapLivePagesState_ghostsKept ec _ _).trans (detachPageTablesState_ghostsKept _ _)).pools.1

/-! ### The retire -/

theorem retireCarvedObject_preserves_bookkeepingAgrees (st : SystemState) (id : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (hSz : st.objects.size < st.objects.capacity)
    (hB : st.bookkeepingAgrees) : (retireCarvedObject st id).bookkeepingAgrees := by
  by_cases hG : ((st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
      (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome) = true
  · have hPres : st.objects[id]? ≠ none := by
      intro hN
      simp [SystemState.getFrame?, SystemState.getUntyped?, SystemState.getVSpaceRoot?,
        SystemState.getPageTable?, hN] at hG
    cases hR : st.getVSpaceRoot? id with
    | none =>
      rw [retireCarvedObject_of_nonRoot hG hR]
      exact withObjectErased_preserves_bookkeepingAgrees st id hB hInv hSz hPres
    | some root =>
      -- WS-SX SX53.2 part 8: the released entry cleared in its pool, a pool
      -- over a pool, then the root erased and its invalidation recorded.
      rw [retireCarvedObject_of_root hR]
      have hO := (SystemState.getVSpaceRoot?_eq_some_iff st id root).mp hR
      have hB1 : (withAsidCleared st (releasedAsid st id root)).bookkeepingAgrees :=
        hB.of_kept (withAsidEntry_bookkeepingKept st _ 0)
      have hPres1 : (withAsidCleared st (releasedAsid st id root)).objects[id]? ≠ none := by
        rcases SystemState.withAsidEntry_objects st (releasedAsid st id root) 0 id with
          e | ⟨⟨p, hp⟩, -⟩
        · show (SystemState.withAsidEntry st _ 0).objects[id]? ≠ none
          rw [e, hO]; simp
        · rw [hO] at hp; cases hp
      have hB2 := withObjectErased_preserves_bookkeepingAgrees _ id hB1
        (SystemState.withAsidEntry_objects_invExt _ 0 hInv)
        (by show (SystemState.withAsidEntry st _ 0).objects.size <
              (SystemState.withAsidEntry st _ 0).objects.capacity
            rw [SystemState.withAsidEntry_objects_size, SystemState.withAsidEntry_objects_capacity]
            exact hSz) hPres1
      unfold withAsidReleased
      split
      · exact hB2
      · generalize withObjectErased _ id = st2 at hB2 ⊢
        exact hB2.of_objects_ghosts rfl
          ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩
  · unfold retireCarvedObject
    rw [ite_eq_right hG]
    exact hB

theorem retireMemoryObject_preserves_bookkeepingAgrees (ec : Concurrency.CoreId)
    (x : SeLe4n.ObjId) (st : SystemState) (hInv : st.objects.invExt)
    (hSz : st.objects.size < st.objects.capacity) (hB : st.bookkeepingAgrees) :
    (retireMemoryObject ec x st).bookkeepingAgrees := by
  have hB2 := retireCarvedObject_preserves_bookkeepingAgrees st x hInv hSz hB
  unfold retireMemoryObject
  split
  · obtain ⟨_, _, _, hR⟩ := asidReleaseRound_eq_with ec _ (retireCarvedObject _ x)
    rw [hR]
    exact hB2.of_objects_ghosts rfl ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩
  · exact hB2

/-- **The object a delete left without a capability is accounted for by the
retire**: it leaves the carve records with the store, or its range is marked
stranded; so the agreement holds with no object excused. -/
theorem retireFinalObject_preserves_bookkeepingAgrees (ec : Concurrency.CoreId)
    (target named : UInt64) (st : SystemState) (hInv : st.objects.invExt)
    (hT : target = 0 ∨ target = named)
    (hB : st.bookkeepingAgreesBut (· = ⟨named⟩)) :
    (retireFinalObject ec target named st).bookkeepingAgrees := by
  rcases retireFinalObject_cases ec target named st with ⟨-, e⟩ | ⟨h0, hSz, -, -, e⟩
  · rw [e]
    by_cases hz : named = 0
    · subst hz
      rw [strandFinalObject_zero]
      exact hB.excused (poolIndexOf?_none_of_placed hB.poolsPlaced (.inl rfl))
    by_cases hP : leavesAsidPool st named = true
    · have e2 : strandFinalObject named st = st.retireCarve ⟨named⟩ := by
        unfold strandFinalObject; rw [hP]; rfl
      rw [e2]
      exact hB.of_carves (.inl rfl) (by
        show carvesPooled (st.cdt.withCarves (·.retire _)).carves _ _
        rw [CapDerivationTree.withCarves_carves]
        exact hB.carvesPooled.retire)
    · have e2 : strandFinalObject named st =
          { st with idPools := strandObjId st.idPools ⟨named⟩ } := by
        unfold strandFinalObject
        rw [Bool.not_eq_true] at hP
        rw [hP]
        show { st with cdt := st.cdt.withCarves id, idPools := strandFinalPools named st.idPools } = _
        rw [CapDerivationTree.withCarves_id, strandFinalPools, ite_eq_right hz]
      rw [e2]
      exact hB.of_carves (cdt := st.cdt) (.inr ⟨_, rfl⟩) hB.carvesPooled.strand
  · obtain rfl := hT.resolve_left h0
    rw [e]
    have hR : (st.retireCarve ⟨target⟩).bookkeepingAgrees :=
      hB.of_carves (.inl rfl) (by
        show carvesPooled (st.cdt.withCarves (·.retire _)).carves _ _
        rw [CapDerivationTree.withCarves_carves]
        exact hB.carvesPooled.retire)
    obtain ⟨i0, room0, -⟩ := eraseRetiredObject_frame (st.retireCarve ⟨target⟩) ⟨target⟩ hInv hSz
    refine retireMemoryObject_preserves_bookkeepingAgrees ec _ _ i0 room0 ?_
    unfold eraseRetiredObject
    split
    · next hE =>
      refine withObjectErased_preserves_bookkeepingAgrees _ _ hR hInv hSz fun hN => ?_
      simp [erasableKindAt, passiveKindAt, schedulingKindAt,
        SystemState.getObjectType?_eq_none_of_getElem hN] at hE
    · exact hR

/-- The retire target is the object the slot was the last to name, or none. -/
theorem slotRetireTarget_zero_or_final (st : SystemState) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) : slotRetireTarget st cnode slot = 0 ∨
      slotRetireTarget st cnode slot = st.slotFinalObject cnode slot :=
  Decidable.byCases .inl fun h => .inr (slotRetireTarget_eq_final h)

/-- **The finalising delete keeps the agreement**: the delete, the teardown, and
the retire — a node's line, or the finalisation and the object's erase. -/
theorem cspaceDeleteSlotFinalising_preserves_bookkeepingAgrees (ec : Concurrency.CoreId)
    {addr : CSpaceAddr} {st st' : SystemState} (hInv : st.objects.invExt)
    (hB : st.bookkeepingAgrees) (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    st'.objects.invExt ∧ st'.bookkeepingAgrees := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  obtain ⟨hI1, hB1⟩ := cspaceDeleteSlot_preserves_bookkeepingAgrees hInv hB hD
  obtain ⟨hI2, hB2⟩ := finaliseDestroyedCapabilities_preserves_bookkeepingAgrees ec _ _ hI1 hB1 hF
  rcases retireFinalisedObject_cases ec (slotRetireTarget st addr.cnode addr.slot)
      (st.slotFinalObject addr.cnode addr.slot) st2 with ⟨hN, hR⟩ | ⟨-, hR⟩
  · rw [hR]
    have hF := (slotRetireTarget_zero_or_final st addr.cnode addr.slot).resolve_left
      (retireTargetsIrqNode_ne_zero hN)
    unfold retireTargetsIrqNode at hN
    rw [Bool.and_eq_true] at hN
    have hB3 := hB2.excused (poolIndexOf?_none_of_placed hB2.poolsPlaced (.inr (hF ▸ hN.2)))
    refine ⟨by rw [retireIrqNode_objects]; exact hI2,
      hB3.of_objects_ghosts (retireIrqNode_objects _ _) ⟨?_, ?_, ?_, ?_, ?_, ?_,
        .of_objects_eq (retireIrqNode_objects _ _)⟩⟩
    · exact Architecture.setIrqLineSignal_objectIndex _ _ _
    · exact Architecture.setIrqLineSignal_objectIndexSet _ _ _
    · exact congrArg (·.objectTypes) (Architecture.setIrqLineSignal_lifecycle _ _ _)
    · rw [retireIrqNode_objects]; exact Nat.le_refl _
    · refine ⟨Architecture.setIrqLineSignal_idPools _ _ _, ?_⟩
      unfold retireIrqNode
      rw [Architecture.setIrqLineSignal_cdt, CapDerivationTree.withIrqLineIssued_carves]
    · exact Architecture.setIrqLineSignal_asidPools _ _ _
  · rw [hR]
    have hFr := finaliseFinalObject_frame (slotRetireTarget st addr.cnode addr.slot) st2 hI2
    exact ⟨(retireFinalObject_frame ec _ _ _ hFr.invExt).1,
      retireFinalObject_preserves_bookkeepingAgrees ec _ _ _ hFr.invExt
        (slotRetireTarget_zero_or_final st addr.cnode addr.slot) (hFr.bookkeepingAgrees hB2)⟩

theorem finaliseFinalObject_preserves_bookkeepingAgrees (target : UInt64) (st : SystemState)
    (hInv : st.objects.invExt) (hB : st.bookkeepingAgrees) :
    (finaliseFinalObject target st).objects.invExt ∧
      (finaliseFinalObject target st).bookkeepingAgrees :=
  have hF := finaliseFinalObject_frame target st hInv
  ⟨hF.invExt, hF.bookkeepingAgrees hB⟩

/-- **An exchange of two slots keeps the agreement**: it stores over live objects,
then writes the tree and its links. -/
theorem exchangeSlots_preserves_bookkeepingAgrees {st : SystemState} (hInv : st.objects.invExt)
    (hB : st.bookkeepingAgrees) (a b : SlotRef) :
    (st.exchangeSlots a b).objects.invExt ∧ (st.exchangeSlots a b).bookkeepingAgrees := by
  refine ⟨SystemState.exchangeSlots_invExt hInv a b, ?_⟩
  cases ha : st.slotCapAt a with
  | none => unfold SystemState.exchangeSlots; rw [ha]; exact hB
  | some ca =>
    cases hb : st.slotCapAt b with
    | none => unfold SystemState.exchangeSlots; rw [ha, hb]; exact hB
    | some cb =>
      obtain ⟨oa, st1, ob, st2, hOa, -, -, h1, hOb, -, -, h2, hE⟩ :=
        SystemState.exchangeSlots_decompose hInv ha hb
      have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hInv h1
      have hI2 := storeObject_preserves_objects_invExt _ _ _ _ hI1 h2
      have hB2 := storeObject_preserves_bookkeepingAgrees_of_some
        (storeObject_preserves_bookkeepingAgrees_of_some hB hInv h1 hOa) hI1 h2 hOb
      rw [hE]
      have hL := SystemState.cdtExchange_reach st2 a b
      exact hL.bookkeepingAgrees hI2 (hB2.of_objects_ghosts rfl
          ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, .of_objects_eq rfl⟩)

/-- **The finalising revocation keeps the agreement**: a run of finalising
deletes and finalisations. -/
theorem cspaceRevokeCdtFinalising_preserves_bookkeepingAgrees (ec : Concurrency.CoreId)
    {addr : CSpaceAddr} {st st' : SystemState} (hInv : st.objects.invExt)
    (hB : st.bookkeepingAgrees) (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    st'.bookkeepingAgrees :=
  (cspaceRevokeCdtFinalising_closed (fun s => s.objects.invExt ∧ s.bookkeepingAgrees)
    (fun _ _ _ hQ hD => cspaceDeleteSlotFinalising_preserves_bookkeepingAgrees ec hQ.1 hQ.2 hD)
    (fun t s hQ => finaliseFinalObject_preserves_bookkeepingAgrees t s hQ.1 hQ.2)
      (fun a b _ hQ _ _ => exchangeSlots_preserves_bookkeepingAgrees hQ.1 hQ.2 a b) ⟨hInv, hB⟩ h).2

/-- **The zombie delete keeps the agreement**: a chain of finalising deletes and
finalisations. -/
theorem cspaceDeleteSlotZombie_preserves_bookkeepingAgrees (ec : Concurrency.CoreId)
    {addr : CSpaceAddr} {st st' : SystemState} (hInv : st.objects.invExt)
    (hB : st.bookkeepingAgrees) (h : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    st'.bookkeepingAgrees :=
  (cspaceDeleteSlotZombie_closed (fun s => s.objects.invExt ∧ s.bookkeepingAgrees)
    (fun _ _ _ hQ hD => cspaceDeleteSlotFinalising_preserves_bookkeepingAgrees ec hQ.1 hQ.2 hD)
    (fun t s hQ => finaliseFinalObject_preserves_bookkeepingAgrees t s hQ.1 hQ.2)
      (fun a b _ hQ _ _ => exchangeSlots_preserves_bookkeepingAgrees hQ.1 hQ.2 a b) ⟨hInv, hB⟩ h).2

/-! ### The thread-space set -/

theorem threadSlotCopied_preserves_bookkeepingAgrees {st : SystemState} {tid : SeLe4n.ThreadId}
    {t : TCB} (hInv : st.objects.invExt) (hT : st.getTcb? tid = some t) (slot : SeLe4n.Slot)
    (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64)
    (hB : st.bookkeepingAgrees) :
    (threadSlotCopied st tid slot srcCNode srcSlot rights data).bookkeepingAgreesBut
      (· = ⟨st.slotFinalObject tid.toObjId slot⟩) := by
  have hS := threadSlotCleared_store hT slot
  have hInvC := storeObject_preserves_objects_invExt _ _ _ _ hInv hS
  have hBC := storeObject_preserves_bookkeepingAgrees_of_some hB hInv hS
    ((SystemState.getTcb?_eq_some_iff st tid t).mp hT)
  have hR := spliceDeletedCdtNode_reach ((threadSlotCleared tid.toObjId slot st).loseCarve
      (st.slotFinalObject tid.toObjId slot))
    { cnode := tid.toObjId, slot := slot }
  have hBD := hR.bookkeepingAgrees hInvC
    ((loseCarve_preserves_bookkeepingAgrees _ hBC).of_objects_ghosts rfl
      ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩)
  have hID := hR.invExt hInvC
  rcases threadSlotCopied_cases st tid slot srcCNode srcSlot rights data with ⟨-, e⟩ | ⟨cap, -, e⟩
  · rw [e]; exact hBD
  · rw [e]
    exact cdtAddChild_preserves_bookkeepingAgrees
      (SystemState.updateTcb_preserves_objects_invExt _ tid _ hID)
      (hBD.of_kept (SystemState.BookkeepingKept.updateTcb _ _ _ hID))

theorem threadSlotSet_preserves_bookkeepingAgrees (ec : Concurrency.CoreId) {st : SystemState}
    {tid : SeLe4n.ThreadId} {t : TCB} (hInv : st.objects.invExt) (hT : st.getTcb? tid = some t)
    (slot : SeLe4n.Slot) (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (rights : AccessRightSet) (data : UInt64) (hB : st.bookkeepingAgrees) :
    (threadSlotSet ec st tid slot srcCNode srcSlot rights data).objects.invExt ∧
      (threadSlotSet ec st tid slot srcCNode srcSlot rights data).bookkeepingAgrees := by
  have hI := (threadSlotCopied_tcb hInv hT slot srcCNode srcSlot rights data).2
  unfold threadSlotSet
  dsimp only
  exact ⟨(retireFinalObject_frame ec _ _ _ hI).1, retireFinalObject_preserves_bookkeepingAgrees
    ec _ _ _ hI ((threadSlotRetireTarget_eq st tid.toObjId slot).elim .inl fun e =>
      e ▸ slotRetireTarget_zero_or_final st tid.toObjId slot)
    (threadSlotCopied_preserves_bookkeepingAgrees hInv hT slot srcCNode srcSlot rights data hB)⟩

theorem copyThreadSpaces_preserves_bookkeepingAgrees (ec : Concurrency.CoreId)
    {st st' : SystemState} {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64}
    {fhSrc : CSpaceAddr} (hInv : st.objects.invExt) (hB : st.bookkeepingAgrees)
    (hStep : copyThreadSpaces ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    st'.objects.invExt ∧ st'.bookkeepingAgrees := by
  obtain ⟨tcb, t1, t2, hT, -, -, -, hT1, hI1, hT2, hI2, rfl⟩ := copyThreadSpaces_ok_steps hInv hStep
  obtain ⟨-, hB1⟩ := threadSlotSet_preserves_bookkeepingAgrees ec hInv hT TCB.cspaceRootSlot
    cnSrc.cnode cnSrc.slot TCB.cspaceRootRights cnData hB
  obtain ⟨-, hB2⟩ := threadSlotSet_preserves_bookkeepingAgrees ec hI1 hT1 TCB.vspaceRootSlot
    vrSrc.cnode vrSrc.slot TCB.vspaceRootRights 0 hB1
  exact threadSlotSet_preserves_bookkeepingAgrees ec hI2 hT2 TCB.faultHandlerSlot fhSrc.cnode
    fhSrc.slot TCB.faultHandlerRights 0 hB2

/-- **Setting a thread's space through the zombie delete keeps the agreement**:
finalising deletes and finalisations, then the plain space change. -/
theorem copyThreadSpacesZombie_preserves_bookkeepingAgrees (ec : Concurrency.CoreId)
    {st st' : SystemState} {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64}
    {fhSrc : CSpaceAddr} (hInv : st.objects.invExt) (hB : st.bookkeepingAgrees)
    (hStep : copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    st'.bookkeepingAgrees := by
  rcases copyThreadSpacesZombie_cases hStep with h1 | ⟨s, hR, rfl | h2⟩
  · exact (copyThreadSpaces_preserves_bookkeepingAgrees ec hInv hB h1).2
  · exact (hR.closed (fun s => s.objects.invExt ∧ s.bookkeepingAgrees)
      (fun _ _ _ hQ hD => cspaceDeleteSlotFinalising_preserves_bookkeepingAgrees ec hQ.1 hQ.2 hD)
      (fun t s hQ => finaliseFinalObject_preserves_bookkeepingAgrees t s hQ.1 hQ.2)
      (fun a b _ hQ _ _ => exchangeSlots_preserves_bookkeepingAgrees hQ.1 hQ.2 a b)
      ⟨hInv, hB⟩).2
  · have hC := hR.closed (fun s => s.objects.invExt ∧ s.bookkeepingAgrees)
      (fun _ _ _ hQ hD => cspaceDeleteSlotFinalising_preserves_bookkeepingAgrees ec hQ.1 hQ.2 hD)
      (fun t s hQ => finaliseFinalObject_preserves_bookkeepingAgrees t s hQ.1 hQ.2)
      (fun a b _ hQ _ _ => exchangeSlots_preserves_bookkeepingAgrees hQ.1 hQ.2 a b) ⟨hInv, hB⟩
    exact (copyThreadSpaces_preserves_bookkeepingAgrees ec hC.1 hC.2 h2).2

end SeLe4n.Kernel
