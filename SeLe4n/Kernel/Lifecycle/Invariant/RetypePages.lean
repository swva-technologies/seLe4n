-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Invariant.PagesBelowFreeIndex

/-! # The retype's page step

WS-UC UC8: what the retype owes the hardware's cleared bytes and the pages below
every free index, read off the writes it records.  The reset records one
zero-range write per chunk and nothing else, and every byte it gives back below
the free index lies in one of them (`untypedResetLoop_pendingZeroes`): no write
of the reset stores, so the cleared relation over it is a coverage fact
(`HwStepKeepsCleared.of_noStores`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture
open Architecture.PhysicalWrite

/-- **A chunk's clear appends its zero-range write**, which stores nothing and
zeroes the chunk's bytes, from its start up to the free index. -/
theorem untypedResetClear_pendingZeroes (ut : UntypedObject) (fi : UInt64) (st : SystemState)
    (hNoWrap : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64)
    (hfi : fi.toNat ≤ ut.regionSize) (hz : fi ≠ 0) :
    ∃ w, (untypedResetClear ut fi st).pendingPhysicalWrites = st.pendingPhysicalWrites ++ [w] ∧
      (∀ a, ¬ w.stores a) ∧
      ∀ a : SeLe4n.PAddr, ut.regionBase.toNat + (untypedResetOffset ut fi).toNat ≤ a.toNat →
        a.toNat < ut.regionBase.toNat + fi.toNat → w.zeroes a := by
  have hOff := untypedResetOffset_lt ut hz
  have hLen := untypedResetLength_toNat ut hz
  have hBase : (ut.regionBase.word + untypedResetOffset ut fi).toNat =
      ut.regionBase.toNat + (untypedResetOffset ut fi).toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by
      show ut.regionBase.word.toNat + _ < 2 ^ 64
      have : ut.regionBase.word.toNat = ut.regionBase.toNat := rfl
      omega)
  refine ⟨_, SystemState.pendingPhysicalWrites_recordPhysicalWrite _ _, ?_, ?_⟩
  · rintro a ⟨p, v, hw, -⟩; simp [storedWord?] at hw
  · intro a h1 h2
    simp only [zeroes, SeLe4n.PAddr.toNat, SeLe4n.PAddr.val_ofWord, hBase, hLen]
    simp only [SeLe4n.PAddr.toNat] at h1 h2
    exact ⟨h1, by omega⟩

/-- **The reset loop appends only zeroings, and they cover every byte it gives
back**: from the index it stops at up to the one it started from. -/
theorem untypedResetLoop_pendingZeroes (src : CSpaceAddr) (ut : UntypedObject)
    (units fi : UInt64) (st : SystemState) (hNoWrap : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64)
    (hfi : fi.toNat ≤ ut.regionSize) :
    ∃ ws, (untypedResetLoop src ut units fi st).pendingPhysicalWrites =
        st.pendingPhysicalWrites ++ ws ∧ (∀ w ∈ ws, ∀ a, ¬ w.stores a) ∧
      ∀ a : SeLe4n.PAddr,
        ut.regionBase.toNat + (untypedResetLoopIndex src ut units fi st).toNat ≤ a.toNat →
        a.toNat < ut.regionBase.toNat + fi.toNat → ∃ w ∈ ws, w.zeroes a := by
  induction units, fi, st using untypedResetLoop.induct src ut with
  | case1 units st =>
    rw [untypedResetLoop, untypedResetLoopIndex]; simp only [↓reduceDIte]
    exact ⟨[], by simp, by simp, fun a h1 h2 => absurd h2 (by omega)⟩
  | case2 units fi st hz hP =>
    rw [untypedResetLoop, untypedResetLoopIndex]
    simp only [hz, ↓reduceDIte, hP, ↓reduceIte]
    exact ⟨[], by simp, by simp, fun a h1 h2 => absurd h2 (by omega)⟩
  | case3 units fi st hz hP ih =>
    rw [untypedResetLoop, untypedResetLoopIndex]
    simp only [hz, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨w, hw, hwS, hwZ⟩ := untypedResetClear_pendingZeroes ut fi st hNoWrap hfi hz
    obtain ⟨ws, e, hS, hZ⟩ := ih (Nat.le_trans (Nat.le_of_lt (untypedResetOffset_lt ut hz)) hfi)
    refine ⟨w :: ws, ?_, ?_, ?_⟩
    · rw [e, untypedResetChunk_eq, setCapFreeIndex_pendingPhysicalWrites, hw]; simp
    · intro w' hw'
      rcases List.mem_cons.mp hw' with rfl | hw'
      · exact hwS
      · exact hS w' hw'
    · intro a h1 h2
      by_cases hlo : ut.regionBase.toNat + (untypedResetOffset ut fi).toNat ≤ a.toNat
      · exact ⟨w, List.mem_cons_self, hwZ a hlo h2⟩
      · obtain ⟨w', hw', hz'⟩ := hZ a h1 (by omega)
        exact ⟨w', List.mem_cons_of_mem _ hw', hz'⟩

/-! ## A free-index rewrite -/

/-- **What a free-index rewrite of one slot newly requires zero**: the bytes of
the slot's untyped from the index it writes; every other byte it requires, the
state before it required. -/
theorem clearedRequired_of_capRewrite {st st' : SystemState} {src : CSpaceAddr} {cn cn' : CNode}
    {c0 : Capability} {w : UInt64}
    (hO : st.objects[src.cnode]? = some (.cnode cn))
    (hO' : st'.objects[src.cnode]? = some (.cnode cn'))
    (hL' : cn'.lookup src.slot = some (c0.withFreeIndexWord w))
    (hOther : ∀ s, s ≠ src.slot → cn'.lookup s = cn.lookup s)
    (hNe : ∀ oid, oid ≠ src.cnode → st'.objects[oid]? = st.objects[oid]?) {a : SeLe4n.PAddr}
    (hR : clearedRequired st' a) :
    clearedRequired st a ∨ ∃ (utId : SeLe4n.ObjId) (ut : UntypedObject),
      c0.target = .object utId ∧ st.objects[utId]? = some (.untyped ut) ∧ ut.isDevice = false ∧
      ut.regionBase.toNat + w.toNat ≤ a.toNat ∧ a.toNat < ut.regionBase.toNat + ut.regionSize := by
  obtain ⟨r, c, oid, u, hc, ht, ho, hd, h1, h2⟩ := hR
  have hNeO : oid ≠ src.cnode := by intro e; rw [e, hO'] at ho; cases ho
  have ho₀ : st.objects[oid]? = some (.untyped u) := by rw [← hNe oid hNeO]; exact ho
  by_cases hA : r.cnode = src.cnode
  · rw [SystemState.slotCapAt_of_object (hA ▸ hO')] at hc
    simp only [KernelObject.slotCap] at hc
    by_cases hS : r.slot = src.slot
    · rw [hS, hL'] at hc; cases hc
      rw [Capability.withFreeIndexWord_target] at ht
      rw [Capability.withFreeIndexWord_freeIndex] at h1
      exact .inr ⟨oid, u, ht, ho₀, hd, h1, h2⟩
    · rw [hOther _ hS] at hc
      exact .inl ⟨r, c, oid, u, by rw [SystemState.slotCapAt_of_object (hA ▸ hO)]; exact hc,
        ht, ho₀, hd, h1, h2⟩
  · refine .inl ⟨r, c, oid, u, ?_, ht, ho₀, hd, h1, h2⟩
    rw [SystemState.slotCapAt_eq_bind] at hc ⊢; rwa [hNe _ hA] at hc

/-- **A free-index rewrite owns no new page**: it rewrites a CNode, which owns
none. -/
theorem objectPage_of_capRewrite {st st' : SystemState} {k : SeLe4n.ObjId} {cn' : CNode}
    (hO' : st'.objects[k]? = some (.cnode cn'))
    (hNe : ∀ oid, oid ≠ k → st'.objects[oid]? = st.objects[oid]?) {a : SeLe4n.PAddr}
    (h : st'.objectPage a) : st.objectPage a := by
  obtain ⟨oid, o, p, ho, hp, hw⟩ := h
  have hNeO : oid ≠ k := by
    intro e; rw [e, hO'] at ho; cases ho; exact hp
  exact ⟨oid, o, p, by rw [← hNe oid hNeO]; exact ho, hp, hw⟩

/-! ## The reset -/

/-- **The reset loop's page step, from its slot's capability**: it owns no new
page, it appends only zeroings, and every byte it newly requires zero lies in
the slot's untyped's region and is one of them zeroes. -/
theorem untypedResetLoop_pageFacts (src : CSpaceAddr) (ut : UntypedObject) (utId : SeLe4n.ObjId)
    (cap : Capability) (cn : CNode) (units : UInt64) (st : SystemState) (hInv : st.objects.invExt)
    (hO : st.objects[src.cnode]? = some (.cnode cn)) (hL : cn.lookup src.slot = some cap)
    (hT : cap.target = .object utId) (hU : st.objects[utId]? = some (.untyped ut))
    (hNoWrap : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64)
    (hfi : cap.freeIndex ≤ ut.regionSize) :
    let st' := untypedResetLoop src ut units cap.freeIndexWord st
    pagesFrom st st' ∧ ∃ ws, st'.pendingPhysicalWrites = st.pendingPhysicalWrites ++ ws ∧
      (∀ w ∈ ws, ∀ a, ¬ w.stores a) ∧ ∀ a, clearedRequired st' a →
        clearedRequired st a ∨ ((ut.regionBase.toNat ≤ a.toNat ∧
          a.toNat < ut.regionBase.toNat + ut.regionSize) ∧ ∃ w ∈ ws, w.zeroes a) := by
  intro st'
  have hCap : cap.withFreeIndexWord cap.freeIndexWord = cap := rfl
  obtain ⟨cn', hO', hL', hOther, -⟩ :=
    untypedResetLoop_capAt src ut cap units cap.freeIndexWord st cn hInv hO (by rw [hCap]; exact hL)
  have hNe : ∀ oid, oid ≠ src.cnode → st'.objects[oid]? = st.objects[oid]? := fun oid h =>
    (untypedResetLoop_objects_ne src ut units cap.freeIndexWord st hInv h).1
  obtain ⟨ws, e, hS, hZ⟩ := untypedResetLoop_pendingZeroes src ut units cap.freeIndexWord st
    hNoWrap hfi
  refine ⟨fun a h => objectPage_of_capRewrite hO' hNe h, ws, e, hS, fun a hR => ?_⟩
  rcases clearedRequired_of_capRewrite hO hO' hL' hOther hNe hR with h | ⟨o, u, ht, ho, hd, h1, h2⟩
  · exact .inl h
  · rw [hT] at ht; cases ht; rw [hU] at ho; cases ho
    by_cases hHi : a.toNat < ut.regionBase.toNat + cap.freeIndex
    · exact .inr ⟨⟨by omega, h2⟩, hZ a h1 hHi⟩
    · have hSlot : st.slotCapAt src = some cap := by
        rw [SystemState.slotCapAt_of_object hO]; exact hL
      exact .inl ⟨src, cap, utId, ut, hSlot, hT, hU, hd, by omega, h2⟩

/-- **The retype's reset is a page step**, from a state whose regions fit the
address space and where the reset's own untyped, when its capability has no
derivation child, holds no owned page (`hNoPage`, the reset's part of R1): it
owns no new page, every byte it newly requires zero lies in that region, and
each is zeroed by a write it records. -/
theorem untypedRetypeReset_pageStep (src : CSpaceAddr) (st : SystemState)
    (hInv : st.objects.invExt) (hFit : untypedRegionsFit st)
    (hNoPage : ∀ (cap : Capability) (utId : SeLe4n.ObjId) (ut : UntypedObject),
      st.slotCapAt src = some cap → cap.target = .object utId →
      st.objects[utId]? = some (.untyped ut) → hasCdtChildren st src = false →
      ut.isDevice = false → ∀ a, st.objectPage a →
        ¬ (ut.regionBase.toNat ≤ a.toNat ∧ a.toNat < ut.regionBase.toNat + ut.regionSize)) :
    (pagesBelowFreeIndex st → pagesBelowFreeIndex (untypedRetypeReset src st)) ∧
      ClearedStage st (untypedRetypeReset src st) := by
  -- the loop from a capability `c` in the slot, closing both halves
  have loop : ∀ (s : SystemState) (cn : CNode) (c : Capability) (utId : SeLe4n.ObjId)
      (ut : UntypedObject), s.objects.invExt → s.objects[src.cnode]? = some (.cnode cn) →
      cn.lookup src.slot = some c → c.target = .object utId →
      s.objects[utId]? = some (.untyped ut) → c.freeIndex ≤ ut.regionSize →
      ut.isDevice = false → ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64 → requiredFrom st s → (∀ a, s.objectPage a → st.objectPage a) →
      s.pendingPhysicalWrites = st.pendingPhysicalWrites →
      (∀ a, st.objectPage a →
        ¬ (ut.regionBase.toNat ≤ a.toNat ∧ a.toNat < ut.regionBase.toNat + ut.regionSize)) →
      (pagesBelowFreeIndex st → pagesBelowFreeIndex (untypedResetLoop src ut 0 c.freeIndexWord s)) ∧
        ClearedStage st (untypedResetLoop src ut 0 c.freeIndexWord s) := by
    intro s cn c utId ut hInvS hO hL hT hU hfi hd hNW hRs hPs hPend hNo
    obtain ⟨hPg, ws, e, hS, hZ⟩ := untypedResetLoop_pageFacts src ut utId c cn 0 s hInvS hO hL hT hU
      hNW hfi
    refine ⟨fun hP a hOwn hReq => ?_, ws, by rw [e, hPend], HwStepKeepsCleared.of_noStores hS
      fun a hReq => ?_⟩
    · rcases hZ a hReq with h | ⟨hReg, -⟩
      · exact hP a (hPs a (hPg a hOwn)) (hRs a h)
      · exact hNo a (hPs a (hPg a hOwn)) hReg
    · rcases hZ a hReq with h | ⟨-, hz⟩
      · exact .inl (hRs a h)
      · exact .inr hz
  unfold untypedRetypeReset
  cases hL : SystemState.lookupSlotCap st src with
  | none => exact ⟨id, ClearedStage.of_pending_eq rfl (requiredFrom.refl _)⟩
  | some cap =>
    dsimp only
    cases hT : cap.target with
    | object utId =>
      dsimp only
      cases hU : st.getUntyped? utId with
      | none => exact ⟨id, ClearedStage.of_pending_eq rfl (requiredFrom.refl _)⟩
      | some ut =>
        dsimp only
        obtain ⟨cn, hO, hLk⟩ := SystemState.lookupSlotCap_cnode hL
        have hUo := (SystemState.getUntyped?_eq_some_iff st utId ut).mp hU
        have hSlot : st.slotCapAt src = some cap := by
          rw [SystemState.slotCapAt_of_object hO]; exact hLk
        have hNeU : utId ≠ src.cnode := by intro h; rw [h, hO] at hUo; cases hUo
        -- a free-index write of the slot, to `w`, requires nothing new past `w`
        have write : ∀ w : UInt64, (ut.isDevice = false → ut.regionSize ≤ w.toNat) →
            requiredFrom st (setCapFreeIndexWord st src w) ∧
              (∀ a, (setCapFreeIndexWord st src w).objectPage a → st.objectPage a) := by
          intro w hw
          rw [setCapFreeIndexWord_eq]
          have hO' := setCapFreeIndex_objects_self (idx := w.toNat) hInv hO
          have hNe : ∀ oid, oid ≠ src.cnode →
              (setCapFreeIndex st src w.toNat).objects[oid]? = st.objects[oid]? :=
            fun oid h => setCapFreeIndex_objects_ne hInv h
          have hL' : (cn.setFreeIndex src.slot w.toNat).lookup src.slot =
              some (cap.withFreeIndexWord w) := by
            rw [CNode.lookup_setFreeIndex_self, hLk]
            simp only [Option.map_some, Capability.withFreeIndex, UInt64.ofNat_toNat]
          refine ⟨fun a hR => ?_, fun a h => objectPage_of_capRewrite hO' hNe h⟩
          rcases clearedRequired_of_capRewrite hO hO' hL'
            (fun s hs => CNode.lookup_setFreeIndex_ne _ _ (Ne.symm hs)) hNe hR with
            h | ⟨o, u, ht, ho, hd, h1, h2⟩
          · exact h
          · rw [hT] at ht; cases ht; rw [hUo] at ho; cases ho
            have := hw hd; omega
        by_cases hC : hasCdtChildren st src = true
        · rw [ite_eq_left hC]; exact ⟨id, ClearedStage.of_pending_eq rfl (requiredFrom.refl _)⟩
        rw [ite_eq_right hC]
        have hNC : hasCdtChildren st src = false := by simpa using hC
        by_cases h0 : cap.freeIndexWord = 0
        · rw [ite_eq_left h0]; exact ⟨id, ClearedStage.of_pending_eq rfl (requiredFrom.refl _)⟩
        rw [ite_eq_right h0]
        by_cases hD : ut.isDevice = true
        · rw [ite_eq_left hD]
          obtain ⟨hR, hPg⟩ := write 0 (fun h => by rw [hD] at h; cases h)
          refine ⟨fun hP a hOwn hReq => hP a (hPg a hOwn) (hR a hReq), ?_⟩
          refine ClearedStage.of_pending_eq ?_ hR
          rw [setCapFreeIndexWord_eq, setCapFreeIndex_pendingPhysicalWrites]
        rw [ite_eq_right hD]
        have hd : ut.isDevice = false := by simpa using hD
        have hNo := hNoPage cap utId ut hSlot hT hUo hNC hd
        by_cases hF : cap.freeIndexWord ≤ ut.regionSizeWord
        · simp only [hF, ↓reduceIte]
          exact loop st cn cap utId ut hInv hO hLk hT hUo (UInt64.le_iff_toNat_le.mp hF) hd
            (hFit utId ut hUo) (requiredFrom.refl _) (fun _ h => h) rfl hNo
        · simp only [hF, ↓reduceIte]
          obtain ⟨hR, hPg⟩ := write ut.regionSizeWord (fun _ => Nat.le_of_eq rfl)
          rw [setCapFreeIndexWord_eq] at hR hPg ⊢
          have r := loop _ (cn.setFreeIndex src.slot ut.regionSizeWord.toNat)
            (cap.withFreeIndexWord ut.regionSizeWord) utId ut
            (setCapFreeIndex_preserves_objects_invExt hInv) (setCapFreeIndex_objects_self hInv hO)
            (by rw [CNode.lookup_setFreeIndex_self, hLk]
                simp only [Option.map_some, Capability.withFreeIndex, UInt64.ofNat_toNat])
            hT (by rw [setCapFreeIndex_objects_ne hInv hNeU]; exact hUo) (Nat.le_of_eq rfl) hd (hFit utId ut hUo) hR hPg
            (setCapFreeIndex_pendingPhysicalWrites _ _ _) hNo
          exact r
    | _ => exact ⟨id, ClearedStage.of_pending_eq rfl (requiredFrom.refl _)⟩

/-! ## The carve -/

/-- **A carve leaves its source holding the capability it advanced**: the
destination is an empty slot, so it is not the source, and the source holds its
capability at the index past the carve. -/
theorem untypedRetypeObject_slotCapAt_src {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st st' : SystemState} (hInv : st.objects.invExt)
    (hF : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    ∃ (utCap : Capability) (U : SeLe4n.ObjId) (ut : UntypedObject),
      SystemState.lookupSlotCap st src = some utCap ∧ utCap.target = .object U ∧
      st.objects[U]? = some (.untyped ut) ∧
      st'.slotCapAt src = some (utCap.withFreeIndex
        (req.carveIndex ut (retypeFreeIndex st src utCap) + req.size)) := by
  obtain ⟨utCap, U, ut, st1, st2, hLkS, hTgt, hUt, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hF hStep
  obtain ⟨ut', cap', stCh, cn, hObjU, -, -, hLk', -, -, hObjA, hLkA, -, -, hStCh,
    -, hStIdx⟩ := untypedStage_ok_stores st st1 src U childId _ _ hInv hRt
  have hL := cspaceLookupSlot_ok_lookupSlotCap hLkS
  obtain rfl : utCap = cap' :=
    Option.some.inj (hL.symm.trans (cspaceLookupSlot_ok_lookupSlotCap hLk'))
  have hUo := (SystemState.getUntyped?_eq_some_iff st U ut).mp hUt
  rw [hUo] at hObjU; cases hObjU
  rw [CarveRequest.object_objectType] at hStIdx
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hInv hStCh
  have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInvCh hStIdx
  have hObjZ := CarveRequest.scrub_objects st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap)) req
  have hInvZ : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).objects.invExt := by
    rw [hObjZ]; exact hInv1
  obtain ⟨cnD, hGetD, -, hEmpty, hStD⟩ := cspaceInsertSlot_ok_decompose _ st2 dst _ hIns
  have hInv2 := storeObject_preserves_objects_invExt _ _ _ _ hInvZ hStD
  have hFr := SystemState.SlotTreeFrame.of_linkReach (SystemState.cdtAddChild_reach st2 src dst .retype) hInv2
  have hSrc2 : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).slotCapAt src = some (utCap.withFreeIndex
      (req.carveIndex ut (retypeFreeIndex st src utCap) + req.size)) := by
    unfold SystemState.slotCapAt SystemState.getObject?
    rw [hObjZ, storeObject_objects_eq _ _ _ _ hInvCh hStIdx]
    simp only [KernelObject.slotCap]
    rw [CNode.lookup_insert_eq _ _ _ (CNode.slotsUnique_holds _)
      (CNode.slotAddressable_of_lookup _ _ _ hLkA)]
    simp [CarveRequest.carveIndex]
  refine ⟨utCap, U, ut, hL, hTgt, hUo, ?_⟩
  have hD : src ≠ dst := by
    intro hE; subst hE
    have hO := (SystemState.getCNode?_eq_some_iff _ src.cnode cnD).mp hGetD
    rw [SystemState.slotCapAt_of_object hO] at hSrc2
    simp only [KernelObject.slotCap, hEmpty] at hSrc2; cases hSrc2
  refine (hFr.slotCapAt src).trans ?_
  show st2.slotCapAt src = _
  rw [cspaceInsertSlot_slotCapAt_ne hInvZ hIns src hD]
  exact hSrc2

/-- **A carve appends at most its scrub's zeroing**, which stores nothing. -/
theorem untypedRetypeObject_pendingPhysicalWrites {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {req : CarveRequest} {st st' : SystemState}
    (hInv : st.objects.invExt) (hF : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    ∃ ws, st'.pendingPhysicalWrites = st.pendingPhysicalWrites ++ ws ∧
      ∀ w ∈ ws, ∀ a, ¬ w.stores a := by
  obtain ⟨utCap, U, ut, st1, st2, -, -, -, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hF hStep
  obtain ⟨_, _, stCh, _, _, _, _, _, _, _, _, _, _, _, hStCh, _, hStIdx⟩ :=
    untypedStage_ok_stores st st1 src U childId _ _ hInv hRt
  obtain ⟨_, _, _, _, hStD⟩ := cspaceInsertSlot_ok_decompose _ st2 dst _ hIns
  show ∃ ws, (st2.cdtAddChild src dst .retype).pendingPhysicalWrites = _ ++ ws ∧ _
  rw [SystemState.cdtAddChild_pendingPhysicalWrites,
    storeObject_pendingPhysicalWrites_eq _ _ _ _ hStD]
  have h1 : st1.pendingPhysicalWrites = st.pendingPhysicalWrites := by
    rw [storeObject_pendingPhysicalWrites_eq _ _ _ _ hStIdx,
      storeObject_pendingPhysicalWrites_eq _ _ _ _ hStCh]
  rcases CarveRequest.scrub_pendingPhysicalWrites st1 ut
      (req.carveIndex ut (retypeFreeIndex st src utCap)) req with h | ⟨b, h⟩
  · exact ⟨[], by rw [h, h1, List.append_nil], by simp⟩
  · refine ⟨[PhysicalWrite.zeroPage b], by rw [h, h1], ?_⟩
    rintro w hw a ⟨p, v, hs, -⟩
    simp only [List.mem_singleton] at hw; subst hw; simp [storedWord?] at hs

/-- **A byte within a page's span from its base lies in the page**, when the
page ends inside the address space. -/
theorem pageOffset_bounds {a p : SeLe4n.PAddr} (hN : p.toNat + SeLe4n.pageBytes ≤ 2 ^ 64)
    (h : (a.word - p.word).toNat < SeLe4n.pageBytes) :
    p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + SeLe4n.pageBytes := by
  have hp : p.word.toNat = p.toNat := rfl
  have ha : a.word.toNat = a.toNat := rfl
  by_cases hle : p.word ≤ a.word
  · rw [UInt64.toNat_sub_of_le _ _ hle, hp, ha] at h
    have := UInt64.le_iff_toNat_le.mp hle; rw [hp, ha] at this; omega
  · exfalso
    rw [UInt64.le_iff_toNat_le, hp, ha] at hle
    rw [UInt64.toNat_sub, hp, ha, Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- **The pages a carved object owns start at the carve's index**: a frame, a
root and a table own the page there, and their sizes cover it; every other kind
owns none. -/
theorem CarveRequest.object_ownsPage {childId : SeLe4n.ObjId} {ut : UntypedObject} {idx : Nat}
    {req : CarveRequest} {p : SeLe4n.PAddr} (h : (req.object childId ut idx).ownsPage p) :
    p = SeLe4n.PAddr.ofWord (ut.regionBase.word + idx.toUInt64) ∧ SeLe4n.pageBytes ≤ req.size := by
  cases req <;> simp [CarveRequest.object, KernelObject.ownsPage, untypedNextFrame,
    untypedNextVSpaceRoot, untypedNextPageTable, VSpaceRoot.tableBase, VSpaceRoot.lookup,
    CarveRequest.size, objectTypeAllocSize, SeLe4n.pageBytes] at h ⊢ <;> first | exact h | exact h.symm

/-! ## The two facts the retype rests on

WS-UC UC8: carried by no kernel-wide proof yet, so each is a named premise of
the retype's page step alone (the WS-PK carry inventory lists them beside B1 to
B4).  Both speak of the bytes a retype through `src` hands out: from the index
its carve starts from (`retypeFreeIndex`, `0` when the slot has no derivation
child and the reset gives the region back) to the region's end. -/

/-- **R1: the bytes a retype through `src` hands out hold no owned page**, while
no object of the untyped's id range has outlived its last capability (the reset's
admission).  Where the slot has a derivation child the range is required zero
through `src` itself, so this follows from `pagesBelowFreeIndex`; where it has
none it says that every object the untyped was carved into has gone, as
`kids_nil_of_reset` proves of the carve records. -/
def retypeHandOutOwnsNoPage (st : SystemState) (src : CSpaceAddr) : Prop :=
  ∀ (cap : Capability) (utId : SeLe4n.ObjId) (ut : UntypedObject),
    st.slotCapAt src = some cap → cap.target = .object utId →
    st.objects[utId]? = some (.untyped ut) → ut.isDevice = false →
    strandedAt st.idPools utId = false →
    ∀ a : SeLe4n.PAddr, ut.regionBase.toNat + retypeFreeIndex st src cap ≤ a.toNat →
      a.toNat < ut.regionBase.toNat + ut.regionSize → ¬ st.objectPage a

/-- **R2: the bytes a retype through `src` hands out are required zero through
`src` alone**: no other slot holds a capability to a RAM untyped whose unused
part covers one of them, whether `src`'s untyped is RAM or device memory.  seL4's derivation rules are what keep it: an untyped
capability is derived only from a slot with no derivation child, and the source
is then set full (`untypedDeriveRefused`, `untypedSourceSetFull`); a child
untyped lies below its parent's index. -/
def retypeHandOutRequiredAtSourceOnly (st : SystemState) (src : CSpaceAddr) : Prop :=
  ∀ (cap : Capability) (utId : SeLe4n.ObjId) (ut : UntypedObject),
    st.slotCapAt src = some cap → cap.target = .object utId →
    st.objects[utId]? = some (.untyped ut) →
    ∀ a : SeLe4n.PAddr, ut.regionBase.toNat + retypeFreeIndex st src cap ≤ a.toNat →
      a.toNat < ut.regionBase.toNat + ut.regionSize →
      ∀ (r : SlotRef) (c : Capability) (oid : SeLe4n.ObjId) (u : UntypedObject),
        st.slotCapAt r = some c → c.target = .object oid →
        st.objects[oid]? = some (.untyped u) → u.isDevice = false →
        u.regionBase.toNat + c.freeIndex ≤ a.toNat →
        a.toNat < u.regionBase.toNat + u.regionSize → r = src

/-- **A carve's page step, from what it needs**: the source's index does not
move down (`hGrow`), and the object it hands out owns no page or, by R2, the
bytes it hands out were required zero through its source alone.  It requires no
byte its start did not, it records only a zeroing, and the page it hands out is
required zero by nothing after it. -/
theorem untypedRetypeObject_pageStep_of {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st st' : SystemState}
    (hB : capabilityInvariantBundle st) (hF : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st'))
    (hFit : untypedRegionsFit st)
    (hMode : ((∀ p ut idx, ¬ (req.object childId ut idx).ownsPage p) ∧
        (∀ ut idx u, req.object childId ut idx ≠ .untyped u) ∧
        ∀ (c : Capability) (utId : SeLe4n.ObjId) (ut : UntypedObject),
          SystemState.lookupSlotCap st src = some c → c.target = .object utId →
          st.objects[utId]? = some (.untyped ut) →
          ut.regionSize ≤ req.carveIndex ut (retypeFreeIndex st src c) + req.size) ∨
      (untypedRetypeStartsAtIndex st src ∧ retypeHandOutRequiredAtSourceOnly st src)) :
    requiredFrom st st' ∧ ClearedStage st st' ∧
      (pagesBelowFreeIndex st → pagesBelowFreeIndex st') := by
  have hInv : st.objects.invExt := hB.2.2.2.2.1
  obtain ⟨utCap, U, ut, hL, hT, hU, hAlloc, -, hObj, hCaps, -⟩ :=
    untypedRetypeObject_anatomy hInv hF hStep
  obtain ⟨utCap', U', ut', hL', hT', hU', hSrc'⟩ := untypedRetypeObject_slotCapAt_src hInv hF hStep
  have e1 : utCap' = utCap := Option.some.inj (hL'.symm.trans hL)
  subst utCap'
  rw [hT] at hT'; cases hT'
  rw [hU] at hU'; cases hU'
  have hBk := capabilityInvariantBundle_objectCapsBacked hB
  have hNW := hFit U ut hU
  have hrfi : retypeFreeIndex st src utCap ≤ req.carveIndex ut (retypeFreeIndex st src utCap) :=
    le_alignedCarveIndex _ _ _ _
  have hi : utCap.freeIndex ≤ req.carveIndex ut (retypeFreeIndex st src utCap) + req.size ∨
      ut.regionSize ≤ req.carveIndex ut (retypeFreeIndex st src utCap) + req.size := by
    rcases hMode with ⟨-, -, hG⟩ | ⟨hS, -⟩
    · exact .inr (hG utCap U ut hL hT hU)
    · exact .inl (Nat.le_trans (Nat.le_trans (hS utCap hL) hrfi) (Nat.le_add_right _ _))
  have hiU : (∃ u, req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap)) =
      .untyped u) → utCap.freeIndex ≤ req.carveIndex ut (retypeFreeIndex st src utCap) := by
    rintro ⟨u, hu⟩
    rcases hMode with ⟨-, hNU, -⟩ | ⟨hS, -⟩
    · exact absurd hu (hNU _ _ _)
    · exact Nat.le_trans (hS utCap hL) hrfi
  have hA : req.carveIndex ut (retypeFreeIndex st src utCap) + req.size ≤ ut.regionSize := by
    unfold UntypedObject.canAllocate at hAlloc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAlloc; exact hAlloc.2
  generalize hIdx : req.carveIndex ut (retypeFreeIndex st src utCap) = idx
    at hrfi hi hiU hA hObj hCaps hSrc'
  obtain ⟨cnA, hObjA, hLkA⟩ := SystemState.lookupSlotCap_cnode hL
  have hSlotA : st.slotCapAt src = some utCap := by
    rw [SystemState.slotCapAt_of_object hObjA]; exact hLkA
  have hNotUt : ∀ u, ¬ (st.objects[childId]? = some (.untyped u)) := fun u h => by
    rw [hF.1] at h; cases h
  have hObjU : ∀ oid u, st'.objects[oid]? = some (.untyped u) →
      (oid = childId ∧ KernelObject.untyped u = req.object childId ut idx) ∨
        st.objects[oid]? = some (.untyped u) :=
    fun oid u h => hObj oid _ h (fun _ e => by cases e) (fun _ e => by cases e)
  have hSrcFi : (utCap.withFreeIndex (idx + req.size)).freeIndex = idx + req.size :=
    Capability.withFreeIndex_freeIndex_of_lt _ (by have := ut.regionSize_lt; omega)
  -- every byte required after the carve was required before it
  have hReq : requiredFrom st st' := by
    rintro a ⟨r, c, oid, u, hR, hTc, hUo, hD, h1, h2⟩
    rcases hCaps r c hR with ⟨-, rfl⟩ | ⟨-, rfl⟩ | hPre
    · rw [CarveRequest.capability_eq, Capability.of_target] at hTc
      have hOid : oid = childId := by
        rcases CarveRequest.target_cases childId req with h | h <;> rw [h] at hTc <;> cases hTc
        rfl
      subst hOid
      rcases hObjU _ u hUo with ⟨-, hE⟩ | hPre
      · obtain ⟨b, hReqB, rfl⟩ := CarveRequest.object_eq_untyped hE.symm
        have hA' : idx + 2 ^ b ≤ ut.regionSize := by
          have hSz : req.size = 2 ^ b := by rw [hReqB]; rfl
          rw [← hSz]; exact hA
        have hi0 := hiU ⟨_, hE.symm⟩
        obtain ⟨hBase, hSize⟩ := untypedNextChild_placed hNW hA'
        rw [hBase] at h1; rw [hBase, hSize] at h2
        exact ⟨src, utCap, U, ut, hSlotA, hT, hU, hD, by omega, by omega⟩
      · exact absurd hPre (hNotUt u)
    · rw [Capability.withFreeIndex_target, hT] at hTc
      cases hTc
      rcases hObjU _ u hUo with ⟨hE, -⟩ | hPre
      · rw [hE, hF.1] at hU; cases hU
      rw [hU] at hPre; cases hPre
      rw [hSrcFi] at h1
      exact ⟨src, utCap, U, ut, hSlotA, hT, hU, hD, by rcases hi with hi | hi <;> omega, h2⟩
    · rcases hObjU _ u hUo with ⟨rfl, -⟩ | hPre'
      · exact absurd hF.1 (hBk.slotCapAt hPre hTc)
      · exact ⟨r, c, oid, u, hPre, hTc, hPre', hD, h1, h2⟩
  refine ⟨hReq, ?_, ?_⟩
  · obtain ⟨ws, hP, hNS⟩ := untypedRetypeObject_pendingPhysicalWrites hInv hF hStep
    exact ClearedStage.of_noStores hP hNS (fun a h => .inl (hReq a h))
  · rintro hPg a ⟨oid, o, p, ho, hp, hw⟩ ⟨r, c, oid', u, hR, hTc, hUo, hD, h1, h2⟩
    have hNC : ∀ cn, o ≠ .cnode cn := by rintro cn rfl; exact hp
    have hNT : ∀ t, o ≠ .tcb t := by rintro t rfl; exact hp
    rcases hObj oid o ho hNC hNT with ⟨hk, rfl⟩ | hOld
    · -- the page the carve hands out
      subst oid
      rcases hMode with ⟨hNP, -⟩ | ⟨-, hR2⟩
      · exact hNP p ut idx hp
      obtain ⟨rfl, hPgSz⟩ := CarveRequest.object_ownsPage hp
      have hPN : (SeLe4n.PAddr.ofWord (ut.regionBase.word + idx.toUInt64)).toNat =
          ut.regionBase.toNat + idx := by
        show (ut.regionBase.word + idx.toUInt64).toNat = _
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
        exact Nat.mod_eq_of_lt (by
          show ut.regionBase.word.toNat + idx < 2 ^ 64
          have : ut.regionBase.word.toNat = ut.regionBase.toNat := rfl
          have := ut.regionSize_lt; omega)
      obtain ⟨hlo, hhi⟩ := pageOffset_bounds (by rw [hPN]; omega) hw
      rw [hPN] at hlo hhi
      rcases hCaps r c hR with ⟨-, rfl⟩ | ⟨-, rfl⟩ | hPre
      · rw [CarveRequest.capability_eq, Capability.of_target] at hTc
        have hOid : oid' = childId := by
          rcases CarveRequest.target_cases childId req with h | h <;> rw [h] at hTc <;> cases hTc
          rfl
        subst hOid
        rw [Option.some.inj (ho.symm.trans hUo)] at hp
        exact hp
      · rw [hSrcFi] at h1
        rw [Capability.withFreeIndex_target, hT] at hTc; cases hTc
        rcases hObjU _ u hUo with ⟨hE, -⟩ | hPre
        · rw [hE, hF.1] at hU; cases hU
        rw [hU] at hPre; cases hPre
        omega
      · rcases hObjU _ u hUo with ⟨rfl, -⟩ | hPre'
        · exact absurd hF.1 (hBk.slotCapAt hPre hTc)
        obtain rfl := hR2 utCap U ut hSlotA hT hU a (by omega) (by omega)
          r c oid' u hPre hTc hPre' hD h1 h2
        rw [hSlotA] at hPre; cases hPre
        rw [hT] at hTc; cases hTc
        rw [hU] at hPre'; cases hPre'
        have hE := Option.some.inj (hSrc'.symm.trans hR)
        rw [← hE, hSrcFi] at h1
        omega
    · exact hPg a ⟨oid, o, p, hOld, hp, hw⟩ (hReq a ⟨r, c, oid', u, hR, hTc, hUo, hD, h1, h2⟩)

/-! ## Carrying R2 and the pages along the retype -/


/-- **A carve's page step**: it requires no byte its start did not, it records
only a zeroing, and the page it hands out is required zero by nothing after it
— its source's index moved past the page, and by R2 nothing else covered it. -/
theorem untypedRetypeObject_pageStep {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st st' : SystemState}
    (hB : capabilityInvariantBundle st) (hF : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st'))
    (hFit : untypedRegionsFit st) (hS : untypedRetypeStartsAtIndex st src)
    (hR2 : retypeHandOutRequiredAtSourceOnly st src) :
    requiredFrom st st' ∧ ClearedStage st st' ∧
      (pagesBelowFreeIndex st → pagesBelowFreeIndex st') :=
  untypedRetypeObject_pageStep_of hB hF hStep hFit (.inr ⟨hS, hR2⟩)

/-- **R2 reads the slots, the objects and the slot's derivation child alone.** -/
theorem retypeHandOutRequiredAtSourceOnly_of_objects_eq {s s' : SystemState} {src : CSpaceAddr}
    (hO : s'.objects = s.objects) (hC : hasCdtChildren s' src = hasCdtChildren s src)
    (h : retypeHandOutRequiredAtSourceOnly s src) : retypeHandOutRequiredAtSourceOnly s' src := by
  have hS : ∀ r, s'.slotCapAt r = s.slotCapAt r := fun r => by
    rw [SystemState.slotCapAt_eq_bind, SystemState.slotCapAt_eq_bind, hO]
  intro cap utId ut hSl hT hU a h1 h2 r c oid u hR hTc hUo hD h3 h4
  rw [hS] at hSl hR; rw [hO] at hU hUo
  rw [retypeFreeIndex_eq_ite, hC, ← retypeFreeIndex_eq_ite] at h1
  exact h cap utId ut hSl hT hU a h1 h2 r c oid u hR hTc hUo hD h3 h4

/-- **The reset's writes keep R2**: a chunk's clearing writes no slot and no
object, and the free index it lowers is the source's own, which has no
derivation child before or after, so the bytes handed out stay the whole
region. -/
theorem RetypeResetKeeps.requiredAtSourceOnly (src : CSpaceAddr) :
    RetypeResetKeeps src (fun s => s.objects.invExt ∧ retypeHandOutRequiredAtSourceOnly s src) := by
  refine ⟨fun ut fi hP => ⟨hP.1, retypeHandOutRequiredAtSourceOnly_of_objects_eq
    (untypedResetClear_objects ut fi _) (untypedResetClear_hasCdtChildren ut fi _ src) hP.2⟩, ?_⟩
  intro s cn cap utId ut idx hO hL hT hU hNC hP
  obtain ⟨hInv, h⟩ := hP
  refine ⟨setCapFreeIndex_preserves_objects_invExt hInv, ?_⟩
  have hNeU : utId ≠ src.cnode := by intro e; rw [e, hO] at hU; cases hU
  have hSrc : (setCapFreeIndex s src idx).slotCapAt src = some (cap.withFreeIndex idx) := by
    rw [SystemState.slotCapAt_of_object (setCapFreeIndex_objects_self hInv hO)]
    simp only [KernelObject.slotCap, CNode.lookup_setFreeIndex_self, hL, Option.map_some]
  have hSlot : s.slotCapAt src = some cap := by rw [SystemState.slotCapAt_of_object hO]; exact hL
  intro cap' utId' ut' hSl hT' hU' a h1 h2 r c oid u hR hTc hUo hD h3 h4
  rw [hSrc] at hSl; cases hSl
  rw [Capability.withFreeIndex_target, hT] at hT'; cases hT'
  rw [setCapFreeIndex_objects_ne hInv hNeU, hU] at hU'; cases hU'
  rw [retypeFreeIndex_eq_ite, hasCdtChildren_setCapFreeIndex hInv, hNC] at h1
  by_cases hr : r = src
  · exact hr
  rw [setCapFreeIndex_slotCapAt_ne hInv idx hr] at hR
  have hNeO : oid ≠ src.cnode := by
    intro e; rw [e, setCapFreeIndex_objects_self hInv hO] at hUo; cases hUo
  rw [setCapFreeIndex_objects_ne hInv hNeO] at hUo
  exact h cap utId ut hSlot hT hU a (by rw [retypeFreeIndex_eq_ite, hNC]; simpa using h1) h2
    r c oid u hR hTc hUo hD h3 h4

/-- **A carve keeps every region inside the address space.** -/
theorem untypedRetypeObject_preserves_untypedRegionsFit {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {req : CarveRequest} {st st' : SystemState}
    (hInv : st.objects.invExt) (hF : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st'))
    (hFit : untypedRegionsFit st) : untypedRegionsFit st' := by
  obtain ⟨utCap, U, ut, -, -, hU, hAlloc, -, hObj, -, -⟩ :=
    untypedRetypeObject_anatomy hInv hF hStep
  have hNW := hFit U ut hU
  have hA : req.carveIndex ut (retypeFreeIndex st src utCap) + req.size ≤ ut.regionSize := by
    unfold UntypedObject.canAllocate at hAlloc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAlloc; exact hAlloc.2
  intro oid u hUo
  rcases hObj oid _ hUo (fun _ e => by cases e) (fun _ e => by cases e) with ⟨-, hE⟩ | hPre
  · obtain ⟨b, hReq, rfl⟩ := CarveRequest.object_eq_untyped hE.symm
    have hA' : req.carveIndex ut (retypeFreeIndex st src utCap) + 2 ^ b ≤ ut.regionSize := by
      have hSz : req.size = 2 ^ b := by rw [hReq]; rfl
      rw [← hSz]; exact hA
    obtain ⟨hBase, hSize⟩ := untypedNextChild_placed hNW hA'
    rw [hBase, hSize]; omega
  · exact hFit oid u hPre

/-- **A carve keeps R2 for the next carve through its source**: the source's
index moves past the carve and the slot gains a derivation child, so the bytes
the next carve hands out lie past the carve; the child untyped a carve makes
lies below them. -/
theorem untypedRetypeObject_preserves_requiredAtSourceOnly {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {req : CarveRequest} {st st' : SystemState}
    (hB : capabilityInvariantBundle st) (hF : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st'))
    (hD0 : dst.cnode.word ≠ 0) (hFit : untypedRegionsFit st)
    (hR2 : retypeHandOutRequiredAtSourceOnly st src) :
    retypeHandOutRequiredAtSourceOnly st' src := by
  have hInv : st.objects.invExt := hB.2.2.2.2.1
  obtain ⟨utCap, U, ut, hL, hT, hU, hAlloc, -, hObj, hCaps, hCh⟩ :=
    untypedRetypeObject_anatomy hInv hF hStep
  obtain ⟨utCap', U', ut', hL', hT', hU', hSrc'⟩ := untypedRetypeObject_slotCapAt_src hInv hF hStep
  have e1 : utCap' = utCap := Option.some.inj (hL'.symm.trans hL)
  subst utCap'
  rw [hT] at hT'; cases hT'
  rw [hU] at hU'; cases hU'
  have hBk := capabilityInvariantBundle_objectCapsBacked hB
  have hNW := hFit U ut hU
  have hrfi : retypeFreeIndex st src utCap ≤ req.carveIndex ut (retypeFreeIndex st src utCap) :=
    le_alignedCarveIndex _ _ _ _
  have hA : req.carveIndex ut (retypeFreeIndex st src utCap) + req.size ≤ ut.regionSize := by
    unfold UntypedObject.canAllocate at hAlloc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAlloc; exact hAlloc.2
  generalize hIdx : req.carveIndex ut (retypeFreeIndex st src utCap) = idx at hrfi hA hObj hCaps hSrc'
  obtain ⟨cnA, hObjA, hLkA⟩ := SystemState.lookupSlotCap_cnode hL
  have hSlotA : st.slotCapAt src = some utCap := by
    rw [SystemState.slotCapAt_of_object hObjA]; exact hLkA
  have hNotUt : ∀ u, ¬ (st.objects[childId]? = some (.untyped u)) := fun u h => by
    rw [hF.1] at h; cases h
  have hObjU : ∀ oid u, st'.objects[oid]? = some (.untyped u) →
      (oid = childId ∧ KernelObject.untyped u = req.object childId ut idx) ∨
        st.objects[oid]? = some (.untyped u) :=
    fun oid u h => hObj oid _ h (fun _ e => by cases e) (fun _ e => by cases e)
  have hSrcFi : (utCap.withFreeIndex (idx + req.size)).freeIndex = idx + req.size :=
    Capability.withFreeIndex_freeIndex_of_lt _ (by have := ut.regionSize_lt; omega)
  intro cap utId u0 hSl hTg hU0 a h1 h2 r c oid u hR hTc hUo hD h3 h4
  rw [hSrc'] at hSl; cases hSl
  rw [Capability.withFreeIndex_target, hT] at hTg; cases hTg
  rcases hObjU _ u0 hU0 with ⟨hE, -⟩ | hPre
  · rw [hE, hF.1] at hU; cases hU
  rw [hU] at hPre; cases hPre
  rw [retypeFreeIndex_eq_ite, hCh hD0, ite_eq_left rfl, hSrcFi] at h1
  rcases hCaps r c hR with ⟨-, rfl⟩ | ⟨hr, -⟩ | hPre
  · rw [CarveRequest.capability_eq, Capability.of_target] at hTc
    have hOid : oid = childId := by
      rcases CarveRequest.target_cases childId req with h | h <;> rw [h] at hTc <;> cases hTc
      rfl
    subst hOid
    rcases hObjU _ u hUo with ⟨-, hE⟩ | hPre
    · obtain ⟨b, hReqB, rfl⟩ := CarveRequest.object_eq_untyped hE.symm
      have hA' : idx + 2 ^ b ≤ ut.regionSize := by
        have hSz : req.size = 2 ^ b := by rw [hReqB]; rfl
        rw [← hSz]; exact hA
      have hSz : req.size = 2 ^ b := by rw [hReqB]; rfl
      obtain ⟨hBase, hSize⟩ := untypedNextChild_placed hNW hA'
      rw [hBase, hSize] at h4; omega
    · exact absurd hPre (hNotUt u)
  · exact hr
  · rcases hObjU _ u hUo with ⟨rfl, -⟩ | hPre'
    · exact absurd hF.1 (hBk.slotCapAt hPre hTc)
    exact hR2 utCap U ut hSlotA hT hU a (by omega) h2 r c oid u hPre hTc hPre' hD h3 h4

/-- **A chain of carves through one slot keeps the pages below every free index
and owes the cleared bytes nothing**, from a state where the first carve starts
at or past its capability's index and R2 holds: each carve keeps both, and
leaves the next starting at its capability's index. -/
theorem RetypeCarveChain.pageStep {src : CSpaceAddr} {req : CarveRequest} {st st' : SystemState}
    (h : RetypeCarveChain src req st st') :
    capabilityInvariantBundle st → untypedRegionsFit st → untypedRetypeStartsAtIndex st src →
      retypeHandOutRequiredAtSourceOnly st src →
      (pagesBelowFreeIndex st → pagesBelowFreeIndex st') ∧ ClearedStage st st' := by
  induction h with
  | done _ => exact fun _ _ _ _ => ⟨id, ClearedStage.of_pending_eq rfl (requiredFrom.refl _)⟩
  | carve dst childId hF hDst hStep _ ih =>
    intro hB hFit hS hR2
    obtain ⟨-, hC1, hP1⟩ := untypedRetypeObject_pageStep hB hF hStep hFit hS hR2
    obtain ⟨hP2, hC2⟩ :=
      ih (untypedRetypeObject_preserves_capabilityInvariantBundle _ _ _ _ _ _ hB hF hStep)
        (untypedRetypeObject_preserves_untypedRegionsFit hB.2.2.2.2.1 hF hStep hFit)
        (untypedRetypeObject_startsAtIndex hB.2.2.2.2.1 hF hStep hDst)
        (untypedRetypeObject_preserves_requiredAtSourceOnly hB hF hStep hDst hFit hR2)
    exact ⟨hP2 ∘ hP1, hC1.trans hC2⟩

/-- **A carve chain whose request owns no page and is no untyped, from an
untyped no larger than one object**: each carve fills its source's whole region
(the request's size is at least the region's), so the source's index moves to
the region's end and nothing it handed out stays required. -/
theorem RetypeCarveChain.pageStep_filling {src : CSpaceAddr} {req : CarveRequest}
    {st st' : SystemState} (h : RetypeCarveChain src req st st')
    (hNP : ∀ childId p ut idx, ¬ (req.object childId ut idx).ownsPage p)
    (hNU : ∀ childId ut idx u, req.object childId ut idx ≠ .untyped u) :
    capabilityInvariantBundle st → untypedRegionsFit st →
      (∀ (c : Capability) (utId : SeLe4n.ObjId) (ut : UntypedObject),
        st.slotCapAt src = some c → c.target = .object utId →
        st.objects[utId]? = some (.untyped ut) → ut.regionSize ≤ req.size) →
      (pagesBelowFreeIndex st → pagesBelowFreeIndex st') ∧ ClearedStage st st' := by
  induction h with
  | done _ => exact fun _ _ _ => ⟨id, ClearedStage.of_pending_eq rfl (requiredFrom.refl _)⟩
  | carve dst childId hF hDst hStep _ ih =>
    intro hB hFit hFill
    have hInv : _ := hB.2.2.2.2.1
    obtain ⟨-, hC1, hP1⟩ := untypedRetypeObject_pageStep_of hB hF hStep hFit
      (.inl ⟨hNP childId, hNU childId, fun c U ut hc hT hU => by
        obtain ⟨cn, hO, hLk⟩ := SystemState.lookupSlotCap_cnode hc
        exact Nat.le_trans
          (hFill c U ut (by rw [SystemState.slotCapAt_of_object hO]; exact hLk) hT hU)
          (Nat.le_add_left _ _)⟩)
    obtain ⟨utCap, U, ut, hL, hT, hU, -, -, hObj, -, -⟩ := untypedRetypeObject_anatomy hInv hF hStep
    obtain ⟨utCap', U', ut', hL', hT', hU', hSrc'⟩ := untypedRetypeObject_slotCapAt_src hInv hF hStep
    have e1 : utCap' = utCap := Option.some.inj (hL'.symm.trans hL)
    subst utCap'
    rw [hT] at hT'; cases hT'
    rw [hU] at hU'; cases hU'
    obtain ⟨cn, hO, hLk⟩ := SystemState.lookupSlotCap_cnode hL
    have hSlot := (SystemState.slotCapAt_of_object hO).trans hLk
    obtain ⟨hP2, hC2⟩ :=
      ih (untypedRetypeObject_preserves_capabilityInvariantBundle _ _ _ _ _ _ hB hF hStep)
        (untypedRetypeObject_preserves_untypedRegionsFit hInv hF hStep hFit)
        (fun c U2 u hc hT2 hU2 => by
          rw [hSrc'] at hc; cases hc
          rw [Capability.withFreeIndex_target, hT] at hT2; cases hT2
          rcases hObj _ _ hU2 (fun _ e => by cases e) (fun _ e => by cases e) with
            ⟨-, hE⟩ | hPre
          · exact absurd hE.symm (hNU _ _ _ _)
          · rw [hU] at hPre; cases hPre
            exact hFill utCap U ut hSlot hT hU)
    exact ⟨hP2 ∘ hP1, hC1.trans hC2⟩

/-- **WS-UC UC8: a retype invocation keeps the pages below every free index and
owes the cleared bytes nothing beyond the zeroings it records**, under R1 and
R2 at its start.  The reset gives a region back only when its slot has no
derivation child, and the window's refusal admitted it only with no object of
the range outliving its last capability, so by R1 no owned page lies in what it
zeroes; each carve then hands out bytes that by R2 only the source required. -/
theorem untypedRetypeInvoke_pageStep {src dst : CSpaceAddr} {req : CarveRequest} {count : Nat}
    {st st' : SystemState} (hB : capabilityInvariantBundle st) (hR : st.retypeReady)
    (hFit : untypedRegionsFit st) (hR1 : retypeHandOutOwnsNoPage st src)
    (hR2 : retypeHandOutRequiredAtSourceOnly st src)
    (h : untypedRetypeInvoke src dst req count st = .ok ((), st')) :
    (pagesBelowFreeIndex st → pagesBelowFreeIndex st') ∧ ClearedStage st st' := by
  obtain ⟨hW, hP⟩ := untypedRetypeInvoke_ok h
  have hInv := hR.objectsInv
  obtain ⟨U, ut0, cap, a0, -, -, F⟩ := untypedRetypeWindowRefusal_none_frame hInv hR.bookkeeping hW
  obtain ⟨cnF, hOF, hLF⟩ := SystemState.lookupSlotCap_cnode F.lookup
  have hSlotF : st.slotCapAt src = some cap := by rw [SystemState.slotCapAt_of_object hOF]; exact hLF
  have hNoPage : ∀ (c : Capability) (utId : SeLe4n.ObjId) (ut : UntypedObject),
      st.slotCapAt src = some c → c.target = .object utId →
      st.objects[utId]? = some (.untyped ut) → hasCdtChildren st src = false →
      ut.isDevice = false → ∀ a, st.objectPage a →
        ¬ (ut.regionBase.toNat ≤ a.toNat ∧ a.toNat < ut.regionBase.toNat + ut.regionSize) := by
    intro c utId ut hSl hT hU hNC hD a hA ⟨h1, h2⟩
    rw [hSlotF] at hSl; cases hSl
    rw [F.target] at hT; cases hT
    have hStr : strandedAt st.idPools U = false := by
      have := F.reset; unfold retypeResetAdmitted at this; rw [hNC] at this; simpa using this
    exact hR1 cap U ut hSlotF F.target hU hD hStr a
      (by rw [retypeFreeIndex_eq_ite, hNC]; simpa using h1) h2 hA
  have hRes := untypedRetypeReset_pageStep src st hInv hFit hNoPage
  rcases hP with ⟨-, rfl⟩ | ⟨hPend, rfl⟩
  · exact hRes
  have hS := untypedRetypeReset_steps src st hInv
  have hR1' := hS.preserves (RetypeResetKeeps.retypeReady src) hR
  have hB1 := hS.preserves (RetypeResetKeeps.capabilityInvariantBundle src) hB
  have hFit1 := (hS.preserves (RetypeResetKeeps.untypedRegionsFit src) ⟨hInv, hFit⟩).2
  have hR2' := (hS.preserves (RetypeResetKeeps.requiredAtSourceOnly src) ⟨hInv, hR2⟩).2
  obtain ⟨s1, hChain, hE⟩ := untypedRetypeWindowResult_chain hR1' ((hS.refusal hInv).trans hW)
  rw [hE]
  obtain ⟨hP2, hC2⟩ :=
    hChain.pageStep hB1 hFit1 (untypedRetypeStartsAtIndex_of_not_pending hPend) hR2'
  exact ⟨fun hp => hP2 (hRes.1 hp), hRes.2.trans hC2⟩

/-- **What the retype's page step rests on, of the state an entry starts the
retype from**: the capability bundle, every region inside the address space,
and R1 and R2 for every slot.  WS-PK's carry: each `MappingStage` statement
read with `H := False` asks none of it. -/
def retypePagePremises (st : SystemState) : Prop :=
  capabilityInvariantBundle st ∧ untypedRegionsFit st ∧
    ∀ src, retypeHandOutOwnsNoPage st src ∧ retypeHandOutRequiredAtSourceOnly st src

/-- **A kind-preserving write keeps the retype's page premises**: it keeps every
slot's capability, every untyped record and every object's mapping facts, so
no page appears and no hand-out range moves (the links agree with the tree
before and after, and the tree is unchanged).  A register write, a trap-frame
save and a reply-word store are such writes. -/
theorem retypePagePremises.of_kindPreserving {st st' : SystemState} (h : retypePagePremises st)
    (hK : kindPreservingWrite st st') (hCdt : st'.cdt = st.cdt)
    (hPools : st'.idPools = st.idPools) (hI : st'.objects.invExt) : retypePagePremises st' := by
  obtain ⟨hB, hFit, hR⟩ := h
  have hB' := capabilityInvariantBundle_of_kindPreserving hB hCdt hI hK
  have hM := hK.mappingFactsKept
  have hSl : ∀ r, st'.slotCapAt r = st.slotCapAt r := fun r => by
    rw [SystemState.slotCapAt_eq_bind, SystemState.slotCapAt_eq_bind]
    rcases hK r.cnode with e | ⟨pre, post, hp, hq, hT, hn, hsl, -⟩
    · rw [e]
    · rw [hp, hq]; simp [(KernelObject.slots_eq_of_tcbSlots hT hn hsl).1]
  have hCh : ∀ r, hasCdtChildren st' r = hasCdtChildren st r := fun r => by
    rw [hasCdtChildren_eq_tree hB'.2.2.2.2.2.2.1.1, hasCdtChildren_eq_tree hB.2.2.2.2.2.2.1.1, hCdt]
  have hUt : ∀ oid (ut : UntypedObject), st'.objects[oid]? = some (KernelObject.untyped ut) →
      st.objects[oid]? = some (KernelObject.untyped ut) := fun oid ut ho => by
    have hU := hK.untyped oid
    rw [ho] at hU
    cases hO : st.objects[oid]? with
    | none => rw [hO] at hU; cases hU
    | some o =>
      rw [hO] at hU
      cases o <;> simp_all [KernelObject.untyped?]
  refine ⟨hB', fun oid ut ho => hFit oid ut (hUt oid ut ho), fun src => ⟨?_, ?_⟩⟩
  · intro cap utId ut hS hT hU hD hStr a h1 h2 hPg
    rw [hSl] at hS; rw [hPools] at hStr
    rw [retypeFreeIndex_eq_ite, hCh, ← retypeFreeIndex_eq_ite] at h1
    exact (hR src).1 cap utId ut hS hT (hUt _ _ hU) hD hStr a h1 h2
      (pagesFrom_of_mappingFactsKept hM a hPg)
  · intro cap utId ut hS hT hU a h1 h2 r c oid u hRc hTc hUo hD h3 h4
    rw [hSl] at hS hRc
    rw [retypeFreeIndex_eq_ite, hCh, ← retypeFreeIndex_eq_ite] at h1
    exact (hR src).2 cap utId ut hS hT (hUt _ _ hU) a h1 h2 r c oid u hRc hTc (hUt _ _ hUo) hD h3 h4

/-- **A step that keeps the objects, the tree and the id pools keeps the
retype's page premises.** -/
theorem retypePagePremises.of_objects_eq {st st' : SystemState} (h : retypePagePremises st)
    (hO : st'.objects = st.objects) (hCdt : st'.cdt = st.cdt)
    (hPools : st'.idPools = st.idPools) : retypePagePremises st' := by
  obtain ⟨hB, hFit, hR⟩ := h
  have hB' := capabilityInvariantBundle_of_objects_and_cdt_eq hB hO hCdt
  have hCh : ∀ r, hasCdtChildren st' r = hasCdtChildren st r := fun r => by
    rw [hasCdtChildren_eq_tree hB'.2.2.2.2.2.2.1.1, hasCdtChildren_eq_tree hB.2.2.2.2.2.2.1.1, hCdt]
  refine ⟨hB', fun oid ut ho => hFit oid ut (hO ▸ ho), fun src => ⟨?_,
    retypeHandOutRequiredAtSourceOnly_of_objects_eq hO (hCh src) (hR src).2⟩⟩
  intro cap utId ut hS hT hU hD hStr a h1 h2 hPg
  rw [SystemState.slotCapAt_eq_bind, hO, ← SystemState.slotCapAt_eq_bind] at hS
  rw [hO] at hU; rw [hPools] at hStr
  rw [retypeFreeIndex_eq_ite, hCh, ← retypeFreeIndex_eq_ite] at h1
  exact (hR src).1 cap utId ut hS hT hU hD hStr a h1 h2 (pagesFrom_of_objects_eq hO a hPg)

end SeLe4n.Kernel
