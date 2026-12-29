-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Lifecycle.Operations.RetypeWindowAdmission
import SeLe4n.Kernel.Lifecycle.Operations.UntypedRegionReset
import SeLe4n.Kernel.Capability.Invariant.Preservation.Bookkeeping

/-!
# The retype's reset, as steps a proof can follow

WS-UC UC8.  A retype through an untyped capability with no derivation child
first resets the untyped (`untypedRetypeReset`, seL4's `resetUntypedCap`).
Its writes are of two kinds, and a proof about the retype follows them one at
a time (`RetypeResetSteps`):

* a chunk's bytes cleared, the model's memory and one ledger entry
  (`untypedResetClear`), which writes no object;
* the capability's free index lowered (`setCapFreeIndex`), at a slot that holds
  a capability naming an untyped and has no derivation child.

An invariant kept by both is kept by the reset (`RetypeResetSteps.preserves`).
The window's carves then start from the state the reset leaves, from the same
checks the window made before it (`RetypeResetSteps.frame`), so an admitted
retype whose reset finished is a reset and a window's carves
(`untypedRetypeInvoke_steps`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **Where a reset clears**: the capability in `src` names the untyped `ut`,
and the free index `fi` the chunk lies below is inside its region, so every
byte the clear writes is in `ut`'s region (`untypedResetClear_memory`). -/
def ResetClearAt (src : CSpaceAddr) (st : SystemState) (ut : UntypedObject) (fi : UInt64) : Prop :=
  ∃ cn cap utId, st.objects[src.cnode]? = some (.cnode cn) ∧ cn.lookup src.slot = some cap ∧
    cap.target = .object utId ∧ st.objects[utId]? = some (.untyped ut) ∧ fi ≠ 0 ∧
    fi.toNat ≤ ut.regionSize

/-- **The writes of a retype's reset through `src`**, from one state to
another: chunks cleared (`clear`) and the capability's free index lowered
(`lower`), at a slot holding a capability that names an untyped and has no
derivation child, so lowering its index leaves no derived capability
behind it. -/
inductive RetypeResetSteps (src : CSpaceAddr) : SystemState → SystemState → Prop
  | done (st : SystemState) : RetypeResetSteps src st st
  | clear {st st' : SystemState} (ut : UntypedObject) (fi : UInt64) (hA : ResetClearAt src st ut fi)
      (rest : RetypeResetSteps src (untypedResetClear ut fi st) st') : RetypeResetSteps src st st'
  | lower {st st' : SystemState} (cn : CNode) (cap : Capability) (utId : SeLe4n.ObjId)
      (ut : UntypedObject) (idx : Nat)
      (hO : st.objects[src.cnode]? = some (.cnode cn)) (hL : cn.lookup src.slot = some cap)
      (hT : cap.target = .object utId) (hU : st.objects[utId]? = some (.untyped ut))
      (hNC : hasCdtChildren st src = false)
      (rest : RetypeResetSteps src (setCapFreeIndex st src idx) st') : RetypeResetSteps src st st'

/-- The two kinds of reset write a step must keep `P` across. -/
structure RetypeResetKeeps (src : CSpaceAddr) (P : SystemState → Prop) : Prop where
  clear : ∀ {s : SystemState} (ut : UntypedObject) (fi : UInt64), P s → P (untypedResetClear ut fi s)
  lower : ∀ {s : SystemState} (cn : CNode) (cap : Capability) (utId : SeLe4n.ObjId)
      (ut : UntypedObject) (idx : Nat),
      s.objects[src.cnode]? = some (.cnode cn) → cn.lookup src.slot = some cap →
      cap.target = .object utId → s.objects[utId]? = some (.untyped ut) →
      hasCdtChildren s src = false → P s → P (setCapFreeIndex s src idx)

/-- **An invariant both kinds of reset write keep, the reset keeps.** -/
theorem RetypeResetSteps.preserves {src : CSpaceAddr} {P : SystemState → Prop}
    (K : RetypeResetKeeps src P) {st st' : SystemState} (h : RetypeResetSteps src st st')
    (hP : P st) : P st' := by
  induction h with
  | done _ => exact hP
  | clear ut fi _ _ ih => exact ih (K.clear ut fi hP)
  | lower cn cap utId ut idx hO hL hT hU hNC _ ih => exact ih (K.lower cn cap utId ut idx hO hL hT hU hNC hP)

/-- **What both kinds of reset write do, the reset does**: a relation that is
reflexive and transitive and holds across each write from a state satisfying
`P`, which both keep, holds across the reset. -/
theorem RetypeResetSteps.rel {src : CSpaceAddr} {P : SystemState → Prop}
    {R : SystemState → SystemState → Prop}
    (hRefl : ∀ s, R s s) (hTrans : ∀ {a b c}, R a b → R b c → R a c)
    (K : RetypeResetKeeps src P)
    (hClear : ∀ {s : SystemState} (ut : UntypedObject) (fi : UInt64), ResetClearAt src s ut fi →
      P s → R s (untypedResetClear ut fi s))
    (hLower : ∀ {s : SystemState} (cn : CNode) (cap : Capability) (utId : SeLe4n.ObjId)
      (ut : UntypedObject) (idx : Nat),
      s.objects[src.cnode]? = some (.cnode cn) → cn.lookup src.slot = some cap →
      cap.target = .object utId → s.objects[utId]? = some (.untyped ut) →
      hasCdtChildren s src = false → P s → R s (setCapFreeIndex s src idx))
    {st st' : SystemState} (h : RetypeResetSteps src st st') (hP : P st) : R st st' := by
  induction h with
  | done s => exact hRefl s
  | clear ut fi hA _ ih => exact hTrans (hClear ut fi hA hP) (ih (K.clear ut fi hP))
  | lower cn cap utId ut idx hO hL hT hU hNC _ ih =>
    exact hTrans (hLower cn cap utId ut idx hO hL hT hU hNC hP)
      (ih (K.lower cn cap utId ut idx hO hL hT hU hNC hP))

-- ============================================================================
-- What each write keeps
-- ============================================================================

/-- A free-index write keeps every slot's derivation links. -/
theorem CNode.setFreeIndex_linkNodeWord (cn : CNode) (slot : SeLe4n.Slot) (idx : Nat)
    (s : SeLe4n.Slot) (f : LinkField) :
    (cn.setFreeIndex slot idx).linkNodeWord s f = cn.linkNodeWord s f := by
  rw [← CNode.setFreeIndexCells_eq]; rfl

/-- **A free-index write leaves whether a slot has a derivation child.** -/
theorem hasCdtChildren_setCapFreeIndex {st : SystemState} {a : CSpaceAddr} {idx : Nat}
    (hInv : st.objects.invExt) (r : CSpaceAddr) :
    hasCdtChildren (setCapFreeIndex st a idx) r = hasCdtChildren st r := by
  unfold hasCdtChildren SystemState.linkHasChild
  rw [SystemState.slotLinkNodeWord_def, SystemState.slotLinkNodeWord_def]
  cases hO : st.objects[a.cnode]? with
  | none => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]
  | some o =>
    cases o with
    | cnode cn =>
      by_cases hr : r.cnode = a.cnode
      · rw [hr, setCapFreeIndex_objects_self hInv hO, hO]
        simp only [KernelObject.linkNodeWord, CNode.setFreeIndex_linkNodeWord]
      · rw [setCapFreeIndex_objects_ne hInv hr]
    | _ => all_goals (unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO])

/-- A free-index write leaves every other slot's capability as it was. -/
theorem setCapFreeIndex_slotCapAt_ne {st : SystemState} (hInv : st.objects.invExt)
    {a r : SlotRef} (idx : Nat) (h : r ≠ a) :
    (setCapFreeIndex st a idx).slotCapAt r = st.slotCapAt r := by
  by_cases e : r.cnode = a.cnode
  · cases hC : st.objects[a.cnode]? with
    | some o =>
      cases o with
      | cnode cn =>
        rw [SystemState.slotCapAt_of_object (show st.objects[r.cnode]? = _ by rw [e]; exact hC),
          SystemState.slotCapAt_of_object (show (setCapFreeIndex st a idx).objects[r.cnode]? = _ by
            rw [e]; exact setCapFreeIndex_objects_self hInv hC)]
        exact CNode.lookup_setFreeIndex_ne _ _ (fun es => h (by cases r; cases a; simp_all))
      | _ => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hC]
    | none => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hC]
  · rw [SystemState.slotCapAt_eq_bind, SystemState.slotCapAt_eq_bind,
      setCapFreeIndex_objects_ne hInv e]

/-- A chunk's clearing writes no object, no tree and no pool. -/
@[simp] theorem untypedResetClear_cdt (ut : UntypedObject) (fi : UInt64) (st : SystemState) :
    (untypedResetClear ut fi st).cdt = st.cdt := rfl

@[simp] theorem untypedResetClear_idPools (ut : UntypedObject) (fi : UInt64) (st : SystemState) :
    (untypedResetClear ut fi st).idPools = st.idPools := rfl

@[simp] theorem untypedResetClear_hasCdtChildren (ut : UntypedObject) (fi : UInt64)
    (st : SystemState) (r : CSpaceAddr) :
    hasCdtChildren (untypedResetClear ut fi st) r = hasCdtChildren st r := rfl

-- ============================================================================
-- The reset is its steps
-- ============================================================================

/-- **The reset loop is reset steps**, from a slot holding a capability that
names the untyped `ut` (at `utId`) and has no derivation child. -/
theorem untypedResetLoop_steps (src : CSpaceAddr) (ut : UntypedObject) (utId : SeLe4n.ObjId)
    (cap : Capability) (hT : cap.target = .object utId) :
    ∀ (units fi : UInt64) (st : SystemState) (cn : CNode), st.objects.invExt →
      st.objects[src.cnode]? = some (.cnode cn) →
      cn.lookup src.slot = some (cap.withFreeIndexWord fi) →
      st.objects[utId]? = some (.untyped ut) → hasCdtChildren st src = false →
      fi.toNat ≤ ut.regionSize →
      RetypeResetSteps src st (untypedResetLoop src ut units fi st) := by
  intro units fi st
  induction units, fi, st using untypedResetLoop.induct src ut with
  | case1 units st => intro _ _ _ _ _ _ _; rw [untypedResetLoop]; exact .done _
  | case2 units fi st hz hP =>
    intro _ _ _ _ _ _ _
    rw [untypedResetLoop]; simp only [hz, ↓reduceDIte, hP, ↓reduceIte]; exact .done _
  | case3 units fi st hz hP ih =>
    intro cn hInv hO hL hU hNC hfi
    rw [untypedResetLoop]
    simp only [hz, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte]
    have hInv1 : (untypedResetClear ut fi st).objects.invExt := hInv
    have hNeU : utId ≠ src.cnode := by intro h; rw [h, hO] at hU; cases hU
    refine .clear ut fi ⟨cn, _, utId, hO, hL, by rw [Capability.withFreeIndexWord_target, hT], hU,
      hz, hfi⟩ (.lower cn (cap.withFreeIndexWord fi) utId ut
      (untypedResetOffset ut fi).toNat hO hL (by rw [Capability.withFreeIndexWord_target, hT])
      hU hNC ?_)
    rw [← untypedResetChunk_eq]
    refine ih (cn.setFreeIndex src.slot (untypedResetOffset ut fi).toNat) ?_ ?_ ?_ ?_ ?_
      (Nat.le_trans (Nat.le_of_lt (untypedResetOffset_lt ut hz)) hfi)
    · rw [untypedResetChunk_eq]; exact setCapFreeIndex_preserves_objects_invExt hInv1
    · rw [untypedResetChunk_eq]; exact setCapFreeIndex_objects_self hInv1 hO
    · rw [CNode.setFreeIndex_of_lookup hL, CNode.lookup_insert_eq _ _ _ (CNode.slotsUnique_holds _)
        (CNode.slotAddressable_of_lookup _ _ _ hL)]
      simp [Capability.withFreeIndex, Capability.withFreeIndexWord]
    · rw [untypedResetChunk_eq, setCapFreeIndex_objects_ne hInv1 hNeU]; exact hU
    · rw [untypedResetChunk_eq, hasCdtChildren_setCapFreeIndex hInv1]; exact hNC

/-- **The retype's reset is reset steps.** -/
theorem untypedRetypeReset_steps (src : CSpaceAddr) (st : SystemState)
    (hInv : st.objects.invExt) : RetypeResetSteps src st (untypedRetypeReset src st) := by
  unfold untypedRetypeReset
  cases hL : SystemState.lookupSlotCap st src with
  | none => exact .done _
  | some cap =>
    dsimp only
    cases hT : cap.target with
    | object utId =>
      dsimp only
      cases hU : st.getUntyped? utId with
      | none => exact .done _
      | some ut =>
        dsimp only
        obtain ⟨cn, hO, hLk⟩ := SystemState.lookupSlotCap_cnode hL
        have hUo := (SystemState.getUntyped?_eq_some_iff st utId ut).mp hU
        by_cases hC : hasCdtChildren st src = true
        · rw [ite_eq_left hC]; exact .done _
        rw [ite_eq_right hC]
        have hNC : hasCdtChildren st src = false := by simpa using hC
        by_cases h0 : cap.freeIndexWord = 0
        · rw [ite_eq_left h0]; exact .done _
        rw [ite_eq_right h0]
        by_cases hD : ut.isDevice = true
        · rw [ite_eq_left hD, setCapFreeIndexWord_eq]
          exact .lower cn cap utId ut _ hO hLk hT hUo hNC (.done _)
        rw [ite_eq_right hD]
        by_cases hF : cap.freeIndexWord ≤ ut.regionSizeWord
        · simp only [hF, ↓reduceIte]
          exact untypedResetLoop_steps src ut utId cap hT 0 cap.freeIndexWord st cn hInv hO
            (by rw [show cap.withFreeIndexWord cap.freeIndexWord = cap from rfl]; exact hLk) hUo hNC
            (UInt64.le_iff_toNat_le.mp hF)
        · simp only [hF, ↓reduceIte]; rw [setCapFreeIndexWord_eq]
          have hNeU : utId ≠ src.cnode := by intro h; rw [h, hO] at hUo; cases hUo
          refine .lower cn cap utId ut ut.regionSizeWord.toNat hO hLk hT hUo hNC ?_
          exact untypedResetLoop_steps src ut utId cap hT 0 ut.regionSizeWord _
            (cn.setFreeIndex src.slot ut.regionSizeWord.toNat)
            (setCapFreeIndex_preserves_objects_invExt hInv) (setCapFreeIndex_objects_self hInv hO)
            (by rw [CNode.setFreeIndex_of_lookup hLk, CNode.lookup_insert_eq _ _ _
                  (CNode.slotsUnique_holds _) (CNode.slotAddressable_of_lookup _ _ _ hLk)]
                simp only [Capability.withFreeIndex, Capability.withFreeIndexWord,
                  UInt64.ofNat_toNat])
            (by rw [setCapFreeIndex_objects_ne hInv hNeU]; exact hUo)
            (by rw [hasCdtChildren_setCapFreeIndex hInv]; exact hNC) (Nat.le_refl _)
    | _ => exact .done _

/-- **The retype's reset keeps every RAM untyped's region cleared from each
capability's free index** (WS-UC UC8), whether it runs to the end or stops at a
preemption point partway: each chunk it clears lies below the capability's
index and the index is lowered only past cleared bytes
(`untypedResetLoop_preserves_untypedRegionsCleared`).  A device untyped's
index drops to `0` with nothing cleared, which the fact does not cover, as seL4
never clears device memory; an index past the region's end is first lowered to
the end, past which nothing is owed. -/
theorem untypedRetypeReset_preserves_untypedRegionsCleared (src : CSpaceAddr)
    (st : SystemState) (hInv : st.objects.invExt) (hFit : untypedRegionsFit st)
    (hC : untypedRegionsCleared st) : untypedRegionsCleared (untypedRetypeReset src st) := by
  unfold untypedRetypeReset
  cases hL : SystemState.lookupSlotCap st src with
  | none => exact hC
  | some cap =>
    dsimp only
    cases hT : cap.target with
    | object utId =>
      dsimp only
      cases hU : st.getUntyped? utId with
      | none => exact hC
      | some ut =>
        dsimp only
        obtain ⟨cn, hO, hLk⟩ := SystemState.lookupSlotCap_cnode hL
        have hUo := (SystemState.getUntyped?_eq_some_iff st utId ut).mp hU
        have hNW := hFit utId ut hUo
        by_cases hCh : hasCdtChildren st src = true
        · rw [ite_eq_left hCh]; exact hC
        rw [ite_eq_right hCh]
        by_cases h0 : cap.freeIndexWord = 0
        · rw [ite_eq_left h0]; exact hC
        rw [ite_eq_right h0]
        by_cases hD : ut.isDevice = true
        · rw [ite_eq_left hD]
          exact setCapFreeIndexWord_preserves_untypedRegionsCleared 0 hInv hO hLk hT hUo
            (fun h => by rw [hD] at h; cases h) hC
        rw [ite_eq_right hD]
        by_cases hF : cap.freeIndexWord ≤ ut.regionSizeWord
        · simp only [hF, ↓reduceIte]
          exact untypedResetLoop_preserves_untypedRegionsCleared src ut utId cap cn 0 st hInv hO
            hLk hT hUo hNW (UInt64.le_iff_toNat_le.mp hF) hC
        · simp only [hF, ↓reduceIte]
          have hNeU : utId ≠ src.cnode := by intro h; rw [h, hO] at hUo; cases hUo
          have hC1 := setCapFreeIndexWord_preserves_untypedRegionsCleared ut.regionSizeWord hInv
            hO hLk hT hUo (fun _ a h1 h2 => by
              simp only [UntypedObject.regionSizeWord_toNat] at h1; exact absurd h2 (by omega)) hC
          rw [setCapFreeIndexWord_eq] at hC1 ⊢
          exact untypedResetLoop_preserves_untypedRegionsCleared src ut utId
            (cap.withFreeIndexWord ut.regionSizeWord)
            (cn.setFreeIndex src.slot ut.regionSizeWord.toNat) 0 _
            (setCapFreeIndex_preserves_objects_invExt hInv) (setCapFreeIndex_objects_self hInv hO)
            (by rw [CNode.setFreeIndex_of_lookup hLk, CNode.lookup_insert_eq _ _ _
                  (CNode.slotsUnique_holds _) (CNode.slotAddressable_of_lookup _ _ _ hLk)]
                simp only [Capability.withFreeIndex, Capability.withFreeIndexWord,
                  UInt64.ofNat_toNat])
            (by rw [Capability.withFreeIndexWord_target]; exact hT)
            (by rw [setCapFreeIndex_objects_ne hInv hNeU]; exact hUo) hNW
            (by simp) hC1
    | _ => exact hC

-- ============================================================================
-- The window's refusal reads nothing the reset writes
-- ============================================================================

/-- A free-index write leaves every slot empty or occupied as it was. -/
theorem CNode.lookup_setFreeIndex_isNone (cn : CNode) (slot s : SeLe4n.Slot) (idx : Nat) :
    ((cn.setFreeIndex slot idx).lookup s).isNone = (cn.lookup s).isNone := by
  cases h : cn.lookup s with
  | none => rw [CNode.lookup_setFreeIndex_none _ _ _ _ h]
  | some c =>
    cases h' : (cn.setFreeIndex slot idx).lookup s with
    | none =>
      have hR := CNode.lookup_setFreeIndex_none (cn.setFreeIndex slot idx) slot s idx h'
      by_cases hEq : slot = s
      · subst hEq; rw [CNode.lookup_setFreeIndex_self, h] at h'; cases h'
      · rw [CNode.lookup_setFreeIndex_ne _ _ hEq, h] at h'; cases h'
    | some _ => rfl

/-- **A free-index write leaves every destination's refusal.** -/
theorem cspaceDstRefusal_setCapFreeIndex {st : SystemState} {a : CSpaceAddr} {idx : Nat}
    (hInv : st.objects.invExt) (r : CSpaceAddr) :
    cspaceDstRefusal r (setCapFreeIndex st a idx) = cspaceDstRefusal r st := by
  unfold cspaceDstRefusal
  cases hO : st.objects[a.cnode]? with
  | none => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]
  | some o =>
    cases o with
    | cnode cn =>
      by_cases hr : r.cnode = a.cnode
      · have hC : st.getCNode? r.cnode = some cn :=
          (SystemState.getCNode?_eq_some_iff _ _ _).mpr (hr ▸ hO)
        have hC' : (setCapFreeIndex st a idx).getCNode? r.cnode =
            some (cn.setFreeIndex a.slot idx) :=
          (SystemState.getCNode?_eq_some_iff _ _ _).mpr (hr ▸ setCapFreeIndex_objects_self hInv hO)
        rw [hC, hC']
        have hA : (cn.setFreeIndex a.slot idx).slotAddressable r.slot = cn.slotAddressable r.slot := by
          unfold CNode.slotAddressable CNode.slotCount; simp
        have hN := CNode.lookup_setFreeIndex_isNone cn a.slot r.slot idx
        simp only [hA]
        split
        · rfl
        · cases h1 : cn.lookup r.slot <;> cases h2 : (cn.setFreeIndex a.slot idx).lookup r.slot <;>
            simp_all
      · have : (setCapFreeIndex st a idx).getCNode? r.cnode = st.getCNode? r.cnode := by
          unfold SystemState.getCNode?
          rw [setCapFreeIndex_objects_ne hInv hr]
        rw [this]
    | _ => all_goals (unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO])

/-- The window's slot refusal reads each destination's refusal alone. -/
theorem retypeWindowSlotsRefusal_of_dst {st st' : SystemState}
    (h : ∀ r, cspaceDstRefusal r st' = cspaceDstRefusal r st) (dstCnode : SeLe4n.ObjId)
    (dstSlot : SeLe4n.Slot) :
    ∀ (i k : Nat), retypeWindowSlotsRefusal st' dstCnode dstSlot i k =
      retypeWindowSlotsRefusal st dstCnode dstSlot i k
  | _, 0 => rfl
  | i, k + 1 => by
    have e := retypeWindowSlotsRefusal_eq st' ⟨dstCnode, dstSlot⟩ i k
    have e' := retypeWindowSlotsRefusal_eq st ⟨dstCnode, dstSlot⟩ i k
    simp only at e e'
    rw [e, e', h, retypeWindowSlotsRefusal_of_dst h dstCnode dstSlot (i + 1) k]

/-- A free-index write leaves the window's slot refusal. -/
theorem retypeWindowSlotsRefusal_setCapFreeIndex {st : SystemState} {a : CSpaceAddr} {idx : Nat}
    (hInv : st.objects.invExt) (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (i k : Nat) :
    retypeWindowSlotsRefusal (setCapFreeIndex st a idx) dstCnode dstSlot i k =
      retypeWindowSlotsRefusal st dstCnode dstSlot i k :=
  retypeWindowSlotsRefusal_of_dst (cspaceDstRefusal_setCapFreeIndex hInv) dstCnode dstSlot i k

/-- The window's address refusal reads the address width and the pools alone. -/
theorem retypeWindowAddressRefusal_of_eq {st st' : SystemState}
    (hM : st'.machine.physicalAddressWidth = st.machine.physicalAddressWidth)
    (hP : st'.idPools = st.idPools) (u : SeLe4n.ObjId) :
    ∀ (i k : Nat), retypeWindowAddressRefusal st' u i k = retypeWindowAddressRefusal st u i k
  | _, 0 => rfl
  | i, k + 1 => by
    unfold retypeWindowAddressRefusal objectIdInAddressSpace
    rw [hM, hP, retypeWindowAddressRefusal_of_eq hM hP u (i + 1) k]

/-- A free-index write leaves the slot holding the capability with that index. -/
theorem lookupSlotCap_setCapFreeIndex_self {st : SystemState} {src : CSpaceAddr} {cn : CNode}
    {cap : Capability} {idx : Nat} (hInv : st.objects.invExt)
    (hO : st.objects[src.cnode]? = some (.cnode cn)) (hL : cn.lookup src.slot = some cap) :
    SystemState.lookupSlotCap (setCapFreeIndex st src idx) src = some (cap.withFreeIndex idx) := by
  unfold SystemState.lookupSlotCap SystemState.lookupCNode
  rw [setCapFreeIndex_objects_self hInv hO]
  simp only
  rw [CNode.setFreeIndex_of_lookup hL, CNode.lookup_insert_eq _ _ _ (CNode.slotsUnique_holds _)
    (CNode.slotAddressable_of_lookup _ _ _ hL)]

/-- A free-index write leaves every untyped record: it writes a CNode over a
CNode. -/
theorem getUntyped?_setCapFreeIndex {st : SystemState} {src : CSpaceAddr} {cn : CNode}
    {idx : Nat} (hInv : st.objects.invExt) (hO : st.objects[src.cnode]? = some (.cnode cn))
    (u : SeLe4n.ObjId) : (setCapFreeIndex st src idx).getUntyped? u = st.getUntyped? u := by
  rw [SystemState.getUntyped?_eq_bind, SystemState.getUntyped?_eq_bind]
  by_cases hu : u = src.cnode
  · rw [hu, setCapFreeIndex_objects_self hInv hO, hO]; rfl
  · rw [setCapFreeIndex_objects_ne hInv hu]

/-- **A free-index write through a slot with no derivation child leaves the
window's refusal**: the capability's target is kept, and with no child the
carve starts from 0 whatever its index. -/
theorem untypedRetypeWindowRefusal_setCapFreeIndex {st : SystemState} {src dst : CSpaceAddr}
    {cn : CNode} {cap : Capability} {idx : Nat} (req : CarveRequest) (count : Nat)
    (hInv : st.objects.invExt) (hO : st.objects[src.cnode]? = some (.cnode cn))
    (hL : cn.lookup src.slot = some cap) (hNC : hasCdtChildren st src = false) :
    untypedRetypeWindowRefusal (setCapFreeIndex st src idx) src dst req count =
      untypedRetypeWindowRefusal st src dst req count := by
  have hL' := lookupSlotCap_setCapFreeIndex_self (idx := idx) hInv hO hL
  have hL0 : SystemState.lookupSlotCap st src = some cap := by
    unfold SystemState.lookupSlotCap SystemState.lookupCNode; rw [hO]; exact hL
  have hNC' := hasCdtChildren_setCapFreeIndex (a := src) (idx := idx) hInv src
  have hPools : (setCapFreeIndex st src idx).idPools = st.idPools := storeCNodeWith_idPools _ _ _
  have hM := setCapFreeIndex_machine st src idx
  unfold untypedRetypeWindowRefusal untypedRetypeWindowRefusalWith
  rw [hL', hL0, hM]
  simp only [Capability.withFreeIndex_target]
  cases hT : cap.target with
  | object u =>
    simp only
    rw [getUntyped?_setCapFreeIndex hInv hO u]
    cases st.getUntyped? u with
    | none => rfl
    | some _ =>
    simp only
    rw [retypeWindowSlotsRefusal_setCapFreeIndex hInv]
    unfold retypeResetAdmitted retypeFreeIndexWord
    rw [hNC', hNC, hPools, retypeWindowAddressRefusal_of_eq (congrArg MachineState.physicalAddressWidth hM) hPools]
    simp only [Bool.false_eq_true, ↓reduceIte]
  | _ => rfl

/-- **A chunk's clearing leaves the window's refusal**: it writes no object,
no pool and none of the machine state the refusal reads. -/
theorem untypedRetypeWindowRefusal_untypedResetClear (ut : UntypedObject) (fi : UInt64)
    (st : SystemState) (src dst : CSpaceAddr) (req : CarveRequest) (count : Nat) :
    untypedRetypeWindowRefusal (untypedResetClear ut fi st) src dst req count =
      untypedRetypeWindowRefusal st src dst req count := by
  unfold untypedRetypeWindowRefusal untypedRetypeWindowRefusalWith
  simp only [retypeWindowSlotsRefusal_of_dst (st' := untypedResetClear ut fi st) (st := st)
      (fun _ => rfl),
    retypeWindowAddressRefusal_of_eq (st' := untypedResetClear ut fi st) (st := st) rfl rfl]
  rfl

/-- **The reset leaves the window's refusal.** -/
theorem RetypeResetSteps.refusal {src dst : CSpaceAddr} {req : CarveRequest} {count : Nat}
    {st st' : SystemState} (h : RetypeResetSteps src st st') (hInv : st.objects.invExt) :
    untypedRetypeWindowRefusal st' src dst req count =
      untypedRetypeWindowRefusal st src dst req count := by
  induction h with
  | done _ => rfl
  | clear ut fi _ _ ih =>
    exact (ih hInv).trans (untypedRetypeWindowRefusal_untypedResetClear _ _ _ _ _ _ _)
  | lower cn cap utId ut idx hO hL hT hU hNC _ ih =>
    exact (ih (setCapFreeIndex_preserves_objects_invExt hInv)).trans
      (untypedRetypeWindowRefusal_setCapFreeIndex req count hInv hO hL hNC)

/-- **Whether a retype stops after its reset and carves nothing**: the reset
stopped at a preemption point (`untypedResetPending`), or (WS-UC UC9) the carve
is built in its range and the reset cleared bytes, which reach memory only at
the entry's commit (`untypedRetypeResetK`).  The restarted call owes no reset
once the reset is done (`untypedRetypeStops_of_not_pending`). -/
noncomputable def untypedRetypeStops (src : CSpaceAddr) (req : CarveRequest) (st : SystemState) :
    Bool :=
  (carvesIntoRange req.kindWord && untypedResetClearsRegion src st) ||
    untypedResetPending src (untypedRetypeReset src st)

/-- **Progress**: a retype whose reset is done does not stop, whatever it
carves: it carves without resetting again. -/
theorem untypedRetypeStops_of_not_pending {src : CSpaceAddr} {req : CarveRequest}
    {st : SystemState} (h : untypedResetPending src st = false) :
    untypedRetypeStops src req st = false := by
  unfold untypedRetypeStops
  rw [untypedResetClearsRegion_of_not_pending h, untypedRetypeReset_of_not_pending h, h]
  simp

/-- **WS-UC UC8: the retype invocation** — seL4's `invokeUntyped_Retype`: every
refusal first (`untypedRetypeWindowRefusal`, which reads no byte the reset
writes), then the reset a capability with no derivation child owes
(`untypedRetypeReset`), then the window's carves from 0.  A reset that stopped
at a preemption point commits what it cleared and carves nothing
(`untypedRetypeStops`): the specification commits that state, and the
compiled arm answers the internal `preempted` with it, so the thread restarts
the call, which resumes the reset where it stopped (`untypedResetLoopIndex_lt`).
WS-UC UC9: a carve built in its range stops the same way after a reset that
cleared bytes, and the restarted call carves.
An admitted retype through a capability with a child, or whose untyped is
already reset, is the window (`untypedRetypeInvoke_of_not_pending`). -/
noncomputable def untypedRetypeInvoke (src dst : CSpaceAddr) (req : CarveRequest) (count : Nat) :
    Kernel Unit :=
  fun st =>
    match untypedRetypeWindowRefusal st src dst req count with
    | some e => .error e
    | none =>
      if untypedRetypeStops src req st then .ok ((), untypedRetypeReset src st)
      else .ok ((), untypedRetypeWindowResult src dst req count (untypedRetypeReset src st))


/-- **A successful retype invocation is a refusal-free check**, then either a
reset that stopped (the state it leaves committed, nothing carved) or a reset
that finished and the window's carves from the state it leaves. -/
theorem untypedRetypeInvoke_ok {src dst : CSpaceAddr} {req : CarveRequest} {count : Nat}
    {st st' : SystemState} (h : untypedRetypeInvoke src dst req count st = .ok ((), st')) :
    untypedRetypeWindowRefusal st src dst req count = none ∧
      ((untypedRetypeStops src req st = true ∧ st' = untypedRetypeReset src st) ∨
        (untypedResetPending src (untypedRetypeReset src st) = false ∧
          st' = untypedRetypeWindowResult src dst req count (untypedRetypeReset src st))) := by
  unfold untypedRetypeInvoke at h
  cases hR : untypedRetypeWindowRefusal st src dst req count with
  | some e => rw [hR] at h; cases h
  | none =>
    rw [hR] at h
    simp only at h
    refine ⟨rfl, ?_⟩
    cases hP : untypedRetypeStops src req st <;>
      simp only [hP, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq,
        true_and] at h
    · refine .inr ⟨?_, h.symm⟩
      unfold untypedRetypeStops at hP
      simp only [Bool.or_eq_false_iff] at hP
      exact hP.2
    · exact .inl ⟨rfl, h.symm⟩

/-- **An admitted retype whose untyped owes no reset is the window**: the
progress a restarted call makes once its reset is done. -/
theorem untypedRetypeInvoke_of_reset_done {src dst : CSpaceAddr} {req : CarveRequest}
    {count : Nat} {st : SystemState} (hP : untypedResetPending src st = false) :
    untypedRetypeInvoke src dst req count st = untypedRetypeWindow src dst req count st := by
  unfold untypedRetypeInvoke untypedRetypeWindow
  rw [untypedRetypeStops_of_not_pending hP, untypedRetypeReset_of_not_pending hP]
  rfl

/-- **An admitted retype through a capability with a child is the window.** -/
theorem untypedRetypeInvoke_of_not_pending {src dst : CSpaceAddr} {req : CarveRequest}
    {count : Nat} {st : SystemState} (hNC : hasCdtChildren st src = true) :
    untypedRetypeInvoke src dst req count st = untypedRetypeWindow src dst req count st :=
  untypedRetypeInvoke_of_reset_done (by unfold untypedResetPending; split <;> simp [hNC])

/-- A reset leaves the id pools. -/
theorem RetypeResetSteps.idPools {src : CSpaceAddr} {st st' : SystemState}
    (h : RetypeResetSteps src st st') : st'.idPools = st.idPools :=
  h.preserves (P := fun s => s.idPools = st.idPools)
    ⟨fun _ _ hP => hP, fun _ _ _ _ _ _ _ _ _ _ hP => (storeCNodeWith_idPools _ _ _).trans hP⟩ rfl

/-- The reset's writes keep the object store well formed. -/
theorem RetypeResetKeeps.objects_invExt (src : CSpaceAddr) :
    RetypeResetKeeps src (fun s => s.objects.invExt) :=
  ⟨fun _ _ hP => hP, fun _ _ _ _ _ _ _ _ _ _ hP => setCapFreeIndex_preserves_objects_invExt hP⟩

/-- **What an admitted retype writes**: a reset through `src`, then, unless it
stopped, a window's carves at fresh ids and their draw. -/
def RetypeInvokeSteps (src : CSpaceAddr) (st st' : SystemState) : Prop :=
  ∃ mid, RetypeResetSteps src st mid ∧ (st' = mid ∨ RetypeWindowSteps mid st')

/-- The reset's writes keep the store ready for a retype. -/
theorem RetypeResetKeeps.retypeReady (src : CSpaceAddr) :
    RetypeResetKeeps src SystemState.retypeReady :=
  ⟨fun _ _ R => R.of_tables_eq rfl, fun _ _ _ _ _ _ _ _ _ _ R =>
    ⟨setCapFreeIndex_preserves_objects_invExt R.objectsInv,
      setCapFreeIndex_preserves_bookkeepingAgrees R.objectsInv R.bookkeeping⟩⟩

/-- **WS-UC UC8: a successful retype invocation is its reset's steps to a state
ready for a retype, whose window refuses nothing** (the window's checks read
nothing the reset writes, `RetypeResetSteps.refusal`), then either nothing more
(the reset stopped) or the window's carves from that state. -/
theorem untypedRetypeInvoke_mid {src dst : CSpaceAddr} {req : CarveRequest} {count : Nat}
    {st st' : SystemState} (hR : st.retypeReady)
    (h : untypedRetypeInvoke src dst req count st = .ok ((), st')) :
    ∃ mid, RetypeResetSteps src st mid ∧ mid.retypeReady ∧
      untypedRetypeWindowRefusal mid src dst req count = none ∧
      (st' = mid ∨ st' = untypedRetypeWindowResult src dst req count mid) := by
  obtain ⟨hW, hP | hP⟩ := untypedRetypeInvoke_ok h
  all_goals
    have hS := untypedRetypeReset_steps src st hR.objectsInv
    refine ⟨_, hS, hS.preserves (RetypeResetKeeps.retypeReady src) hR,
      (hS.refusal hR.objectsInv).trans hW, ?_⟩
  · exact .inl hP.2
  · exact .inr hP.2

/-- **WS-UC UC8: a successful retype invocation is its reset's steps and,
where the reset finished, the window's carves**, on a store ready for a
retype (`untypedRetypeInvoke_mid`). -/
theorem untypedRetypeInvoke_steps {src dst : CSpaceAddr} {req : CarveRequest} {count : Nat}
    {st st' : SystemState} (hR : st.retypeReady)
    (h : untypedRetypeInvoke src dst req count st = .ok ((), st')) :
    RetypeInvokeSteps src st st' := by
  obtain ⟨mid, hS, hRm, hW, hE | hE⟩ := untypedRetypeInvoke_mid hR h
  · exact ⟨mid, hS, .inl hE⟩
  · exact ⟨mid, hS, .inr (hE ▸ untypedRetypeWindowResult_steps hRm hW)⟩

/-- **An invariant the reset's writes, every carve and the draw keep, an
admitted retype keeps.** -/
theorem RetypeInvokeSteps.preserves {src : CSpaceAddr} {P : SystemState → Prop}
    (K : RetypeResetKeeps src P)
    (hKeep : ∀ {src dst childId req s s1}, P s → carveIdFresh s childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → P s1)
    (hDraw : ∀ {s : SystemState} (pools : IdPools), P s → P { s with idPools := pools })
    {st st' : SystemState} (h : RetypeInvokeSteps src st st') (hP : P st) : P st' := by
  obtain ⟨mid, hS, rfl | hW⟩ := h
  · exact hS.preserves K hP
  · exact hW.preserves hKeep hDraw (hS.preserves K hP)

/-- **What the reset's writes, every carve and the draw do, an admitted retype
does.** -/
theorem RetypeInvokeSteps.rel {src : CSpaceAddr} {P : SystemState → Prop}
    {R : SystemState → SystemState → Prop}
    (hRefl : ∀ s, R s s) (hTrans : ∀ {a b c}, R a b → R b c → R a c)
    (K : RetypeResetKeeps src P)
    (hClear : ∀ {s : SystemState} (ut : UntypedObject) (fi : UInt64), ResetClearAt src s ut fi →
      P s → R s (untypedResetClear ut fi s))
    (hLower : ∀ {s : SystemState} (cn : CNode) (cap : Capability) (utId : SeLe4n.ObjId)
      (ut : UntypedObject) (idx : Nat),
      s.objects[src.cnode]? = some (.cnode cn) → cn.lookup src.slot = some cap →
      cap.target = .object utId → s.objects[utId]? = some (.untyped ut) →
      hasCdtChildren s src = false → P s → R s (setCapFreeIndex s src idx))
    (hKeep : ∀ {src dst childId req s s1}, P s → carveIdFresh s childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → P s1)
    (hStep : ∀ {src dst childId req s s1}, P s → carveIdFresh s childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → R s s1)
    (hDraw : ∀ {s : SystemState} (pools : IdPools), P s → R s { s with idPools := pools })
    {st st' : SystemState} (h : RetypeInvokeSteps src st st') (hP : P st) : R st st' := by
  obtain ⟨mid, hS, rfl | hW⟩ := h
  · exact hS.rel hRefl hTrans K hClear hLower hP
  · exact hTrans (hS.rel hRefl hTrans K hClear hLower hP)
      (hW.rel hRefl hTrans hKeep hStep hDraw (hS.preserves K hP))

end SeLe4n.Kernel
