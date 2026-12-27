-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Lifecycle.Invariant.RegionsCleared
import SeLe4n.Kernel.Architecture.PhysicalWriteEffect

/-!
# The memory the hardware holds, and the bytes above every free index

The state's `machine.memory` is the model's memory: the carve's scrub and the
reset's clear write it, and the information-flow projection reads it.  The
kernel's other stores (a delivered message word, a table descriptor) and every
user store reach physical memory only: they are recorded on the physical-write
ledger, which the HAL applies at the entry's exit and which is then drained.
So the model's memory forgets them, and a fact stated over it says nothing
about the bytes the hardware holds.

This module carries a proof-only **hardware memory** beside the state:

* `PhysicalWrite.hwApply` is a recorded write's effect on the bytes, as the HAL
  performs it (`apply_physical_write`): a zeroing zeroes its range, a store
  writes its eight bytes little-endian, the rest store nothing.
* `hwCleared st m`: in `m`, every byte of a RAM untyped's region at or above a
  capability's free index is zero — the fact a carve from that index relies on,
  over the bytes a carve hands out.
* `HwStepKeepsCleared st st' ws`: what one step owes for `hwCleared` to pass
  from `st` to `st'` while the hardware applies `ws` in order.  Each byte the
  step requires zero either was required zero before and no store of `ws` writes
  it, or the last write of `ws` that reaches it is a zeroing.
  `hwCleared_step` is the step theorem, reused by every entry and by WS-PK.

Nothing here is compiled: the hardware memory is a ghost the proofs carry.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture



open Architecture.PhysicalWrite

/-- **The bytes `st` requires zero**: `a` lies in a RAM untyped's region at or
above the free index of a capability naming it. -/
def clearedRequired (st : SystemState) (a : SeLe4n.PAddr) : Prop :=
  ∃ (r : SlotRef) (cap : Capability) (oid : SeLe4n.ObjId) (ut : UntypedObject),
    st.slotCapAt r = some cap ∧ cap.target = .object oid ∧
    st.objects[oid]? = some (KernelObject.untyped ut) ∧ ut.isDevice = false ∧
    ut.regionBase.toNat + cap.freeIndex ≤ a.toNat ∧
    a.toNat < ut.regionBase.toNat + ut.regionSize

/-- **The hardware's bytes above every free index are zero**: every byte `st`
requires zero reads 0 in the hardware memory `m`. -/
def hwCleared (st : SystemState) (m : SeLe4n.GhostMemory) : Prop :=
  ∀ a, clearedRequired st a → m a = 0

/-- `untypedRegionsCleared` is `hwCleared` over the model's memory. -/
theorem untypedRegionsCleared_iff_hwCleared (st : SystemState) :
    untypedRegionsCleared st ↔ hwCleared st st.machine.memory := by
  constructor
  · rintro h a ⟨r, cap, oid, ut, hR, hT, hU, hD, hLo, hHi⟩
    exact h r cap oid ut hR hT hU hD a hLo hHi
  · intro h r cap oid ut hR hT hU hD a hLo hHi
    exact h a ⟨r, cap, oid, ut, hR, hT, hU, hD, hLo, hHi⟩

/-- **What one step owes the hardware's cleared bytes**: every byte `st'`
requires zero was required zero in `st` with no write of `ws` storing into it,
or the last write of `ws` that reaches it zeroes it. -/
def HwStepKeepsCleared (st st' : SystemState) (ws : List PhysicalWrite) : Prop :=
  ∀ a, clearedRequired st' a →
    (clearedRequired st a ∧ ∀ w ∈ ws, ¬ w.stores a) ∨ lastReachZeroes ws a

/-- **The step theorem**: a step that owes `HwStepKeepsCleared` carries the
hardware's cleared bytes across the writes it records. -/
theorem hwCleared_step {st st' : SystemState} {m : SeLe4n.GhostMemory}
    {ws : List PhysicalWrite} (hC : hwCleared st m) (hK : HwStepKeepsCleared st st' ws) :
    hwCleared st' (hwApplyAll m ws) := by
  intro a hReq
  rcases hK a hReq with ⟨hOld, hs⟩ | hL
  · exact hwApplyAll_zero_of_noStore (hC a hOld) hs
  · exact hwApplyAll_zero_of_lastReachZeroes hL

/-- A step that requires no new byte zero and stores into none it requires
owes nothing more. -/
theorem HwStepKeepsCleared.of_required_subset {st st' : SystemState}
    {ws : List PhysicalWrite}
    (hSub : ∀ a, clearedRequired st' a → clearedRequired st a)
    (hs : ∀ a, clearedRequired st a → ∀ w ∈ ws, ¬ w.stores a) :
    HwStepKeepsCleared st st' ws :=
  fun a h => .inl ⟨hSub a h, hs a (hSub a h)⟩

end SeLe4n.Kernel

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture
open Architecture.PhysicalWrite

-- ============================================================================
-- Within one entry: the hardware memory the ledger has reached
-- ============================================================================

/-- **The hardware memory part-way through an entry**: the memory `M` the
entry started on, with the writes `s` has recorded since applied in order.  An
entry starts on a drained ledger, so at its start this is `M` itself, and at its
exit it is what the HAL leaves once it applies the ledger. -/
noncomputable def hwView (M : SeLe4n.GhostMemory) (s : SystemState) : SeLe4n.GhostMemory :=
  hwApplyAll M s.pendingPhysicalWrites

/-- A free-index write records nothing. -/
theorem setCapFreeIndex_pendingPhysicalWrites (st : SystemState) (addr : CSpaceAddr) (idx : Nat) :
    (setCapFreeIndex st addr idx).pendingPhysicalWrites = st.pendingPhysicalWrites := by
  cases hO : st.objects[addr.cnode]? with
  | some o =>
    cases o with
    | cnode cn => exact storeObject_pendingPhysicalWrites_eq _ _ _ _ (setCapFreeIndex_eq_storeObject hO)
    | _ => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]
  | none => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]

/-- **The hardware memory a chunk leaves**: the chunk's bytes zero, the rest as
they were — the same bytes the model's memory clears
(`untypedResetClear_memory`), reached through the ledger entry the chunk
records. -/
theorem untypedResetClear_hwView (M : SeLe4n.GhostMemory) (ut : UntypedObject) (fi : UInt64)
    (st : SystemState) (hNoWrap : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64)
    (hfi : fi.toNat ≤ ut.regionSize) (hz : fi ≠ 0) (a : SeLe4n.PAddr) :
    hwView M (untypedResetClear ut fi st) a =
      if ut.regionBase.toNat + (untypedResetOffset ut fi).toNat ≤ a.toNat ∧
          a.toNat < ut.regionBase.toNat + fi.toNat
      then 0 else hwView M st a := by
  have hOff := untypedResetOffset_lt ut hz
  have hLen := untypedResetLength_toNat ut hz
  have hBase : (ut.regionBase.word + untypedResetOffset ut fi).toNat =
      ut.regionBase.toNat + (untypedResetOffset ut fi).toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by
      show ut.regionBase.word.toNat + _ < 2 ^ 64
      have : ut.regionBase.word.toNat = ut.regionBase.toNat := rfl
      omega)
  unfold hwView untypedResetClear
  rw [SystemState.pendingPhysicalWrites_recordPhysicalWrite]
  simp only [hwApplyAll, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change hwApply (hwApplyAll M st.pendingPhysicalWrites) _ a = _
  by_cases h : ut.regionBase.toNat + (untypedResetOffset ut fi).toNat ≤ a.toNat ∧
      a.toNat < ut.regionBase.toNat + fi.toNat
  · simp only [h, and_self, ite_true]
    apply hwApply_zeroes
    simp only [zeroes, SeLe4n.PAddr.toNat, SeLe4n.PAddr.val_ofWord, hBase, hLen]
    exact ⟨h.1, by have := h.2; simp only [SeLe4n.PAddr.toNat] at this; omega⟩
  · simp only [h, ite_false]
    apply hwApply_kept
    · simp only [zeroes, SeLe4n.PAddr.toNat, SeLe4n.PAddr.val_ofWord, hBase, hLen]
      intro hc; apply h; simp only [SeLe4n.PAddr.toNat]; omega
    · rintro ⟨p, v, hw, -⟩; simp [storedWord?] at hw

/-- A chunk only clears hardware bytes. -/
theorem untypedResetClear_hwView_zero_or_kept (M : SeLe4n.GhostMemory) (ut : UntypedObject)
    (fi : UInt64) (st : SystemState) (a : SeLe4n.PAddr) :
    hwView M (untypedResetClear ut fi st) a = 0 ∨ hwView M (untypedResetClear ut fi st) a = hwView M st a := by
  unfold hwView untypedResetClear
  rw [SystemState.pendingPhysicalWrites_recordPhysicalWrite]
  simp only [hwApplyAll, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change hwApply (hwApplyAll M st.pendingPhysicalWrites) _ a = 0 ∨
    hwApply (hwApplyAll M st.pendingPhysicalWrites) _ a = hwApplyAll M st.pendingPhysicalWrites a
  by_cases hz : (PhysicalWrite.zeroRange (SeLe4n.PAddr.ofWord (ut.regionBase.word +
      untypedResetOffset ut fi)) (untypedResetLength ut fi)).zeroes a
  · exact .inl (hwApply_zeroes hz)
  · exact .inr (hwApply_kept hz (by rintro ⟨p, v, hw, -⟩; simp [storedWord?] at hw))

theorem untypedResetChunk_hwView_eq (M : SeLe4n.GhostMemory) (src : CSpaceAddr) (ut : UntypedObject)
    (fi : UInt64) (st : SystemState) :
    hwView M (untypedResetChunk src ut fi st) = hwView M (untypedResetClear ut fi st) := by
  rw [untypedResetChunk_eq]; unfold hwView; rw [setCapFreeIndex_pendingPhysicalWrites]

/-- The reset loop only clears hardware bytes. -/
theorem untypedResetLoop_hwView_zero_or_kept (M : SeLe4n.GhostMemory) (src : CSpaceAddr)
    (ut : UntypedObject) (units fi : UInt64) (st : SystemState) (a : SeLe4n.PAddr) :
    hwView M (untypedResetLoop src ut units fi st) a = 0 ∨
      hwView M (untypedResetLoop src ut units fi st) a = hwView M st a := by
  induction units, fi, st using untypedResetLoop.induct src ut with
  | case1 units st => rw [untypedResetLoop]; simp only [↓reduceDIte, or_true]
  | case2 units fi st hz hP =>
    rw [untypedResetLoop]; simp only [hz, ↓reduceDIte, hP, ↓reduceIte, or_true]
  | case3 units fi st hz hP ih =>
    rw [untypedResetLoop]
    simp only [hz, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte]
    have hC := untypedResetClear_hwView_zero_or_kept M ut fi st a
    rw [← untypedResetChunk_hwView_eq M src] at hC
    rcases ih with h | h
    · exact Or.inl h
    · rw [h]; exact hC

/-- **The reset loop leaves the hardware's region bytes zero from the free index
it stops at**, given them zero from the index it starts at: every byte it gives
back it cleared in hardware. -/
theorem untypedResetLoop_hwZeroFrom (M : SeLe4n.GhostMemory) (src : CSpaceAddr) (ut : UntypedObject)
    (units fi : UInt64) (st : SystemState) (hNoWrap : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64)
    (hfi : fi.toNat ≤ ut.regionSize) (h : untypedRegionZeroFrom (hwView M st) ut fi.toNat) :
    untypedRegionZeroFrom (hwView M (untypedResetLoop src ut units fi st)) ut
      (untypedResetLoopIndex src ut units fi st).toNat := by
  induction units, fi, st using untypedResetLoop.induct src ut with
  | case1 units st =>
    rw [untypedResetLoop, untypedResetLoopIndex]; simp only [↓reduceDIte]; exact h
  | case2 units fi st hz hP =>
    rw [untypedResetLoop, untypedResetLoopIndex]
    simp only [hz, ↓reduceDIte, hP, ↓reduceIte]; exact h
  | case3 units fi st hz hP ih =>
    rw [untypedResetLoop, untypedResetLoopIndex]
    simp only [hz, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte]
    refine ih (Nat.le_trans (Nat.le_of_lt (untypedResetOffset_lt ut hz)) hfi) ?_
    intro a hLo hHi
    rw [untypedResetChunk_hwView_eq, untypedResetClear_hwView M ut fi st hNoWrap hfi hz a]
    split
    · rfl
    · next hOut => exact h a (by omega) hHi

/-- `hwCleared` read capability by capability, as `untypedRegionsCleared` is. -/
theorem hwCleared_iff (st : SystemState) (m : SeLe4n.GhostMemory) :
    hwCleared st m ↔ ∀ (r : SlotRef) (cap : Capability) (oid : SeLe4n.ObjId) (ut : UntypedObject),
      st.slotCapAt r = some cap → cap.target = .object oid →
      st.objects[oid]? = some (KernelObject.untyped ut) → ut.isDevice = false →
      untypedRegionZeroFrom m ut cap.freeIndex := by
  constructor
  · intro h r cap oid ut hR hT hU hD a hLo hHi
    exact h a ⟨r, cap, oid, ut, hR, hT, hU, hD, hLo, hHi⟩
  · rintro h a ⟨r, cap, oid, ut, hR, hT, hU, hD, hLo, hHi⟩
    exact h r cap oid ut hR hT hU hD a hLo hHi

/-- **The reset loop keeps the hardware's bytes above every free index zero**:
it only clears, and it lowers its capability's index only past bytes it
cleared in hardware. -/
theorem untypedResetLoop_preserves_hwCleared (M : SeLe4n.GhostMemory) (src : CSpaceAddr)
    (ut : UntypedObject) (utId : SeLe4n.ObjId) (cap : Capability) (cn : CNode)
    (units : UInt64) (st : SystemState) (hInv : st.objects.invExt)
    (hO : st.objects[src.cnode]? = some (.cnode cn)) (hL : cn.lookup src.slot = some cap)
    (hT : cap.target = .object utId) (hU : st.objects[utId]? = some (.untyped ut))
    (hNoWrap : ut.regionBase.toNat + ut.regionSize ≤ 2 ^ 64)
    (hfi : cap.freeIndex ≤ ut.regionSize)
    (hC : hwCleared st (hwView M st)) :
    hwCleared (untypedResetLoop src ut units cap.freeIndexWord st)
      (hwView M (untypedResetLoop src ut units cap.freeIndexWord st)) := by
  rw [hwCleared_iff] at hC ⊢
  have hCap : cap.withFreeIndexWord cap.freeIndexWord = cap := rfl
  obtain ⟨cn', hO', hL', hOther, -⟩ :=
    untypedResetLoop_capAt src ut cap units cap.freeIndexWord st cn hInv hO (by rw [hCap]; exact hL)
  have hMem := untypedResetLoop_hwView_zero_or_kept M src ut units cap.freeIndexWord st
  intro r c oid u hR hTc hUo hD
  have hNeO : oid ≠ src.cnode := by
    intro h; rw [h, hO'] at hUo; cases hUo
  have hUpre : st.objects[oid]? = some (.untyped u) := by
    rw [← (untypedResetLoop_objects_ne src ut units cap.freeIndexWord st hInv hNeO).1]; exact hUo
  by_cases hA : r.cnode = src.cnode
  · rw [SystemState.slotCapAt_of_object (hA ▸ hO')] at hR
    simp only [KernelObject.slotCap] at hR
    by_cases hS : r.slot = src.slot
    · rw [hS, hL'] at hR
      cases hR
      have hTo : oid = utId := by
        rw [Capability.withFreeIndexWord_target, hT] at hTc; cases hTc; rfl
      subst hTo
      rw [hU] at hUpre; cases hUpre
      rw [Capability.withFreeIndexWord_freeIndex]
      have hSlot : st.slotCapAt src = some cap := by
        rw [SystemState.slotCapAt_of_object hO]; exact hL
      exact untypedResetLoop_hwZeroFrom M src ut units cap.freeIndexWord st hNoWrap hfi
        (hC src cap oid ut hSlot hT hU hD)
    · rw [hOther _ hS] at hR
      have hPre : st.slotCapAt r = some c := by
        rw [SystemState.slotCapAt_of_object (hA ▸ hO)]; exact hR
      exact untypedRegionZeroFrom_of_clears hMem (hC r c oid u hPre hTc hUpre hD)
  · have hPre : st.slotCapAt r = some c := by
      unfold SystemState.slotCapAt SystemState.getObject? at hR ⊢
      rwa [(untypedResetLoop_objects_ne src ut units cap.freeIndexWord st hInv hA).1] at hR
    exact untypedRegionZeroFrom_of_clears hMem (hC r c oid u hPre hTc hUpre hD)

/-- **A free-index write keeps the hardware's cleared bytes** when the region is
zero in `m` from the index it writes: it changes no byte and no other
capability. -/
theorem setCapFreeIndexWord_preserves_hwCleared {st : SystemState} {m : SeLe4n.GhostMemory}
    {src : CSpaceAddr} {cn : CNode} {cap : Capability} {utId : SeLe4n.ObjId}
    {ut : UntypedObject} (w : UInt64) (hInv : st.objects.invExt)
    (hO : st.objects[src.cnode]? = some (.cnode cn)) (hL : cn.lookup src.slot = some cap)
    (hT : cap.target = .object utId) (hU : st.objects[utId]? = some (.untyped ut))
    (hZ : ut.isDevice = false → untypedRegionZeroFrom m ut w.toNat)
    (hC : hwCleared st m) :
    hwCleared (setCapFreeIndexWord st src w) m := by
  rw [hwCleared_iff] at hC ⊢
  rw [setCapFreeIndexWord_eq]
  have hO' := setCapFreeIndex_objects_self (idx := w.toNat) hInv hO
  intro r c oid u hR hTc hUo hD
  have hNeO : oid ≠ src.cnode := by
    intro h; rw [h, hO'] at hUo; cases hUo
  have hUpre : st.objects[oid]? = some (.untyped u) := by
    rw [← setCapFreeIndex_objects_ne (idx := w.toNat) hInv hNeO]; exact hUo
  by_cases hA : r.cnode = src.cnode
  · rw [SystemState.slotCapAt_of_object (hA ▸ hO')] at hR
    simp only [KernelObject.slotCap] at hR
    by_cases hS : r.slot = src.slot
    · rw [hS, CNode.lookup_setFreeIndex_self, hL] at hR
      simp only [Option.map_some, Option.some.injEq] at hR
      subst hR
      rw [Capability.withFreeIndex_target, hT] at hTc
      cases hTc
      rw [hU] at hUpre; cases hUpre
      rw [Capability.withFreeIndex_toNat, Capability.withFreeIndexWord_freeIndex]
      exact hZ hD
    · rw [CNode.lookup_setFreeIndex_ne _ _ (Ne.symm hS)] at hR
      have hPre : st.slotCapAt r = some c := by
        rw [SystemState.slotCapAt_of_object (hA ▸ hO)]; exact hR
      exact hC r c oid u hPre hTc hUpre hD
  · have hPre : st.slotCapAt r = some c := by
      unfold SystemState.slotCapAt SystemState.getObject? at hR
      unfold SystemState.slotCapAt SystemState.getObject?
      rwa [setCapFreeIndex_objects_ne hInv hA] at hR
    exact hC r c oid u hPre hTc hUpre hD

/-- **The retype's reset keeps the hardware's bytes above every free index
zero** (WS-UC UC8.2), whether it runs to the end or stops at a preemption point:
every byte it gives back by lowering the index it zeroed through the ledger, so
the hardware holds zero there whatever the model's memory says.  A device
untyped's index drops to `0` with nothing cleared, which the fact does not
cover, as seL4 never clears device memory. -/
theorem untypedRetypeReset_preserves_hwCleared (M : SeLe4n.GhostMemory) (src : CSpaceAddr)
    (st : SystemState) (hInv : st.objects.invExt) (hFit : untypedRegionsFit st)
    (hC : hwCleared st (hwView M st)) :
    hwCleared (untypedRetypeReset src st) (hwView M (untypedRetypeReset src st)) := by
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
          have hV : hwView M (setCapFreeIndexWord st src 0) = hwView M st := by
            unfold hwView; rw [setCapFreeIndexWord_eq, setCapFreeIndex_pendingPhysicalWrites]
          rw [hV]
          exact setCapFreeIndexWord_preserves_hwCleared 0 hInv hO hLk hT hUo
            (fun h => by rw [hD] at h; cases h) hC
        rw [ite_eq_right hD]
        by_cases hF : cap.freeIndexWord ≤ ut.regionSizeWord
        · simp only [hF, ↓reduceIte]
          exact untypedResetLoop_preserves_hwCleared M src ut utId cap cn 0 st hInv hO
            hLk hT hUo hNW (UInt64.le_iff_toNat_le.mp hF) hC
        · simp only [hF, ↓reduceIte]
          have hNeU : utId ≠ src.cnode := by intro h; rw [h, hO] at hUo; cases hUo
          have hV : hwView M (setCapFreeIndexWord st src ut.regionSizeWord) = hwView M st := by
            unfold hwView; rw [setCapFreeIndexWord_eq, setCapFreeIndex_pendingPhysicalWrites]
          have hC1 := setCapFreeIndexWord_preserves_hwCleared ut.regionSizeWord hInv
            hO hLk hT hUo (fun _ a h1 h2 => by
              simp only [UntypedObject.regionSizeWord_toNat] at h1; exact absurd h2 (by omega)) hC
          rw [← hV] at hC1
          rw [setCapFreeIndexWord_eq] at hC1 ⊢
          exact untypedResetLoop_preserves_hwCleared M src ut utId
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

end SeLe4n.Kernel
