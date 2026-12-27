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

-- ============================================================================
-- The carve
-- ============================================================================

/-- **A carve's scrub records at most one write, a page zeroing.** -/
theorem CarveRequest.scrub_pendingPhysicalWrites (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) :
    (req.scrub st ut idx).pendingPhysicalWrites = st.pendingPhysicalWrites ∨
      ∃ b, (req.scrub st ut idx).pendingPhysicalWrites =
        st.pendingPhysicalWrites ++ [PhysicalWrite.zeroPage b] := by
  cases req <;> simp only [CarveRequest.scrub, true_or]
  · unfold carveZeroFrame
    split
    · exact .inl rfl
    · exact .inr ⟨_, by simp only [SystemState.pendingPhysicalWrites,
        PhysicalWriteLedger.toList_pushAfter, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  all_goals exact .inr ⟨_, by simp only [SystemState.pendingPhysicalWrites,
        PhysicalWriteLedger.toList_pushAfter, Bool.false_eq_true, ↓reduceIte]; rfl⟩

/-- Appending one zeroing only clears hardware bytes. -/
theorem hwApplyAll_append_zeroPage_zero_or_kept (M : SeLe4n.GhostMemory) (ws : List PhysicalWrite)
    (b a : SeLe4n.PAddr) :
    hwApplyAll M (ws ++ [PhysicalWrite.zeroPage b]) a = 0 ∨
      hwApplyAll M (ws ++ [PhysicalWrite.zeroPage b]) a = hwApplyAll M ws a := by
  simp only [hwApplyAll, List.foldl_append, List.foldl_cons, List.foldl_nil]
  by_cases hz : (PhysicalWrite.zeroPage b).zeroes a
  · exact .inl (hwApply_zeroes hz)
  · exact .inr (hwApply_kept hz (by rintro ⟨p, v, hw, -⟩; simp [storedWord?] at hw))

/-- **A carve only clears hardware bytes**: its stores record nothing and its
scrub records a page zeroing or nothing. -/
theorem untypedRetypeObject_hwView_zero_or_kept (M : SeLe4n.GhostMemory) {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {req : CarveRequest} {st st' : SystemState}
    (hInv : st.objects.invExt) (hF : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st')) (a : SeLe4n.PAddr) :
    hwView M st' a = 0 ∨ hwView M st' a = hwView M st a := by
  obtain ⟨utCap, U, ut, st1, st2, -, -, -, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hF hStep
  obtain ⟨_, _, stCh, _, _, _, _, _, _, _, _, _, _, _, hStCh, _, hStIdx⟩ :=
    untypedStage_ok_stores st st1 src U childId _ _ hInv hRt
  obtain ⟨_, _, _, _, hStD⟩ := cspaceInsertSlot_ok_decompose _ st2 dst _ hIns
  unfold hwView
  show hwApplyAll M (st2.cdtAddChild src dst .retype).pendingPhysicalWrites a = 0 ∨
    hwApplyAll M (st2.cdtAddChild src dst .retype).pendingPhysicalWrites a = _
  rw [SystemState.cdtAddChild_pendingPhysicalWrites,
    storeObject_pendingPhysicalWrites_eq _ _ _ _ hStD]
  have h1 : st1.pendingPhysicalWrites = st.pendingPhysicalWrites := by
    rw [storeObject_pendingPhysicalWrites_eq _ _ _ _ hStIdx,
      storeObject_pendingPhysicalWrites_eq _ _ _ _ hStCh]
  rcases CarveRequest.scrub_pendingPhysicalWrites st1 ut
      (req.carveIndex ut (retypeFreeIndex st src utCap)) req with h | ⟨b, h⟩
  · rw [h, h1]; exact .inr rfl
  · rw [h, h1]; exact hwApplyAll_append_zeroPage_zero_or_kept M _ b a

/-- **A carve keeps the hardware's bytes above every free index zero**, when it
starts at or past its capability's free index: the bytes it hands out lay above
that index, and a child untyped it makes is zero throughout in hardware. -/
theorem untypedRetypeObject_preserves_hwCleared (M : SeLe4n.GhostMemory) {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {req : CarveRequest} {st st' : SystemState}
    (hB : capabilityInvariantBundle st) (hF : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st'))
    (hFit : untypedRegionsFit st) (hS : untypedRetypeStartsAtIndex st src)
    (hC : hwCleared st (hwView M st)) : hwCleared st' (hwView M st') := by
  rw [hwCleared_iff] at hC ⊢
  have hInv : st.objects.invExt := hB.2.2.2.2.1
  obtain ⟨utCap, U, ut, hL, hT, hU, hAlloc, -, hObj, hCaps, -⟩ :=
    untypedRetypeObject_anatomy hInv hF hStep
  have hMem := untypedRetypeObject_hwView_zero_or_kept M hInv hF hStep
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
  intro r c oid u hR hTc hUo hD
  rcases hCaps r c hR with ⟨-, rfl⟩ | ⟨-, rfl⟩ | hPre
  · rw [CarveRequest.capability_eq, Capability.of_target] at hTc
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
  · rw [Capability.withFreeIndex_target, hT] at hTc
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

/-- **A chain of carves keeps the hardware's cleared bytes**, from a state where
the first carve starts at or past its capability's index.  The model's cleared
fact rides along, because each carve's fit is proved beside it. -/
theorem RetypeCarveChain.preserves_hwCleared (M : SeLe4n.GhostMemory) {src : CSpaceAddr}
    {st st' : SystemState} (h : RetypeCarveChain src st st') :
    capabilityInvariantBundle st → untypedRegionsFit st → untypedRetypeStartsAtIndex st src →
      untypedRegionsCleared st → hwCleared st (hwView M st) → hwCleared st' (hwView M st') := by
  induction h with
  | done _ => exact fun _ _ _ _ hC => hC
  | carve dst childId req hF hDst hStep _ ih =>
    intro hB hFit hS hCm hC
    have hC1 := untypedRetypeObject_preserves_hwCleared M hB hF hStep hFit hS hC
    obtain ⟨hCm1, hFit1⟩ := untypedRetypeObject_preserves_regions hB hF hStep hFit hS hCm
    exact ih (untypedRetypeObject_preserves_capabilityInvariantBundle _ _ _ _ _ _ hB hF hStep)
      hFit1 (untypedRetypeObject_startsAtIndex hB.2.2.2.2.1 hF hStep hDst) hCm1 hC1

/-- **WS-UC UC8.2: a retype invocation keeps the hardware's bytes above every
free index zero**, its reset preempted partway or finished and its window
carved: the reset zeroes in hardware every byte it gives back
(`untypedRetypeReset_preserves_hwCleared`) and each carve only clears
(`RetypeCarveChain.preserves_hwCleared`).  `M` is the hardware memory the entry
started on; `hwView M st'` is what the HAL leaves once it applies the ledger. -/
theorem untypedRetypeInvoke_preserves_hwCleared (M : SeLe4n.GhostMemory) {src dst : CSpaceAddr}
    {req : CarveRequest} {count : Nat} {st st' : SystemState}
    (hB : capabilityInvariantBundle st) (hR : st.retypeReady) (hFit : untypedRegionsFit st)
    (hCm : untypedRegionsCleared st) (hC : hwCleared st (hwView M st))
    (h : untypedRetypeInvoke src dst req count st = .ok ((), st')) :
    hwCleared st' (hwView M st') := by
  have hS := untypedRetypeReset_steps src st hR.objectsInv
  have hC1 := untypedRetypeReset_preserves_hwCleared M src st hR.objectsInv hFit hC
  obtain ⟨hW, ⟨-, rfl⟩ | ⟨hP, rfl⟩⟩ := untypedRetypeInvoke_ok h
  · exact hC1
  · have hCm1 := untypedRetypeReset_preserves_untypedRegionsCleared src st hR.objectsInv hFit hCm
    have hFit1 := (hS.preserves (RetypeResetKeeps.untypedRegionsFit src) ⟨hR.objectsInv, hFit⟩).2
    have hR1 := hS.preserves (RetypeResetKeeps.retypeReady src) hR
    have hB1 := hS.preserves (RetypeResetKeeps.capabilityInvariantBundle src) hB
    obtain ⟨s1, hChain, hE⟩ :=
      untypedRetypeWindowResult_chain hR1 ((hS.refusal hR.objectsInv).trans hW)
    rw [hE]
    exact hChain.preserves_hwCleared M hB1 hFit1 (untypedRetypeStartsAtIndex_of_not_pending hP)
      hCm1 hC1

-- ============================================================================
-- No stale data in hardware
-- ============================================================================

/-- **What a step makes of frames, in hardware**: every hardware byte it changes
it clears, and every RAM frame it leaves is the frame that was at its id, or
zero throughout in hardware (`NewFramesZeroed`, over `hwView M`). -/
def HwNewFramesZeroed (M : SeLe4n.GhostMemory) (st st' : SystemState) : Prop :=
  (∀ a, hwView M st' a = 0 ∨ hwView M st' a = hwView M st a) ∧
  (∀ (oid : SeLe4n.ObjId) (f : FrameObject), st'.objects[oid]? = some (KernelObject.frame f) →
    f.isDevice = false →
      st.objects[oid]? = some (KernelObject.frame f) ∨ frameZeroed (hwView M st') f)

theorem HwNewFramesZeroed.refl (M : SeLe4n.GhostMemory) (st : SystemState) :
    HwNewFramesZeroed M st st :=
  ⟨fun _ => .inr rfl, fun _ _ h _ => .inl h⟩

theorem HwNewFramesZeroed.trans {M : SeLe4n.GhostMemory} {s₁ s₂ s₃ : SystemState}
    (h₁ : HwNewFramesZeroed M s₁ s₂) (h₂ : HwNewFramesZeroed M s₂ s₃) :
    HwNewFramesZeroed M s₁ s₃ := by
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

/-- **A carve hands out only hardware-zero bytes as a frame**: a RAM frame it
makes lies in the region above its capability's free index, which the
hardware's cleared fact says is zero, and the carve only clears. -/
theorem untypedRetypeObject_hwNewFramesZeroed (M : SeLe4n.GhostMemory) {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {req : CarveRequest} {st st' : SystemState}
    (hInv : st.objects.invExt) (hF : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st'))
    (hFit : untypedRegionsFit st) (hS : untypedRetypeStartsAtIndex st src)
    (hC : hwCleared st (hwView M st)) : HwNewFramesZeroed M st st' := by
  rw [hwCleared_iff] at hC
  obtain ⟨utCap, U, ut, hL, hT, hU, hAlloc, -, hObj, -, -⟩ :=
    untypedRetypeObject_anatomy hInv hF hStep
  have hMem := untypedRetypeObject_hwView_zero_or_kept M hInv hF hStep
  have hFr : ∀ (oid : SeLe4n.ObjId) (f : FrameObject), st'.objects[oid]? = some (KernelObject.frame f) →
      (oid = childId ∧ KernelObject.frame f =
        req.object childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))) ∨
        st.objects[oid]? = some (KernelObject.frame f) :=
    fun oid f h => hObj oid _ h (fun _ e => by cases e) (fun _ e => by cases e)
  refine ⟨hMem, fun oid f h hD => ?_⟩
  rcases hFr oid f h with ⟨-, hE⟩ | e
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

/-- **A chain of carves makes only hardware-zero RAM frames.** -/
theorem RetypeCarveChain.hwNewFramesZeroed (M : SeLe4n.GhostMemory) {src : CSpaceAddr}
    {st st' : SystemState} (h : RetypeCarveChain src st st') :
    capabilityInvariantBundle st → untypedRegionsFit st → untypedRetypeStartsAtIndex st src →
      untypedRegionsCleared st → hwCleared st (hwView M st) → HwNewFramesZeroed M st st' := by
  induction h with
  | done s => exact fun _ _ _ _ _ => HwNewFramesZeroed.refl M s
  | carve dst childId req hF hDst hStep _ ih =>
    intro hB hFit hS hCm hC
    obtain ⟨hCm1, hFit1⟩ := untypedRetypeObject_preserves_regions hB hF hStep hFit hS hCm
    have hC1 := untypedRetypeObject_preserves_hwCleared M hB hF hStep hFit hS hC
    exact (untypedRetypeObject_hwNewFramesZeroed M hB.2.2.2.2.1 hF hStep hFit hS hC).trans
      (ih (untypedRetypeObject_preserves_capabilityInvariantBundle _ _ _ _ _ _ hB hF hStep)
        hFit1 (untypedRetypeObject_startsAtIndex hB.2.2.2.2.1 hF hStep hDst) hCm1 hC1)

/-- **The reset's writes make no frame and only clear hardware bytes.** -/
theorem RetypeResetSteps.hwNewFramesZeroed (M : SeLe4n.GhostMemory) {src : CSpaceAddr}
    {st st' : SystemState} (h : RetypeResetSteps src st st') (hInv : st.objects.invExt) :
    HwNewFramesZeroed M st st' := by
  have K : RetypeResetKeeps src (fun s => s.objects.invExt ∧ HwNewFramesZeroed M st s) := by
    refine ⟨fun ut fi hP => ⟨hP.1, hP.2.trans ⟨untypedResetClear_hwView_zero_or_kept M ut fi _,
      fun _ _ e _ => .inl e⟩⟩, fun _ _ _ _ idx hO _ _ _ _ hP => ⟨setCapFreeIndex_preserves_objects_invExt hP.1,
      hP.2.trans ⟨fun _ => .inr (by unfold hwView; rw [setCapFreeIndex_pendingPhysicalWrites]),
        fun oid f e _ => .inl ?_⟩⟩⟩
    have hNe : oid ≠ _ := fun h => by
      rw [h, setCapFreeIndex_objects_self (idx := idx) hP.1 hO] at e; cases e
    rw [← setCapFreeIndex_objects_ne hP.1 hNe]; exact e
  exact (h.preserves K ⟨hInv, HwNewFramesZeroed.refl M st⟩).2

/-- **WS-UC UC8.2: a retype hands out no stale data, in hardware.**  Every RAM
frame a successful retype invocation makes is zero over its whole page in the
memory the hardware holds once the HAL applies the entry's ledger, whatever
the region held before — another domain's data, a message word the kernel
stored, a user store.  It rests on the hardware's cleared fact (`hwCleared`),
not on the carve's own scrub. -/
theorem untypedRetypeInvoke_newFramesZeroedInHardware (M : SeLe4n.GhostMemory)
    {src dst : CSpaceAddr} {req : CarveRequest} {count : Nat} {st st' : SystemState}
    (hB : capabilityInvariantBundle st) (hR : st.retypeReady) (hFit : untypedRegionsFit st)
    (hCm : untypedRegionsCleared st) (hC : hwCleared st (hwView M st))
    (h : untypedRetypeInvoke src dst req count st = .ok ((), st')) :
    ∀ (oid : SeLe4n.ObjId) (f : FrameObject), st'.objects[oid]? = some (KernelObject.frame f) →
      st.objects[oid]? = none → f.isDevice = false → frameZeroed (hwView M st') f := by
  have hS := untypedRetypeReset_steps src st hR.objectsInv
  have hN0 := hS.hwNewFramesZeroed M hR.objectsInv
  suffices hN : HwNewFramesZeroed M st st' by
    intro oid f hO hNone hD
    rcases hN.2 oid f hO hD with e | hz
    · rw [hNone] at e; cases e
    · exact hz
  obtain ⟨hW, ⟨-, rfl⟩ | ⟨hP, rfl⟩⟩ := untypedRetypeInvoke_ok h
  · exact hN0
  · have hC1 := untypedRetypeReset_preserves_hwCleared M src st hR.objectsInv hFit hC
    have hCm1 := untypedRetypeReset_preserves_untypedRegionsCleared src st hR.objectsInv hFit hCm
    have hFit1 := (hS.preserves (RetypeResetKeeps.untypedRegionsFit src) ⟨hR.objectsInv, hFit⟩).2
    have hR1 := hS.preserves (RetypeResetKeeps.retypeReady src) hR
    have hB1 := hS.preserves (RetypeResetKeeps.capabilityInvariantBundle src) hB
    obtain ⟨s1, hChain, hE⟩ :=
      untypedRetypeWindowResult_chain hR1 ((hS.refusal hR.objectsInv).trans hW)
    rw [hE]
    exact hN0.trans (hChain.hwNewFramesZeroed M hB1 hFit1
      (untypedRetypeStartsAtIndex_of_not_pending hP) hCm1 hC1)

end SeLe4n.Kernel
