-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Capability.Invariant.Preservation.Revoke

/-!
# The delete loop's claims

WS-ZA ZA5.4 part 35, restated over the delete loop by WS-SX SX53.3 part 2 (D76).
A final delete of a capability whose object still holds capabilities, a
revocation, and a thread's space change run the delete loop (`deleteLoopK`,
seL4's `cteRevoke` and `finaliseSlot` loops, with their preemption points).
This module proves what the loop does on every state the capability invariants
hold in:

* The loop is a run of finalising deletes, finalisations and slot exchanges
  (`deleteLoop_chain`), and each keeps the capability invariants, so the loop does
  (`deleteLoop_preserves_capabilityInvariantBundle`).
* A finalising delete empties its own slot and keeps every other
  (`cspaceDeleteSlotFinalising_slots`), and a finalisation writes no slot
  (`finaliseFinalObject_slots`).
* The loop never takes its illegal exit (`deleteLoopK_legal`): a revoked child
  its source still names holds a capability.  So a delete it does not stop has
  emptied its slot (`zombieDelete_legal`) and a revocation it does not stop leaves
  its source childless (`cspaceRevokeCdtFinalising_ok_childless`).
* A slot that is no leaf names, by its object's only capability, an object with a
  capability in a slot other than itself (`zombieSlotClass_ne_leaf`), which is
  where the loop works next.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- §1  Slots only emptied
-- ============================================================================

/-- **Every slot keeps its capability or is emptied**: what each step of the
zombie loop does to the slots. -/
def SlotsShrink (st st' : SystemState) : Prop :=
  ∀ r, st'.slotCapAt r = st.slotCapAt r ∨ st'.slotCapAt r = none

namespace SlotsShrink

theorem refl (st : SystemState) : SlotsShrink st st := fun _ => .inl rfl

theorem of_eq {st st' : SystemState} (h : ∀ r, st'.slotCapAt r = st.slotCapAt r) :
    SlotsShrink st st' := fun r => .inl (h r)

theorem trans {a b c : SystemState} (h₁ : SlotsShrink a b) (h₂ : SlotsShrink b c) :
    SlotsShrink a c := fun r =>
  match h₂ r with
  | .inl e => (h₁ r).imp e.trans e.trans
  | .inr e => .inr e

theorem occupied {a b : SystemState} (h : SlotsShrink a b) {r : SlotRef}
    (hr : b.slotCapAt r ≠ none) : a.slotCapAt r ≠ none := by
  rcases h r with e | e
  · exact e ▸ hr
  · exact absurd e hr

end SlotsShrink

-- ============================================================================
-- §2  The loop's two steps
-- ============================================================================

/-- **The finalisation writes no slot and keeps the capability invariants.** -/
theorem finaliseFinalObject_slots (target : UInt64) {st : SystemState}
    (hB : capabilityInvariantBundle st) :
    capabilityInvariantBundle (finaliseFinalObject target st) ∧
      ∀ r, (finaliseFinalObject target st).slotCapAt r = st.slotCapAt r :=
  ⟨finaliseFinalObject_preserves_capabilityInvariantBundle target st hB,
    (finaliseFinalObject_frame target st hB.2.2.2.2.1).slotCapAt⟩

/-- **A slot with no object holding slots behind it holds nothing.** -/
theorem slotCapAt_none_of_not_admitted {st : SystemState} {addr : CSpaceAddr}
    (h : cspaceDeleteFinalisingAdmitted addr st = false) :
    st.slotCapAt ⟨addr.cnode, addr.slot⟩ = none := by
  unfold cspaceDeleteFinalisingAdmitted at h
  unfold SystemState.slotCapAt
  cases hO : st.getObject? addr.cnode with
  | none => rfl
  | some o =>
    rw [hO] at h
    cases o <;> first | rfl | (simp [KernelObject.holdsSlots] at h)

/-- **One slot's delete in the loop empties that slot and keeps every other**,
and keeps the capability invariants: the delete itself, the teardown (which
writes no slot), the finalisation (which writes no slot) and the retire (which
erases an object holding no capability, `retireFinalObject_slotCapAt`). -/
theorem zombieDeleteSlot_slots (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) {st : SystemState} (hB : capabilityInvariantBundle st) :
    capabilityInvariantBundle (zombieDeleteSlot ec cnode slot st) ∧
      (zombieDeleteSlot ec cnode slot st).slotCapAt ⟨cnode, slot⟩ = none ∧
      ∀ r, r ≠ ⟨cnode, slot⟩ →
        (zombieDeleteSlot ec cnode slot st).slotCapAt r = st.slotCapAt r := by
  unfold zombieDeleteSlot
  split
  · next hA =>
    have hD := cspaceDeleteSlotFinalising_of_slotHolder (ec := ec) hA
    refine ⟨cspaceDeleteSlotFinalising_preserves_capabilityInvariantBundle ec _ st _ hB hD, ?_⟩
    obtain ⟨st1, st2, h1, h2, e⟩ := cspaceDeleteSlotFinalising_ok ec _ st _ hD
    have hB1 := cspaceDeleteSlot_preserves_capabilityInvariantBundle st st1 _ hB h1
    obtain ⟨hC1n, hC1, -⟩ := cspaceDeleteSlot_slots hB.2.2.2.2.1 h1
    obtain ⟨hI2, -, hC2, -, -⟩ := finaliseDestroyedCapabilities_slots ec _ _ st1 st2
      hB1.2.2.2.2.1 h2
    have hLast : ∀ r, (cspaceDeleteFinalisingPerformAt ec cnode slot st).slotCapAt r =
        st2.slotCapAt r := by
      intro r
      rw [e]
      rcases retireFinalisedObject_cases ec (slotRetireTarget st cnode slot)
          (slotRetireRecorder st cnode slot) st2 with ⟨-, hR⟩ | ⟨-, hR⟩
      · rw [hR, retireIrqNode_slotCapAt]
      rw [hR, retireFinalObject_slotCapAt ec _ _ _
          (finaliseReleased_frame _ st2 hI2).invExt r,
        (finaliseReleased_frame _ st2 hI2).slotCapAt r]
    refine ⟨by rw [hLast, hC2]; exact hC1n, fun r hr => ?_⟩
    rw [hLast, hC2, hC1 r hr]
  · next hA =>
    refine ⟨hB, slotCapAt_none_of_not_admitted (addr := ⟨cnode, slot⟩) ?_, fun _ _ => rfl⟩
    simpa using hA

/-- One slot's delete only empties slots. -/
theorem zombieDeleteSlot_shrink (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) {st : SystemState} (hB : capabilityInvariantBundle st) :
    SlotsShrink st (zombieDeleteSlot ec cnode slot st) := by
  obtain ⟨-, h0, h1⟩ := zombieDeleteSlot_slots ec cnode slot hB
  intro r
  by_cases hr : r = ⟨cnode, slot⟩
  · subst hr; exact .inr h0
  · exact .inl (h1 r hr)

/-- **A finalising delete empties its own slot and keeps every other**, and keeps
the capability invariants: the delete itself, the teardown (which writes no
slot) and the retire (which erases an object holding no capability). -/
theorem cspaceDeleteSlotFinalising_slots (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    {st st' : SystemState} (hB : capabilityInvariantBundle st)
    (hD : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    capabilityInvariantBundle st' ∧ st'.slotCapAt ⟨addr.cnode, addr.slot⟩ = none ∧
      ∀ r, r ≠ ⟨addr.cnode, addr.slot⟩ → st'.slotCapAt r = st.slotCapAt r := by
  refine ⟨cspaceDeleteSlotFinalising_preserves_capabilityInvariantBundle ec _ st _ hB hD, ?_⟩
  obtain ⟨st1, st2, h1, h2, e⟩ := cspaceDeleteSlotFinalising_ok ec _ st _ hD
  have hB1 := cspaceDeleteSlot_preserves_capabilityInvariantBundle st st1 _ hB h1
  obtain ⟨hC1n, hC1, -⟩ := cspaceDeleteSlot_slots hB.2.2.2.2.1 h1
  obtain ⟨hI2, -, hC2, -, -⟩ := finaliseDestroyedCapabilities_slots ec _ _ st1 st2
    hB1.2.2.2.2.1 h2
  have hLast : ∀ r, st'.slotCapAt r = st2.slotCapAt r := by
    intro r
    rw [e]
    rcases retireFinalisedObject_cases ec (slotRetireTarget st addr.cnode addr.slot)
        (slotRetireRecorder st addr.cnode addr.slot) st2 with ⟨-, hR⟩ | ⟨-, hR⟩
    · rw [hR, retireIrqNode_slotCapAt]
    rw [hR, retireFinalObject_slotCapAt ec _ _ _
        (finaliseReleased_frame _ st2 hI2).invExt r,
      (finaliseReleased_frame _ st2 hI2).slotCapAt r]
  refine ⟨by rw [hLast, hC2]; exact hC1n, fun r hr => ?_⟩
  rw [hLast, hC2, hC1 r hr]

/-- **A finalising delete only empties slots.** -/
theorem cspaceDeleteSlotFinalising_shrink (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    {st st' : SystemState} (hB : capabilityInvariantBundle st)
    (hD : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) : SlotsShrink st st' := by
  obtain ⟨-, h0, h1⟩ := cspaceDeleteSlotFinalising_slots ec addr hB hD
  intro r
  by_cases hr : r = ⟨addr.cnode, addr.slot⟩
  · subst hr; exact .inr h0
  · exact .inl (h1 r hr)

/-- **A chain keeps the capability invariants**: every finalising delete, every
finalisation and every exchange does. -/
theorem FinalisingDeleteChain.preserves_capabilityInvariantBundle {ec : Concurrency.CoreId}
    {st st' : SystemState} (hC : FinalisingDeleteChain ec st st')
    (hB : capabilityInvariantBundle st) : capabilityInvariantBundle st' :=
  hC.closed capabilityInvariantBundle
    (fun c _ _ hs hD => cspaceDeleteSlotFinalising_preserves_capabilityInvariantBundle ec c _ _
      hs hD)
    (fun d _ hs => finaliseFinalObject_preserves_capabilityInvariantBundle d _ hs)
    (fun a b _ hs _ _ => exchangeSlots_preserves_capabilityInvariantBundle hs a b) hB

-- ============================================================================
-- §3  What the loop's codes say about the slots
-- ============================================================================

/-- A CNode's slot holds a capability exactly when its cell is occupied. -/
theorem cnode_slotCap_ne_none_iff (cn : CNode) {i : Nat} (hi : i < 2 ^ 64) :
    (KernelObject.cnode cn).slotCap (SeLe4n.Slot.ofNat i) ≠ none ↔
      SlotOccupancy.occupied cn.cells i = true := by
  simp only [KernelObject.slotCap, CNode.lookup, cn.slots_agree, slotArrayGet,
    SlotOccupancy.occupied, SeLe4n.Slot.toNat, SeLe4n.Slot.val_ofNat hi]
  by_cases h : i < cn.cells.size
  · simp [h, Array.getD_eq_getD_getElem?, Option.isSome_iff_ne_none]
  · simp [h, Array.getD_eq_getD_getElem?]

/-- **What a CNode's next-slot code says**: `0` when every occupied slot is the
passed-over one, or `k + 1` for an occupied slot `k` that is not. -/
theorem zombieNextSlot_cnode (cn : CNode) (skip : UInt64) :
    (zombieNextSlot (.cnode cn) skip = 0 ∧
        ∀ i, SlotOccupancy.occupied cn.cells i = true → i + 1 = skip.toNat) ∨
      ∃ k, (zombieNextSlot (.cnode cn) skip).toNat = k + 1 ∧
        SlotOccupancy.occupied cn.cells k = true ∧ k + 1 ≠ skip.toNat := by
  obtain ⟨L, hL⟩ := cn.occ_agree
  have hH := hL.head_eq
  have hC := hL.chain
  dsimp only [zombieNextSlot]
  cases L with
  | nil =>
    left
    simp only [List.head?_nil, SlotOccupancy.code_none] at hH
    have h0 : cn.occHead = 0 := UInt64.toNat_inj.mp hH
    refine ⟨?_, fun i hi => absurd ((hL.mem i).2 hi) (by simp)⟩
    rw [h0]
    by_cases hs : skip = 0 <;> simp [hs]
    intro h; exact absurd h.symm hs
  | cons a rest =>
    simp only [List.head?_cons, SlotOccupancy.code_some] at hH
    obtain ⟨-, hN, -⟩ := hC
    by_cases hs : a + 1 = skip.toNat
    · have he : cn.occHead = skip := UInt64.toNat_inj.mp (hH.trans hs)
      have h0 : skip ≠ 0 := by
        intro h; rw [h] at hs; exact absurd hs (by simp)
      have e : (skip != 0 && cn.occHead == skip) = true := by simp [he, h0]
      have hn : (SlotOccupancy.nextAt cn.occ (cn.occHead - 1)).toNat =
          SlotOccupancy.code rest.head? := by
        rw [SlotOccupancy.nextAt_toNat _ cn.occ_mod8,
          SlotOccupancy.toNat_sub_one (fun h0 => by rw [h0] at hH; simp at hH), hH,
          Nat.add_sub_cancel, hN]
      rw [if_pos e]
      cases rest with
      | nil =>
        left
        refine ⟨UInt64.toNat_inj.mp hn, fun i hi => ?_⟩
        have := (hL.mem i).2 hi
        simp only [List.mem_singleton] at this
        rw [this]; exact hs
      | cons b rest' =>
        right
        refine ⟨b, hn, (hL.mem b).1 (by simp), fun hb => ?_⟩
        have hab : a ≠ b := by
          have := hL.nodup
          simp only [List.nodup_cons, List.mem_cons, not_or] at this
          exact this.1.1
        omega
    · have e : (skip != 0 && cn.occHead == skip) = false := by
        have : cn.occHead ≠ skip := fun h => hs (by rw [← h]; exact hH.symm)
        simp [this]
      rw [if_neg (by simp [e])]
      exact .inr ⟨a, hH, (hL.mem a).1 (by simp), hs⟩

/-- **What an object's next-slot code says**: `0` when every slot holding a
capability is the passed-over one (`skip`, a code), or `k + 1` for a slot `k`
holding one that is not. -/
theorem zombieNextSlot_spec (o : KernelObject) (skip : UInt64) :
    (zombieNextSlot o skip = 0 ∧
        ∀ i, i < 2 ^ 64 → o.slotCap (SeLe4n.Slot.ofNat i) ≠ none → i + 1 = skip.toNat) ∨
      ∃ k, (zombieNextSlot o skip).toNat = k + 1 ∧ o.slotCap (SeLe4n.Slot.ofNat k) ≠ none ∧
        k + 1 ≠ skip.toNat ∧ k < 2 ^ 64 := by
  cases o with
  | cnode cn =>
    rcases zombieNextSlot_cnode cn skip with ⟨h0, hA⟩ | ⟨k, hk, hO, hne⟩
    · exact .inl ⟨h0, fun i hw hi => hA i ((cnode_slotCap_ne_none_iff cn hw).1 hi)⟩
    · have hw := cn.lt_word_of_lt_cells (SlotOccupancy.occupied_lt hO)
      exact .inr ⟨k, hk, (cnode_slotCap_ne_none_iff cn hw).2 hO, hne, hw⟩
  | tcb t =>
    have hS : ∀ i, i < 2 ^ 64 → (KernelObject.tcb t).slotCap (SeLe4n.Slot.ofNat i) =
        if h : i < 4 then t.spaceCells[i] else none := fun i hw => by
      show (if h : (SeLe4n.Slot.ofNat i).val < 4 then _ else none) = _
      simp only [SeLe4n.Slot.toNat, SeLe4n.Slot.val_ofNat hw]
    have hS0 : (KernelObject.tcb t).slotCap (SeLe4n.Slot.ofNat 0) = t.cspaceRootCap := rfl
    have hS1 : (KernelObject.tcb t).slotCap (SeLe4n.Slot.ofNat 1) = t.vspaceRootCap := rfl
    have hS2 : (KernelObject.tcb t).slotCap (SeLe4n.Slot.ofNat 2) = t.ipcBufferCap := rfl
    have hS3 : (KernelObject.tcb t).slotCap (SeLe4n.Slot.ofNat 3) = t.faultHandlerCap := rfl
    have hw : ∀ k : UInt64, skip ≠ k → k.toNat ≠ skip.toNat := fun k h e =>
      h (UInt64.toNat_inj.mp e.symm)
    dsimp only [zombieNextSlot]
    by_cases hA : (t.cspaceRootCap.isSome && skip != 1) = true
    · rw [if_pos hA]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hA
      refine .inr ⟨0, rfl, ?_, hw 1 hA.2, by decide⟩
      rw [hS0]; exact Option.isSome_iff_ne_none.1 hA.1
    · rw [if_neg hA]
      by_cases hB : (t.vspaceRootCap.isSome && skip != 2) = true
      · rw [if_pos hB]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hB
        refine .inr ⟨1, rfl, ?_, hw 2 hB.2, by decide⟩
        rw [hS1]; exact Option.isSome_iff_ne_none.1 hB.1
      · rw [if_neg hB]
        by_cases hC : (t.ipcBufferCap.isSome && skip != 3) = true
        · rw [if_pos hC]
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hC
          refine .inr ⟨2, rfl, ?_, hw 3 hC.2, by decide⟩
          rw [hS2]; exact Option.isSome_iff_ne_none.1 hC.1
        · rw [if_neg hC]
          by_cases hD : (t.faultHandlerCap.isSome && skip != 4) = true
          · rw [if_pos hD]
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hD
            refine .inr ⟨3, rfl, ?_, hw 4 hD.2, by decide⟩
            rw [hS3]; exact Option.isSome_iff_ne_none.1 hD.1
          · rw [if_neg hD]
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hA hB hC hD
            refine .inl ⟨rfl, fun i hw hi => ?_⟩
            rw [hS i hw] at hi
            by_cases hi2 : i < 4
            · rw [dif_pos hi2] at hi
              have hs := Option.isSome_iff_ne_none.2 hi
              have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
              rcases this with rfl | rfl | rfl | rfl
              · rw [hA hs]; rfl
              · rw [hB hs]; rfl
              · rw [hC hs]; rfl
              · rw [hD hs]; rfl
            · rw [dif_neg hi2] at hi; exact absurd rfl hi
  | _ => exact .inl ⟨rfl, fun _ _ h => absurd rfl h⟩

-- ============================================================================
-- §4  What a class says about its slot
-- ============================================================================

/-- **A slot that is no leaf, read**: its capability is final and names an object
standing in the store, and the slot the loop looks at next in that object
(`zombieChildSlot`) holds a capability and is not the slot itself. -/
theorem zombieSlotClass_ne_leaf {st : SystemState} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    (hB : capabilityInvariantBundle st) (h : zombieSlotClass st cnode slot ≠ .leaf) :
    ∃ x o, slotRetireTarget st cnode slot = x.word ∧
      SystemState.namesAt st.slotCapAt ⟨cnode, slot⟩ x ∧ st.capFinalSpec ⟨cnode, slot⟩ ∧
      st.getObject? x = some o ∧
      st.slotCapAt ⟨x, zombieChildSlot st cnode slot x⟩ ≠ none ∧
      (⟨x, zombieChildSlot st cnode slot x⟩ : SlotRef) ≠ ⟨cnode, slot⟩ := by
  have hT : slotRetireTarget st cnode slot ≠ 0 := by
    intro h0; apply h; unfold zombieSlotClass; simp only [h0, ↓reduceIte]
  obtain ⟨c, hc, hn, hf⟩ := slotRetireTarget_spec hB hT
  refine ⟨(⟨slotRetireTarget st cnode slot⟩ : SeLe4n.ObjId), ?_⟩
  unfold zombieSlotClass at h
  simp only [hT, ↓reduceIte] at h
  have hw : slotRetireTarget st cnode slot =
      (⟨slotRetireTarget st cnode slot⟩ : SeLe4n.ObjId).word := rfl
  generalize (⟨slotRetireTarget st cnode slot⟩ : SeLe4n.ObjId) = x at hw hn h ⊢
  cases hO : st.getObject? x with
  | none => rw [hO] at h; exact absurd rfl h
  | some o =>
    rw [hO] at h
    dsimp only at h
    split at h
    · exact absurd rfl h
    next hk =>
    refine ⟨o, hw, ⟨c, hc, hn⟩, hf, rfl, ?_⟩
    unfold zombieChildSlot
    rw [hO]
    dsimp only
    rcases zombieNextSlot_spec o (zombieSkip cnode slot x) with ⟨h0, -⟩ | ⟨k, hk1, hs, hne, hkw⟩
    · exact absurd h0 hk
    have hlt := (zombieNextSlot o (zombieSkip cnode slot x)).toNat_lt
    have e : (⟨zombieNextSlot o (zombieSkip cnode slot x) - 1⟩ : SeLe4n.Slot) =
        SeLe4n.Slot.ofNat k := by
      have h1 : (zombieNextSlot o (zombieSkip cnode slot x) - 1).toNat = k := by
        rw [SlotOccupancy.toNat_sub_one hk, hk1]; rfl
      have h2 : (SeLe4n.Slot.ofNat k).word.toNat = k := SeLe4n.Slot.toNat_ofNat hkw
      exact congrArg SeLe4n.Slot.mk (UInt64.toNat_inj.mp (h1.trans h2.symm))
    rw [e]
    refine ⟨by unfold SystemState.slotCapAt; rw [hO]; exact hs, fun he => hne ?_⟩
    have hx : x = cnode := congrArg SlotRef.cnode he
    have hsl : SeLe4n.Slot.ofNat k = slot := congrArg SlotRef.slot he
    unfold zombieSkip
    rw [if_pos (by simp [hx]), ← hsl, UInt64.toNat_add]
    have h2 : (SeLe4n.Slot.ofNat k).word.toNat = k := SeLe4n.Slot.toNat_ofNat hkw
    rw [h2]
    show k + 1 = (k + 1) % 2 ^ 64
    omega

/-- **A slot of class `thread` names a thread not yet finalised.** -/
theorem zombieSlotClass_thread {st : SystemState} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    (h : zombieSlotClass st cnode slot = .thread) :
    ∃ x t, slotRetireTarget st cnode slot = x.word ∧ st.getObject? x = some (.tcb t) ∧
      zombieThreadFinalised st t = false := by
  unfold zombieSlotClass at h
  dsimp only at h
  split at h
  · cases h
  refine ⟨(⟨slotRetireTarget st cnode slot⟩ : SeLe4n.ObjId), ?_⟩
  split at h
  · next o hO =>
    split at h
    · cases h
    · cases o with
      | tcb t =>
        dsimp only at h
        split at h
        · cases h
        · next hF => exact ⟨t, rfl, hO, by simpa using hF⟩
      | _ => cases h
  · cases h

/-- **A thread a slot of class `holder` names is finalised.** -/
theorem zombieSlotClass_holder_finalised {st : SystemState} {cnode : SeLe4n.ObjId}
    {slot : SeLe4n.Slot} {x : SeLe4n.ObjId} {t : TCB}
    (h : zombieSlotClass st cnode slot = .holder)
    (hT : slotRetireTarget st cnode slot = x.word) (hO : st.getObject? x = some (.tcb t)) :
    zombieThreadFinalised st t = true := by
  unfold zombieSlotClass at h
  simp only [hT, hO] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · next hF => exact hF
      · cases h

/-- **A slot that is no leaf holds a capability.** -/
theorem slotCapAt_ne_none_of_class {st : SystemState} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    (hB : capabilityInvariantBundle st) (h : zombieSlotClass st cnode slot ≠ .leaf) :
    st.slotCapAt ⟨cnode, slot⟩ ≠ none := by
  obtain ⟨_, _, -, ⟨c, hc, -⟩, -⟩ := zombieSlotClass_ne_leaf hB h
  rw [hc]; exact Option.some_ne_none c

/-- A slot names at most one object. -/
theorem namesAt_unique {cap : SlotRef → Option Capability} {r : SlotRef} {a b : SeLe4n.ObjId}
    (ha : SystemState.namesAt cap r a) (hb : SystemState.namesAt cap r b) : a = b := by
  obtain ⟨c, hc, hca⟩ := ha
  obtain ⟨c', hc', hcb⟩ := hb
  rw [hc] at hc'; cases hc'
  rw [hca] at hcb; cases hcb; rfl

-- ============================================================================
-- §5  The delete loop never meets a unit it cannot run
-- ============================================================================

/-- **A slot holding a capability has its holder**, so its finalising delete is
admitted. -/
theorem cspaceDeleteFinalisingAdmitted_of_occupied {st : SystemState} {addr : CSpaceAddr}
    (h : st.slotCapAt ⟨addr.cnode, addr.slot⟩ ≠ none) :
    cspaceDeleteFinalisingAdmitted addr st = true := by
  cases hA : cspaceDeleteFinalisingAdmitted addr st
  · exact absurd (slotCapAt_none_of_not_admitted hA) h
  · rfl

/-- **A child the source's first-child link names holds a capability**, on a
state the capability invariants hold in: the link is the head of the source's
children (`cdtLinksAgree`), and a slot the tree names holds a capability
(`cdtCompleteness`). -/
theorem slotCapAt_ne_none_of_firstChild {st : SystemState}
    {src : SeLe4n.ObjId} {srcSlot : SeLe4n.Slot} {zc : SeLe4n.ObjId} {zs : SeLe4n.Slot}
    (hB : capabilityInvariantBundle st)
    (h : st.slotLinkNodeWord src srcSlot .firstChild ≠ 0 ∧
      (⟨st.slotLinkNodeWord src srcSlot .firstChild⟩ : SeLe4n.ObjId) = zc ∧
      (⟨st.slotLinkSlotWord src srcSlot .firstChild⟩ : SeLe4n.Slot) = zs) :
    st.slotCapAt ⟨zc, zs⟩ ≠ none := by
  have hHead := hB.linksAgree.1.firstChild ⟨src, srcSlot⟩
  rw [slotLinkAt_eq_decodeLink] at hHead
  obtain ⟨h0, h1, h2⟩ := h
  simp only [decodeLink, h0, if_false, h1, h2] at hHead
  have hm := List.mem_of_mem_head? hHead.symm
  have hMent : st.cdt.mentions ⟨zc, zs⟩ := by
    obtain ⟨e, he, -, hc⟩ := (CapDerivationTree.mem_childrenOf _ _ _).1 hm
    exact .inl ⟨e, he, .inr hc⟩
  obtain ⟨o, hO, hL⟩ := hB.2.1 _ hMent
  rw [SystemState.slotCapAt_of_object hO]; exact hL

/-- WS-SX SX53.3 part 2: **the delete loop never takes its illegal exit on a
state the capability invariants hold in, and a delete it does not stop leaves
its slot empty.**  A revocation's first child holds a capability
(`slotCapAt_ne_none_of_firstChild`), and every unit keeps the invariants
(`deleteUnit_chain`), so the loop ends at its goal or at a preemption point; a
delete's goal is its slot holding nothing. -/
theorem deleteLoopK_legal (ec : Concurrency.CoreId) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (revoking : Bool) (units : UInt64) (st : SystemState) (hB : capabilityInvariantBundle st) :
    deleteLoopK (fun s => revoking = false → s.slotCapAt ⟨src, srcSlot⟩ = none) (fun _ => True)
      (fun _ => False) ec src srcSlot revoking units st := by
  fun_induction deleteLoopK (fun s : SystemState => revoking = false →
    s.slotCapAt ⟨src, srcSlot⟩ = none) (fun _ => True) (fun _ => False) ec src srcSlot revoking
    units st
  case case1 h => intro hr; simp [hr] at h
  case case2 s _ _ h1 h2 h3 =>
    refine slotCapAt_ne_none_of_firstChild hB (src := src) (srcSlot := srcSlot)
      (zc := deleteGoalNode revoking src srcSlot s) (zs := deleteGoalSlot revoking src srcSlot s)
      ⟨fun h0 => h1 ?_, ?_, ?_⟩ (Option.isNone_iff_eq_none.1 h2)
    · subst h3
      simpa (config := { zetaDelta := true }) [deleteGoalNode] using h0
    · rw [h3]; rfl
    · rw [h3]; rfl
  case case3 h1 h2 h3 =>
    intro hr
    subst hr
    exact Option.isNone_iff_eq_none.1 h2
  case case4 => trivial
  case case5 ih =>
    exact ih ((deleteUnit_chain ec _ _ _).preserves_capabilityInvariantBundle hB)

/-- WS-SX SX53.3 part 2: **the delete loop's illegal exit is unreachable on a
state the capability invariants hold in**, and a delete it does not stop has
emptied its slot (`deleteLoopK_legal`). -/
theorem deleteLoop_legal (ec : Concurrency.CoreId) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (revoking : Bool) (units : UInt64) {st : SystemState} (hB : capabilityInvariantBundle st) :
    deleteLoopIllegal ec src srcSlot revoking units st = false ∧
      (deleteLoopStops ec src srcSlot revoking units st = false → revoking = false →
        (deleteLoop ec src srcSlot revoking units st).slotCapAt ⟨src, srcSlot⟩ = none) := by
  have hK := deleteLoopK_legal ec src srcSlot revoking units st hB
  rw [deleteLoopK_eq] at hK
  by_cases hS : deleteLoopStops ec src srcSlot revoking units st = true
  · refine ⟨?_, fun h => absurd h (by rw [hS]; decide)⟩
    -- a stopped run takes no other exit
    unfold deleteLoopIllegal
    rw [deleteLoopK_eq, if_pos hS]
  · rw [if_neg hS] at hK
    by_cases hI : deleteLoopIllegal ec src srcSlot revoking units st = true
    · rw [if_pos hI] at hK; exact hK.elim
    · rw [if_neg hI] at hK
      exact ⟨by simpa using hI, fun _ h => hK h⟩

/-- WS-SX SX53.3 part 2: **the delete loop keeps the capability invariants**, at
whichever exit it ends (`deleteLoop_chain`). -/
theorem deleteLoop_preserves_capabilityInvariantBundle (ec : Concurrency.CoreId)
    (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (revoking : Bool) (units : UInt64)
    {st : SystemState} (hB : capabilityInvariantBundle st) :
    capabilityInvariantBundle (deleteLoop ec src srcSlot revoking units st) :=
  (deleteLoop_chain ec src srcSlot revoking units st).preserves_capabilityInvariantBundle hB

/-- WS-SX SX53.3 part 2: **a revocation's arm never answers `deleteStuck`** on a
state the capability invariants hold in: the loop never meets a unit it cannot
run there (`deleteLoop_legal`), so the arm answers that the run stopped at a
preemption point or finished. -/
theorem cspaceRevokeRunR_not_stuck (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) {st : SystemState} (hB : capabilityInvariantBundle st) :
    cspaceRevokeRunR ec cnode slot st =
      if deleteLoopStops ec cnode slot true 0 st then
        deleteRunPreempted (cspaceRevokePerformAt ec cnode slot st)
      else deleteRunDone (cspaceRevokePerformAt ec cnode slot st) := by
  rw [cspaceRevokeRunR_eq, (deleteLoop_legal ec cnode slot true 0 hB).1]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- WS-SX SX53.3 part 2: **a revocation the loop does not stop is complete**: on
a state the capability invariants hold in, a successful revocation whose loop
ends at its goal rather than at a preemption point (`deleteLoopStops`) or at a
unit it cannot run (`deleteLoopIllegal`, never taken there:
`cspaceRevokeRunR_not_stuck`) leaves its source with no children, as seL4's `cteRevoke` does.  The loop's goal is the
source reading no first child (`deleteLoop_revoke_goal`), and the invariants the
revocation keeps make that link the head of the source's children
(`cdtLinksAgree`). -/
theorem cspaceRevokeCdtFinalising_ok_childless (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    (st st' : SystemState) (hInv : capabilityInvariantBundle st)
    (hRun : deleteLoopStops ec addr.cnode addr.slot true 0 st = false)
    (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    st'.cdt.childrenOf addr = [] := by
  have hB := cspaceRevokeCdtFinalising_preserves_capabilityInvariantBundle ec addr st st' hInv h
  unfold cspaceRevokeCdtFinalising at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    have h0 := deleteLoop_revoke_goal ec addr.cnode addr.slot 0 st hRun
      (deleteLoop_legal ec addr.cnode addr.slot true 0 hInv).1
    have hHead := hB.linksAgree.1.firstChild ⟨addr.cnode, addr.slot⟩
    rw [slotLinkAt_eq_decodeLink] at hHead
    unfold cspaceRevokePerformAt at hHead
    rw [h0] at hHead
    exact List.head?_eq_none_iff.1 (by simpa [decodeLink] using hHead.symm)
  · split at h <;> cases h

/-- WS-SX SX53.3 part 2: **a zombie delete never meets a unit it cannot run** on
a state the capability invariants hold in, and one it does not stop leaves its
slot empty, as seL4's `cteDelete` does. -/
theorem zombieDelete_legal (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) {st : SystemState} (hB : capabilityInvariantBundle st) :
    zombieDeleteIllegal ec cnode slot st = false ∧
      (zombieDeleteStops ec cnode slot st = false →
        (zombieDeleteRun ec cnode slot st).slotCapAt ⟨cnode, slot⟩ = none) := by
  unfold zombieDeleteIllegal zombieDeleteStops zombieDeleteRunK zombieDeleteRun
  split
  · next hD =>
    refine ⟨rfl, fun _ => ?_⟩
    exact (cspaceDeleteSlotFinalising_slots ec ⟨cnode, slot⟩ hB
      (cspaceDeleteSlotFinalising_of_admitted (ec := ec) hD)).2.1
  split
  · exact ⟨rfl, fun _ => (zombieDeleteSlot_slots ec cnode slot hB).2.1⟩
  · obtain ⟨hI, hG⟩ := deleteLoop_legal ec cnode slot false 0 hB
    exact ⟨hI, fun hS => hG hS rfl⟩

end SeLe4n.Kernel
