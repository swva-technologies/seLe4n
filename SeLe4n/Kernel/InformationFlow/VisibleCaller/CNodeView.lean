-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.VisibleCaller.Basic

/-!
# What the view shows of a CNode

The view keeps a CNode's radix and, slot by slot, the capabilities that name
something the observer sees (`projectCNode_eq_iff`).  So a write of one slot in
two runs keeps two CNodes looking the same when the slot then shows the same in
both, and a read of a slot answers the same in both when neither holds a
capability the view hides there (`slotShown`).

**A hidden capability in a visible CNode is a limit of the theorems, not of the
kernel**: a caller that sees the CNode can learn that such a slot is occupied
(`CNode_SlotOccupied`, or a Copy, Mint or Move into it), which the view does
not show.  `slotShown` is the premise that no such slot is read.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

section CNodeView

variable {ctx : LabelingContext} {observer : IfObserver}

/-- What the observer sees of slot `s` of a CNode: its capability, unless that
names something hidden. -/
noncomputable def shownCap (ctx : LabelingContext) (observer : IfObserver) (cn : CNode)
    (s : SeLe4n.Slot) : Option Capability :=
  (cn.lookup s).filter fun cap => capTargetObservable ctx observer cap.target

theorem lookup_filterSlots_eq_shownCap (cn : CNode) (s : SeLe4n.Slot) :
    (cn.filterSlots fun _ cap => capTargetObservable ctx observer cap.target).lookup s =
      shownCap ctx observer cn s :=
  congrFun (CNode.slots_filterSlots cn fun _ cap => capTargetObservable ctx observer cap.target) s

/-- **Two CNodes look the same exactly when they have one radix and show the
same capability in every slot.** -/
theorem projectCNode_eq_iff (a b : CNode) :
    projectKernelObject ctx observer (.cnode a) = projectKernelObject ctx observer (.cnode b) ↔
      a.radixWidth = b.radixWidth ∧
        ∀ s, shownCap ctx observer a s = shownCap ctx observer b s := by
  simp only [projectKernelObject, KernelObject.cnode.injEq]
  constructor
  · intro h
    refine ⟨(congrArg CNode.radixWidth h :), fun s => ?_⟩
    have e := congrArg (CNode.lookup · s) h
    simp only [CNode.lookup_withoutLinks] at e
    rwa [lookup_filterSlots_eq_shownCap, lookup_filterSlots_eq_shownCap] at e
  · rintro ⟨hR, hS⟩
    have hC : (a.filterSlots fun _ cap => capTargetObservable ctx observer cap.target).cells =
        (b.filterSlots fun _ cap => capTargetObservable ctx observer cap.target).cells := by
      apply Array.ext
      · rw [CNode.cells_size, CNode.cells_size]; show 2 ^ a.radixWidth = 2 ^ b.radixWidth; rw [hR]
      · intro i h₁ h₂
        have hi : i < 2 ^ 57 := by
          rw [CNode.cells_size] at h₁
          exact Nat.lt_of_lt_of_le h₁ (Nat.pow_le_pow_right (by decide) a.radixWidth_le)
        have hT : (SeLe4n.Slot.ofNat i).toNat = i := SeLe4n.Slot.toNat_ofNat (by omega)
        have e := hS (SeLe4n.Slot.ofNat i)
        rw [← lookup_filterSlots_eq_shownCap, ← lookup_filterSlots_eq_shownCap] at e
        change slotArrayGet _ _ = slotArrayGet _ _ at e
        unfold slotArrayGet at e
        simpa [hT, h₁, h₂] using e
    have hN : a.slotCount = b.slotCount := by unfold CNode.slotCount; rw [hR]
    have hZ : ∀ {n m : Nat} (hn hm), n = m → WordArray.zeros n hn = WordArray.zeros m hm := by
      intro n m hn hm e; subst e; rfl
    let F : CNode → CNode := fun cn =>
      cn.filterSlots fun _ cap => capTargetObservable ctx observer cap.target
    have hO : ∀ cn : CNode, (F cn).withoutLinks.occ = SlotOccupancy.buildWordsW (F cn).cells
        cn.slotCount (WordArray.zeros (2 * 2 ^ cn.radixWidth) (by have := cn.fits; omega)) 0 :=
      fun _ => rfl
    have hH : ∀ cn : CNode, (F cn).withoutLinks.occHead =
        SlotOccupancy.buildHeadW (F cn).cells cn.slotCount 0 := fun _ => rfl
    have hC' : (F a).cells = (F b).cells := hC
    refine CNode.ext_of_fields hR hC ?_ ?_ ?_
    · have hB : ∀ cn : CNode, 8 * (slotLinkWords * 2 ^ cn.radixWidth) < USize.size := fun cn => by
        have := cn.fits; unfold slotLinkWords; omega
      exact hZ (hB a) (hB b) (by rw [hR])
    · refine (hO a).trans (Eq.trans ?_ (hO b).symm)
      rw [hC', hN, hZ _ _ (by rw [hR] : 2 * 2 ^ a.radixWidth = 2 * 2 ^ b.radixWidth)]
    · exact (hH a).trans ((by rw [hC', hN] : _ = _).trans (hH b).symm)

/-- **Slot `a` holds nothing the view hides**: a capability there names
something the observer sees.  A premise of the arms that read a CNode's slot;
the capability-authority invariant is to give it. -/
def slotShown (ctx : LabelingContext) (observer : IfObserver) (st : SystemState)
    (a : SlotRef) : Prop :=
  ∀ cap, SystemState.lookupSlotCap st a = some cap →
    capTargetObservable ctx observer cap.target = true

/-- The CNode a visible slot holds, read in two runs: none in both, or two that
look the same. -/
theorem lowEquivalent_smp.cnodeCases {s₁ s₂ : SystemState} {k : SeLe4n.ObjId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hk : objectObservable ctx observer k = true) :
    (s₁.getCNode? k = none ∧ s₂.getCNode? k = none) ∨
      ∃ a b, s₁.getCNode? k = some a ∧ s₂.getCNode? k = some b ∧ a.radixWidth = b.radixWidth ∧
        ∀ s, shownCap ctx observer a s = shownCap ctx observer b s := by
  unfold SystemState.getCNode?
  rcases hL.slotCases hk with ⟨h₁, h₂⟩ | ⟨o₁, o₂, h₁, h₂, hT, hP⟩
  · rw [h₁, h₂]; exact .inl ⟨rfl, rfl⟩
  · rw [h₁, h₂]
    cases o₁ <;> cases o₂ <;> simp only [KernelObject.objectType, reduceCtorEq] at hT <;>
      first
        | exact .inl ⟨rfl, rfl⟩
        | exact .inr ⟨_, _, rfl, rfl, (projectCNode_eq_iff _ _).mp hP⟩

theorem lookupSlotCap_eq_getCNode? (st : SystemState) (a : SlotRef) :
    SystemState.lookupSlotCap st a = (st.getCNode? a.cnode).bind (·.lookup a.slot) := by
  unfold SystemState.lookupSlotCap SystemState.lookupCNode SystemState.getCNode?
  split <;> rename_i h <;> split at h <;> simp_all

/-- **A slot read in two runs**: the same capability, where neither holds one
the view hides. -/
theorem lowEquivalent_smp.lookupSlotCap {s₁ s₂ : SystemState} {a : SlotRef}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hk : objectObservable ctx observer a.cnode = true)
    (h₁ : slotShown ctx observer s₁ a) (h₂ : slotShown ctx observer s₂ a) :
    SystemState.lookupSlotCap s₁ a = SystemState.lookupSlotCap s₂ a := by
  have hS : ∀ {s : SystemState} {cn : CNode}, slotShown ctx observer s a →
      s.getCNode? a.cnode = some cn → shownCap ctx observer cn a.slot = cn.lookup a.slot := by
    intro s cn h hcn
    unfold shownCap
    cases hc : cn.lookup a.slot with
    | none => rfl
    | some cap =>
      have := h cap (by rw [lookupSlotCap_eq_getCNode?, hcn]; exact hc)
      simp [this]
  rcases hL.cnodeCases hk with ⟨e₁, e₂⟩ | ⟨x, y, e₁, e₂, _, e⟩
  · rw [lookupSlotCap_eq_getCNode?, lookupSlotCap_eq_getCNode?, e₁, e₂]
  · rw [lookupSlotCap_eq_getCNode?, lookupSlotCap_eq_getCNode?, e₁, e₂]
    show x.lookup a.slot = y.lookup a.slot
    rw [← hS h₁ e₁, ← hS h₂ e₂, e]

/-- **One slot written alike in two CNodes that look the same** leaves them
looking the same. -/
theorem shownCap_insert_pair {a b : CNode} (hR : a.radixWidth = b.radixWidth)
    (hS : ∀ s, shownCap ctx observer a s = shownCap ctx observer b s)
    (q : SeLe4n.Slot) (cap : Capability) :
    projectKernelObject ctx observer (.cnode (a.insert q cap)) =
      projectKernelObject ctx observer (.cnode (b.insert q cap)) := by
  refine (projectCNode_eq_iff _ _).mpr
    ⟨by rw [CNode.insert_radixWidth, CNode.insert_radixWidth, hR], fun s => ?_⟩
  by_cases h : a.slotAddressable q
  · have h' : b.slotAddressable q := by
      unfold CNode.slotAddressable CNode.slotCount at h ⊢; rwa [← hR]
    unfold shownCap CNode.lookup
    rw [CNode.insert_slots_of_addressable a q cap h, CNode.insert_slots_of_addressable b q cap h']
    show Option.filter _ (if s = q then some cap else a.slots s) =
      Option.filter _ (if s = q then some cap else b.slots s)
    split
    · rfl
    · exact hS s
  · have h' : ¬ b.slotAddressable q := by
      unfold CNode.slotAddressable CNode.slotCount at h ⊢; rwa [← hR]
    rw [CNode.insert_eq_self_of_not_addressable a q cap h,
      CNode.insert_eq_self_of_not_addressable b q cap h']
    exact hS s

end CNodeView

end SeLe4n.Kernel
