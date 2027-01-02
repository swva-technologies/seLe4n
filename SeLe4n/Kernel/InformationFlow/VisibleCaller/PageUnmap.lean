-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.VisibleCaller.AddressSpace

/-!
# `Page_Unmap`, for a caller the observer sees

The unmap takes down the page the frame capability records and clears the
record.  The capability's slot and the ASID it records are ones the observer
sees (`slotShown`, `asidShown`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

section PageUnmap

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **Whether a recorded page is still mapped** is the same in both runs. -/
theorem mappedPageLive_pair {s₁ s₂ : SystemState} {p : MappedPage}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hT : tableLabelsFollowRoots ctx s₁) (hB : asidBindingsLabelled ctx s₁)
    (a₁ : asidShown ctx observer s₁ p.asid) (a₂ : asidShown ctx observer s₂ p.asid) :
    mappedPageLive s₁ p = mappedPageLive s₂ p := by
  unfold mappedPageLive
  rw [← hL.resolveAsidRoot hB a₁ a₂]
  cases hQ : Architecture.resolveAsidRoot s₁ p.asid with
  | none => rfl
  | some q =>
    obtain ⟨r, root⟩ := q
    have hR := resolveAsidRoot_observable hB a₁ hQ
    dsimp only
    unfold Architecture.leafMapsTo Architecture.leafEntryLive
    rw [← hL.leafDescriptorAt hR hT, ← hL.leafEpochAt hR hT]

/-- The state one page's unmap leaves, up to what no observer sees: the root
stored without the page and its leaf entry cleared. -/
theorem unmapPageState_lowEquivalent {ec : CoreId} {asid : SeLe4n.ASID} {v : SeLe4n.VAddr}
    {st : SystemState} {r : SeLe4n.ObjId} {root : VSpaceRoot}
    (hQ : Architecture.resolveAsidRoot st asid = some (r, root))
    (hT : (v.pageOffset != 0 || Architecture.leafDescriptorAt st r v == 0) = false) :
    lowEquivalent_smp ctx observer (unmapPageState ec asid v st)
      (Architecture.writeSlotEntryState r 4 (Architecture.leafEntryIndex v) 0 0
        (storeObjectState r (.vspaceRoot (root.unmapPage v))
          (Architecture.recordPhysicalWrites st
            (Architecture.descriptorStore? st r v 0).toList))) := by
  unfold unmapPageState
  rw [hQ]
  simp only [hT, Bool.false_eq_true, ↓reduceIte]
  generalize Architecture.writeSlotEntryState r 4 (Architecture.leafEntryIndex v) 0 0 _ = X
  split <;> exact fun _ => rfl

/-- **One page unmapped in two runs.** -/
theorem unmapPageState_lowEquivalent_pair {ec : CoreId} {asid : SeLe4n.ASID} {v : SeLe4n.VAddr}
    {s₁ s₂ : SystemState} (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hT : tableLabelsFollowRoots ctx s₁) (hB : asidBindingsLabelled ctx s₁)
    (a₁ : asidShown ctx observer s₁ asid) (a₂ : asidShown ctx observer s₂ asid) :
    lowEquivalent_smp ctx observer (unmapPageState ec asid v s₁) (unmapPageState ec asid v s₂) := by
  have hE := hL.resolveAsidRoot hB a₁ a₂
  cases hQ : Architecture.resolveAsidRoot s₁ asid with
  | none =>
    have hQ₂ := hE.symm.trans hQ
    unfold unmapPageState; rw [hQ, hQ₂]; exact hL
  | some q =>
    obtain ⟨r, root⟩ := q
    have hQ₂ := hE.symm.trans hQ
    have hR := resolveAsidRoot_observable hB a₁ hQ
    have hD := hL.leafDescriptorAt hR hT v
    cases hN : (v.pageOffset != 0 || Architecture.leafDescriptorAt s₁ r v == 0) with
    | true =>
      have hN₂ := hN; rw [hD] at hN₂
      unfold unmapPageState; rw [hQ, hQ₂]
      simp only [hN, hN₂, ↓reduceIte]; exact hL
    | false =>
      have hN₂ := hN; rw [hD] at hN₂
      have o₁ := (Architecture.resolveAsidRoot_some_implies_obj _ _ _ _ hQ).2.1
      have o₂ := (Architecture.resolveAsidRoot_some_implies_obj _ _ _ _ hQ₂).2.1
      refine lowEquivalent_smp_trans (unmapPageState_lowEquivalent hQ hN)
        (lowEquivalent_smp_trans ?_ (lowEquivalent_smp_symm (unmapPageState_lowEquivalent hQ₂ hN₂)))
      have hW : ∀ s : SystemState, lowEquivalent_smp ctx observer
          (Architecture.recordPhysicalWrites s (Architecture.descriptorStore? s r v 0).toList) s :=
        fun s => recordPhysicalWrites_lowEquivalent s _
      generalize hX₁ : Architecture.recordPhysicalWrites s₁ _ = x₁
      generalize hX₂ : Architecture.recordPhysicalWrites s₂ _ = x₂
      have hX : lowEquivalent_smp ctx observer x₁ x₂ := by
        rw [← hX₁, ← hX₂]
        exact lowEquivalent_smp_trans (hW s₁)
          (lowEquivalent_smp_trans hL (lowEquivalent_smp_symm (hW s₂)))
      have b₁ : x₁.objects = s₁.objects := by
        rw [← hX₁, Architecture.recordPhysicalWrites_objects]
      have b₂ : x₂.objects = s₂.objects := by
        rw [← hX₂, Architecture.recordPhysicalWrites_objects]
      have c₁ := storeObject_eq_storeObjectState r (.vspaceRoot (root.unmapPage v)) x₁
      have c₂ := storeObject_eq_storeObjectState r (.vspaceRoot (root.unmapPage v)) x₂
      have i₁ : x₁.objects.invExt := by rw [b₁]; exact hI₁
      have i₂ : x₂.objects.invExt := by rw [b₂]; exact hI₂
      have hS := storeObject_lowEquivalent_pair (ctx := ctx) (observer := observer)
        (by rw [b₁, o₁]; rfl) (by rw [b₂, o₂]; rfl) (fun _ => rfl) i₁ i₂ hX c₁ c₂
      have hF := Architecture.objectsFall_storeObject (st := x₁) (old := .vspaceRoot root)
        (by rw [b₁]; exact o₁) c₁
        (fun _ h => ⟨root, rfl, by cases h; exact Architecture.rootFalls_of_eq rfl rfl⟩)
        (fun _ h => by cases h)
      have hT' : tableLabelsFollowRoots ctx
          (storeObjectState r (.vspaceRoot (root.unmapPage v)) x₁) :=
        (hT.of_walksFall fun r l i =>
          .inl (Architecture.walkTable_of_objects_eq b₁ r l i)).of_objectsFall hF
      have hE := writeSlotEntry_answersAlike (level := 4)
        (index := Architecture.leafEntryIndex v) (d := 0) (e := 0)
        (storeObject_preserves_objects_invExt _ _ _ _ i₁ c₁)
        (storeObject_preserves_objects_invExt _ _ _ _ i₂ c₂) hS hR hT'
      rw [Architecture.writeSlotEntry_eq_state, Architecture.writeSlotEntry_eq_state] at hE
      exact hE

/-- An object replaced by another, neither a CNode, leaves every CNode. -/
theorem storeObject_getCNode?_of_not_cnode {st st' : SystemState} {x : SeLe4n.ObjId}
    {old new : KernelObject} (hI : st.objects.invExt) (ho : st.objects[x]? = some old)
    (h₀ : old.objectType ≠ .cnode) (h₁ : new.objectType ≠ .cnode)
    (h : storeObject x new st = .ok ((), st')) (k : SeLe4n.ObjId) :
    st'.getCNode? k = st.getCNode? k := by
  unfold SystemState.getCNode?
  by_cases e : k = x
  · subst e
    rw [storeObject_objects_eq _ _ _ _ hI h, ho]
    cases old <;> cases new <;> simp_all [KernelObject.objectType]
  · rw [storeObject_objects_ne _ _ _ _ _ e hI h]

/-- **One page's unmap leaves every CNode**, and the store well formed. -/
theorem unmapPageState_cnodes (ec : CoreId) (asid : SeLe4n.ASID) (v : SeLe4n.VAddr)
    {st : SystemState} (hI : st.objects.invExt) :
    (unmapPageState ec asid v st).objects.invExt ∧
      ∀ k, (unmapPageState ec asid v st).getCNode? k = st.getCNode? k := by
  cases hQ : Architecture.resolveAsidRoot st asid with
  | none => unfold unmapPageState; rw [hQ]; exact ⟨hI, fun _ => rfl⟩
  | some q =>
    obtain ⟨r, root⟩ := q
    cases hN : (v.pageOffset != 0 || Architecture.leafDescriptorAt st r v == 0) with
    | true =>
      unfold unmapPageState; rw [hQ]; simp only [hN, ↓reduceIte]; exact ⟨hI, fun _ => trivial⟩
    | false =>
      have o := (Architecture.resolveAsidRoot_some_implies_obj _ _ _ _ hQ).2.1
      have hO := (unmapPageState_tables (ec := ec) hQ hN).1
      have hG : ∀ k, (unmapPageState ec asid v st).getCNode? k =
          SystemState.getCNode? (Architecture.writeSlotEntryState r 4
            (Architecture.leafEntryIndex v) 0 0
            (storeObjectState r (.vspaceRoot (root.unmapPage v))
              (Architecture.recordPhysicalWrites st
                (Architecture.descriptorStore? st r v 0).toList))) k := by
        intro k; unfold SystemState.getCNode?; rw [hO]
      rw [hO]
      simp only [hG]
      generalize hX : Architecture.recordPhysicalWrites st _ = x
      have b : x.objects = st.objects := by rw [← hX, Architecture.recordPhysicalWrites_objects]
      have i : x.objects.invExt := by rw [b]; exact hI
      have c := storeObject_eq_storeObjectState r (.vspaceRoot (root.unmapPage v)) x
      have j := storeObject_preserves_objects_invExt _ _ _ _ i c
      have g : ∀ k, (storeObjectState r (.vspaceRoot (root.unmapPage v)) x).getCNode? k =
          st.getCNode? k := by
        intro k
        rw [storeObject_getCNode?_of_not_cnode i (old := .vspaceRoot root) (by rw [b]; exact o)
          (by simp [KernelObject.objectType]) (by simp [KernelObject.objectType]) c k]
        unfold SystemState.getCNode?; rw [b]
      have w := Architecture.writeSlotEntry_eq_state r 4 (Architecture.leafEntryIndex v) 0 0
        (storeObjectState r (.vspaceRoot (root.unmapPage v)) x)
      refine ⟨Architecture.writeSlotEntry_preserves_objects_invExt j w, fun k => ?_⟩
      rcases Architecture.writeSlotEntry_cases w with e | ⟨y, -, hy, hs⟩ | ⟨t, -, -, ht, hs⟩
      · rw [e]; exact g k
      · rw [storeObject_getCNode?_of_not_cnode j hy (by simp [KernelObject.objectType])
          (by simp [KernelObject.objectType]) hs k]
        exact g k
      · rw [storeObject_getCNode?_of_not_cnode j ht (by simp [KernelObject.objectType])
          (by simp [KernelObject.objectType]) hs k]
        exact g k

/-- The pages a capability records taken down leave every CNode. -/
theorem unmapLivePagesState_cnodes (ec : CoreId) :
    ∀ (ps : List MappedPage) {st : SystemState}, st.objects.invExt →
      ∀ k, (unmapLivePagesState ec ps st).getCNode? k = st.getCNode? k
  | [], _, _, _ => rfl
  | p :: ps, st, hI, k => by
    unfold unmapLivePagesState
    split
    · obtain ⟨i, g⟩ := unmapPageState_cnodes ec p.asid p.vaddr hI
      rw [unmapLivePagesState_cnodes ec ps i k, g k]
    · exact unmapLivePagesState_cnodes ec ps hI k

/-- A CNode's slot read as a link does and as a lookup does. -/
theorem slotCapAt_of_cnode {st : SystemState} {a : CSpaceAddr} {cn : CNode}
    (h : st.getCNode? a.cnode = some cn) :
    st.slotCapAt a = SystemState.lookupSlotCap st a := by
  rw [SystemState.slotCapAt_of_object ((SystemState.getCNode?_eq_some_iff _ _ _).mp h),
    lookupSlotCap_eq_getCNode?, h]
  rfl

/-- **`Page_Unmap` tells a visible caller nothing outside the view**, where the
slot holds nothing the view hides and the ASID the capability records lies in
no hidden pool. -/
theorem vspaceUnmapFrameCap_answersAlike {ec : CoreId} {a : CSpaceAddr} {s₁ s₂ : SystemState}
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hV : objectObservable ctx observer a.cnode = true)
    (hS₁ : slotShown ctx observer s₁ a) (hS₂ : slotShown ctx observer s₂ a)
    (hT : tableLabelsFollowRoots ctx s₁) (hB : asidBindingsLabelled ctx s₁)
    (hA : ∀ cap m, SystemState.lookupSlotCap s₁ a = some cap → cap.mapping = some m →
      asidShown ctx observer s₁ m.asid ∧ asidShown ctx observer s₂ m.asid) :
    answersAlike ctx observer (stateOf (vspaceUnmapFrameCap ec a s₁))
      (stateOf (vspaceUnmapFrameCap ec a s₂)) := by
  have hC := hL.lookupSlotCap hV hS₁ hS₂
  -- The record cleared, in two states whose CNodes are the first two's.
  have hClear : ∀ {t₁ t₂ : SystemState}, t₁.objects.invExt → t₂.objects.invExt →
      lowEquivalent_smp ctx observer t₁ t₂ →
      (∀ k, t₁.getCNode? k = s₁.getCNode? k) → (∀ k, t₂.getCNode? k = s₂.getCNode? k) →
      answersAlike ctx observer (stateOf (cspaceClearFrameMapping a t₁))
        (stateOf (cspaceClearFrameMapping a t₂)) := by
    intro t₁ t₂ i₁ i₂ hT g₁ g₂
    unfold cspaceClearFrameMapping
    rcases hT.cnodeCases hV with ⟨e₁, e₂⟩ | ⟨x, y, e₁, e₂, hR, e⟩
    · rw [e₁, e₂]; exact rfl
    · have l₁ : SystemState.lookupSlotCap s₁ a = x.lookup a.slot := by
        rw [lookupSlotCap_eq_getCNode?, ← g₁, e₁]; rfl
      have l₂ : SystemState.lookupSlotCap s₂ a = y.lookup a.slot := by
        rw [lookupSlotCap_eq_getCNode?, ← g₂, e₂]; rfl
      have l : x.lookup a.slot = y.lookup a.slot := by rw [← l₁, ← l₂, hC]
      rw [e₁, e₂]
      dsimp only
      unfold CNode.clearMapping
      rw [← l]
      cases x.lookup a.slot with
      | none => exact rfl
      | some cap =>
        exact storeObject_lowEquivalent_pair
          (by rw [(SystemState.getCNode?_eq_some_iff _ _ _).mp e₁]; rfl)
          (by rw [(SystemState.getCNode?_eq_some_iff _ _ _).mp e₂]; rfl)
          (fun _ => shownCap_insert_pair hR e _ _) i₁ i₂ hT rfl rfl
  rcases hL.cnodeCases hV with ⟨n₁, n₂⟩ | ⟨cn₁, cn₂, n₁, n₂, -, -⟩
  · unfold vspaceUnmapFrameCap
    rw [unmapLivePages_eq_ok_state, unmapLivePages_eq_ok_state]
    dsimp only
    unfold cspaceClearFrameMapping
    rw [unmapLivePagesState_cnodes ec _ hI₁, unmapLivePagesState_cnodes ec _ hI₂, n₁, n₂]
    exact rfl
  have hM : slotMappedPages s₁ a = slotMappedPages s₂ a := by
    unfold slotMappedPages
    rw [slotCapAt_of_cnode n₁, slotCapAt_of_cnode n₂, ← hC]
    cases hQ : SystemState.lookupSlotCap s₁ a with
    | none => rfl
    | some cap =>
      have hO := hS₁ cap hQ
      show (capabilityMappedPage s₁ cap).toList = (capabilityMappedPage s₂ cap).toList
      unfold capabilityMappedPage
      split
      · rename_i m f _ hF
        rw [hF] at hO
        rw [hL.getFrame? hO]
      · rfl
  have hP : ∀ p ∈ slotMappedPages s₁ a,
      asidShown ctx observer s₁ p.asid ∧ asidShown ctx observer s₂ p.asid := by
    intro p hp
    unfold slotMappedPages at hp
    rw [slotCapAt_of_cnode n₁] at hp
    cases hQ : SystemState.lookupSlotCap s₁ a with
    | none => rw [hQ] at hp; cases hp
    | some cap =>
      rw [hQ] at hp
      change p ∈ (capabilityMappedPage s₁ cap).toList at hp
      unfold capabilityMappedPage at hp
      split at hp
      · rename_i m f hm _
        cases hf : s₁.getFrame? f with
        | none => rw [hf] at hp; cases hp
        | some fr =>
          rw [hf] at hp
          have : p = _ := List.mem_singleton.mp hp
          rw [this]; exact hA cap m hQ hm
      · cases hp
  have hOne : (slotMappedPages s₁ a).length ≤ 1 := by
    unfold slotMappedPages
    cases (s₁.slotCapAt a).bind (capabilityMappedPage s₁) <;> simp
  unfold vspaceUnmapFrameCap
  rw [unmapLivePages_eq_ok_state, unmapLivePages_eq_ok_state, ← hM]
  dsimp only
  match hp : slotMappedPages s₁ a with
  | [] => exact hClear hI₁ hI₂ hL (fun _ => rfl) (fun _ => rfl)
  | p :: q :: l => rw [hp] at hOne; simp at hOne
  | [p] =>
    obtain ⟨a₁, a₂⟩ := hP p (by rw [hp]; exact List.mem_singleton.mpr rfl)
    unfold unmapLivePagesState
    rw [← mappedPageLive_pair hL hT hB a₁ a₂]
    split
    · obtain ⟨i₁, g₁⟩ := unmapPageState_cnodes ec p.asid p.vaddr hI₁
      obtain ⟨i₂, g₂⟩ := unmapPageState_cnodes ec p.asid p.vaddr hI₂
      exact hClear i₁ i₂ (unmapPageState_lowEquivalent_pair hI₁ hI₂ hL hT hB a₁ a₂) g₁ g₂
    · exact hClear hI₁ hI₂ hL (fun _ => rfl) (fun _ => rfl)

end PageUnmap

end SeLe4n.Kernel
