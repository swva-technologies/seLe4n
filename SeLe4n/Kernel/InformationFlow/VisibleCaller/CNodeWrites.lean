-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.VisibleCaller.CNodeView
import SeLe4n.Kernel.InformationFlow.Enforcement.Wrappers
import SeLe4n.Kernel.Capability.Invariant.Preservation.Insert

/-!
# Copy, Mint and Move, in two runs

Each of the three, made by a caller the observer sees between CNodes it sees,
answers the same and leaves states that look the same, from any two states that
do, under two premises the view itself cannot give:

* `slotShown`: neither slot holds a capability naming something hidden;
* `derivesAlike`: an untyped capability's source has derivations in both runs
  or in neither.  The derivation tree is outside the view, and a Copy or Mint
  of an untyped answers by it (seL4's `ensureNoChildren`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

section CNodeWrites

variable {ctx : LabelingContext} {observer : IfObserver}

/-- The states two runs of a unit-valued transition answer with. -/
def stateOf (r : Except KernelError (Unit × SystemState)) : Except KernelError SystemState :=
  r.map Prod.snd

/-- **One present object stored in two runs**, looking the same where the
observer sees it. -/
theorem storeObject_lowEquivalent_pair {s₁ s₂ s₁' s₂' : SystemState} {x : SeLe4n.ObjId}
    {o₁ o₂ : KernelObject}
    (hp₁ : (s₁.objects[x]?).isSome = true) (hp₂ : (s₂.objects[x]?).isSome = true)
    (hP : objectObservable ctx observer x = true →
      projectKernelObject ctx observer o₁ = projectKernelObject ctx observer o₂)
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (h₁ : storeObject x o₁ s₁ = .ok ((), s₁')) (h₂ : storeObject x o₂ s₂ = .ok ((), s₂')) :
    lowEquivalent_smp ctx observer s₁' s₂' := by
  have hW : ∀ {s s' : SystemState} {o : KernelObject}, (s.objects[x]?).isSome = true →
      storeObject x o s = .ok ((), s') → storeAndQueueWrite s s' ∧
        ∀ c, projectRunnableOnCore ctx observer s' c = projectRunnableOnCore ctx observer s c := by
    intro s s' o hp h
    unfold storeObject at h; cases h
    refine ⟨⟨?_, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
    simp only [SystemState.objectIndex, hp, ite_true]
  have w₁ := hW hp₁ h₁
  have w₂ := hW hp₂ h₂
  refine lowEquivalent_smp_pair_of_storeAndQueueWrite hL w₁.1 w₂.1 ?_
    (fun c => by rw [w₁.2, w₂.2]; exact hL.runnable c)
  funext k
  have hk := congrFun hL.objects k
  unfold projectObjects SystemState.getObject? at hk ⊢
  split
  · rename_i hO
    simp only [hO, ite_true] at hk
    by_cases e : k = x
    · subst e
      rw [storeObject_objects_eq _ _ _ _ hI₁ h₁, storeObject_objects_eq _ _ _ _ hI₂ h₂]
      exact congrArg some (hP hO)
    · rw [storeObject_objects_ne _ _ _ _ _ e hI₁ h₁, storeObject_objects_ne _ _ _ _ _ e hI₂ h₂]
      exact hk
  · rfl

/-- A run of derivation-link writes, with the tree replaced, is invisible on
every core. -/
theorem lowEquivalent_smp_of_linkReach {st st' : SystemState} {cdt : CapDerivationTree}
    (h : SystemState.linkReach { st with cdt := cdt } st')
    (hP : projectState ctx observer st' = projectState ctx observer st)
    (hLines : st'.irqSignalLines = st.irqSignalLines) :
    lowEquivalent_smp ctx observer st' st := by
  have hF := h.fields
  refine lowEquivalent_smp_pair_of_storeAndQueueWrite (lowEquivalent_smp_refl st) ?_
    (storeAndQueueWrite.of_objects rfl) (congrArg ObservableState.objects hP) ?_
  · refine ⟨?_, hLines, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hF] <;> intros <;> rfl
  · intro c; rw [hF]; rfl

/-- Recording a derivation is invisible on every core. -/
theorem cdtAddChild_lowEquivalent (st : SystemState) (p c : SlotRef) (op : DerivationOp)
    (hInv : st.objects.invExt) :
    lowEquivalent_smp ctx observer (st.cdtAddChild p c op) st :=
  lowEquivalent_smp_of_linkReach (SystemState.cdtAddChild_reach st p c op)
    (projectState_cdtAddChild ctx observer st p c op hInv)
    (by simp only [SystemState.irqSignalLines]; rw [(SystemState.cdtAddChild_reach st p c op).cdt]; rfl)

/-- Moving a derivation is invisible on every core. -/
theorem cdtMove_lowEquivalent (st : SystemState) (a b : SlotRef) (hInv : st.objects.invExt) :
    lowEquivalent_smp ctx observer (st.cdtMove a b) st :=
  lowEquivalent_smp_of_linkReach (SystemState.cdtMove_reach st a b)
    (projectState_cdtMove ctx observer st a b hInv)
    (by simp only [SystemState.irqSignalLines]; rw [(SystemState.cdtMove_reach st a b).cdt]; rfl)

/-- **One capability installed in two runs**: refused alike, or installed in
both, the states still looking the same. -/
theorem cspaceInsertSlot_pair {dst : CSpaceAddr} {cap : Capability} {s₁ s₂ : SystemState}
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hD : objectObservable ctx observer dst.cnode = true)
    (h₁ : slotShown ctx observer s₁ dst) (h₂ : slotShown ctx observer s₂ dst) :
    (∃ e, cspaceInsertSlot dst cap s₁ = .error e ∧ cspaceInsertSlot dst cap s₂ = .error e) ∨
      ∃ t₁ t₂, cspaceInsertSlot dst cap s₁ = .ok ((), t₁) ∧
        cspaceInsertSlot dst cap s₂ = .ok ((), t₂) ∧ t₁.objects.invExt ∧ t₂.objects.invExt ∧
        lowEquivalent_smp ctx observer t₁ t₂ := by
  have hS := hL.lookupSlotCap hD h₁ h₂
  unfold cspaceInsertSlot
  rcases hL.cnodeCases hD with ⟨e₁, e₂⟩ | ⟨x, y, e₁, e₂, hR, e⟩
  · rw [e₁, e₂]; exact .inl ⟨_, rfl, rfl⟩
  · rw [lookupSlotCap_eq_getCNode?, lookupSlotCap_eq_getCNode?, e₁, e₂] at hS
    have hS' : x.lookup dst.slot = y.lookup dst.slot := hS
    have hA : x.slotAddressable dst.slot = y.slotAddressable dst.slot := by
      unfold CNode.slotAddressable CNode.slotCount; rw [hR]
    simp only [e₁, e₂, hA, hS']
    split
    · exact .inl ⟨_, rfl, rfl⟩
    · cases y.lookup dst.slot with
      | some _ => exact .inl ⟨_, rfl, rfl⟩
      | none =>
        have hO₁ := (SystemState.getCNode?_eq_some_iff _ _ _).mp e₁
        have hO₂ := (SystemState.getCNode?_eq_some_iff _ _ _).mp e₂
        refine .inr ⟨_, _, rfl, rfl, storeObject_preserves_objects_invExt _ _ _ _ hI₁ rfl,
          storeObject_preserves_objects_invExt _ _ _ _ hI₂ rfl,
          storeObject_lowEquivalent_pair (by rw [hO₁]; rfl) (by rw [hO₂]; rfl)
            (fun _ => shownCap_insert_pair hR e _ _) hI₁ hI₂ hL rfl rfl⟩

/-- **A free index written in two runs** keeps two states looking the same:
the capability keeps its target. -/
theorem setCapFreeIndex_lowEquivalent_pair {s₁ s₂ : SystemState} {a : CSpaceAddr} {idx : Nat}
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hk : objectObservable ctx observer a.cnode = true) :
    lowEquivalent_smp ctx observer (setCapFreeIndex s₁ a idx) (setCapFreeIndex s₂ a idx) := by
  have hN : ∀ {s : SystemState}, s.getCNode? a.cnode = none → setCapFreeIndex s a idx = s := by
    intro s h
    unfold setCapFreeIndex SystemState.storeCNodeWith
    unfold SystemState.getCNode? at h
    split <;> simp_all
  have hF : ∀ (cn : CNode) (t : SeLe4n.Slot), shownCap ctx observer (cn.setFreeIndex a.slot idx) t =
      if t = a.slot then (shownCap ctx observer cn a.slot).map (·.withFreeIndex idx)
      else shownCap ctx observer cn t := by
    intro cn t
    unfold CNode.setFreeIndex
    cases hc : cn.lookup a.slot with
    | none =>
      by_cases e : t = a.slot
      · subst e; simp [shownCap, hc]
      · simp [e]
    | some cap =>
      unfold shownCap CNode.lookup
      rw [CNode.insert_slots_of_addressable cn _ _ (CNode.slotAddressable_of_lookup _ _ _ hc)]
      show Option.filter _ (if t = a.slot then some (cap.withFreeIndex idx) else cn.slots t) = _
      by_cases e : t = a.slot
      · have hc' : cn.slots.get? a.slot = some cap := hc
        have hT : (cap.withFreeIndex idx).target = cap.target := rfl
        simp only [e, ite_true, hc', Option.filter, hT]
        split <;> rfl
      · simp only [e, ite_false]; rfl
  rcases hL.cnodeCases hk with ⟨e₁, e₂⟩ | ⟨x, y, e₁, e₂, hR, e⟩
  · rw [hN e₁, hN e₂]; exact hL
  · have hO₁ := (SystemState.getCNode?_eq_some_iff _ _ _).mp e₁
    have hO₂ := (SystemState.getCNode?_eq_some_iff _ _ _).mp e₂
    refine storeObject_lowEquivalent_pair (by rw [hO₁]; rfl) (by rw [hO₂]; rfl)
      (fun _ => (projectCNode_eq_iff _ _).mpr ⟨?_, fun t => by rw [hF, hF, e, e]⟩) hI₁ hI₂ hL
      (setCapFreeIndex_eq_storeObject hO₁) (setCapFreeIndex_eq_storeObject hO₂)
    have hW : ∀ cn : CNode, (cn.setFreeIndex a.slot idx).radixWidth = cn.radixWidth := by
      intro cn; unfold CNode.setFreeIndex; split
      · exact CNode.insert_radixWidth _ _ _
      · rfl
    rw [hW, hW, hR]

/-- **A capability set full in two runs**, where it names something the
observer sees: the untyped's size is the same. -/
theorem untypedSourceSetFull_lowEquivalent_pair {s₁ s₂ : SystemState} {a : CSpaceAddr}
    {cap : Capability} (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hk : objectObservable ctx observer a.cnode = true)
    (hT : capTargetObservable ctx observer cap.target = true) :
    lowEquivalent_smp ctx observer (untypedSourceSetFull s₁ a cap)
      (untypedSourceSetFull s₂ a cap) := by
  unfold untypedSourceSetFull
  split
  · rename_i oid hO
    rw [hO] at hT
    rw [hL.getUntyped? hT]
    split
    · rw [setCapFreeIndexWord_eq, setCapFreeIndexWord_eq]
      exact setCapFreeIndex_lowEquivalent_pair hI₁ hI₂ hL hk
    · exact hL
  · exact hL

/-- **An untyped source has derivations in both runs or in neither.**  The view
does not show the derivation tree, and a Copy or Mint of an untyped capability
answers by it. -/
def derivesAlike (s₁ s₂ : SystemState) (src : CSpaceAddr) : Prop :=
  ∀ cap oid, SystemState.lookupSlotCap s₁ src = some cap → cap.target = .object oid →
    (s₁.getUntyped? oid).isSome = true → hasCdtChildren s₁ src = hasCdtChildren s₂ src

theorem untypedDeriveRefused_eq {s₁ s₂ : SystemState} {src : CSpaceAddr} {cap : Capability}
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hD : derivesAlike s₁ s₂ src)
    (hC : SystemState.lookupSlotCap s₁ src = some cap)
    (hT : capTargetObservable ctx observer cap.target = true) :
    untypedDeriveRefused s₁ src cap = untypedDeriveRefused s₂ src cap := by
  unfold untypedDeriveRefused
  split
  · rename_i oid hO
    have hD' := hD cap oid hC hO
    rw [hO] at hT
    rw [hL.getUntyped? hT] at hD' ⊢
    split
    · rename_i h; exact hD' (by rw [h]; rfl)
    · rfl
  · rfl

/-- The lookup of a shown slot, in two runs. -/
theorem cspaceLookupSlot_pair {a : CSpaceAddr} {s₁ s₂ : SystemState}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hk : objectObservable ctx observer a.cnode = true)
    (h₁ : slotShown ctx observer s₁ a) (h₂ : slotShown ctx observer s₂ a) :
    (∃ e, cspaceLookupSlot a s₁ = .error e ∧ cspaceLookupSlot a s₂ = .error e) ∨
      ∃ cap, cspaceLookupSlot a s₁ = .ok (cap, s₁) ∧ cspaceLookupSlot a s₂ = .ok (cap, s₂) ∧
        SystemState.lookupSlotCap s₁ a = some cap ∧ SystemState.lookupSlotCap s₂ a = some cap ∧
        capTargetObservable ctx observer cap.target = true := by
  have e := hL.lookupSlotCap hk h₁ h₂
  unfold cspaceLookupSlot
  cases hc : SystemState.lookupSlotCap s₂ a with
  | some cap =>
    rw [hc] at e
    simp only [e]
    exact .inr ⟨cap, rfl, rfl, rfl, rfl, h₂ cap hc⟩
  | none =>
    rw [hc] at e
    simp only [e]
    rcases hL.cnodeCases hk with ⟨e₁, e₂⟩ | ⟨x, y, e₁, e₂, _, _⟩ <;> rw [e₁, e₂] <;>
      exact .inl ⟨_, rfl, rfl⟩

/-- The end of a Copy or Mint: the derivation recorded and an untyped source
set full. -/
theorem deriveRecorded_lowEquivalent_pair {s₁ s₂ : SystemState} {src dst : CSpaceAddr}
    {op : DerivationOp} {cap : Capability}
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hk : objectObservable ctx observer src.cnode = true)
    (hT : capTargetObservable ctx observer cap.target = true) :
    lowEquivalent_smp ctx observer (untypedSourceSetFull (s₁.cdtAddChild src dst op) src cap)
      (untypedSourceSetFull (s₂.cdtAddChild src dst op) src cap) :=
  untypedSourceSetFull_lowEquivalent_pair
    ((SystemState.cdtAddChild_reach s₁ src dst op).invExt hI₁)
    ((SystemState.cdtAddChild_reach s₂ src dst op).invExt hI₂)
    (lowEquivalent_smp_trans (cdtAddChild_lowEquivalent s₁ src dst op hI₁)
      (lowEquivalent_smp_trans hL (lowEquivalent_smp_symm (cdtAddChild_lowEquivalent s₂ src dst op hI₂))))
    hk hT

/-- **`CNode_Copy` tells a visible caller nothing outside the view.** -/
theorem cspaceCopyChecked_answersAlike {src dst : CSpaceAddr} {mask : AccessRightSet}
    {s₁ s₂ : SystemState} (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hS : objectObservable ctx observer src.cnode = true)
    (hD : objectObservable ctx observer dst.cnode = true)
    (hS₁ : slotShown ctx observer s₁ src) (hS₂ : slotShown ctx observer s₂ src)
    (hD₁ : slotShown ctx observer s₁ dst) (hD₂ : slotShown ctx observer s₂ dst)
    (hU : derivesAlike s₁ s₂ src) :
    answersAlike ctx observer (stateOf (cspaceCopyChecked ctx src dst mask s₁))
      (stateOf (cspaceCopyChecked ctx src dst mask s₂)) := by
  unfold cspaceCopyChecked cspaceCopy
  dsimp only
  split
  · rcases cspaceLookupSlot_pair hL hS hS₁ hS₂ with ⟨e, e₁, e₂⟩ | ⟨cap, e₁, e₂, c₁, -, hT⟩
    · rw [e₁, e₂]; exact rfl
    · rw [e₁, e₂]
      dsimp only
      split
      · exact rfl
      · rename_i nn _
        rcases cspaceInsertSlot_pair (cap := nn.val.withoutMapping) hI₁ hI₂ hL hD hD₁ hD₂ with
          ⟨e, i₁, i₂⟩ | ⟨t₁, t₂, i₁, i₂, j₁, j₂, hT'⟩
        · rw [i₁, i₂]; exact rfl
        · rw [i₁, i₂, untypedDeriveRefused_eq hL hU c₁ hT]
          dsimp only
          split
          · exact rfl
          · exact deriveRecorded_lowEquivalent_pair j₁ j₂ hT' hS hT
  · exact rfl

/-- What a capability's target is, in two runs, where the observer sees it. -/
theorem capDataKind_eq {s₁ s₂ : SystemState} {cap : Capability}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hT : capTargetObservable ctx observer cap.target = true) :
    capDataKind s₁ cap = capDataKind s₂ cap := by
  unfold capDataKind
  split
  · rename_i oid hO
    rw [hO] at hT
    unfold SystemState.getObject?
    rcases hL.slotCases hT with ⟨h₁, h₂⟩ | ⟨o₁, o₂, h₁, h₂, hK, hP⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂]
      cases o₁ <;> cases o₂ <;> simp only [KernelObject.objectType, reduceCtorEq] at hK <;>
        first
          | rfl
          | (show CapDataKind.cnode _ = CapDataKind.cnode _
             rw [((projectCNode_eq_iff _ _).mp hP).1])
  · rfl

/-- **`CNode_Mint` tells a visible caller nothing outside the view.** -/
theorem cspaceMintChecked_answersAlike {src dst : CSpaceAddr} {rights : AccessRightSet}
    {badge : Option SeLe4n.Badge}
    {s₁ s₂ : SystemState} (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hS : objectObservable ctx observer src.cnode = true)
    (hD : objectObservable ctx observer dst.cnode = true)
    (hS₁ : slotShown ctx observer s₁ src) (hS₂ : slotShown ctx observer s₂ src)
    (hD₁ : slotShown ctx observer s₁ dst) (hD₂ : slotShown ctx observer s₂ dst)
    (hU : derivesAlike s₁ s₂ src) :
    answersAlike ctx observer (stateOf (cspaceMintChecked ctx src dst rights badge s₁))
      (stateOf (cspaceMintChecked ctx src dst rights badge s₂)) := by
  unfold cspaceMintChecked cspaceMintWithCdt cspaceMint
  dsimp only
  split
  · rcases cspaceLookupSlot_pair hL hS hS₁ hS₂ with ⟨e, e₁, e₂⟩ | ⟨cap, e₁, e₂, c₁, c₂, hT⟩
    · rw [e₁, e₂]; exact rfl
    · rw [e₁, e₂, c₁, c₂]
      dsimp only
      cases hN : cap.toNonNull? with
      | none => exact rfl
      | some nn =>
        dsimp only
        rw [capDataKind_eq hL hT]
        cases mintDerivedCap nn rights (capDataKind s₂ cap) badge with
        | error e => exact rfl
        | ok child =>
          dsimp only
          rcases cspaceInsertSlot_pair (cap := child) hI₁ hI₂ hL hD hD₁ hD₂ with
            ⟨e, i₁, i₂⟩ | ⟨t₁, t₂, i₁, i₂, j₁, j₂, hT'⟩
          · rw [i₁, i₂]; exact rfl
          · rw [i₁, i₂, untypedDeriveRefused_eq hL hU c₁ hT]
            dsimp only
            split
            · exact rfl
            · exact deriveRecorded_lowEquivalent_pair j₁ j₂ hT' hS hT
  · exact rfl

/-- **One slot of a CNode emptied in two runs.** -/
theorem cspaceDeleteSlotCore_pair {a : CSpaceAddr} {s₁ s₂ : SystemState}
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hk : objectObservable ctx observer a.cnode = true)
    (hC : (s₁.getCNode? a.cnode).isSome = true) :
    ∃ t₁ t₂, cspaceDeleteSlotCore a s₁ = .ok ((), t₁) ∧ cspaceDeleteSlotCore a s₂ = .ok ((), t₂) ∧
      t₁.objects.invExt ∧ t₂.objects.invExt ∧ lowEquivalent_smp ctx observer t₁ t₂ := by
  rcases hL.cnodeCases hk with ⟨e₁, _⟩ | ⟨x, y, e₁, e₂, hR, e⟩
  · rw [e₁] at hC; cases hC
  · have hO₁ := (SystemState.getCNode?_eq_some_iff _ _ _).mp e₁
    have hO₂ := (SystemState.getCNode?_eq_some_iff _ _ _).mp e₂
    have hD : ∀ {s : SystemState} {cn : CNode}, s.objects[a.cnode]? = some (.cnode cn) →
        cspaceDeleteSlotCore a s = storeObject a.cnode (.cnode (cn.remove a.slot)) s := by
      intro s cn h; unfold cspaceDeleteSlotCore SystemState.getObject?; rw [h]; rfl
    have hF : ∀ (cn : CNode) (t : SeLe4n.Slot), shownCap ctx observer (cn.remove a.slot) t =
        if t = a.slot then none else shownCap ctx observer cn t := by
      intro cn t
      unfold shownCap CNode.lookup
      rw [CNode.slots_remove]
      show Option.filter _ (if t = a.slot then none else cn.slots t) = _
      split <;> rfl
    rw [hD hO₁, hD hO₂]
    exact ⟨_, _, rfl, rfl, storeObject_preserves_objects_invExt _ _ _ _ hI₁ rfl,
      storeObject_preserves_objects_invExt _ _ _ _ hI₂ rfl,
      storeObject_lowEquivalent_pair (by rw [hO₁]; rfl) (by rw [hO₂]; rfl)
        (fun _ => (projectCNode_eq_iff (x.remove a.slot) (y.remove a.slot)).mpr
          ⟨hR, fun t => by rw [hF, hF, e]⟩)
        hI₁ hI₂ hL rfl rfl⟩

/-- An installed capability keeps every CNode a CNode. -/
theorem cspaceInsertSlot_getCNode?_isSome {st st' : SystemState} {addr : CSpaceAddr}
    {cap : Capability} (hInv : st.objects.invExt)
    (h : cspaceInsertSlot addr cap st = .ok ((), st')) (k : SeLe4n.ObjId)
    (hk : (st.getCNode? k).isSome = true) : (st'.getCNode? k).isSome = true := by
  obtain ⟨cn, -, -, -, hStore⟩ := cspaceInsertSlot_ok_decompose st st' addr cap h
  unfold SystemState.getCNode? at hk ⊢
  by_cases e : k = addr.cnode
  · subst e; rw [storeObject_objects_eq _ _ _ _ hInv hStore]; rfl
  · rwa [storeObject_objects_ne _ _ _ _ _ e hInv hStore]

/-- **`CNode_Move` tells a visible caller nothing outside the view.** -/
theorem cspaceMoveChecked_answersAlike {src dst : CSpaceAddr}
    {s₁ s₂ : SystemState} (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hS : objectObservable ctx observer src.cnode = true)
    (hD : objectObservable ctx observer dst.cnode = true)
    (hS₁ : slotShown ctx observer s₁ src) (hS₂ : slotShown ctx observer s₂ src)
    (hD₁ : slotShown ctx observer s₁ dst) (hD₂ : slotShown ctx observer s₂ dst) :
    answersAlike ctx observer (stateOf (cspaceMoveChecked ctx src dst s₁))
      (stateOf (cspaceMoveChecked ctx src dst s₂)) := by
  unfold cspaceMoveChecked cspaceMove
  dsimp only
  split
  · split
    · exact rfl
    · rcases cspaceLookupSlot_pair hL hS hS₁ hS₂ with ⟨e, e₁, e₂⟩ | ⟨cap, e₁, e₂, c₁, -, -⟩
      · rw [e₁, e₂]; exact rfl
      · rw [e₁, e₂]
        dsimp only
        have hC : (s₁.getCNode? src.cnode).isSome = true := by
          rw [lookupSlotCap_eq_getCNode?] at c₁
          cases h : s₁.getCNode? src.cnode with
          | none => rw [h] at c₁; cases c₁
          | some _ => rfl
        cases cap.toNonNull? with
        | none => exact rfl
        | some nn =>
          dsimp only
          rcases cspaceInsertSlot_pair (cap := nn.val) hI₁ hI₂ hL hD hD₁ hD₂ with
            ⟨e, i₁, i₂⟩ | ⟨t₁, t₂, i₁, i₂, j₁, j₂, hT⟩
          · rw [i₁, i₂]; exact rfl
          · obtain ⟨u₁, u₂, d₁, d₂, k₁, k₂, hU⟩ := cspaceDeleteSlotCore_pair j₁ j₂ hT hS
              (cspaceInsertSlot_getCNode?_isSome hI₁ i₁ _ hC)
            rw [i₁, i₂]
            dsimp only
            rw [d₁, d₂]
            exact lowEquivalent_smp_trans (cdtMove_lowEquivalent u₁ src dst k₁)
              (lowEquivalent_smp_trans hU
                (lowEquivalent_smp_symm (cdtMove_lowEquivalent u₂ src dst k₂)))
  · exact rfl

/-- The rights a Mint masks by its source's, in two runs. -/
theorem mintMaskedRights_eq {src : CSpaceAddr} {r : AccessRightSet} {s₁ s₂ : SystemState}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hS : objectObservable ctx observer src.cnode = true)
    (hS₁ : slotShown ctx observer s₁ src) (hS₂ : slotShown ctx observer s₂ src) :
    mintMaskedRights s₁ src r = mintMaskedRights s₂ src r := by
  unfold mintMaskedRights; rw [hL.lookupSlotCap hS hS₁ hS₂]

end CNodeWrites

end SeLe4n.Kernel
