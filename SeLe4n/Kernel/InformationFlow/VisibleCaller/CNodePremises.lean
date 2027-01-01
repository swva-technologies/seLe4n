-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.VisibleCaller.CNodeWrites

/-!
# The CNode premises can hold, and what they exclude

The theorems on the arms that read a CNode assume that the slots read hold
nothing the view hides (`slotShown`) and that an untyped source has derivations
in both runs or in neither (`derivesAlike`).  Two concrete states that look the
same to a public observer show two things.

* `cnodePremises_satisfiable`: the premises hold at every slot but one, over an
  untyped capability that has a derivation, while the two states differ in what
  the observer does not see.
* `hiddenSlot_occupancy_differs`: at the one slot that holds a hidden
  capability in the first state, the two states differ in whether the slot is
  occupied.  The premise cannot be dropped.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

namespace CNodePremises

/-- Objects below id 6 are public and the others are secret. -/
noncomputable def labels : LabelingContext :=
  { defaultLabelingContext with objectLabels := .threshold 6 .publicLabel .kernelTrusted }

/-- An observer cleared for public things only. -/
noncomputable def publicObserver : IfObserver := ⟨.publicLabel⟩

/-- The public CNode. -/
noncomputable def cnodeId : SeLe4n.ObjId := ⟨4⟩
/-- The public untyped. -/
noncomputable def untypedId : SeLe4n.ObjId := ⟨5⟩
/-- The secret notification. -/
noncomputable def secretId : SeLe4n.ObjId := ⟨6⟩

/-- A full capability to object `o`. -/
noncomputable def capTo (o : SeLe4n.ObjId) : Capability :=
  Capability.of (.object o) (AccessRightSet.ofList [.read, .write, .grant])

/-- The CNode both states share: a capability to itself in slot 0, one to the
untyped in slot 1 and the copy derived from it in slot 2. -/
noncomputable def sharedCNode : CNode :=
  (((CNode.mk' 3).insert ⟨0⟩ (capTo cnodeId)).insert ⟨1⟩ (capTo untypedId)).insert ⟨2⟩
    (capTo untypedId)

/-- The CNode of one state: with a capability to the secret notification in
slot 3, or without. -/
noncomputable def cnode (secretCap : Bool) : CNode :=
  if secretCap then sharedCNode.insert ⟨3⟩ (capTo secretId) else sharedCNode

/-- The state `st` with object `o` stored at `id`. -/
noncomputable def stored (st : SystemState) (id : SeLe4n.ObjId) (o : KernelObject) : SystemState :=
  match storeObject id o st with
  | .ok (_, st') => st'
  | .error _ => st

/-- The objects of one state, before the derivation is recorded. -/
noncomputable def objectsOnly (secretCap : Bool) : SystemState :=
  stored
    (stored (stored default untypedId (.untyped ⟨SeLe4n.PAddr.ofNat 4096, 4096, false⟩))
      cnodeId (.cnode sharedCNode))
    cnodeId (.cnode (cnode secretCap))

/-- One of the two states: slot 2's capability is derived from slot 1's. -/
noncomputable def state (secretCap : Bool) : SystemState :=
  (objectsOnly secretCap).cdtAddChild ⟨cnodeId, ⟨1⟩⟩ ⟨cnodeId, ⟨2⟩⟩ .copy

theorem observable_iff (o : SeLe4n.ObjId) :
    objectObservable labels publicObserver o = decide (o.toNat < 6) := by
  show securityFlowsTo ((LabelMap.threshold 6 .publicLabel .kernelTrusted).apply o.toNat) _ = _
  rw [LabelMap.apply_threshold]
  by_cases h : o.toNat < 6
  · rw [ite_eq_left (by simpa using h), decide_eq_true h]; rfl
  · rw [ite_eq_right (by simpa using h), decide_eq_false h]; rfl

theorem stored_objects (st : SystemState) (id k : SeLe4n.ObjId) (o : KernelObject) :
    (stored st id o).objects[k]? = if k = id then some o else st.objects[k]? := by
  have h : storeObject id o st = .ok ((), stored st id o) := rfl
  split
  · rename_i e; subst e
    exact storeObject_objects_eq _ _ _ _ (ObjectStore.invExt_holds _) h
  · rename_i e
    exact storeObject_objects_ne _ _ _ _ _ e (ObjectStore.invExt_holds _) h

theorem objectsOnly_objects (b : Bool) (k : SeLe4n.ObjId) :
    (objectsOnly b).objects[k]? =
      if k = cnodeId then some (.cnode (cnode b))
      else if k = untypedId then
        some (.untyped ⟨SeLe4n.PAddr.ofNat 4096, 4096, false⟩)
      else none := by
  unfold objectsOnly
  rw [stored_objects, stored_objects, stored_objects, SystemState.default_objects_getElem?]
  split <;> rfl

theorem cnode_false : cnode false = sharedCNode := by simp [cnode]

theorem cnode_true : cnode true = sharedCNode.insert ⟨3⟩ (capTo secretId) := by simp [cnode]

theorem empty_radixWidth : (CNode.mk' 3).radixWidth = 3 := CNode.ofSlots_radixWidth 3 []

theorem empty_lookup (q : SeLe4n.Slot) : (CNode.mk' 3).lookup q = none := by
  show (CNode.ofSlots 3 []).slots.get? q = none
  rw [CNode.slots_ofSlots]; simp

theorem shared_radixWidth : sharedCNode.radixWidth = 3 := by
  simp only [sharedCNode, CNode.insert_radixWidth, empty_radixWidth]

theorem cnode_radixWidth (b : Bool) : (cnode b).radixWidth = 3 := by
  cases b
  · rw [cnode_false, shared_radixWidth]
  · rw [cnode_true]; exact (CNode.insert_radixWidth _ _ _).trans shared_radixWidth

theorem lookup_of_ne_three (b : Bool) {q : SeLe4n.Slot} (h : q ≠ ⟨3⟩) :
    (cnode b).lookup q = sharedCNode.lookup q := by
  cases b
  · rw [cnode_false]
  · rw [cnode_true]
    exact CNode.lookup_insert_ne sharedCNode _ _ _ (Ne.symm h) (CNode.slotsUnique_holds _)

theorem lookup_insert (cn : CNode) (s q : SeLe4n.Slot) (c : Capability) (hr : cn.radixWidth = 3)
    (hs : s.toNat < 8) :
    (cn.insert s c).lookup q = if s = q then some c else cn.lookup q := by
  split
  · rename_i e; subst e
    exact CNode.lookup_insert_eq _ _ _ (CNode.slotsUnique_holds _)
      (by unfold CNode.slotAddressable CNode.slotCount; rw [hr]; simpa using hs)
  · rename_i e
    exact CNode.lookup_insert_ne _ _ _ _ e (CNode.slotsUnique_holds _)

theorem lookup_shared (q : SeLe4n.Slot) :
    sharedCNode.lookup q = if (⟨2⟩ : SeLe4n.Slot) = q then some (capTo untypedId)
      else if (⟨1⟩ : SeLe4n.Slot) = q then some (capTo untypedId)
      else if (⟨0⟩ : SeLe4n.Slot) = q then some (capTo cnodeId) else none := by
  unfold sharedCNode
  rw [lookup_insert _ _ _ _ (by simp only [CNode.insert_radixWidth, empty_radixWidth]) (by decide),
    lookup_insert _ _ _ _ (by simp only [CNode.insert_radixWidth, empty_radixWidth]) (by decide),
    lookup_insert _ _ _ _ empty_radixWidth (by decide), empty_lookup]

theorem lookup_shared_target {q : SeLe4n.Slot} {cap : Capability}
    (h : sharedCNode.lookup q = some cap) :
    cap.target = .object cnodeId ∨ cap.target = .object untypedId := by
  rw [lookup_shared] at h
  split at h
  · cases h; exact .inr rfl
  split at h
  · cases h; exact .inr rfl
  split at h
  · cases h; exact .inl rfl
  · cases h

theorem lookup_secret_slot : (cnode true).lookup ⟨3⟩ = some (capTo secretId) := by
  rw [cnode_true]
  exact (lookup_insert sharedCNode ⟨3⟩ ⟨3⟩ (capTo secretId) shared_radixWidth (by decide)).trans
    (ite_eq_left rfl)

theorem lookup_free_slot : (cnode false).lookup ⟨3⟩ = none := by
  rw [cnode_false, lookup_shared]; rfl

theorem cnode_linksClear (b : Bool) : (cnode b).linksClear = true := by
  have h : (CNode.mk' 3).linksClear = true := WordArray.allZero_zeros _ (by
    have := cnodeRadixFor_fits 3; unfold slotLinkWords; omega)
  cases b <;> simpa [cnode, sharedCNode, CNode.linksClear, CNode.insert_links] using h

theorem objectsOnly_links (b : Bool) :
    LinksAgree (objectsOnly b).slotLinkAt (objectsOnly b).cdt ∧ (objectsOnly b).nullFree := by
  refine ⟨LinksAgree.of_empty CapDerivationTree.empty_edges
    CapDerivationTree.empty_rootChains fun r f => ?_, fun r ⟨o, ho, _⟩ => ?_⟩
  · rw [SystemState.slotLinkAt_def, objectsOnly_objects]
    by_cases h : r.cnode = cnodeId
    · simp only [h, ite_true]; exact CNode.linkAt_of_linksClear (cnode_linksClear b) r.slot f
    · by_cases h' : r.cnode = untypedId
      · rw [ite_eq_right h, ite_eq_left h']; rfl
      · rw [ite_eq_right h, ite_eq_right h']
  · rw [objectsOnly_objects] at ho
    split at ho
    · rename_i e; rw [e]; decide
    split at ho
    · rename_i e; rw [e]; decide
    · cases ho

theorem state_agreesObjects (b : Bool) (r : SlotRef) :
    SystemState.lookupSlotCap (state b) r = SystemState.lookupSlotCap (objectsOnly b) r :=
  (SystemState.cdtAddChild_agreeObjects (ObjectStore.invExt_holds _) _ _ _).1.lookupSlotCap r

theorem state_lookup (b : Bool) (q : SeLe4n.Slot) :
    SystemState.lookupSlotCap (state b) ⟨cnodeId, q⟩ = (cnode b).lookup q := by
  rw [state_agreesObjects]
  unfold SystemState.lookupSlotCap SystemState.lookupCNode
  rw [objectsOnly_objects]; rfl

/-- Both states hold a derivation from slot 1's untyped capability. -/
theorem state_hasChild (b : Bool) :
    hasCdtChildren (state b) ⟨cnodeId, ⟨1⟩⟩ = true := by
  have hS : ∀ q : SeLe4n.Slot, q.toNat < 8 → (objectsOnly b).slotInObject ⟨cnodeId, q⟩ :=
    fun q hq => ⟨.cnode (cnode b), by rw [objectsOnly_objects]; rfl, by
      show q.toNat < 2 ^ (cnode b).radixWidth
      rw [cnode_radixWidth]; exact hq⟩
  have hE : ∀ r, ¬ (objectsOnly b).cdt.mentions r := CapDerivationTree.empty_not_mentions
  have h := (SystemState.cdtAddChild_agree (ObjectStore.invExt_holds _) (objectsOnly_links b)
    (fun r hr => absurd hr (hE r)) .copy (hS ⟨1⟩ (by decide)) (hS ⟨2⟩ (by decide)) (hE _)
    (by decide)).1
  unfold state
  rw [hasCdtChildren_eq_tree h, SystemState.cdtAddChild_cdt, CapDerivationTree.childrenOf_addEdge,
    ite_eq_left rfl]
  rfl

/-- The two states look the same to the public observer on every core. -/
theorem states_lowEquivalent :
    lowEquivalent_smp labels publicObserver (state true) (state false) := by
  refine lowEquivalent_smp_trans (cdtAddChild_lowEquivalent _ _ _ _ (ObjectStore.invExt_holds _))
    (lowEquivalent_smp_trans ?_ (lowEquivalent_smp_symm
      (cdtAddChild_lowEquivalent _ _ _ _ (ObjectStore.invExt_holds _))))
  refine storeObject_lowEquivalent_pair (x := cnodeId) ?_ ?_ (fun _ => ?_)
    (ObjectStore.invExt_holds _) (ObjectStore.invExt_holds _) (lowEquivalent_smp_refl _) rfl rfl
  · rw [stored_objects, ite_eq_left rfl]; rfl
  · rw [stored_objects, ite_eq_left rfl]; rfl
  · refine (projectCNode_eq_iff _ _).mpr ⟨by rw [cnode_radixWidth, cnode_radixWidth], fun q => ?_⟩
    unfold shownCap
    by_cases h : q = ⟨3⟩
    · subst h
      have e₁ := lookup_secret_slot
      have e₂ := lookup_free_slot
      rw [e₁, e₂]
      show (if objectObservable labels publicObserver secretId = true then _ else _) = _
      rw [observable_iff]; rfl
    · rw [lookup_of_ne_three true h, lookup_of_ne_three false h]

end CNodePremises

open CNodePremises in
/-- **The CNode premises hold of two states that differ in what the observer
does not see**: every slot but slot 3 holds nothing hidden in either state, and
slot 1's untyped capability, which has a derivation, has one in both. -/
theorem cnodePremises_satisfiable :
    lowEquivalent_smp labels publicObserver (state true) (state false) ∧
      state true ≠ state false ∧
      objectObservable labels publicObserver cnodeId = true ∧
      (∀ b q, q ≠ ⟨3⟩ → slotShown labels publicObserver (state b) ⟨cnodeId, q⟩) ∧
      SystemState.lookupSlotCap (state true) ⟨cnodeId, ⟨1⟩⟩ = some (capTo untypedId) ∧
      (∀ b, hasCdtChildren (state b) ⟨cnodeId, ⟨1⟩⟩ = true) ∧
      derivesAlike (state true) (state false) ⟨cnodeId, ⟨1⟩⟩ := by
  refine ⟨states_lowEquivalent, fun e => ?_, by rw [observable_iff]; rfl, fun b q hq cap hc => ?_,
    ?_, state_hasChild, fun _ _ _ _ _ => by rw [state_hasChild, state_hasChild]⟩
  · have h := congrArg (SystemState.lookupSlotCap · ⟨cnodeId, ⟨3⟩⟩) e
    simp only [state_lookup, lookup_secret_slot, lookup_free_slot] at h
    cases h
  · rw [state_lookup, lookup_of_ne_three b hq] at hc
    unfold capTargetObservable
    rcases lookup_shared_target hc with e | e <;> rw [e] <;>
      exact (observable_iff _).trans rfl
  · rw [state_lookup, lookup_of_ne_three true (by decide), lookup_shared]; rfl

open CNodePremises in
/-- **The premise cannot be dropped**: two states that look the same to the
public observer differ in whether slot 3 of a CNode it sees is occupied, since
in one the slot holds a capability to something secret.  A caller that may ask
about the slot learns which. -/
theorem hiddenSlot_occupancy_differs :
    lowEquivalent_smp labels publicObserver (state true) (state false) ∧
      objectObservable labels publicObserver cnodeId = true ∧
      ¬ slotShown labels publicObserver (state true) ⟨cnodeId, ⟨3⟩⟩ ∧
      (SystemState.lookupSlotCap (state true) ⟨cnodeId, ⟨3⟩⟩).isSome = true ∧
      SystemState.lookupSlotCap (state false) ⟨cnodeId, ⟨3⟩⟩ = none := by
  have h := (state_lookup true ⟨3⟩).trans lookup_secret_slot
  refine ⟨states_lowEquivalent, by rw [observable_iff]; rfl, fun hS => ?_, by rw [h]; rfl,
    (state_lookup false ⟨3⟩).trans lookup_free_slot⟩
  have hO := hS _ h
  rw [show capTargetObservable labels publicObserver (capTo secretId).target =
    objectObservable labels publicObserver secretId from rfl, observable_iff] at hO
  cases hO

end SeLe4n.Kernel
