-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Capability.Invariant.Preservation.Delete
import SeLe4n.Model.SlotExchange

/-!
# The slot exchange keeps the capability invariants

`SystemState.exchangeSlots` is seL4's `capSwapForDelete`: two filled slots trade
capabilities, and the derivation tree and its links trade the slots.  Each slot
then holds what its partner held, off the mapping record, so every capability
still names a live object of its kind with the same geometry, and the renamed
tree covers the slots it names.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Model.CapDerivationTree

/-- **What filling one slot in place does**: the slot reads the capability, every
other slot reads as before, and no link, slot, object kind, CNode radix or tree
moves. -/
structure SlotRefilled (st st' : SystemState) (a : SlotRef) (cap : Capability) : Prop where
  /-- The object store keeps its invariant. -/
  invExt : st'.objects.invExt
  /-- The filled slot reads `cap` and every other slot reads as before. -/
  slotCapAt : ∀ r, st'.slotCapAt r = if r = a then some cap else st.slotCapAt r
  /-- No slot link moves. -/
  slotLinkAt : st'.slotLinkAt = st.slotLinkAt
  /-- Every object keeps its slots. -/
  slotInObject : ∀ r, st'.slotInObject r ↔ st.slotInObject r
  /-- No untyped record moves. -/
  getUntyped? : st'.getUntyped? = st.getUntyped?
  /-- No object leaves the store. -/
  objectPresent : ∀ o, st.objectPresent o → st'.objectPresent o
  /-- The tree does not move. -/
  cdt : st'.cdt = st.cdt
  /-- Every CNode was a CNode of its radix. -/
  radix : ∀ (id : SeLe4n.ObjId) (cn' : CNode), st'.getCNode? id = some cn' →
    ∃ cn, st.getCNode? id = some cn ∧ cn'.radixWidth = cn.radixWidth
  /-- No reply object moves. -/
  getReply? : ∀ rid : SeLe4n.ReplyId, st'.getReply? rid = st.getReply? rid

/-- **The store of an object with one of its slots filled** refills that slot. -/
theorem SlotRefilled.of_store {st st' : SystemState} {a : SlotRef} {o : KernelObject}
    {cap : Capability} (hInv : st.objects.invExt) (hPre : st.objects[a.cnode]? = some o)
    (hH : o.holdsSlots = true) (hs : o.hasSlot a.slot)
    (hStore : storeObject a.cnode (o.insertSlotCap a.slot cap) st = .ok ((), st')) :
    SlotRefilled st st' a cap where
  invExt := storeObject_preserves_objects_invExt st st' _ _ hInv hStore
  slotCapAt r := by
    rw [SystemState.slotCapAt_storeObject hInv hStore, KernelObject.slotCap_insertSlotCap hs]
    by_cases hc : r.cnode = a.cnode
    · rw [ite_eq_left hc]
      by_cases hr : r.slot = a.slot
      · rw [ite_eq_left hr, ite_eq_left (by cases r; cases a; simp_all)]
      · rw [ite_eq_right hr, ite_eq_right (fun e => hr (by rw [e])),
          SystemState.slotCapAt_of_object (hc ▸ hPre)]
    · rw [ite_eq_right hc, ite_eq_right (fun e => hc (by rw [e]))]
  slotLinkAt := SystemState.slotLinkAt_storeObject_of_links hInv hPre
    (KernelObject.linkWords_insertSlotCap ..) hStore
  slotInObject := SystemState.slotInObject_storeObject_of_hasSlot hInv hPre
    (fun _ => KernelObject.hasSlot_insertSlotCap ..) hStore
  getUntyped? := SystemState.getUntyped?_storeObject hInv hStore (by rw [hPre]; cases o <;> rfl)
  objectPresent := SystemState.objectPresent_storeObject hInv hStore
  cdt := storeObject_cdt_eq st st' _ _ hStore
  radix id cn' h := by
    have h' := (SystemState.getCNode?_eq_some_iff st' id cn').mp h
    by_cases hc : id = a.cnode
    · subst hc
      rw [storeObject_objects_eq st st' _ _ hInv hStore] at h'
      obtain ⟨cn, rfl, hR⟩ := KernelObject.insertSlotCap_cnode (Option.some.inj h')
      exact ⟨cn, (SystemState.getCNode?_eq_some_iff st _ cn).mpr hPre, hR⟩
    · rw [storeObject_objects_ne st st' _ id _ hc hInv hStore] at h'
      exact ⟨cn', (SystemState.getCNode?_eq_some_iff st id cn').mpr h', rfl⟩
  getReply? rid := by
    simp only [SystemState.getReply?]
    by_cases hc : rid.toObjId = a.cnode
    · rw [hc, storeObject_objects_eq st st' _ _ hInv hStore, hPre]
      cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.insertSlotCap]
    · rw [storeObject_objects_ne st st' _ _ _ hc hInv hStore]

/-- **Two refills, each slot with its partner's capability off the mapping record,
leave every slot the shape of its partner.** -/
theorem SlotRefilled.exchange_shape {st st1 st2 : SystemState} {a b : SlotRef}
    {ca cb : Capability} (F1 : SlotRefilled st st1 a cb.withoutMapping)
    (F2 : SlotRefilled st1 st2 b ca.withoutMapping) (ha : st.slotCapAt a = some ca)
    (hb : st.slotCapAt b = some cb) (r : SlotRef) :
    SystemState.sameShape (st.slotCapAt (swapSlot a b r)) (st2.slotCapAt r) := by
  rw [F2.slotCapAt]
  split
  · next h => subst h; rw [swapSlot_right, ha]; exact .of_target rfl rfl
  · next hrb =>
    rw [F1.slotCapAt]
    split
    · next h => subst h; rw [swapSlot_left, hb]; exact .of_target rfl rfl
    · next hra => rw [swapSlot_of_ne hra hrb]; rfl

/-- **What an exchange leaves in each slot**: what its partner held, off the
mapping record, so of the same shape; every other slot keeps its capability. -/
theorem exchangeSlots_slotCapAt_shape {st : SystemState} (hObj : st.objects.invExt)
    {a b : SlotRef} (ha : st.slotCapAt a ≠ none) (hb : st.slotCapAt b ≠ none) (r : SlotRef) :
    SystemState.sameShape (st.slotCapAt (swapSlot a b r)) ((st.exchangeSlots a b).slotCapAt r) := by
  obtain ⟨ca, ha⟩ := Option.ne_none_iff_exists'.mp ha
  obtain ⟨cb, hb⟩ := Option.ne_none_iff_exists'.mp hb
  obtain ⟨oa, st1, ob, st2, hOa, hHa, hSa, h1, hOb, hHb, hSb, h2, hE⟩ :=
    SystemState.exchangeSlots_decompose hObj ha hb
  have F1 := SlotRefilled.of_store hObj hOa hHa hSa h1
  have F2 := SlotRefilled.of_store F1.invExt hOb hHb hSb h2
  have e : (st2.cdtExchange a b).slotCapAt r = st2.slotCapAt r :=
    (SystemState.cdtExchange_agreeObjects F2.invExt a b).1.slotCapAt r
  rw [hE, e]
  exact F1.exchange_shape F2 ha hb r

/-- Slots of the same shape name the same object. -/
theorem namesAt_of_sameShape {cap cap' : SlotRef → Option Capability} {r r' : SlotRef}
    {x : SeLe4n.ObjId} (h : SystemState.sameShape (cap r) (cap' r')) :
    SystemState.namesAt cap' r' x ↔ SystemState.namesAt cap r x := by
  have key : ∀ {o o' : Option Capability}, SystemState.sameShape o o' →
      (∃ c, o' = some c ∧ c.namedObject = some x) → ∃ c, o = some c ∧ c.namedObject = some x := by
    rintro o o' hS ⟨c', hc, hn⟩
    obtain ⟨c, hc', hT, -⟩ := hS.some hc
    exact ⟨c, hc', by rw [← hn]; unfold Capability.namedObject; rw [hT]⟩
  exact ⟨key h, key h.symm⟩

/-- **An exchange of two slots keeps the capability invariants.** -/
theorem exchangeSlots_preserves_capabilityInvariantBundle {st : SystemState}
    (hInv : capabilityInvariantBundle st) (a b : SlotRef) :
    capabilityInvariantBundle (st.exchangeSlots a b) := by
  cases ha : st.slotCapAt a with
  | none => unfold SystemState.exchangeSlots; rw [ha]; exact hInv
  | some ca =>
  cases hb : st.slotCapAt b with
  | none => unfold SystemState.exchangeSlots; rw [ha, hb]; exact hInv
  | some cb =>
  have hObj : st.objects.invExt := hInv.2.2.2.2.1
  obtain ⟨oa, st1, ob, st2, hOa, hHa, hSa, h1, hOb, hHb, hSb, h2, hE⟩ :=
    SystemState.exchangeSlots_decompose hObj ha hb
  have F1 := SlotRefilled.of_store hObj hOa hHa hSa h1
  have F2 := SlotRefilled.of_store F1.invExt hOb hHb hSb h2
  -- Each slot reads as its partner did, off the mapping record.
  have hRead : ∀ r c, st2.slotCapAt r = some c → ∃ c0, st.slotCapAt (swapSlot a b r) = some c0 ∧
      (c = c0 ∨ c = c0.withoutMapping) := by
    intro r c hc
    rw [F2.slotCapAt] at hc
    split at hc
    · next h => subst h; cases hc; exact ⟨ca, by rw [swapSlot_right]; exact ha, .inr rfl⟩
    · next hrb =>
      rw [F1.slotCapAt] at hc
      split at hc
      · next h => subst h; cases hc; exact ⟨cb, by rw [swapSlot_left]; exact hb, .inr rfl⟩
      · next hra => exact ⟨c, by rw [swapSlot_of_ne hra hrb]; exact hc, .inl rfl⟩
  have hShape := F1.exchange_shape F2 ha hb
  have hCdt : st2.cdt = st.cdt := F2.cdt.trans F1.cdt
  have hIn : ∀ r, st2.slotInObject r ↔ st.slotInObject r := fun r =>
    (F2.slotInObject r).trans (F1.slotInObject r)
  have hSome : ∀ {s : SystemState} {r : SlotRef}, s.slotCapAt r ≠ none →
      ∃ o, s.objects[r.cnode]? = some o ∧ o.slotCap r.slot ≠ none := by
    intro s r h
    obtain ⟨o, hO, -⟩ := SystemState.slotInObject_of_slotCapAt h
    exact ⟨o, hO, by rw [← SystemState.slotCapAt_of_object hO]; exact h⟩
  -- Every capability after the exchange is one from before it, off its record.
  have hFrom : ∀ (oid : SeLe4n.ObjId) (o : KernelObject) (slot : SeLe4n.Slot) (cap : Capability),
      st2.objects[oid]? = some o → o.slotCap slot = some cap →
      ∃ (oid0 : SeLe4n.ObjId) (o0 : KernelObject) (slot0 : SeLe4n.Slot) (c0 : Capability),
        st.objects[oid0]? = some o0 ∧ o0.slotCap slot0 = some c0 ∧
          (cap = c0 ∨ cap = c0.withoutMapping) := by
    intro oid o slot cap hO hC
    obtain ⟨c0, h0, hc⟩ := hRead ⟨oid, slot⟩ cap
      ((SystemState.slotCapAt_of_object (r := ⟨oid, slot⟩) hO).trans hC)
    obtain ⟨o0, hO0, -⟩ := hSome (by rw [h0]; exact Option.some_ne_none c0)
    exact ⟨_, o0, _, c0, hO0, by rw [← SystemState.slotCapAt_of_object hO0]; exact h0, hc⟩
  have hLinks2 : cdtLinksAgree st2 := cdtLinksAgree_of_eq hInv.linksAgree hCdt
    (F2.slotLinkAt.trans F1.slotLinkAt) hIn
  have hMent : ∀ r, st2.cdt.mentions r → st2.slotInObject r := fun r hM =>
    (hIn r).mpr (hInv.cdtCompleteness.slotInObject (hCdt ▸ hM))
  have hA := SystemState.cdtExchange_agreeObjects F2.invExt a b
  rw [hE]
  refine capabilityInvariantBundle_of_agree
    (st := { st2 with cdt := st2.cdt.exchangeNodes a b }) ⟨cspaceLookupSound_holds _, ?_, ?_, ?_, F2.invExt, ?_⟩
    hA.1 (SystemState.cdtExchange_cdt st2 a b) hA.2
    (SystemState.cdtExchange_agree F2.invExt hLinks2 hMent
      ((hIn a).mpr (SystemState.slotInObject_of_slotCapAt (by rw [ha]; simp)))
      ((hIn b).mpr (SystemState.slotInObject_of_slotCapAt (by rw [hb]; simp)))) ?_
  · intro ref hM
    have hM' : st.cdt.mentions (swapSlot a b ref) :=
      hCdt ▸ (CapDerivationTree.exchangeNodes_mentions st2.cdt a b ref).mp hM
    exact hSome (s := st2) ((hShape ref).isSome.mpr (hInv.cdtCompleteness.slotCapAt _ hM'))
  · exact CapDerivationTree.exchangeNodes_edgeWellFounded _ a b (hCdt ▸ hInv.2.2.1)
  · intro oid o slot cap hO hC
    obtain ⟨oid0, o0, slot0, c0, hO0, hC0, hc⟩ := hFrom oid o slot cap hO hC
    have hG : cnodeCapGeometryAt st cap := by
      have h0 := hInv.2.2.2.1 oid0 o0 slot0 c0 hO0 hC0
      rcases hc with rfl | rfl <;> exact h0
    exact cnodeCapGeometryAt_mono (st := st1) F2.radix cap (cnodeCapGeometryAt_mono F1.radix cap hG)
  · intro oid o slot cap hO hC
    obtain ⟨oid0, o0, slot0, c0, hO0, hC0, hc⟩ := hFrom oid o slot cap hO hC
    have hK : capTargetKindBackedAt st cap.target := by
      have h0 := hInv.2.2.2.2.2.1 oid0 o0 slot0 c0 hO0 hC0
      rcases hc with rfl | rfl <;> exact h0
    exact capTargetKindBackedAt_congr (st := st)
      (fun rid => (F2.getReply? rid).trans (F1.getReply? rid)) _ hK
  · have hT := SystemState.TreeShapeOver.exchange (a := a) (b := b) hInv.treeShape
      (cdt' := st2.cdt.exchangeNodes a b) (by rw [hCdt]) hShape
      (fun o hp => F2.objectPresent o (F1.objectPresent o hp))
    rw [← F1.getUntyped?, ← F2.getUntyped?] at hT
    exact hT

end SeLe4n.Kernel
