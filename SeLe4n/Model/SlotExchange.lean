-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.Object.DerivationExchange
import SeLe4n.Model.SlotTreeShape

/-!
# Exchanging the capabilities of two slots

seL4's `cteSwap` exchanges two occupied slots, each capability keeping its place
in the mapping database.  Its use is the zombie deletion's: a capability buried
in a chain of nested CNodes is exchanged with the capability above it, so a
delete that has gone down as far as one call goes leaves the chain one CNode
shorter (`capSwapForDelete`).

`SystemState.exchangeSlots` is that operation: both capabilities written, then
the derivation tree's exchange (`CapDerivationTree.exchangeNodes`) with the link
words that spell it.  This file proves that the words agree with the exchanged
tree (`cdtExchange_agree`) and that the exchange keeps the tree's shape
(`CapTreeShape.exchange`).
-/

namespace SeLe4n.Model

open CapDerivationTree (swapSlot)

/-- The object word of the link `(c, w)` with slots `(ac, as)` and `(bc, bs)`
exchanged. -/
@[noinline] def swapNodeWord (ac : UInt32) (as : UInt64) (bc : UInt32) (bs : UInt64) (c : UInt32) (w : UInt64) : UInt32 :=
  if c = ac ∧ w = as then bc else if c = bc ∧ w = bs then ac else c

/-- The slot word of the link `(c, w)` with slots `(ac, as)` and `(bc, bs)`
exchanged. -/
@[noinline] def swapSlotWord (ac : UInt32) (as : UInt64) (bc : UInt32) (bs : UInt64) (c : UInt32) (w : UInt64) : UInt64 :=
  if c = ac ∧ w = as then bs else if c = bc ∧ w = bs then as else w

/-- The exchanged words are the exchanged link. -/
theorem decodeLink_swapWords {a b : SlotRef} (ha : a.cnode.word ≠ 0) (hb : b.cnode.word ≠ 0)
    (c : UInt32) (w : UInt64) :
    decodeLink (swapNodeWord a.cnode.word a.slot.word b.cnode.word b.slot.word c w)
      (swapSlotWord a.cnode.word a.slot.word b.cnode.word b.slot.word c w) =
      (decodeLink c w).map (swapSlot a b) := by
  have key : ∀ (r : SlotRef), (c = r.cnode.word ∧ w = r.slot.word) ↔
      (⟨⟨c⟩, ⟨w⟩⟩ : SlotRef) = r := by
    intro r
    obtain ⟨⟨rc⟩, ⟨rs⟩⟩ := r
    simp
  unfold swapNodeWord swapSlotWord
  by_cases h1 : c = a.cnode.word ∧ w = a.slot.word
  · rw [ite_eq_left h1, ite_eq_left h1, decodeLink_ref b hb, h1.1, h1.2, decodeLink_ref a ha]
    simp
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : c = b.cnode.word ∧ w = b.slot.word
    · rw [ite_eq_left h2, ite_eq_left h2, decodeLink_ref a ha, h2.1, h2.2, decodeLink_ref b hb]
      simp
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases hc : c = 0
      · rw [SystemState.decodeLink_of_eq_zero _ hc]; rfl
      · rw [SystemState.decodeLink_of_ne_zero _ hc, Option.map_some,
          CapDerivationTree.swapSlot_of_ne (mt (key a).mpr h1) (mt (key b).mpr h2)]

namespace SystemState

/-- **The link writes of exchanging slots `a = (ac, as)` and `b = (bc, bs)`**,
in words: the state form of `LinkView.exchangeLinks`.  All sixteen words of the
two slots are read first; then the links that lead to each lead to the other, and
the two slots take each other's links, a link between the two reversed. -/
def linkExchangeNodes (st : SystemState) (ac : SeLe4n.ObjId) (as : SeLe4n.Slot)
    (bc : SeLe4n.ObjId) (bs : SeLe4n.Slot) : SystemState :=
  let alc := st.slotLinkNodeWord ac as .lastChild
  let als := st.slotLinkSlotWord ac as .lastChild
  let afc := st.slotLinkNodeWord ac as .firstChild
  let afs := st.slotLinkSlotWord ac as .firstChild
  let anc := st.slotLinkNodeWord ac as .next
  let ans := st.slotLinkSlotWord ac as .next
  let apc := st.slotLinkNodeWord ac as .prev
  let aps := st.slotLinkSlotWord ac as .prev
  let blc := st.slotLinkNodeWord bc bs .lastChild
  let bls := st.slotLinkSlotWord bc bs .lastChild
  let bfc := st.slotLinkNodeWord bc bs .firstChild
  let bfs := st.slotLinkSlotWord bc bs .firstChild
  let bnc := st.slotLinkNodeWord bc bs .next
  let bns := st.slotLinkSlotWord bc bs .next
  let bpc := st.slotLinkNodeWord bc bs .prev
  let bps := st.slotLinkSlotWord bc bs .prev
  let af := st.linkIsFirst ac.word as.word apc aps
  let al := st.linkIsLast ac.word as.word anc ans
  let bf := st.linkIsFirst bc.word bs.word bpc bps
  let bl := st.linkIsLast bc.word bs.word bnc bns
  let st1 := st.linkRenameLinksTo alc als afc afs anc ans apc aps af al bc.word bs.word
  let st2 := st1.linkRenameLinksTo blc bls bfc bfs bnc bns bpc bps bf bl ac.word as.word
  let st3 := st2.linkSetAll ac as
    (swapNodeWord ac.word as.word bc.word bs.word blc bls)
    (swapSlotWord ac.word as.word bc.word bs.word blc bls)
    (swapNodeWord ac.word as.word bc.word bs.word bfc bfs)
    (swapSlotWord ac.word as.word bc.word bs.word bfc bfs)
    (swapNodeWord ac.word as.word bc.word bs.word bnc bns)
    (swapSlotWord ac.word as.word bc.word bs.word bnc bns)
    (swapNodeWord ac.word as.word bc.word bs.word bpc bps)
    (swapSlotWord ac.word as.word bc.word bs.word bpc bps)
  st3.linkSetAll bc bs
    (swapNodeWord ac.word as.word bc.word bs.word alc als)
    (swapSlotWord ac.word as.word bc.word bs.word alc als)
    (swapNodeWord ac.word as.word bc.word bs.word afc afs)
    (swapSlotWord ac.word as.word bc.word bs.word afc afs)
    (swapNodeWord ac.word as.word bc.word bs.word anc ans)
    (swapSlotWord ac.word as.word bc.word bs.word anc ans)
    (swapNodeWord ac.word as.word bc.word bs.word apc aps)
    (swapSlotWord ac.word as.word bc.word bs.word apc aps)

theorem linkExchangeNodes_spec {st : SystemState} (hInv : st.objects.invExt) (hZ : st.nullFree)
    {a b : SlotRef} (ha : st.slotInObject a) (hb : st.slotInObject b)
    (hAll : ∀ r f x, st.slotLinkAt r f = some x → st.slotInObject x) :
    LinksWritten st (st.linkExchangeNodes a.cnode a.slot b.cnode b.slot)
      (st.slotLinkAt.exchangeLinks a b) := by
  have wa := slotInObject.word_ne_zero hZ ha
  have wb := slotInObject.word_ne_zero hZ hb
  have eA := fun f => (slotLinkAt_eq_decode st a f).symm
  have eB := fun f => (slotLinkAt_eq_decode st b f).symm
  unfold linkExchangeNodes LinkView.exchangeLinks
  simp only
  rw [linkIsFirst_eq wa (eA .prev), linkIsLast_eq wa (eA .next), linkIsFirst_eq wb (eB .prev),
    linkIsLast_eq wb (eB .next)]
  have h1 := (LinksWritten.refl hInv).renameLinksTo (P := st.slotLinkAt a) (st.slotLinkAt.isFirst a)
    (st.slotLinkAt.isLast a) (eA .lastChild) (eA .firstChild) (eA .next) (eA .prev)
    (decodeLink_ref b wb) (hAll a)
  have h2 := h1.renameLinksTo (P := st.slotLinkAt b) (st.slotLinkAt.isFirst b)
    (st.slotLinkAt.isLast b) (eB .lastChild) (eB .firstChild) (eB .next) (eB .prev)
    (decodeLink_ref a wa) (hAll b)
  have sw := decodeLink_swapWords wa wb
  have vA : ∀ f, st.slotLinkAt.swapView a b a f = (st.slotLinkAt b f).map (swapSlot a b) := fun f => by
    unfold LinkView.swapView; rw [CapDerivationTree.swapSlot_left]
  have vB : ∀ f, st.slotLinkAt.swapView a b b f = (st.slotLinkAt a f).map (swapSlot a b) := fun f => by
    unfold LinkView.swapView; rw [CapDerivationTree.swapSlot_right]
  have h3 := h2.setAll ha (P := st.slotLinkAt.swapView a b a)
    (by rw [sw, eB, vA]) (by rw [sw, eB, vA]) (by rw [sw, eB, vA]) (by rw [sw, eB, vA])
  exact h3.setAll hb (P := st.slotLinkAt.swapView a b b)
    (by rw [sw, eA, vB]) (by rw [sw, eA, vB]) (by rw [sw, eA, vB]) (by rw [sw, eA, vB])

theorem linkExchangeNodes_reach {st₀ st : SystemState} (h : linkReach st₀ st) (ac : SeLe4n.ObjId)
    (as : SeLe4n.Slot) (bc : SeLe4n.ObjId) (bs : SeLe4n.Slot) :
    linkReach st₀ (st.linkExchangeNodes ac as bc bs) :=
  (((h.renameLinksTo _ _ _ _ _ _ _ _ _ _ _ _).renameLinksTo _ _ _ _ _ _ _ _ _ _ _ _).setAll
    _ _ _ _ _ _ _ _ _ _).setAll _ _ _ _ _ _ _ _ _ _

/-- **Exchange the places of slots `a` and `b` in the derivation tree**, with the
links that spell it. -/
@[inline] def cdtExchange (st : SystemState) (a b : SlotRef) : SystemState :=
  (st.modifyCdt (·.exchangeNodes a b)).linkExchangeNodes a.cnode a.slot b.cnode b.slot

theorem cdtExchange_reach (st : SystemState) (a b : SlotRef) :
    linkReach { st with cdt := st.cdt.exchangeNodes a b } (st.cdtExchange a b) :=
  linkExchangeNodes_reach (linkReach.refl _) _ _ _ _

@[simp] theorem cdtExchange_cdt (st : SystemState) (a b : SlotRef) :
    (st.cdtExchange a b).cdt = st.cdt.exchangeNodes a b := (cdtExchange_reach st a b).cdt

theorem cdtExchange_agreeObjects {st : SystemState} (hInv : st.objects.invExt) (a b : SlotRef) :
    objectsAgreeOffDerivationLinks (st.cdtExchange a b) st ∧ (st.cdtExchange a b).objects.invExt :=
  ⟨(cdtExchange_reach st a b).agree hInv, (cdtExchange_reach st a b).invExt hInv⟩

/-- **Exchanging two slots of live objects keeps the links agreeing with the
tree.** -/
theorem cdtExchange_agree {st : SystemState} (hInv : st.objects.invExt)
    (hL : LinksAgree st.slotLinkAt st.cdt ∧ st.nullFree)
    (hM : ∀ r, st.cdt.mentions r → st.slotInObject r) {a b : SlotRef} (ha : st.slotInObject a)
    (hb : st.slotInObject b) :
    LinksAgree (st.cdtExchange a b).slotLinkAt (st.cdtExchange a b).cdt ∧
      (st.cdtExchange a b).nullFree := by
  obtain ⟨hL, hZ⟩ := hL
  refine ⟨?_, nullFree_of_slotInObject_iff hZ
    ((cdtExchange_reach st a b).agree hInv).slotInObject_iff⟩
  rw [cdtExchange_cdt]
  have hV := linkExchangeNodes_spec (st := { st with cdt := st.cdt.exchangeNodes a b }) hInv hZ
    ha hb (fun _ _ x hx => hM x (hL.target_mentions hx))
  unfold cdtExchange; simp only [modifyCdt_eq]
  rw [hV.links]
  exact hL.exchangeNodes_links a b

/-! ## The tree's shape across an exchange

The exchanged tree read through the exchanged slots is the old tree, so every
clause of the shape holds of it by reading the old one at the partners. -/

/-- **The two capabilities a reading of the shape sees alike**: one target and
one free index. -/
def sameShape (o o' : Option Capability) : Prop :=
  o'.map (fun c => (c.target, c.freeIndex)) = o.map (fun c => (c.target, c.freeIndex))

theorem sameShape.some {o o' : Option Capability} (h : sameShape o o') {c' : Capability}
    (hc : o' = Option.some c') :
    ∃ c, o = Option.some c ∧ c'.target = c.target ∧ c'.freeIndex = c.freeIndex := by
  subst hc
  unfold sameShape at h
  cases o with
  | none => simp at h
  | some c => simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨c, rfl, h⟩

theorem sameShape.symm {o o' : Option Capability} (h : sameShape o o') : sameShape o' o :=
  Eq.symm h

theorem sameShape.isSome {o o' : Option Capability} (h : sameShape o o') :
    o' ≠ none ↔ o ≠ none := by
  unfold sameShape at h
  cases o <;> cases o' <;> simp_all

theorem sameShape.of_target {c c' : Capability} (hT : c'.target = c.target)
    (hF : c'.freeIndex = c.freeIndex) : sameShape (Option.some c) (Option.some c') := by
  unfold sameShape; simp [hT, hF]

/-- **An exchange keeps the shape** when each slot reads as its partner did. -/
theorem TreeShapeOver.exchange {cdt : CapDerivationTree} {cap cap' : SlotRef → Option Capability}
    {present present' : SeLe4n.ObjId → Prop} {ut : SeLe4n.ObjId → Option UntypedObject}
    (h : TreeShapeOver cdt cap present ut (fun _ => False)) {a b : SlotRef}
    {cdt' : CapDerivationTree} (hCdt : cdt' = cdt.exchangeNodes a b)
    (hS : ∀ r, sameShape (cap (swapSlot a b r)) (cap' r))
    (hP : ∀ o, present o → present' o) : TreeShapeOver cdt' cap' present' ut (fun _ => False) := by
  subst hCdt
  have hNB : ∀ {x y : Option Capability}, sameShape x y → ∀ o,
      (∃ c, x = Option.some c ∧ c.namedObject = Option.some o) →
        ∃ c, y = Option.some c ∧ c.namedObject = Option.some o := by
    rintro x y hxy o ⟨c, hc, hn⟩
    obtain ⟨c', hc', ht, -⟩ := hxy.symm.some hc
    exact ⟨c', hc', by rw [← hn]; exact (Capability.namedObject_of_target ht).symm⟩
  have hN : ∀ r o, namesAt cap' r o ↔ namesAt cap (swapSlot a b r) o := fun r o =>
    ⟨hNB (hS r).symm o, hNB (hS r) o⟩
  have hU : ∀ r u, untypedCapAt cap' ut r u ↔ untypedCapAt cap ut (swapSlot a b r) u := by
    refine fun r u => ⟨?_, ?_⟩
    · rintro ⟨c, hc, ht, hu⟩
      obtain ⟨c', hc', ht', -⟩ := (hS r).some hc
      exact ⟨c', hc', ht'.symm.trans ht, hu⟩
    · rintro ⟨c, hc, ht, hu⟩
      obtain ⟨c', hc', ht', -⟩ := (hS r).symm.some hc
      exact ⟨c', hc', ht'.symm.trans ht, hu⟩
  have hR := @CapDerivationTree.CdtChildReachable.exchangeNodes_iff cdt a b
  have hC : ∀ p c, c ∈ (cdt.exchangeNodes a b).childrenOf p ↔
      swapSlot a b c ∈ cdt.childrenOf (swapSlot a b p) := fun p c => by
    rw [CapDerivationTree.childrenOf_exchangeNodes, CapDerivationTree.mem_map_swapSlot]
  obtain ⟨P, hPo⟩ := h.ordered
  refine ⟨fun r hr => ?_, ⟨_, hPo.exchangeNodes a b⟩,
    fun r o hr => hP o (h.live _ o ((hN r o).mp hr)), fun p c o hc hcO hp hpO r hr => ?_,
    fun u p r hp hr => ?_, fun u p r hp hr hpr => ?_, fun p c u U ho hc ht hu hf r hr hru => ?_,
    fun u x hx p r hp hr => ?_,
    fun u x hx => ⟨hP _ (h.childLive u x hx).1, (h.childLive u x hx).2⟩,
    h.childUnique, h.recorderLive, fun u x hx => (h.recordedNamed u x hx).imp
      (fun ⟨r, hr⟩ => ⟨swapSlot a b r,
        (hN _ x).mpr (by rw [CapDerivationTree.swapSlot_swapSlot]; exact hr)⟩) id, fun r u hr hu => ?_, fun Q hQ o => ?_⟩
  · exact (CapDerivationTree.exchangeNodes_mentions cdt a b r).mpr
      (h.inTree _ ((hS r).isSome.mp hr))
  · exact hR.mpr (h.below _ _ o ((hC p c).mp hc) ((hN c o).mp hcO) ((hS p).isSome.mp hp)
      (fun e => hpO ((hN p o).mpr e)) _ ((hN r o).mp hr))
  · rcases h.chainLinear u _ _ ((hU p u).mp hp) ((hU r u).mp hr) with e | e | e
    · exact .inl (CapDerivationTree.swapSlot_inj e)
    · exact .inr (.inl (hR.mpr e))
    · exact .inr (.inr (hR.mpr e))
  · obtain ⟨c, hc, hcu, hcr⟩ := h.chainFirst u _ _ ((hU p u).mp hp) ((hU r u).mp hr) (hR.mp hpr)
    refine ⟨swapSlot a b c, ?_, ?_, ?_⟩
    · rw [CapDerivationTree.childrenOf_exchangeNodes, List.head?_map, hc]; rfl
    · rw [hU, CapDerivationTree.swapSlot_swapSlot]; exact hcu
    · rcases hcr with e | e
      · exact .inl (CapDerivationTree.swapSlot_eq_iff.mpr e)
      · exact .inr (hR.mpr (by rw [CapDerivationTree.swapSlot_swapSlot]; exact e))
  · obtain ⟨c', hc', ht', hf'⟩ := (hS p).some hc
    exact h.notFullLeaf _ c' u U id hc' (ht'.symm.trans ht) hu (hf' ▸ hf) _ (hR.mp hr)
      ((hU r u).mp hru)
  · exact hR.mpr (h.carvedBelow u x hx _ _ ((hU p u).mp hp) ((hN r x).mp hr))
  · exact (hU r u).mpr (h.untypedNamed _ u ((hN r u).mp hr) hu)
  · rw [hQ.unique (hPo.exchangeNodes a b)]
    exact (h.sameObjectContiguous P hPo o).map _ fun x _ => by
      rw [hN, CapDerivationTree.swapSlot_swapSlot]

end SystemState

namespace KernelObject

/-- Slot `s` of the object holding `cap`; the identity on an object with no
slots. -/
noncomputable def insertSlotCap (o : KernelObject) (s : SeLe4n.Slot) (cap : Capability) :
    KernelObject :=
  match o with
  | .cnode cn => .cnode (cn.insert s cap)
  | .tcb t => .tcb (t.insertSpaceCap s cap)
  | o => o

/-- **Filling a slot of the object** fills that slot and leaves the others. -/
theorem slotCap_insertSlotCap {o : KernelObject} {s : SeLe4n.Slot} (hs : o.hasSlot s)
    (cap : Capability) (s' : SeLe4n.Slot) :
    (o.insertSlotCap s cap).slotCap s' = if s' = s then some cap else o.slotCap s' := by
  cases o with
  | tcb t => exact t.spaceSlotCap_insertSpaceCap hs cap s'
  | cnode cn =>
    show (cn.insert s cap).lookup s' = if s' = s then some cap else cn.lookup s'
    by_cases h : s' = s
    · subst h
      rw [ite_eq_left rfl]
      exact cn.lookup_insert_eq _ _ (CNode.slotsUnique_holds _)
        ((CNode.slotAddressable_iff_lt_cells cn s').mpr (by rw [cn.cells_size]; exact hs))
    · rw [ite_eq_right h]
      exact CNode.lookup_insert_ne _ _ _ _ (Ne.symm h) (CNode.slotsUnique_holds _)
  | _ => exact absurd hs id

@[simp] theorem linkWords_insertSlotCap (o : KernelObject) (s : SeLe4n.Slot) (cap : Capability) :
    (o.insertSlotCap s cap).linkWords = o.linkWords := by
  cases o with
  | cnode cn => show (cn.insert s cap).links = cn.links; unfold CNode.insert; split <;> rfl
  | _ => rfl

@[simp] theorem hasSlot_insertSlotCap (o : KernelObject) (s : SeLe4n.Slot) (cap : Capability)
    (s' : SeLe4n.Slot) : (o.insertSlotCap s cap).hasSlot s' ↔ o.hasSlot s' := by
  cases o with
  | cnode cn =>
    show s'.toNat < 2 ^ (cn.insert s cap).radixWidth ↔ _
    have : (cn.insert s cap).radixWidth = cn.radixWidth := by unfold CNode.insert; split <;> rfl
    rw [this]; exact .rfl
  | _ => exact .rfl

@[simp] theorem holdsSlots_insertSlotCap (o : KernelObject) (s : SeLe4n.Slot) (cap : Capability) :
    (o.insertSlotCap s cap).holdsSlots = o.holdsSlots := by cases o <;> rfl

/-- Filling a slot of a CNode keeps a CNode of the same radix, and makes nothing
a CNode that was not one. -/
theorem insertSlotCap_cnode {o : KernelObject} {s : SeLe4n.Slot} {cap : Capability} {cn' : CNode}
    (h : o.insertSlotCap s cap = .cnode cn') :
    ∃ cn, o = .cnode cn ∧ cn'.radixWidth = cn.radixWidth := by
  cases o with
  | cnode cn =>
    cases h; exact ⟨cn, rfl, by show (cn.insert s cap).radixWidth = _; unfold CNode.insert; split <;> rfl⟩
  | tcb t => cases h
  | _ => exact ⟨cn', h, rfl⟩

end KernelObject

namespace SystemState

/-- Slot `s` of the object at `o` filled where the object lies, from the slot's
seven words (`slotFilled_eq_store`).  Out of line, on words, so a caller builds
no capability. -/
@[noinline] def slotFilledWords (st : SystemState) (o : SeLe4n.ObjId) (s : SeLe4n.Slot)
    (w0 w1 w2 w3 w4 w5 w6 : UInt64)
    (hw : ∃ c : Capability, SlotWordsOf (some c) w0 w1 w2 w3 w4 w5 w6) : SystemState :=
  match st.getCNode? o with
  | some _ => st.storeCNodeWith o (·.insertWords s w0 w1 w2 w3 w4 w5 w6 hw)
  | none => st.storeTcbWith o (·.insertSpaceCapWords s w0 w1 w2 w3 w4 w5 w6
      (hw.elim fun c hc => ⟨some c, hc⟩))

/-- **Slot `r` filled with `cap` where its object lies**, over whatever it
holds. -/
@[inline] def slotFilled (st : SystemState) (r : SlotRef) (cap : Capability) : SystemState :=
  st.slotFilledWords r.cnode r.slot cap.head cap.targetWord cap.badgeWord.word cap.mapVaddr.word
    cap.mapEpoch cap.freeIndexWord cap.cnodeGuard ⟨cap, cap.slotWordsOf⟩

/-- **Filling a slot in place is the store of its object with the slot
filled.** -/
theorem slotFilled_eq_store {st : SystemState} {r : SlotRef} {o : KernelObject}
    (hO : st.objects[r.cnode]? = some o) (hH : o.holdsSlots = true) (cap : Capability) :
    storeObject r.cnode (o.insertSlotCap r.slot cap) st = .ok ((), st.slotFilled r cap) := by
  unfold slotFilled slotFilledWords
  cases o with
  | cnode cn =>
    rw [show st.getCNode? r.cnode = some cn by simp [getCNode?, hO]]
    have hF : (fun c : CNode => c.insertWords r.slot cap.head cap.targetWord cap.badgeWord.word
        cap.mapVaddr.word cap.mapEpoch cap.freeIndexWord cap.cnodeGuard ⟨cap, cap.slotWordsOf⟩) =
        (·.insert r.slot cap) :=
      funext fun c => c.insertWords_eq _ _ _ _ _ _ _ _ _ cap.slotWordsOf
    simp only [hF]
    exact storeObject_cnode_eq_storeCNodeWith hO (·.insert r.slot cap)
  | tcb t =>
    rw [show st.getCNode? r.cnode = none by simp [getCNode?, hO]]
    have hF : (fun c : TCB => c.insertSpaceCapWords r.slot cap.head cap.targetWord
        cap.badgeWord.word cap.mapVaddr.word cap.mapEpoch cap.freeIndexWord cap.cnodeGuard
        ⟨some cap, cap.slotWordsOf⟩) = (·.insertSpaceCap r.slot cap) :=
      funext fun c => c.insertSpaceCapWords_eq _ _
    simp only [hF]
    exact storeObject_tcb_eq_storeTcbWith hO (·.insertSpaceCap r.slot cap)
  | _ => simp [KernelObject.holdsSlots] at hH

/-- **The capabilities of slots `a` and `b` exchanged** (seL4's `cteSwap`): each
goes to the other slot, recording no mapping (a capability to an object that
holds slots records none), and the derivation tree exchanges the two slots'
places.  Nothing happens unless both slots are filled. -/
noncomputable def exchangeSlots (st : SystemState) (a b : SlotRef) : SystemState :=
  match st.slotCapAt a, st.slotCapAt b with
  | some ca, some cb =>
    ((st.slotFilled a cb.withoutMapping).slotFilled b ca.withoutMapping).cdtExchange a b
  | _, _ => st

/-- The exchange once slot `(ac, as)`'s capability is read, given as the words slot
`(bc, bs)` is filled with.  Out of line, on words, so neither capability is built. -/
@[noinline] def slotExchangedWords (st : SystemState) (ac : SeLe4n.ObjId) (as : SeLe4n.Slot)
    (bc : SeLe4n.ObjId) (bs : SeLe4n.Slot) (w0 w1 w2 w3 w4 w5 w6 : UInt64)
    (hw : ∃ c : Capability, SlotWordsOf (some c) w0 w1 w2 w3 w4 w5 w6) : SystemState :=
  match st.slotCapAt ⟨bc, bs⟩ with
  | some cb =>
    ((st.slotFilled ⟨ac, as⟩ cb.withoutMapping).slotFilledWords bc bs w0 w1 w2 w3 w4 w5 w6
      hw).cdtExchange ⟨ac, as⟩ ⟨bc, bs⟩
  | none => st

/-- `exchangeSlots` as compiled: one capability read at a time, handed on as words. -/
@[inline] def exchangeSlotsW (st : SystemState) (a b : SlotRef) : SystemState :=
  match st.slotCapAt a with
  | some c =>
    let ca := c.withoutMapping
    st.slotExchangedWords a.cnode a.slot b.cnode b.slot ca.head ca.targetWord ca.badgeWord.word
      ca.mapVaddr.word ca.mapEpoch ca.freeIndexWord ca.cnodeGuard ⟨ca, ca.slotWordsOf⟩
  | none => st

@[csimp] theorem exchangeSlots_eq_w : @exchangeSlots = @exchangeSlotsW := by
  funext st a b
  unfold exchangeSlots exchangeSlotsW slotExchangedWords
  cases st.slotCapAt a <;> cases st.slotCapAt b <;> rfl

/-- **The exchange, step by step**: two stores of a slot-holding object with one
filled slot refilled, then the tree's exchange. -/
theorem exchangeSlots_decompose {st : SystemState} (hInv : st.objects.invExt) {a b : SlotRef}
    {ca cb : Capability} (ha : st.slotCapAt a = some ca) (hb : st.slotCapAt b = some cb) :
    ∃ oa st1 ob st2, st.objects[a.cnode]? = some oa ∧ oa.holdsSlots = true ∧ oa.hasSlot a.slot ∧
      storeObject a.cnode (oa.insertSlotCap a.slot cb.withoutMapping) st = .ok ((), st1) ∧
      st1.objects[b.cnode]? = some ob ∧ ob.holdsSlots = true ∧ ob.hasSlot b.slot ∧
      storeObject b.cnode (ob.insertSlotCap b.slot ca.withoutMapping) st1 = .ok ((), st2) ∧
      st.exchangeSlots a b = st2.cdtExchange a b := by
  have key : ∀ {r : SlotRef} {c : Capability}, st.slotCapAt r = some c →
      ∃ o, st.objects[r.cnode]? = some o ∧ o.holdsSlots = true ∧ o.hasSlot r.slot := by
    intro r c h
    obtain ⟨o, hO, hs⟩ := slotInObject_of_slotCapAt (st := st) (r := r) (by rw [h]; simp)
    refine ⟨o, hO, ?_, hs⟩
    cases o <;> first | rfl | exact absurd hs id
  obtain ⟨oa, hOa, hHa, hSa⟩ := key ha
  obtain ⟨ob, hOb, hHb, hSb⟩ := key hb
  have hS1 := slotFilled_eq_store hOa hHa cb.withoutMapping
  obtain ⟨ob', hOb', hHb', hSb'⟩ : ∃ ob', (st.slotFilled a cb.withoutMapping).objects[b.cnode]? =
      some ob' ∧ ob'.holdsSlots = true ∧ ob'.hasSlot b.slot := by
    by_cases he : b.cnode = a.cnode
    · refine ⟨oa.insertSlotCap a.slot cb.withoutMapping, ?_, by simpa using hHa, ?_⟩
      · rw [he]; exact storeObject_objects_eq _ _ _ _ hInv hS1
      · rw [he, hOa] at hOb; cases hOb
        exact (KernelObject.hasSlot_insertSlotCap ..).mpr hSb
    · exact ⟨ob, (storeObject_objects_ne _ _ _ _ _ he hInv hS1).trans hOb, hHb, hSb⟩
  refine ⟨oa, _, ob', _, hOa, hHa, hSa, hS1, hOb', hHb', hSb',
    slotFilled_eq_store hOb' hHb' ca.withoutMapping, ?_⟩
  unfold exchangeSlots; rw [ha, hb]

/-- **Whatever each step of an exchange keeps, the exchange keeps**: the store of
a slot-holding object with one of its slots filled, a new derivation tree, and
writes of derivation links. -/
theorem exchangeSlots_closed (Q : SystemState → Prop)
    (hStore : ∀ (s s' : SystemState) (r : SlotRef) (o : KernelObject) (cap : Capability),
      s.objects.invExt → Q s → s.objects[r.cnode]? = some o → o.holdsSlots = true →
        o.hasSlot r.slot →
        storeObject r.cnode (o.insertSlotCap r.slot cap) s = .ok ((), s') → Q s')
    (hCdt : ∀ (s : SystemState) (t : CapDerivationTree), Q s → Q { s with cdt := t })
    (hLink : ∀ s s' : SystemState, s.objects.invExt → Q s → linkReach s s' → Q s')
    {st : SystemState} (hInv : st.objects.invExt) (a b : SlotRef) (hQ : Q st) :
    Q (st.exchangeSlots a b) := by
  cases ha : st.slotCapAt a with
  | none => unfold exchangeSlots; rw [ha]; exact hQ
  | some ca =>
    cases hb : st.slotCapAt b with
    | none => unfold exchangeSlots; rw [ha, hb]; exact hQ
    | some cb =>
      obtain ⟨oa, st1, ob, st2, hOa, hHa, hSa, h1, hOb, hHb, hSb, h2, hE⟩ :=
        exchangeSlots_decompose hInv ha hb
      have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hInv h1
      have hI2 := storeObject_preserves_objects_invExt _ _ _ _ hI1 h2
      rw [hE]
      exact hLink { st2 with cdt := st2.cdt.exchangeNodes a b } _ hI2
        (hCdt _ _ (hStore _ _ b _ _ hI1 (hStore _ _ a _ _ hInv hQ hOa hHa hSa h1) hOb hHb hSb h2))
        (cdtExchange_reach st2 a b)

/-- The exchange keeps the object table well formed. -/
theorem exchangeSlots_invExt {st : SystemState} (hInv : st.objects.invExt) (a b : SlotRef) :
    (st.exchangeSlots a b).objects.invExt :=
  exchangeSlots_closed (·.objects.invExt)
    (fun _ _ _ _ _ hI _ _ _ _ hS => storeObject_preserves_objects_invExt _ _ _ _ hI hS)
    (fun _ _ h => h) (fun _ _ _ h hR => hR.invExt h) hInv a b hInv

/-- **Slot `r` names an object that holds slots**: what the delete loop knows of
each of the two slots it exchanges, so neither capability is a frame's, a
reply's or an endpoint's. -/
def slotNamesHolder (st : SystemState) (r : SlotRef) : Prop :=
  ∃ c x o, st.slotCapAt r = some c ∧ c.namedObject = some x ∧ st.objects[x]? = some o ∧
    o.holdsSlots = true

end SystemState

end SeLe4n.Model
