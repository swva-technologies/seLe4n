-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.Object.DerivationOrder

/-!
# Exchanging two slots in the derivation tree

seL4's `cteSwap` exchanges two occupied slots: each capability goes to the other
slot and keeps its place in the mapping database.  The tree after it is the old
tree with the two slots' names exchanged (`CapDerivationTree.exchangeNodes`), and
the exchange undoes itself, so every reading of the new tree is a reading of the
old one through `swapSlot`.  This file proves that for the tree's readers, its
preorder and descent, and shows the link writes that perform the exchange
(`LinkView.exchangeLinks`) leave the links agreeing with it.
-/

namespace SeLe4n.Model

namespace CapDerivationTree

variable {cdt : CapDerivationTree} {a b : SlotRef}

theorem nodup_map_swapSlot {l : List SlotRef} (h : l.Nodup) : (l.map (swapSlot a b)).Nodup :=
  nodup_map_of_inj (fun _ _ _ _ e => swapSlot_inj e) h

theorem mem_map_swapSlot {l : List SlotRef} {x : SlotRef} :
    x ∈ l.map (swapSlot a b) ↔ swapSlot a b x ∈ l := by
  rw [List.mem_map]; simp only [swapSlot_eq_iff, exists_eq_right]

/-- The children after an exchange: the partner's children, exchanged. -/
theorem childrenOf_exchangeNodes (cdt : CapDerivationTree) (a b q : SlotRef) :
    (cdt.exchangeNodes a b).childrenOf q =
      (cdt.childrenOf (swapSlot a b q)).map (swapSlot a b) := by
  unfold childrenOf
  rw [exchangeNodes_edges_eq, List.filter_map, List.map_map, List.map_map]
  rw [List.filter_congr (q := (·.isParentOf (swapSlot a b q))) fun e _ => by
    simp only [Function.comp_def, swapEdge, CapDerivationEdge.isParentOf]
    exact decide_eq_decide.mpr swapSlot_eq_iff]
  rfl

/-- The parent after an exchange: the partner's parent, exchanged. -/
theorem parentOf_exchangeNodes (cdt : CapDerivationTree) (a b r : SlotRef) :
    (cdt.exchangeNodes a b).parentOf r =
      (cdt.parentOf (swapSlot a b r)).map (swapSlot a b) := by
  unfold parentOf
  rw [exchangeNodes_edges_eq, List.find?_map, Option.map_map, Option.map_map]
  rw [find?_congr (q := (·.isChildOf (swapSlot a b r))) fun e _ => by
    simp only [Function.comp_def, swapEdge, CapDerivationEdge.isChildOf]
    exact decide_eq_decide.mpr swapSlot_eq_iff]
  rfl

theorem childrenUnique_exchangeNodes (hU : cdt.childrenUnique) :
    (cdt.exchangeNodes a b).childrenUnique := by
  unfold childrenUnique; rw [exchangeNodes_edges_eq, List.map_map]
  have : cdt.edges.map ((·.child) ∘ swapEdge a b) =
      (cdt.edges.map (·.child)).map (swapSlot a b) := by rw [List.map_map]; rfl
  rw [this]; exact nodup_map_swapSlot hU

theorem exchangeNodes_rootChains_flatten (cdt : CapDerivationTree) (a b : SlotRef) :
    (cdt.exchangeNodes a b).rootChains.flatten = cdt.rootChains.flatten.map (swapSlot a b) := by
  rw [exchangeNodes_rootChains, List.map_flatten]

theorem rootsNodup_exchangeNodes (hnd : cdt.rootChains.flatten.Nodup) :
    (cdt.exchangeNodes a b).rootChains.flatten.Nodup := by
  rw [exchangeNodes_rootChains_flatten]; exact nodup_map_swapSlot hnd

theorem rootsParentless_exchangeNodes (hR : cdt.rootsParentless) :
    (cdt.exchangeNodes a b).rootsParentless := by
  intro x hx
  rw [exchangeNodes_rootChains_flatten, mem_map_swapSlot] at hx
  rw [parentOf_exchangeNodes, hR _ hx]; rfl

/-- The siblings after an exchange: the partner's siblings, exchanged. -/
theorem siblingsOf_exchangeNodes (hnd : cdt.rootChains.flatten.Nodup) (r : SlotRef) :
    (cdt.exchangeNodes a b).siblingsOf r =
      (cdt.siblingsOf (swapSlot a b r)).map (swapSlot a b) := by
  unfold siblingsOf
  rw [parentOf_exchangeNodes]
  cases hP : cdt.parentOf (swapSlot a b r) with
  | some p => simp only [Option.map_some]; rw [childrenOf_exchangeNodes, swapSlot_swapSlot]
  | none =>
    simp only [Option.map_none]
    unfold rootChain
    rcases SlotList.chainOf_cases cdt.rootChains (swapSlot a b r) with ⟨D, hD, hsD, e⟩ | ⟨hn, e⟩
    · rw [e]
      refine SlotList.chainOf_of_mem (rootsNodup_exchangeNodes hnd)
        (by rw [exchangeNodes_rootChains]; exact List.mem_map_of_mem hD) (mem_map_swapSlot.mpr hsD)
    · rw [e, List.map_singleton, swapSlot_swapSlot]
      refine SlotList.chainOf_of_not_mem fun hm => hn ?_
      rw [exchangeNodes_rootChains_flatten, mem_map_swapSlot] at hm; exact hm

/-- Descent after an exchange is descent between the partners. -/
theorem CdtChildReachable.exchangeNodes_iff {x y : SlotRef} :
    CdtChildReachable (cdt.exchangeNodes a b) x y ↔
      CdtChildReachable cdt (swapSlot a b x) (swapSlot a b y) := by
  constructor
  · intro h
    induction h with
    | child h => rw [childrenOf_exchangeNodes, mem_map_swapSlot] at h; exact .child h
    | trans _ h ih => rw [childrenOf_exchangeNodes, mem_map_swapSlot] at h; exact .trans ih h
  · have key : ∀ {u v}, CdtChildReachable cdt u v →
        CdtChildReachable (cdt.exchangeNodes a b) (swapSlot a b u) (swapSlot a b v) := by
      intro u v h
      induction h with
      | child h =>
        refine .child ?_
        rw [childrenOf_exchangeNodes, mem_map_swapSlot, swapSlot_swapSlot, swapSlot_swapSlot]
        exact h
      | trans _ h ih =>
        refine .trans ih ?_
        rw [childrenOf_exchangeNodes, mem_map_swapSlot, swapSlot_swapSlot, swapSlot_swapSlot]
        exact h
    intro h; have := key h; rwa [swapSlot_swapSlot, swapSlot_swapSlot] at this

/-- **The preorder after an exchange** is the old one with the two slots
exchanged in place. -/
theorem TreeOrder.exchangeNodes {P : List SlotRef} (h : TreeOrder cdt P) (a b : SlotRef) :
    TreeOrder (cdt.exchangeNodes a b) (P.map (swapSlot a b)) := by
  refine ⟨?_, nodup_map_swapSlot h.nodup, fun x hx => ?_,
    by rw [exchangeNodes_rootChains, List.length_map]; exact h.oneChain⟩
  · rw [exchangeNodes_rootChains_flatten]
    have key : ∀ {S Q : List SlotRef}, ForestOrder cdt.childrenOf S Q →
        ForestOrder (cdt.exchangeNodes a b).childrenOf (S.map (swapSlot a b))
          (Q.map (swapSlot a b)) := by
      intro S Q hF
      induction hF with
      | nil => exact .nil
      | cons _ _ ihQ ihR =>
        rw [List.map_cons, List.map_cons, List.map_append]
        refine .cons ?_ ihR
        rw [childrenOf_exchangeNodes, swapSlot_swapSlot]; exact ihQ
    exact key h.forest
  · exact mem_map_swapSlot.mpr (h.complete _ ((exchangeNodes_mentions cdt a b x).mp hx))

end CapDerivationTree

namespace LinkView

/-- The links after exchanging `a` and `b`, slot by slot: each slot holds its
partner's links, each naming the partner of the slot it named. -/
def swapView (L : LinkView) (a b : SlotRef) : LinkView := fun r f =>
  (L (CapDerivationTree.swapSlot a b r) f).map (CapDerivationTree.swapSlot a b)

/-- The previous sibling (or, for a first child, the parent) and the next
sibling of a slot whose links were `P` name `v`. -/
def renameNeighbours (L : LinkView) (P : LinkField → Option SlotRef) (v : SlotRef) : LinkView :=
  let L1 := match P .prev with
    | some p => L.set p .next (some v)
    | none => match P .parent with
      | some u => L.set u .firstChild (some v)
      | none => L
  match P .next with
  | some x => L1.set x .prev (some v)
  | none => L1

theorem renameNeighbours_apply (L : LinkView) (P : LinkField → Option SlotRef) (v r : SlotRef)
    (f : LinkField) :
    L.renameNeighbours P v r f =
      if f = .next ∧ P .prev = some r then some v
      else if f = .firstChild ∧ P .prev = none ∧ P .parent = some r then some v
      else if f = .prev ∧ P .next = some r then some v
      else L r f := by
  unfold renameNeighbours
  cases hp : P .prev <;> cases hx : P .next <;> cases hu : P .parent <;>
    cases f <;> simp [set] <;> grind

/-- Slot `r` holds the four links `P`. -/
def setAll (L : LinkView) (r : SlotRef) (P : LinkField → Option SlotRef) : LinkView :=
  (((L.set r .parent (P .parent)).set r .firstChild (P .firstChild)).set r .next (P .next)).set
    r .prev (P .prev)

theorem setAll_apply (L : LinkView) (q : SlotRef) (P : LinkField → Option SlotRef) (r : SlotRef)
    (f : LinkField) : L.setAll q P r f = if r = q then P f else L r f := by
  unfold setAll
  by_cases h : r = q <;> cases f <;> simp [set, h]

/-- **The link writes of exchanging `a` and `b`**, given their children `Ka` and
`Kb`: the children of each take the other as parent, the neighbours of each name
the other, and each takes the other's four links, exchanged. -/
def exchangeLinks (L : LinkView) (a b : SlotRef) (Ka Kb : List SlotRef) : LinkView :=
  let L1 := Ka.foldl (fun L x => L.set x .parent (some b)) L
  let L2 := Kb.foldl (fun L x => L.set x .parent (some a)) L1
  let L3 := L2.renameNeighbours (L a) b
  let L4 := L3.renameNeighbours (L b) a
  (L4.setAll a (L.swapView a b a)).setAll b (L.swapView a b b)

end LinkView

namespace LinksAgree

open CapDerivationTree LinkView

variable {L : LinkView} {cdt : CapDerivationTree}

/-- **Exchanging two slots' places** keeps the links agreeing. -/
theorem exchangeNodes (h : LinksAgree L cdt) (a b : SlotRef) :
    LinksAgree (L.swapView a b) (cdt.exchangeNodes a b) := by
  refine ⟨childrenUnique_exchangeNodes h.childrenUnique, rootsNodup_exchangeNodes h.rootsNodup,
    rootsParentless_exchangeNodes h.rootsParentless, fun r => ?_, fun p => ?_, fun r => ?_,
    fun r => ?_⟩
  · rw [parentOf_exchangeNodes, ← h.parent]; rfl
  · rw [childrenOf_exchangeNodes, List.head?_map, ← h.firstChild]; rfl
  · rw [siblingsOf_exchangeNodes h.rootsNodup]
    have e := SlotList.succIn_map (swapSlot a b) (l := cdt.siblingsOf (swapSlot a b r))
      (r := swapSlot a b r) (fun x _ e => swapSlot_inj e)
    rw [swapSlot_swapSlot] at e; rw [e, ← h.next]; rfl
  · rw [siblingsOf_exchangeNodes h.rootsNodup]
    have e := SlotList.predIn_map (swapSlot a b) (l := cdt.siblingsOf (swapSlot a b r))
      (r := swapSlot a b r) (fun x _ e => swapSlot_inj e)
    rw [swapSlot_swapSlot] at e; rw [e, ← h.prev]; rfl

/-- **The exchange's link writes give the exchanged links.** -/
theorem exchangeLinks_eq (h : LinksAgree L cdt) (a b : SlotRef) :
    L.exchangeLinks a b (cdt.childrenOf a) (cdt.childrenOf b) = L.swapView a b := by
  funext r f
  unfold exchangeLinks
  simp only [setAll_apply, renameNeighbours_apply, foldl_set_parent]
  by_cases hb : r = b
  · rw [if_pos hb, hb]
  rw [if_neg hb]
  by_cases ha : r = a
  · rw [if_pos ha, ha]
  rw [if_neg ha]
  unfold swapView
  rw [swapSlot_of_ne ha hb]
  have hm : ∀ v : Option SlotRef, v.map (swapSlot a b) =
      if v = some a then some b else if v = some b then some a else v := by
    intro v
    cases v with
    | none => rfl
    | some y =>
      simp only [Option.map_some, swapSlot, Option.some.injEq]
      by_cases hya : y = a
      · simp [hya]
      · by_cases hyb : y = b
        · subst hyb; simp [hya]
        · simp [hya, hyb]
  rw [hm]
  cases f
  · have hOne : r ∈ cdt.childrenOf a → r ∈ cdt.childrenOf b → a = b := fun h1 h2 =>
      Option.some.inj (((mem_childrenOf_iff_parentOf h.childrenUnique a r).mp h1).symm.trans
        ((mem_childrenOf_iff_parentOf h.childrenUnique b r).mp h2))
    simp only [true_and, reduceCtorEq, false_and, if_false, h.parent_eq_some_iff]
    grind
  · have hOne : L r .firstChild = some a → L r .firstChild = some b → a = b := fun h1 h2 =>
      Option.some.inj (h1.symm.trans h2)
    simp only [h.firstChild_eq_some_iff] at hOne
    simp only [true_and, reduceCtorEq, false_and, if_false, h.firstChild_eq_some_iff]
    grind
  · have hOne : L r .next = some a → L r .next = some b → a = b := fun h1 h2 =>
      Option.some.inj (h1.symm.trans h2)
    simp only [h.next_eq_some_iff] at hOne
    simp only [true_and, reduceCtorEq, false_and, if_false, h.next_eq_some_iff]
    grind
  · have hOne : L r .prev = some a → L r .prev = some b → a = b := fun h1 h2 =>
      Option.some.inj (h1.symm.trans h2)
    simp only [← h.next_eq_some_iff] at hOne
    simp only [true_and, reduceCtorEq, false_and, if_false, ← h.next_eq_some_iff]
    grind

/-- **Exchanging two slots' places**, with its link writes, keeps the links
agreeing. -/
theorem exchangeNodes_links (h : LinksAgree L cdt) (a b : SlotRef) :
    LinksAgree (L.exchangeLinks a b (cdt.childrenOf a) (cdt.childrenOf b))
      (cdt.exchangeNodes a b) := by
  rw [h.exchangeLinks_eq]; exact h.exchangeNodes a b

end LinksAgree

end SeLe4n.Model
