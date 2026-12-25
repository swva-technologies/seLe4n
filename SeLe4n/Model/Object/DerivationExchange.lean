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

namespace TreeAgrees

open CapDerivationTree

variable {T : TreeView} {cdt : CapDerivationTree}

/-- **Exchanging two slots' places** exchanges the tree's relations. -/
theorem exchangeNodes (h : TreeAgrees T cdt) (a b : SlotRef) :
    TreeAgrees (fun r f => (T (swapSlot a b r) f).map (swapSlot a b))
      (cdt.exchangeNodes a b) := by
  refine ⟨childrenUnique_exchangeNodes h.childrenUnique, rootsNodup_exchangeNodes h.rootsNodup,
    rootsParentless_exchangeNodes h.rootsParentless, fun r => ?_, fun p => ?_, fun p => ?_,
    fun r => ?_, fun r => ?_⟩
  · rw [parentOf_exchangeNodes, ← h.parent]
  · rw [childrenOf_exchangeNodes, List.head?_map, ← h.firstChild]
  · rw [childrenOf_exchangeNodes, List.getLast?_map, ← h.lastChild]
  · rw [siblingsOf_exchangeNodes h.rootsNodup]
    have e := SlotList.succIn_map (swapSlot a b) (l := cdt.siblingsOf (swapSlot a b r))
      (r := swapSlot a b r) (fun x _ e => swapSlot_inj e)
    rw [swapSlot_swapSlot] at e; rw [e, ← h.next]
  · rw [siblingsOf_exchangeNodes h.rootsNodup]
    have e := SlotList.predIn_map (swapSlot a b) (l := cdt.siblingsOf (swapSlot a b r))
      (r := swapSlot a b r) (fun x _ e => swapSlot_inj e)
    rw [swapSlot_swapSlot] at e; rw [e, ← h.prev]

end TreeAgrees

namespace LinksAgree

open CapDerivationTree LinkView

variable {L : LinkView} {cdt : CapDerivationTree}

/-- **Exchanging two slots' places** keeps the links agreeing. -/
theorem exchangeNodes (h : LinksAgree L cdt) (a b : SlotRef) :
    LinksAgree (L.swapView a b) (cdt.exchangeNodes a b) := by
  have key := (h.tree.exchangeNodes a b).links
  have e : L.swapView a b =
      TreeView.thread (fun r f => (cdt.places (swapSlot a b r) f).map (swapSlot a b)) := by
    funext r f
    unfold swapView TreeView.thread
    rw [h.eq_thread]
    cases f
    · rfl
    · rfl
    · simp only [TreeView.thread]
      cases cdt.places (swapSlot a b r) .next <;> rfl
    · simp only [TreeView.thread]
      cases cdt.places (swapSlot a b r) .prev <;> rfl
  rw [e]; exact key

/-- **The exchange's link writes give the exchanged links.** -/
theorem exchangeLinks_eq (h : LinksAgree L cdt) (a b : SlotRef) :
    L.exchangeLinks a b = L.swapView a b := by
  funext r f
  unfold exchangeLinks
  simp only [setAll_apply, renameLinksTo_apply]
  by_cases hb : r = b
  · rw [ite_eq_left hb, hb]
  rw [ite_eq_right hb]
  by_cases ha : r = a
  · rw [ite_eq_left ha, ha]
  rw [ite_eq_right ha]
  unfold swapView
  rw [swapSlot_of_ne ha hb]
  simp only [← h.names_iff]
  cases L r f with
  | none => simp
  | some y =>
    simp only [Option.map_some, swapSlot, Option.some.injEq]
    by_cases hya : y = a <;> by_cases hyb : y = b <;> simp [hya, hyb]
    exact Eq.symm

/-- **Exchanging two slots' places**, with its link writes, keeps the links
agreeing. -/
theorem exchangeNodes_links (h : LinksAgree L cdt) (a b : SlotRef) :
    LinksAgree (L.exchangeLinks a b) (cdt.exchangeNodes a b) := by
  rw [h.exchangeLinks_eq]; exact h.exchangeNodes a b

end LinksAgree

end SeLe4n.Model
