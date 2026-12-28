-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Invariant.RetypePages

/-! # Owned pages lie in the carve records (WS-UC UC8)

seL4 knows what an untyped was carved into through its mapping database alone
(`untyped_mdb`, `untyped_inc`).  The model's ghost carve records
(`CarveRecords.kids`) are that database's view of memory, and the placement
invariant here ties the pages objects own to them:

* `ownedPagesInRecords`: a byte of a RAM untyped's region that some object's
  page covers lies in a record of that untyped;
* `untypedChildrenBoundsInvariant` (`Lifecycle/Invariant.lean`): every record
  lies below the free index of every capability naming its untyped.

Together with the capability tree's shape and the bookkeeping's pool records,
which every entry already carries, they give **R1**
(`retypeHandOutOwnsNoPage_of_carvePlacement`): the bytes a retype hands out
hold no owned page.  A capability with a derivation child hands out bytes from
its free index up, above every record; one without, the reset, belongs to an
untyped with no records at all (`kids_nil_of_reset`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **(I1) Owned pages lie in the carve records**: a byte of a RAM untyped's
region that a page some object owns covers lies in one of the untyped's
records. -/
def ownedPagesInRecords (st : SystemState) : Prop :=
  ∀ (u : SeLe4n.ObjId) (ut : UntypedObject) (a : SeLe4n.PAddr),
    st.objects[u]? = some (.untyped ut) → ut.isDevice = false →
    ut.regionBase.toNat ≤ a.toNat → a.toNat < ut.regionBase.toNat + ut.regionSize →
    st.objectPage a →
    ∃ ch ∈ st.cdt.carves.kids u,
      ut.regionBase.toNat + ch.offset ≤ a.toNat ∧ a.toNat < ut.regionBase.toNat + ch.offset + ch.size

/-- **The carve placement invariant**: owned pages lie in the carve records,
and the records lie below every capability's free index. -/
def carvePlacement (st : SystemState) : Prop :=
  ownedPagesInRecords st ∧ untypedChildrenBoundsInvariant st

/-- **R1, derived**: under the capability tree's shape, the bookkeeping's pool
records and the carve placement, the bytes a retype through any slot hands out
hold no owned page. -/
theorem retypeHandOutOwnsNoPage_of_carvePlacement {st : SystemState}
    (hB : capabilityInvariantBundle st) (hK : st.bookkeepingAgrees) (hC : carvePlacement st)
    (src : CSpaceAddr) : retypeHandOutOwnsNoPage st src := by
  intro cap utId ut hS hT hO hDev hStr a h1 h2 hPg
  have hBase : ut.regionBase.toNat ≤ a.toNat := Nat.le_trans (Nat.le_add_right _ _) h1
  obtain ⟨ch, hch, -, l2⟩ := hC.1 utId ut a hO hDev hBase h2 hPg
  rw [retypeFreeIndex_eq_ite] at h1
  split at h1
  · have := hC.2 src cap utId ut hS hT hO ch hch
    omega
  · rename_i hNo
    have hNil : st.cdt.childrenOf src = [] := by
      rw [hasCdtChildren_eq_tree hB.2.2.2.2.2.2.1.1] at hNo; simpa using hNo
    rw [kids_nil_of_reset hB.2.2.2.2.2.2.2 hK.carvesPooled ⟨cap, hS, hT, by
      rw [(SystemState.getUntyped?_eq_some_iff st utId ut).mpr hO]; simp⟩ hNil hStr] at hch
    cases hch


/-- **What the retype's page step rests on, of the state an entry starts the
retype from**: the capability bundle, every region inside the address space,
the carve placement, and R2 for every slot.  R1 is no premise: it follows from
the bundle and the placement (`retypePagePremises.handOutOwnsNoPage`), with the
bookkeeping's pool records the retype's readiness carries.  WS-PK's carry: each
`MappingStage` statement read with `H := False` asks none of it. -/
def retypePagePremises (st : SystemState) : Prop :=
  capabilityInvariantBundle st ∧ untypedRegionsFit st ∧ carvePlacement st ∧
    ∀ src, retypeHandOutRequiredAtSourceOnly st src

/-- **R1 from the page premises**, with the bookkeeping. -/
theorem retypePagePremises.handOutOwnsNoPage {st : SystemState} (h : retypePagePremises st)
    (hK : st.bookkeepingAgrees) (src : CSpaceAddr) : retypeHandOutOwnsNoPage st src :=
  retypeHandOutOwnsNoPage_of_carvePlacement h.1 hK h.2.2.1 src

/-- **The carve placement reads the owned pages, the untyped regions, the slots'
capabilities and the carve records**: a step that owns no new page, keeps every
untyped it leaves, every slot's capability and the records keeps it. -/
theorem carvePlacement.of_kept {st st' : SystemState} (h : carvePlacement st)
    (hPg : pagesFrom st st')
    (hUt : ∀ (oid : SeLe4n.ObjId) (ut : UntypedObject),
      st'.objects[oid]? = some (KernelObject.untyped ut) →
      st.objects[oid]? = some (KernelObject.untyped ut))
    (hSl : ∀ r, st'.slotCapAt r = st.slotCapAt r) (hCv : st'.cdt.carves = st.cdt.carves) :
    carvePlacement st' := by
  obtain ⟨hI, hB⟩ := h
  refine ⟨fun u ut a hU hD h1 h2 hA => ?_, fun r cap oid ut hS hT hU => ?_⟩
  · rw [hCv]; exact hI u ut a (hUt u ut hU) hD h1 h2 (hPg a hA)
  · rw [hCv]; exact hB r cap oid ut (by rw [← hSl]; exact hS) hT (hUt oid ut hU)


/-- **A kind-preserving write keeps the retype's page premises**: it keeps every
slot's capability, every untyped record and every object's mapping facts, so
no page appears and no hand-out range moves (the links agree with the tree
before and after, and the tree is unchanged).  A register write, a trap-frame
save and a reply-word store are such writes. -/
theorem retypePagePremises.of_kindPreserving {st st' : SystemState} (h : retypePagePremises st)
    (hK : kindPreservingWrite st st') (hCdt : st'.cdt = st.cdt)
    (hI : st'.objects.invExt) : retypePagePremises st' := by
  obtain ⟨hB, hFit, hC, hR⟩ := h
  have hB' := capabilityInvariantBundle_of_kindPreserving hB hCdt hI hK
  have hSl : ∀ r, st'.slotCapAt r = st.slotCapAt r := fun r => by
    rw [SystemState.slotCapAt_eq_bind, SystemState.slotCapAt_eq_bind]
    rcases hK r.cnode with e | ⟨pre, post, hp, hq, hT, hn, hsl, -⟩
    · rw [e]
    · rw [hp, hq]; simp [(KernelObject.slots_eq_of_tcbSlots hT hn hsl).1]
  have hCh : ∀ r, hasCdtChildren st' r = hasCdtChildren st r := fun r => by
    rw [hasCdtChildren_eq_tree hB'.2.2.2.2.2.2.1.1, hasCdtChildren_eq_tree hB.2.2.2.2.2.2.1.1, hCdt]
  have hUt : ∀ oid (ut : UntypedObject), st'.objects[oid]? = some (KernelObject.untyped ut) →
      st.objects[oid]? = some (KernelObject.untyped ut) := fun oid ut ho => by
    have hU := hK.untyped oid
    rw [ho] at hU
    cases hO : st.objects[oid]? with
    | none => rw [hO] at hU; cases hU
    | some o =>
      rw [hO] at hU
      cases o <;> simp_all [KernelObject.untyped?]
  refine ⟨hB', fun oid ut ho => hFit oid ut (hUt oid ut ho),
    carvePlacement.of_kept hC (pagesFrom_of_mappingFactsKept hK.mappingFactsKept) hUt hSl (by rw [hCdt]),
    fun src => ?_⟩
  intro cap utId ut hS hT hU a h1 h2 r c oid u hRc hTc hUo hD h3 h4
  rw [hSl] at hS hRc
  rw [retypeFreeIndex_eq_ite, hCh, ← retypeFreeIndex_eq_ite] at h1
  exact hR src cap utId ut hS hT (hUt _ _ hU) a h1 h2 r c oid u hRc hTc (hUt _ _ hUo) hD h3 h4

/-- **A step that keeps the objects and the tree keeps the retype's page
premises.** -/
theorem retypePagePremises.of_objects_eq {st st' : SystemState} (h : retypePagePremises st)
    (hO : st'.objects = st.objects) (hCdt : st'.cdt = st.cdt) : retypePagePremises st' := by
  obtain ⟨hB, hFit, hC, hR⟩ := h
  have hB' := capabilityInvariantBundle_of_objects_and_cdt_eq hB hO hCdt
  have hCh : ∀ r, hasCdtChildren st' r = hasCdtChildren st r := fun r => by
    rw [hasCdtChildren_eq_tree hB'.2.2.2.2.2.2.1.1, hasCdtChildren_eq_tree hB.2.2.2.2.2.2.1.1, hCdt]
  have hSl : ∀ r, st'.slotCapAt r = st.slotCapAt r := fun r => by
    rw [SystemState.slotCapAt_eq_bind, hO, ← SystemState.slotCapAt_eq_bind]
  exact ⟨hB', fun oid ut ho => hFit oid ut (hO ▸ ho),
    carvePlacement.of_kept hC (pagesFrom_of_objects_eq hO) (fun _ _ ho => hO ▸ ho) hSl (by rw [hCdt]),
    fun src => retypeHandOutRequiredAtSourceOnly_of_objects_eq hO (hCh src) (hR src)⟩

end SeLe4n.Kernel
