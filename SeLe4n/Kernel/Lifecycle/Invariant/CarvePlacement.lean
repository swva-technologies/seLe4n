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

end SeLe4n.Kernel
