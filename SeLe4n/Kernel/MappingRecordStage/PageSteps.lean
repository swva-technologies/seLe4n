-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.MappingRecordStage.Basic
import SeLe4n.Kernel.Capability.Invariant.Preservation.CopyMoveMutate
import SeLe4n.Kernel.Capability.Invariant.Preservation.Delete
import SeLe4n.Kernel.Lifecycle.Invariant

/-! # The page steps of the slot-writing primitives

WS-UC UC8.2: the steps the capability arms are built from, each read as a
`PageStep`: an insert of a capability some capability before it covers, a
derivation edge or node move (link words), a core delete, and the source set
full.  None records a physical write, none owns a new page (they write CNodes and
threads alone, `Kernel.slotHoldersOnly`), and none requires a byte zero that the
state before it did not (`Kernel.requiredFrom`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

variable {st st' : SystemState}

/-- **A step that keeps every cleared memory cleared requires no new byte**: read
with the memory that is zero exactly where `st` requires it. -/
theorem requiredFrom_of_hwCleared (h : ∀ m, hwCleared st m → hwCleared st' m) :
    requiredFrom st st' := by
  classical
  intro a ha
  refine Classical.byContradiction fun hn => ?_
  have := h (SeLe4n.GhostFn.ofFn fun b => if clearedRequired st b then (0 : UInt8) else 1)
    (fun b hb => by simp [hb]) a ha
  simp [hn] at this

/-- A step whose every capability is one the state before it held, at the same
slot or not, covers every untyped capability. -/
theorem untypedCapsCovered_of_capsKept (hC : ∀ r, st'.slotCapAt r = st.slotCapAt r) :
    untypedCapsCovered st st' :=
  fun r cap _ _ hc ht _ _ => .inr ⟨r, cap, (hC r).symm.trans hc, ht, Nat.le_refl _⟩

/-! ## Link-word writes -/

/-- **A link-word write writes slot holders alone.** -/
theorem slotHoldersOnly_of_linkReach (hR : SystemState.linkReach st st') (hInv : st.objects.invExt) :
    slotHoldersOnly st st' := fun k => by
  rcases hR.agree hInv k with e | ⟨cn, cn', h1, h2, -⟩ | ⟨t, t', h1, h2, -⟩
  · exact .inl e
  · exact .inr ⟨_, _, h1, h2, rfl, rfl⟩
  · exact .inr ⟨_, _, h1, h2, rfl, rfl⟩

/-- **A link-word write requires no new byte**: it keeps every slot's capability. -/
theorem requiredFrom_of_linkReach (hR : SystemState.linkReach st st') (hInv : st.objects.invExt) :
    requiredFrom st st' :=
  requiredFrom_of_slotHoldersOnly (slotHoldersOnly_of_linkReach hR hInv)
    (untypedCapsCovered_of_capsKept ((SystemState.SlotTreeFrame.of_linkReach hR hInv).slotCapAt))

/-! ## Inserts -/

/-- **An insert writes one CNode over a CNode.** -/
theorem slotHoldersOnly_of_cspaceInsertSlot {addr : CSpaceAddr} {cap : Capability}
    (hInv : st.objects.invExt) (hStep : cspaceInsertSlot addr cap st = .ok ((), st')) :
    slotHoldersOnly st st' := fun k => by
  obtain ⟨cn, hGet, -, -, hStore⟩ := cspaceInsertSlot_ok_decompose st st' addr cap hStep
  by_cases hk : k = addr.cnode
  · subst hk
    exact .inr ⟨_, _, (SystemState.getCNode?_eq_some_iff st _ cn).mp hGet,
      storeObject_objects_eq _ _ _ _ hInv hStore, rfl, rfl⟩
  · exact .inl (storeObject_objects_ne _ _ _ _ _ hk hInv hStore)

/-- **An insert of a capability some capability before it covers requires no new
byte**: the inserted capability names no RAM untyped, or one a capability before
it names with an index no higher; every other slot keeps its capability. -/
theorem requiredFrom_of_cspaceInsertSlot {addr : CSpaceAddr} {cap : Capability}
    (hInv : st.objects.invExt) (hStep : cspaceInsertSlot addr cap st = .ok ((), st'))
    (hW : ∀ oid ut, cap.target = .object oid → st.objects[oid]? = some (.untyped ut) →
      ut.isDevice = false → ∃ (r₀ : SlotRef) (cap₀ : Capability), st.slotCapAt r₀ = some cap₀ ∧
        cap₀.target = .object oid ∧ cap₀.freeIndex ≤ cap.freeIndex) :
    requiredFrom st st' := by
  have hS := slotHoldersOnly_of_cspaceInsertSlot hInv hStep
  refine requiredFrom_of_slotHoldersOnly hS fun r c oid ut hc ht ho hd => ?_
  by_cases hr : r = addr
  · subst hr
    rw [cspaceInsertSlot_slotCapAt_self hInv hStep] at hc; cases hc
    have ho₀ : st.objects[oid]? = some (.untyped ut) := by
      rcases hS oid with e | ⟨pre, post, -, hq, -, hv⟩
      · rw [← e]; exact ho
      · rw [ho] at hq; cases hq; simp [KernelObject.mappingView] at hv
    exact .inr (hW oid ut ht ho₀ hd)
  · rw [cspaceInsertSlot_slotCapAt_ne hInv hStep r hr] at hc
    exact .inr ⟨r, c, hc, ht, Nat.le_refl _⟩

/-! ## Core deletes -/

/-- **A core delete writes one slot holder over itself, with the slot empty.** -/
theorem slotHoldersOnly_of_cspaceDeleteSlotCore {addr : CSpaceAddr}
    (hInv : st.objects.invExt) (hDel : cspaceDeleteSlotCore addr st = .ok ((), st')) :
    slotHoldersOnly st st' := fun k => by
  obtain ⟨o, hO, hH, hStore⟩ := cspaceDeleteSlotCore_ok hDel
  by_cases hk : k = addr.cnode
  · subst hk
    refine .inr ⟨_, _, hO, storeObject_objects_eq _ _ _ _ hInv hStore, ?_, ?_⟩ <;>
      cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap,
        KernelObject.mappingView]
  · exact .inl (storeObject_objects_ne _ _ _ _ _ hk hInv hStore)

/-- **A core delete requires no new byte**: it empties one slot and keeps every
other slot's capability. -/
theorem requiredFrom_of_cspaceDeleteSlotCore {addr : CSpaceAddr}
    (hInv : st.objects.invExt) (hDel : cspaceDeleteSlotCore addr st = .ok ((), st')) :
    requiredFrom st st' := by
  refine requiredFrom_of_slotHoldersOnly (slotHoldersOnly_of_cspaceDeleteSlotCore hInv hDel)
    fun r c oid ut hc ht _ _ => ?_
  by_cases hr : r = addr
  · subst hr
    rw [(cspaceDeleteSlotCore_slotCapAt hInv hDel).1] at hc; cases hc
  · rw [(cspaceDeleteSlotCore_slotCapAt hInv hDel).2 r hr] at hc
    exact .inr ⟨r, c, hc, ht, Nat.le_refl _⟩

/-! ## Free-index writes -/

/-- **A free-index write writes one CNode over itself, or nothing.** -/
theorem slotHoldersOnly_setCapFreeIndex (hInv : st.objects.invExt) (addr : CSpaceAddr) (idx : Nat) :
    slotHoldersOnly st (setCapFreeIndex st addr idx) := fun k => by
  by_cases hk : k = addr.cnode
  · subst hk
    by_cases hC : ∃ cn, st.objects[addr.cnode]? = some (.cnode cn)
    · obtain ⟨cn, hO⟩ := hC
      exact .inr ⟨_, _, hO, setCapFreeIndex_objects_self hInv hO, rfl, rfl⟩
    · refine .inl ?_
      unfold setCapFreeIndex SystemState.storeCNodeWith
      split
      · next cn e => exact absurd ⟨cn, e⟩ hC
      · rfl
  · exact .inl (setCapFreeIndex_objects_ne hInv hk)

/-- **Setting the source full writes slot holders alone.** -/
theorem slotHoldersOnly_untypedSourceSetFull (hInv : st.objects.invExt) (src : CSpaceAddr)
    (cap : Capability) : slotHoldersOnly st (untypedSourceSetFull st src cap) :=
  untypedSourceSetFull_of (P := slotHoldersOnly st) (fun _ => .inl rfl)
    (slotHoldersOnly_setCapFreeIndex hInv src)

/-- **Setting the source full requires no new byte**: the source's index becomes
its untyped's region size, from which nothing of the region is required. -/
theorem requiredFrom_untypedSourceSetFull {src : CSpaceAddr} {cap : Capability}
    (hInv : st.objects.invExt) (hS : st.slotCapAt src = some cap) :
    requiredFrom st (untypedSourceSetFull st src cap) := by
  unfold untypedSourceSetFull
  split
  · next oid hT =>
    split
    · next ut hU =>
      rw [SystemState.slotCapAt_eq_bind] at hS
      cases hO : st.objects[src.cnode]? with
      | none => rw [hO] at hS; cases hS
      | some o =>
        cases o with
        | cnode cn =>
          rw [hO] at hS
          exact requiredFrom_of_hwCleared fun m hm =>
            setCapFreeIndexWord_preserves_hwCleared _ hInv hO hS hT
              ((SystemState.getUntyped?_eq_some_iff st oid ut).mp hU)
              (fun _ a h1 h2 => absurd h2 (by simp only [UntypedObject.regionSizeWord_toNat] at h1; omega)) hm
        | _ =>
          have : setCapFreeIndexWord st src ut.regionSizeWord = st := by
            rw [setCapFreeIndexWord_eq]; unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]
          rw [this]; exact requiredFrom.refl st
    · exact requiredFrom.refl st
  · exact requiredFrom.refl st

/-- Setting the source full records nothing. -/
theorem untypedSourceSetFull_pendingPhysicalWrites (st : SystemState) (src : CSpaceAddr)
    (cap : Capability) :
    (untypedSourceSetFull st src cap).pendingPhysicalWrites = st.pendingPhysicalWrites :=
  untypedSourceSetFull_of (P := fun s => s.pendingPhysicalWrites = st.pendingPhysicalWrites) rfl
    (setCapFreeIndex_pendingPhysicalWrites st src)

end SeLe4n.Kernel

namespace SeLe4n.Model.SystemState.PageStep

open SeLe4n.Kernel

variable {H : Prop} {st st' : SystemState}

/-- **A link-word write's page step.** -/
theorem of_linkReach (hR : linkReach st st') (hInv : st.objects.invExt)
    (hW : st'.pendingPhysicalWrites = st.pendingPhysicalWrites) : PageStep H st st' :=
  of_kept (requiredFrom_of_linkReach hR hInv)
    (pagesFrom_of_slotHoldersOnly (slotHoldersOnly_of_linkReach hR hInv)) hW

/-- **A derivation edge's page step.** -/
theorem cdtAddChild (hInv : st.objects.invExt) (p c : SlotRef) (op : DerivationOp) :
    PageStep H st (st.cdtAddChild p c op) :=
  (of_objects_eq (st' := { st with cdt := st.cdt.addEdge p c op }) rfl rfl).trans
    (of_linkReach (cdtAddChild_reach st p c op) hInv (SystemState.cdtAddChild_pendingPhysicalWrites st p c op))

/-- **A derivation node move's page step.** -/
theorem cdtMove (hInv : st.objects.invExt) (old new : SlotRef) :
    PageStep H st (st.cdtMove old new) :=
  (of_objects_eq (st' := { st with cdt := st.cdt.moveNode old new }) rfl rfl).trans
    (of_linkReach (cdtMove_reach st old new) hInv (SystemState.cdtMove_pendingPhysicalWrites st old new))

/-- **A covered insert's page step.** -/
theorem cspaceInsertSlot {addr : CSpaceAddr} {cap : Capability}
    (hInv : st.objects.invExt) (hStep : SeLe4n.Kernel.cspaceInsertSlot addr cap st = .ok ((), st'))
    (hW : ∀ oid ut, cap.target = .object oid → st.objects[oid]? = some (.untyped ut) →
      ut.isDevice = false → ∃ (r₀ : SlotRef) (cap₀ : Capability), st.slotCapAt r₀ = some cap₀ ∧
        cap₀.target = .object oid ∧ cap₀.freeIndex ≤ cap.freeIndex) :
    PageStep H st st' := by
  obtain ⟨_, -, -, -, hStore⟩ := cspaceInsertSlot_ok_decompose st st' addr cap hStep
  exact of_kept (requiredFrom_of_cspaceInsertSlot hInv hStep hW)
    (pagesFrom_of_slotHoldersOnly (slotHoldersOnly_of_cspaceInsertSlot hInv hStep))
    (storeObject_pendingPhysicalWrites_eq _ _ _ _ hStore)

/-- **A core delete's page step.** -/
theorem cspaceDeleteSlotCore {addr : CSpaceAddr} (hInv : st.objects.invExt)
    (hDel : SeLe4n.Kernel.cspaceDeleteSlotCore addr st = .ok ((), st')) : PageStep H st st' := by
  obtain ⟨_, -, -, hStore⟩ := cspaceDeleteSlotCore_ok hDel
  exact of_kept (requiredFrom_of_cspaceDeleteSlotCore hInv hDel)
    (pagesFrom_of_slotHoldersOnly (slotHoldersOnly_of_cspaceDeleteSlotCore hInv hDel))
    (storeObject_pendingPhysicalWrites_eq _ _ _ _ hStore)

/-- **Setting the source full: its page step.** -/
theorem untypedSourceSetFull {src : CSpaceAddr} {cap : Capability} (hInv : st.objects.invExt)
    (hS : st.slotCapAt src = some cap) : PageStep H st (SeLe4n.Kernel.untypedSourceSetFull st src cap) :=
  of_kept (requiredFrom_untypedSourceSetFull hInv hS)
    (pagesFrom_of_slotHoldersOnly (slotHoldersOnly_untypedSourceSetFull hInv src cap))
    (untypedSourceSetFull_pendingPhysicalWrites st src cap)

end SeLe4n.Model.SystemState.PageStep

namespace SeLe4n.Kernel

open SeLe4n.Model

variable {st st' : SystemState}

/-! ## The slot-writing arms -/

/-- A mint's child names its parent's target with its parent's index. -/
theorem cspaceMint_ok_insert {src dst : CSpaceAddr} {rights : AccessRightSet}
    {badge : Option SeLe4n.Badge} {st st1 : SystemState}
    (h : cspaceMint src dst rights badge st = .ok ((), st1)) :
    ∃ parent child, SystemState.lookupSlotCap st src = some parent ∧
      cspaceInsertSlot dst child st = .ok ((), st1) ∧ child.target = parent.target ∧
      child.freeIndex = parent.freeIndex := by
  unfold cspaceMint at h
  cases hL : cspaceLookupSlot src st with
  | error e => simp [hL] at h
  | ok pr =>
    obtain ⟨parent, stL⟩ := pr
    have hEq := cspaceLookupSlot_state_eq st stL src parent hL; subst hEq
    simp only [hL] at h
    cases hNN : parent.toNonNull? with
    | none => simp [hNN] at h
    | some pNN =>
      simp only [hNN] at h
      cases hM : mintDerivedCap pNN rights (capDataKind stL parent) badge with
      | error e => simp [hM] at h
      | ok child =>
        simp only [hM] at h
        have hV : pNN.val = parent := by
          unfold Capability.toNonNull? at hNN; split at hNN
          · cases hNN; rfl
          · cases hNN
        obtain ⟨-, -, -, rfl⟩ := mintDerivedCap_eq_ok hM
        exact ⟨parent, _, cspaceLookupSlot_ok_lookupSlotCap hL, h, hV ▸ rfl, hV ▸ rfl⟩

/-- The source of an insert into an empty slot is another slot. -/
theorem ne_of_cspaceInsertSlot {src dst : CSpaceAddr} {cap c : Capability}
    (hS : st.slotCapAt src = some c) (hIns : cspaceInsertSlot dst cap st = .ok ((), st')) :
    src ≠ dst := fun e => by
  obtain ⟨cn, hGet, -, hNone, -⟩ := cspaceInsertSlot_ok_decompose st st' dst cap hIns
  rw [e, SystemState.slotCapAt_of_object ((SystemState.getCNode?_eq_some_iff st _ cn).mp hGet)] at hS
  simp [KernelObject.slotCap, hNone] at hS

end SeLe4n.Kernel

namespace SeLe4n.Model.SystemState.PageStep

open SeLe4n.Kernel

variable {H : Prop} {st st' : SystemState}

/-- **An insert of a capability read from `src` and a derivation edge from it,
then `src` set full: its page step.** -/
theorem derive {src dst : CSpaceAddr} {parent child : Capability} {st1 : SystemState}
    {op : DerivationOp} (hInv : st.objects.invExt)
    (hL : SystemState.lookupSlotCap st src = some parent)
    (hIns : SeLe4n.Kernel.cspaceInsertSlot dst child st = .ok ((), st1))
    (hT : child.target = parent.target) (hF : parent.freeIndex ≤ child.freeIndex) :
    PageStep H st (SeLe4n.Kernel.untypedSourceSetFull (st1.cdtAddChild src dst op) src parent) := by
  have hI1 := cspaceInsertSlot_objects_invExt hInv hIns
  have hSrc := SystemState.slotCapAt_of_lookupSlotCap hL
  have hS1 : st1.slotCapAt src = some parent := by
    rw [cspaceInsertSlot_slotCapAt_ne hInv hIns src (ne_of_cspaceInsertSlot hSrc hIns)]; exact hSrc
  have hR := SystemState.cdtAddChild_reach st1 src dst op
  have hS2 : (st1.cdtAddChild src dst op).slotCapAt src = some parent := by
    rw [(SystemState.SlotTreeFrame.of_linkReach hR hI1).slotCapAt]; exact hS1
  exact (cspaceInsertSlot hInv hIns fun oid _ ht _ _ => ⟨src, parent, hSrc, hT ▸ ht, hF⟩).trans
    ((cdtAddChild hI1 src dst op).trans (untypedSourceSetFull (hR.invExt hI1) hS2))

/-- **The copy's page step.** -/
theorem cspaceCopy {src dst : CSpaceAddr} {mask : AccessRightSet} (hInv : st.objects.invExt)
    (h : SeLe4n.Kernel.cspaceCopy src dst mask st = .ok ((), st')) : PageStep H st st' := by
  obtain ⟨cap, st2, hL, -, hIns, -, rfl⟩ := cspaceCopy_ok_decompose h
  exact derive hInv hL hIns (by simp) (Nat.le_of_eq rfl)

/-- **The tracked mint's page step.** -/
theorem cspaceMintWithCdt {src dst : CSpaceAddr} {rights : AccessRightSet}
    {badge : Option SeLe4n.Badge} (hInv : st.objects.invExt)
    (h : SeLe4n.Kernel.cspaceMintWithCdt src dst rights badge st = .ok ((), st')) :
    PageStep H st st' := by
  obtain ⟨parent, st1, hM, hL, -, rfl⟩ := cspaceMintWithCdt_ok_decompose h
  obtain ⟨parent', child, hL', hIns, hT, hF⟩ := cspaceMint_ok_insert hM
  rw [hL] at hL'; cases hL'
  exact derive hInv hL hIns hT (Nat.le_of_eq hF.symm)

/-- **The move's page step**: the capability inserted at the empty destination,
the source emptied, the node moved. -/
theorem cspaceMove {src dst : CSpaceAddr} (hInv : st.objects.invExt)
    (h : SeLe4n.Kernel.cspaceMove src dst st = .ok ((), st')) : PageStep H st st' := by
  unfold SeLe4n.Kernel.cspaceMove at h
  by_cases hSelf : src = dst
  · simp [hSelf] at h
  simp only [hSelf, ↓reduceIte] at h
  cases hSrc : cspaceLookupSlot src st with
  | error e => rw [hSrc] at h; cases h
  | ok pair =>
    obtain ⟨cap, st1⟩ := pair
    have hSt1 : st1 = st := cspaceLookupSlot_state_eq st st1 src cap hSrc
    subst hSt1
    have hCapSrc : st1.slotCapAt src = some cap :=
      SystemState.slotCapAt_of_lookupSlotCap (cspaceLookupSlot_ok_lookupSlotCap hSrc)
    rw [hSrc] at h
    simp only at h
    cases hNN : cap.toNonNull? with
    | none => rw [hNN] at h; cases h
    | some capNN =>
      rw [hNN] at h
      simp only at h
      have hVal : capNN.val = cap := by
        unfold Capability.toNonNull? at hNN
        split at hNN
        · cases hNN; rfl
        · cases hNN
      cases hIns : SeLe4n.Kernel.cspaceInsertSlot dst capNN.val st1 with
      | error e => rw [hIns] at h; cases h
      | ok pr2 =>
        obtain ⟨⟨⟩, st2⟩ := pr2
        rw [hIns] at h
        simp only at h
        cases hDel : SeLe4n.Kernel.cspaceDeleteSlotCore src st2 with
        | error e => rw [hDel] at h; cases h
        | ok pr3 =>
          obtain ⟨⟨⟩, st3⟩ := pr3
          rw [hDel] at h
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
          subst h
          have hI2 := cspaceInsertSlot_objects_invExt hInv hIns
          obtain ⟨o, -, -, hS3⟩ := cspaceDeleteSlotCore_ok hDel
          exact (cspaceInsertSlot hInv hIns fun oid _ ht _ _ =>
              ⟨src, cap, hCapSrc, hVal ▸ ht, Nat.le_of_eq (by rw [hVal])⟩).trans
            ((cspaceDeleteSlotCore hI2 hDel).trans
              (cdtMove (storeObject_preserves_objects_invExt _ _ _ _ hI2 hS3) src dst))

/-- **The reply-capability mint's page step**: a reply capability names no
untyped. -/
theorem mintReplyCapWithCdt {src dst : CSpaceAddr} (hInv : st.objects.invExt)
    (h : SeLe4n.Kernel.mintReplyCapWithCdt src dst st = .ok ((), st')) : PageStep H st st' := by
  unfold SeLe4n.Kernel.mintReplyCapWithCdt at h
  cases hM : mintReplyCap src dst st with
  | error e => rw [hM] at h; cases h
  | ok pr =>
    obtain ⟨⟨⟩, st1⟩ := pr
    rw [hM] at h
    cases h
    obtain ⟨-, child, -, hIns, -, hT, -⟩ := mintReplyCap_ok_decompose src dst st st1 hM
    exact (cspaceInsertSlot hInv hIns fun oid _ ht _ _ => absurd ht (hT oid)).trans
      (cdtAddChild (cspaceInsertSlot_objects_invExt hInv hIns) src dst .mint)

end SeLe4n.Model.SystemState.PageStep

namespace SeLe4n.Kernel

open SeLe4n.Model

variable {st st' : SystemState}

/-! ## Stores of objects that own pages -/

/-- **`p` is a page some object of `st` owns.** -/
def ownedPage (st : SystemState) (p : SeLe4n.PAddr) : Prop :=
  ∃ (oid : SeLe4n.ObjId) (o : KernelObject), st.objects[oid]? = some o ∧ o.ownsPage p

/-- **A store of an object holding no region, each of whose capabilities sits
where one of the same target and no higher free index sat, and each of whose
pages some object before it owns, requires no new byte and owns no new page.** -/
theorem requiredFrom_pagesFrom_of_storeObject_caps {k : SeLe4n.ObjId} {obj pre : KernelObject}
    (hInv : st.objects.invExt) (hS : storeObject k obj st = .ok ((), st'))
    (hPre : st.objects[k]? = some pre)
    (hSl : ∀ s c, obj.slotCap s = some c →
      ∃ c', pre.slotCap s = some c' ∧ c'.target = c.target ∧ c'.freeIndex ≤ c.freeIndex)
    (hUo : ∀ ut, obj ≠ .untyped ut) (hOwn : ∀ p, obj.ownsPage p → ownedPage st p) :
    requiredFrom st st' ∧ pagesFrom st st' := by
  refine ⟨?_, ?_⟩
  · rintro a ⟨r, cap, oid, ut, hc, ht, ho, hd, h1, h2⟩
    have hNe : oid ≠ k := fun e => by
      rw [e, storeObject_objects_eq _ _ _ _ hInv hS] at ho; cases ho; exact hUo ut rfl
    rw [storeObject_objects_ne _ _ _ _ _ hNe hInv hS] at ho
    rw [SystemState.slotCapAt_storeObject hInv hS] at hc
    split at hc
    · next e =>
      obtain ⟨c', hc', hT, hF⟩ := hSl _ _ hc
      rw [← SystemState.slotCapAt_of_object (e ▸ hPre)] at hc'
      exact ⟨r, c', oid, ut, hc', hT.trans ht, ho, hd, by omega, h2⟩
    · exact ⟨r, cap, oid, ut, hc, ht, ho, hd, h1, h2⟩
  · rintro a ⟨oid, o, p, ho, hp, hw⟩
    by_cases e : oid = k
    · subst e
      rw [storeObject_objects_eq _ _ _ _ hInv hS] at ho; cases ho
      obtain ⟨oid', o', ho', hp'⟩ := hOwn p hp
      exact ⟨oid', o', p, ho', hp', hw⟩
    · rw [storeObject_objects_ne _ _ _ _ _ e hInv hS] at ho
      exact ⟨oid, o, p, ho, hp, hw⟩

/-- **A store of an object holding no slot and no region, each of whose pages
some object before it owns, requires no new byte and owns no new page.** -/
theorem requiredFrom_pagesFrom_of_storeObject {k : SeLe4n.ObjId} {obj pre : KernelObject}
    (hInv : st.objects.invExt) (hS : storeObject k obj st = .ok ((), st'))
    (hPre : st.objects[k]? = some pre) (hSl : ∀ s, obj.slotCap s = pre.slotCap s)
    (hUo : ∀ ut, obj ≠ .untyped ut) (hOwn : ∀ p, obj.ownsPage p → ownedPage st p) :
    requiredFrom st st' ∧ pagesFrom st st' :=
  requiredFrom_pagesFrom_of_storeObject_caps hInv hS hPre
    (fun s c h => ⟨c, (hSl s).symm.trans h, rfl, Nat.le_refl _⟩) hUo hOwn

/-- An object's own page is a page the state owns. -/
theorem ownedPage_of_object {oid : SeLe4n.ObjId} {o : KernelObject} {p : SeLe4n.PAddr}
    (h : st.objects[oid]? = some o) (hp : o.ownsPage p) : ownedPage st p := ⟨oid, o, h, hp⟩

/-- **The table page a walk names is a page the state owns**: the root's own
page, or a page table's. -/
theorem ownedPage_of_tablePageAt {rootId : SeLe4n.ObjId} {level index : Nat} {p : SeLe4n.PAddr}
    (h : Architecture.tablePageAt? st rootId level index = some p) : ownedPage st p := by
  unfold Architecture.tablePageAt? at h
  split at h
  · cases hR : st.getVSpaceRoot? rootId with
    | none => rw [hR] at h; cases h
    | some r =>
      rw [hR] at h
      exact ⟨rootId, .vspaceRoot r, (SystemState.getVSpaceRoot?_eq_some_iff st rootId r).mp hR,
        .inl h⟩
  · split at h
    · cases h
    · cases hT : st.getPageTable? ⟨Architecture.walkTable st rootId level index⟩ with
      | none => rw [hT] at h; cases h
      | some t =>
        rw [hT] at h; cases h
        exact ⟨_, .pageTable t, (SystemState.getPageTable?_eq_some_iff st _ t).mp hT, rfl⟩

/-- **A word stored at most a page less a word past an owned page's base lands
in that page**, the offset taken in machine words. -/
theorem objectPage_of_store {p a : SeLe4n.PAddr} {off : UInt64} (hp : ownedPage st p)
    (hoff : off.toNat + 8 ≤ SeLe4n.pageBytes)
    (h1 : (SeLe4n.PAddr.ofWord (p.word + off)).toNat ≤ a.toNat)
    (h2 : a.toNat < (SeLe4n.PAddr.ofWord (p.word + off)).toNat + 8) : st.objectPage a := by
  obtain ⟨oid, o, ho, hown⟩ := hp
  refine ⟨oid, o, p, ho, hown, ?_⟩
  have hq : (SeLe4n.PAddr.ofWord (p.word + off)).toNat = (p.word + off).toNat := rfl
  have ha : a.word.toNat = a.toNat := rfl
  rw [hq] at h1 h2
  have hpb : SeLe4n.pageBytes = 4096 := rfl
  rw [hpb] at hoff ⊢
  rw [UInt64.toNat_add] at h1 h2
  rw [UInt64.toNat_sub, ha]
  have := p.word.toNat_lt_size
  have := a.word.toNat_lt_size
  simp only [UInt64.size] at *
  omega

/-- A table entry's eight bytes lie in its table's page. -/
theorem tableEntryOffset_le (i : Nat) : ((i.toUInt64 % 512) * 8).toNat + 8 ≤ SeLe4n.pageBytes := by
  have h : (i.toUInt64 % 512).toNat < 512 := by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide)
  rw [UInt64.toNat_mul]
  show (_ * 8) % 2 ^ 64 + 8 ≤ 4096
  omega

/-- **A descriptor store at an entry of an owned table page stores into that
page alone.** -/
theorem objectPage_of_tableEntryStore {p a : SeLe4n.PAddr} {i : Nat} {d : UInt64}
    (hp : ownedPage st p)
    (hs : (Architecture.PhysicalWrite.storeDescriptor (Architecture.tableEntryAddress p i) d).stores a) :
    st.objectPage a := by
  obtain ⟨q, v, hq, h1, h2⟩ := hs
  simp only [Architecture.PhysicalWrite.storedWord?, Option.some.injEq, Prod.mk.injEq] at hq
  obtain ⟨rfl, -⟩ := hq
  exact objectPage_of_store hp (tableEntryOffset_le i) h1 h2

end SeLe4n.Kernel

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- A top-level entry write keeps the root's table page. -/
theorem tableBase_withTopEntry (root : VSpaceRoot) (j : Nat) (d e : UInt64) :
    (root.withTopEntry j d e).tableBase = root.tableBase := by
  have h1 : (root.withTopEntry j d e).tableBased = root.tableBased := by
    simp only [VSpaceRoot.withTopEntry]
  have h2 : (root.withTopEntry j d e).tableBaseWord = root.tableBaseWord := by
    simp only [VSpaceRoot.withTopEntry]
  unfold VSpaceRoot.tableBase; rw [h1, h2]

/-- A top-level entry write keeps the root's translations. -/
theorem lookup_withTopEntry (root : VSpaceRoot) (j : Nat) (d e : UInt64) (v : SeLe4n.VAddr) :
    (root.withTopEntry j d e).lookup v = root.lookup v := by
  unfold VSpaceRoot.lookup; rw [Architecture.mappings_withTopEntry]

/-- A top-level entry write keeps the pages the root owns. -/
theorem ownsPage_withTopEntry {root : VSpaceRoot} {j : Nat} {d e : UInt64} {p : SeLe4n.PAddr}
    (hp : KernelObject.ownsPage (.vspaceRoot (root.withTopEntry j d e)) p) :
    KernelObject.ownsPage (.vspaceRoot root) p := by
  simp only [KernelObject.ownsPage, tableBase_withTopEntry, lookup_withTopEntry] at hp ⊢
  exact hp

/-- An entry write keeps the page a table owns. -/
theorem ownsPage_withEntry {t : PageTableObject} {j : Nat} {d e : UInt64} {p : SeLe4n.PAddr}
    (hp : KernelObject.ownsPage (.pageTable (t.withEntry j d e)) p) :
    KernelObject.ownsPage (.pageTable t) p := by
  have h : (t.withEntry j d e).base = t.base := by simp only [PageTableObject.withEntry]
  simp only [KernelObject.ownsPage, h] at hp ⊢
  exact hp

end SeLe4n.Kernel

namespace SeLe4n.Kernel

open SeLe4n.Model

variable {st : SystemState}

/-- **A mapping's pages are the root's and the page it maps.** -/
theorem ownsPage_mapPage {root root' : VSpaceRoot} {vaddr : SeLe4n.VAddr} {paddr p : SeLe4n.PAddr}
    {perms : PagePermissions} (hMap : root.mapPage vaddr paddr perms = some root')
    (hp : KernelObject.ownsPage (.vspaceRoot root') p) :
    KernelObject.ownsPage (.vspaceRoot root) p ∨ p = paddr := by
  have hT : root'.tableBase = root.tableBase := by
    rw [VSpaceRoot.mapPage_eq_some hMap]
    have h1 : ((root.withMappings (·.insert vaddr (paddr, perms))).withEpochs
        (·.erase vaddr)).tableBased = root.tableBased := by
      simp only [VSpaceRoot.withMappings, VSpaceRoot.withEpochs]
    have h2 : ((root.withMappings (·.insert vaddr (paddr, perms))).withEpochs
        (·.erase vaddr)).tableBaseWord = root.tableBaseWord := by
      simp only [VSpaceRoot.withMappings, VSpaceRoot.withEpochs]
    unfold VSpaceRoot.tableBase; rw [h1, h2]
  rcases hp with hp | ⟨v, pr, hv⟩
  · exact .inl (.inl (hT ▸ hp))
  · by_cases e : vaddr = v
    · subst e
      rw [VSpaceRoot.lookup_mapPage_eq _ _ _ _ _ hMap] at hv
      cases hv; exact .inr rfl
    · rw [VSpaceRoot.lookup_mapPage_ne _ _ _ _ _ _ e hMap] at hv
      exact .inl (.inr ⟨v, pr, hv⟩)

/-- **The descriptor store a map records lands in an owned table page.** -/
theorem objectPage_of_descriptorStore {rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr} {d : UInt64}
    {w : Architecture.PhysicalWrite} (hw : w ∈ (Architecture.descriptorStore? st rootId vaddr d).toList)
    (a : SeLe4n.PAddr) (hs : w.stores a) : st.objectPage a := by
  unfold Architecture.descriptorStore? at hw
  cases hT : Architecture.tablePageAt? st rootId 3 (PageTableSlot.indexOf 3 vaddr) with
  | none => rw [hT] at hw; cases hw
  | some l3 =>
    rw [hT] at hw
    simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hw
    subst hw
    exact objectPage_of_tableEntryStore (ownedPage_of_tablePageAt hT) hs

end SeLe4n.Kernel

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **The checked map with its shootdown owes what the map owes**: the flush,
the round and the fill record no physical write. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_pending
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions) (st st' : SystemState)
    (hStep : Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec asid vaddr
      paddr perms st = .ok ((), st')) :
    ∃ stB, Architecture.vspaceMapPage asid vaddr paddr perms st = .ok ((), stB) ∧
      st'.pendingPhysicalWrites = stB.pendingPhysicalWrites := by
  unfold Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore at hStep
  cases hS : Architecture.vspaceMapPageCheckedWithShootdownFromState ec asid vaddr paddr
      perms st with
  | error e => rw [hS] at hStep; cases hStep
  | ok pr =>
    obtain ⟨u, stM⟩ := pr; cases u
    rw [hS] at hStep
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
    have hTail : st'.pendingPhysicalWrites = stM.pendingPhysicalWrites := by
      subst hStep
      unfold Architecture.tlbFillOnCore Architecture.drainInitiatorPerCoreView
      split
      · rfl
      · unfold Architecture.tlbInsertOnCore
        split <;> rfl
    unfold Architecture.vspaceMapPageCheckedWithShootdownFromState at hS
    dsimp only at hS
    cases hF : Architecture.vspaceMapPageCheckedWithFlushFromState asid vaddr paddr perms st with
    | error e => rw [hF] at hS; cases hS
    | ok pr2 =>
      obtain ⟨u2, stF⟩ := pr2; cases u2
      rw [hF] at hS
      simp only at hS
      have hRound : stM.pendingPhysicalWrites = stF.pendingPhysicalWrites := by
        split at hS
        · rw [Architecture.withShootdownRound_total] at hS
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
          subst hS
          rfl
        · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
          subst hS; rfl
      unfold Architecture.vspaceMapPageCheckedWithFlushFromState at hF
      split at hF
      · cases hF
      · split at hF
        · cases hF
        · split at hF
          · cases hF
          · unfold Architecture.vspaceMapPageWithFlush at hF
            cases hB : Architecture.vspaceMapPage asid vaddr paddr perms st with
            | error e => rw [hB] at hF; cases hF
            | ok pr3 =>
              obtain ⟨u3, stB⟩ := pr3; cases u3
              rw [hB] at hF
              simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hF
              subst hF
              exact ⟨stB, rfl, hTail.trans (hRound.trans rfl)⟩

end SeLe4n.Kernel

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **A slot an insert fills holds the inserted capability or what it held.** -/
theorem CNode_lookup_insert_some {cn : CNode} {slot s : SeLe4n.Slot} {cap c : Capability}
    (h : (cn.insert slot cap).lookup s = some c) : (s = slot ∧ c = cap) ∨ cn.lookup s = some c := by
  by_cases hA : cn.slotAddressable slot
  · by_cases e : slot = s
    · subst e
      left
      have : (cn.insert slot cap).slots.get? slot = some c := h
      rw [CNode.insert_slots_of_addressable cn slot cap hA,
        SeLe4n.GhostMap.get?_insert_self] at this
      cases this; exact ⟨rfl, rfl⟩
    · right
      have : (cn.insert slot cap).slots.get? s = some c := h
      rw [CNode.insert_slots_of_addressable cn slot cap hA,
        SeLe4n.GhostMap.get?_insert_ne _ _ e] at this
      exact this
  · rw [CNode.insert_eq_self_of_not_addressable cn slot cap hA] at h
    exact .inr h

end SeLe4n.Kernel

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **An unmap's root owns no page the root did not.** -/
theorem ownsPage_unmapPage {root : VSpaceRoot} {vaddr : SeLe4n.VAddr} {p : SeLe4n.PAddr}
    (hp : KernelObject.ownsPage (.vspaceRoot (root.unmapPage vaddr)) p) :
    KernelObject.ownsPage (.vspaceRoot root) p := by
  rcases hp with hp | ⟨v, pr, hv⟩
  · exact .inl (by simpa only [VSpaceRoot.unmapPage_tableBase] using hp)
  · by_cases e : vaddr = v
    · subst e; rw [VSpaceRoot.lookup_unmapPage_eq_none] at hv; cases hv
    · rw [VSpaceRoot.lookup_unmapPage_ne _ _ _ e] at hv
      exact .inr ⟨v, pr, hv⟩

end SeLe4n.Kernel

namespace SeLe4n.Kernel

open SeLe4n.Model

variable {st : SystemState}

/-- **A table-descriptor store at an entry of an owned table page stores into
that page alone.** -/
theorem objectPage_of_tableDescriptorStore {p a : SeLe4n.PAddr} {i : Nat} {d : UInt64}
    (hp : ownedPage st p)
    (hs : (Architecture.PhysicalWrite.storeTableDescriptor
      (Architecture.tableEntryAddress p i) d).stores a) :
    st.objectPage a := by
  obtain ⟨q, v, hq, h1, h2⟩ := hs
  simp only [Architecture.PhysicalWrite.storedWord?, Option.some.injEq, Prod.mk.injEq] at hq
  obtain ⟨rfl, -⟩ := hq
  exact objectPage_of_store hp (tableEntryOffset_le i) h1 h2

/-- **The table-descriptor store an install records lands in an owned table
page.** -/
theorem objectPage_of_slotStore {rootId : SeLe4n.ObjId} {level index : Nat} {d : UInt64}
    {w : Architecture.PhysicalWrite}
    (hw : w ∈ (Architecture.slotStore? st rootId level index d).toList)
    (a : SeLe4n.PAddr) (hs : w.stores a) : st.objectPage a := by
  unfold Architecture.slotStore? at hw
  cases hT : Architecture.tablePageAt? st rootId (level - 1) (index >>> 9) with
  | none => rw [hT] at hw; cases hw
  | some l =>
    rw [hT] at hw
    simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hw
    subst hw
    exact objectPage_of_tableDescriptorStore (ownedPage_of_tablePageAt hT) hs

end SeLe4n.Kernel

namespace SeLe4n.Model.SystemState.PageStep

open SeLe4n.Kernel

variable {H : Prop} {st st' : SystemState}

/-- **A store of an object holding no slot and no region, owning only pages
owned before, recording nothing: its page step.** -/
theorem storeObject_pages {k : SeLe4n.ObjId} {obj pre : KernelObject}
    (hInv : st.objects.invExt) (hS : SeLe4n.Model.storeObject k obj st = .ok ((), st'))
    (hPre : st.objects[k]? = some pre) (hSl : ∀ s, obj.slotCap s = pre.slotCap s)
    (hUo : ∀ ut, obj ≠ .untyped ut) (hOwn : ∀ p, obj.ownsPage p → ownedPage st p) :
    PageStep H st st' :=
  let ⟨hR, hP⟩ := requiredFrom_pagesFrom_of_storeObject hInv hS hPre hSl hUo hOwn
  of_kept hR hP (storeObject_pendingPhysicalWrites_eq _ _ _ _ hS)

/-- **Recording stores into pages the state owns: its page step.** -/
theorem recordPhysicalWrites {ws : List Architecture.PhysicalWrite}
    (hC : ∀ w ∈ ws, ∀ a, w.stores a → st.objectPage a) :
    PageStep H st (Architecture.recordPhysicalWrites st ws) :=
  of_stores (requiredFrom_of_objects_eq (Architecture.recordPhysicalWrites_objects _ _))
    (pagesFrom_of_objects_eq (Architecture.recordPhysicalWrites_objects _ _))
    (Architecture.recordPhysicalWrites_pending _ _) hC

/-- **A table entry write: its page step**: the root or table it rewrites keeps
its pages. -/
theorem writeSlotEntry {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    (hInv : st.objects.invExt)
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st')) :
    PageStep H st st' := by
  rcases Architecture.writeSlotEntry_cases h with rfl | ⟨root, -, hR, hS⟩ | ⟨t, -, -, hT, hS⟩
  · exact refl _
  · exact storeObject_pages (obj := .vspaceRoot (root.withTopEntry index d e)) hInv hS hR
      (fun _ => by simp only [KernelObject.slotCap]) (fun _ e => by cases e)
      fun p hp => ⟨rootId, _, hR, ownsPage_withTopEntry hp⟩
  · exact storeObject_pages (obj := .pageTable (t.withEntry index d e)) hInv hS hT
      (fun _ => by simp only [KernelObject.slotCap]) (fun _ e => by cases e)
      fun p hp => ⟨_, _, hT, ownsPage_withEntry hp⟩

/-- **A map: its page step**, given that the page it maps is owned: it records
the descriptor store into the leaf's table page, stores the root with the new
translation and writes the leaf entry. -/
theorem vspaceMapPage {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {paddr : SeLe4n.PAddr}
    {perms : PagePermissions} (hInv : st.objects.invExt) (hOwn : ownedPage st paddr)
    (h : Architecture.vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    PageStep H st st' := by
  unfold Architecture.vspaceMapPage at h
  cases hRes : Architecture.resolveAsidRoot st asid with
  | none => rw [hRes] at h; cases h
  | some pr =>
    obtain ⟨rootId, root⟩ := pr
    rw [hRes] at h
    simp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hMp : root.mapPageFresh (Architecture.leafDescriptorAt st rootId vaddr) vaddr paddr
            perms with
        | none => rw [hMp] at h; cases h
        | some root' =>
          rw [hMp] at h
          simp only at h
          obtain ⟨s1, hS, hWE⟩ := Architecture.storeThenWriteEntry_ok h
          have hR := (Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hRes).2.1
          have hRec := recordPhysicalWrites (H := H) (st := st)
            (ws := (Architecture.descriptorStore? st rootId vaddr
              (Architecture.userPageDescriptorValue paddr perms)).toList)
            fun w hw a hs => objectPage_of_descriptorStore hw a hs
          have hI0 : (Architecture.recordPhysicalWrites st (Architecture.descriptorStore? st rootId
              vaddr (Architecture.userPageDescriptorValue paddr perms)).toList).objects.invExt := by
            rw [Architecture.recordPhysicalWrites_objects]; exact hInv
          have hS1 := storeObject_pages (H := H) (obj := .vspaceRoot root') hI0 hS
            (by rw [Architecture.recordPhysicalWrites_objects]; exact hR)
            (fun _ => by simp only [KernelObject.slotCap]) (fun _ e => by cases e)
            fun p hp => by
              rcases ownsPage_mapPage (Architecture.mapPage_of_mapPageFresh hMp) hp with hp | rfl
              · exact ⟨rootId, _, by rw [Architecture.recordPhysicalWrites_objects]; exact hR, hp⟩
              · obtain ⟨oid, o, ho, hp⟩ := hOwn
                exact ⟨oid, o, by rw [Architecture.recordPhysicalWrites_objects]; exact ho, hp⟩
          exact hRec.trans (hS1.trans (writeSlotEntry
            (storeObject_preserves_objects_invExt _ _ _ _ hI0 hS) hWE))

/-- **The frame tag: its page step**: the root's epoch store, the leaf entry's
second word and the frame's epoch store each keep the pages owned. -/
theorem tagFrameMapping {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {frameId : SeLe4n.ObjId}
    {perms : PagePermissions} {e : UInt64} (hInv : st.objects.invExt)
    (h : SeLe4n.Kernel.tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) :
    PageStep H st st' := by
  obtain ⟨f, rootId, root, st1, stW, -, hRo, hFo, hNe, -, h1, hW, h2, hI1, hIW, hFW⟩ :=
    tagFrameMapping_ok_objects _ _ _ hInv h
  have hS1 := storeObject_pages (H := H)
    (obj := .vspaceRoot (root.withEpochs (·.insert vaddr (f.mapEpoch + 1)))) hInv h1 hRo
    (fun _ => by simp only [KernelObject.slotCap]) (fun _ e => by cases e)
    fun p hp => ⟨rootId, _, hRo, by
      simpa only [KernelObject.ownsPage, VSpaceRoot.tableBase_withEpochs, VSpaceRoot.lookup,
        VSpaceRoot.mappings_withEpochs] using hp⟩
  have hSW := writeSlotEntry (H := H) hI1 hW
  have hS2 := storeObject_pages (H := H) (st := stW) hIW h2 hFW
    (fun _ => by simp only [KernelObject.slotCap]) (fun _ e => by cases e)
    fun p hp => ⟨frameId, _, hFW, hp⟩
  exact hS1.trans (hSW.trans hS2)

/-- **A capability's mapping record rewritten in its slot: its page step**:
the capability keeps its target and its free index. -/
theorem cnodeWithMapping {k : SeLe4n.ObjId} {cn : CNode} {s : SeLe4n.Slot} {cap : Capability}
    {m : Option FrameMapping} (hInv : st.objects.invExt) (hCn : st.getCNode? k = some cn)
    (hLk : cn.lookup s = some cap)
    (hS : SeLe4n.Model.storeObject k (.cnode (cn.insert s (cap.withMapping m))) st = .ok ((), st')) :
    PageStep H st st' := by
  have hPre := (SystemState.getCNode?_eq_some_iff st _ cn).mp hCn
  obtain ⟨hR, hP⟩ := requiredFrom_pagesFrom_of_storeObject_caps hInv hS hPre
    (fun s' c hc => by
      simp only [KernelObject.slotCap] at hc ⊢
      rcases CNode_lookup_insert_some hc with ⟨rfl, rfl⟩ | hc
      · exact ⟨cap, hLk, by simp, by simp⟩
      · exact ⟨c, hc, rfl, Nat.le_refl _⟩)
    (fun _ e => by cases e) (fun p hp => by cases hp)
  exact of_kept hR hP (storeObject_pendingPhysicalWrites_eq _ _ _ _ hS)

/-- **Recording a frame's mapping on its capability: its page step.** -/
theorem cspaceRecordFrameMapping {addr : CSpaceAddr} {m : FrameMapping}
    (hInv : st.objects.invExt)
    (h : SeLe4n.Kernel.cspaceRecordFrameMapping addr m st = .ok ((), st')) :
    PageStep H st st' :=
  let ⟨_, _, hCn, hLk, hS⟩ := cspaceRecordFrameMapping_ok_decompose _ _ st st' h
  cnodeWithMapping hInv hCn hLk hS

/-- **Dropping a frame's mapping record from its capability: its page step.** -/
theorem cspaceClearFrameMapping {addr : CSpaceAddr} (hInv : st.objects.invExt)
    (h : SeLe4n.Kernel.cspaceClearFrameMapping addr st = .ok ((), st')) :
    PageStep H st st' :=
  let ⟨_, _, hCn, hLk, hS⟩ := cspaceClearFrameMapping_ok_decompose _ st st' h
  cnodeWithMapping hInv hCn hLk hS

/-- **An unmap: its page step**: it records the leaf's descriptor store, stores
the root without the translation and clears the leaf entry; the TLB, the
shootdown round and the instruction-cache record write no object and record
no physical write. -/
theorem unmapPageState {ec : Concurrency.CoreId} {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    (hInv : st.objects.invExt) : PageStep H st (SeLe4n.Kernel.unmapPageState ec asid vaddr st) := by
  unfold SeLe4n.Kernel.unmapPageState
  cases hR : Architecture.resolveAsidRoot st asid with
  | none => exact refl _
  | some pr =>
    obtain ⟨rootId, root⟩ := pr
    simp only
    split
    · exact refl _
    · have hRo := (Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hR).2.1
      have hRec := recordPhysicalWrites (H := H) (st := st)
        (ws := (Architecture.descriptorStore? st rootId vaddr 0).toList)
        fun w hw a hs => objectPage_of_descriptorStore hw a hs
      have hI0 : (Architecture.recordPhysicalWrites st
          (Architecture.descriptorStore? st rootId vaddr 0).toList).objects.invExt := by
        rw [Architecture.recordPhysicalWrites_objects]; exact hInv
      have hS := storeObject_eq_storeObjectState rootId (.vspaceRoot (root.unmapPage vaddr))
        (Architecture.recordPhysicalWrites st (Architecture.descriptorStore? st rootId vaddr 0).toList)
      have hS1 := storeObject_pages (H := H) hI0 hS
        (by rw [Architecture.recordPhysicalWrites_objects]; exact hRo)
        (fun _ => by simp only [KernelObject.slotCap]) (fun _ e => by cases e)
        fun p hp => ⟨rootId, _, by rw [Architecture.recordPhysicalWrites_objects]; exact hRo,
          ownsPage_unmapPage hp⟩
      have hW := writeSlotEntry (H := H)
        (storeObject_preserves_objects_invExt _ _ _ _ hI0 hS)
        (Architecture.writeSlotEntry_eq_state rootId 4 (Architecture.leafEntryIndex vaddr) 0 0 _)
      generalize Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr) 0 0
        _ = X at hW ⊢
      refine hRec.trans (hS1.trans (hW.trans (of_objects_eq ?_ ?_))) <;> split <;> rfl

/-- **The live pages' teardown: its page step**, one unmap at a time. -/
theorem unmapLivePagesState {ec : Concurrency.CoreId} :
    ∀ (ps : List MappedPage) {st : SystemState}, st.objects.invExt →
      PageStep H st (SeLe4n.Kernel.unmapLivePagesState ec ps st)
  | [], _, _ => refl _
  | p :: rest, st, hInv => by
    unfold SeLe4n.Kernel.unmapLivePagesState
    split
    · next hL =>
      obtain ⟨rootId, root, hR, hT⟩ := mappedPageLive_unmapPage hL
      have hI1 := (vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_frame ec p.asid p.vaddr st _ hInv
        (vspaceUnmap_eq_unmapPageState ec p.asid p.vaddr st rootId root hR hT)).1
      exact (unmapPageState hInv).trans (unmapLivePagesState rest hI1)
    · exact unmapLivePagesState rest hInv

/-- **The instruction-page unify: its page step**: it records a unify, which
stores no byte. -/
theorem vspaceUnifyInstructionPage {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    (h : Architecture.vspaceUnifyInstructionPage asid vaddr st = .ok ((), st')) :
    PageStep H st st' := by
  unfold Architecture.vspaceUnifyInstructionPage at h
  split at h
  · cases h
  · split at h
    · cases h
    · next paddr _ _ =>
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
      subst h
      refine of_objects_eq (st' := Architecture.icInvalidateBroadcast st _ _) rfl rfl |>.trans
        (recordPhysicalWrites fun w hw a hs => ?_)
      simp only [List.mem_singleton] at hw
      subst hw
      obtain ⟨q, v, hq, -⟩ := hs
      simp [Architecture.PhysicalWrite.storedWord?] at hq

/-- **A table install: its page step**: the table keeps its page, the
descriptor store lands in the parent's table page, and the entry write keeps
every page. -/
theorem pageTableMap {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    (hInv : st.objects.invExt)
    (h : Architecture.pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    PageStep H st st' := by
  obtain ⟨table, root, level, st1, hT, -, -, -, -, -, hS1, hW⟩ :=
    Architecture.pageTableMap_ok tableId rootId vaddr st st' h
  have hTo := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT
  have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hInv hS1
  have h1 := storeObject_pages (H := H) hInv hS1 hTo
    (fun _ => by simp only [KernelObject.slotCap]) (fun _ e => by cases e)
    fun p hp => ⟨tableId, _, hTo, by
      simpa only [KernelObject.ownsPage, PageTableObject.installedAt] using hp⟩
  have h2 := recordPhysicalWrites (H := H) (st := st1)
    (ws := (Architecture.slotStore? st1 rootId level (PageTableSlot.indexOf level vaddr)
      (Architecture.tableDescriptorValue table.base)).toList)
    fun w hw a hs => objectPage_of_slotStore hw a hs
  exact h1.trans (h2.trans (writeSlotEntry
    (by rw [Architecture.recordPhysicalWrites_objects]; exact hI1) hW))

/-- **An ASID entry write: its page step**: it rewrites an ASID pool, which owns
no page and holds no slot. -/
theorem withAsidEntry {a : SeLe4n.ASID} {w : UInt64} :
    PageStep H st (SystemState.withAsidEntry st a w) := by
  have hK : st.mappingFactsKept (SystemState.withAsidEntry st a w) := fun k => by
    rcases SystemState.withAsidEntry_objects st a w k with h | ⟨⟨p, hp⟩, ⟨p', hp'⟩⟩
    · exact .inl h
    · have hne : (KernelObject.asidPool p').objectType ≠ KernelObjectType.cnode := by
        simp [KernelObject.objectType]
      exact .inr ⟨_, _, hp, hp', rfl, hne, rfl, rfl⟩
  refine of_mappingFactsKept hK ?_
  rcases SystemState.withAsidEntry_cases st a w with h | ⟨_, _, _, _, _, _, h⟩ <;> rw [h]; rfl

end SeLe4n.Model.SystemState.PageStep
