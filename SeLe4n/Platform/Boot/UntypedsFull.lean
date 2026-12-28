-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Platform.Boot.RootServer

/-!
# The boot hands its untyped capabilities out fully used (WS-UC UC8)

seL4's boot writes every untyped capability it makes with the largest free
index its size allows (`MAX_FREE_INDEX` in `create_untypeds_for_region`), so
the first retype through it finds no child, resets the untyped, and clears the
region before it carves: memory the boot handed out as untyped is never handed
to a user unread.  The configuration here describes the boot's capabilities,
and this stage, run before the linking, sets each one that names an untyped
full (`untypedSourceSetFull`, seL4's `setUntypedCapAsFull`), slot by slot over
the slots the linking reads (`bootLinkOrder`).  It writes free indices alone.
-/

namespace SeLe4n.Platform.Boot

open SeLe4n.Model
open SeLe4n.Kernel

/-- One slot of the pass: the capability there, set full if it names an
untyped; an empty slot, or one in no CNode, is left as it is. -/
@[inline] def bootUntypedFullAt (st : SystemState) (r : SlotRef) : SystemState :=
  match SystemState.lookupSlotCap st r with
  | some cap => untypedSourceSetFull st r cap
  | none => st

/-- **The pass over a list of slots**, each set full in turn. -/
def markUntypedsFull (st : SystemState) (rs : List SlotRef) : SystemState :=
  rs.foldl bootUntypedFullAt st

/-- A property every free-index write keeps on well-formed stores is kept by
the pass. -/
theorem markUntypedsFull_induct (P : SystemState → Prop)
    (h : ∀ st addr idx, st.objects.invExt → P st → P (setCapFreeIndex st addr idx)) :
    ∀ (rs : List SlotRef) (st : SystemState), st.objects.invExt → P st →
      P (markUntypedsFull st rs) ∧ (markUntypedsFull st rs).objects.invExt := by
  intro rs
  induction rs with
  | nil => intro st hInv hP; exact ⟨hP, hInv⟩
  | cons r rest ih =>
    intro st hInv hP
    show P (markUntypedsFull (bootUntypedFullAt st r) rest) ∧ _
    apply ih
    · unfold bootUntypedFullAt; split
      · exact untypedSourceSetFull_of (P := fun s => s.objects.invExt) hInv
          (fun _ => setCapFreeIndex_preserves_objects_invExt hInv)
      · exact hInv
    · unfold bootUntypedFullAt; split
      · exact untypedSourceSetFull_of (P := P) hP (fun idx => h st _ idx hInv hP)
      · exact hP

/-- A free-index write keeps every table's well-formedness: it is the store
of the CNode it rewrites, or nothing. -/
theorem setCapFreeIndex_preserves_allTablesInvExtK {st : SystemState} {addr : CSpaceAddr}
    {idx : Nat} (hAll : st.allTablesInvExtK) : (setCapFreeIndex st addr idx).allTablesInvExtK := by
  cases hO : st.objects[addr.cnode]? with
  | none => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]; exact hAll
  | some o =>
    cases o with
    | cnode cn =>
      exact storeObject_preserves_allTablesInvExtK _ _ _ _ hAll (setCapFreeIndex_eq_storeObject hO)
    | _ => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]; exact hAll

/-! ### What a free-index write keeps -/

/-- `cn'` is `cn` with free indices rewritten: the same radix, the same links,
and in every slot the capability `cn` holds but for its free index. -/
def CNode.FreeIndexVariant (cn' cn : CNode) : Prop :=
  cn'.radixWidth = cn.radixWidth ∧ cn'.links = cn.links ∧
    ∀ s, (cn'.lookup s).map (·.withFreeIndexWord 0) = (cn.lookup s).map (·.withFreeIndexWord 0)

theorem CNode.FreeIndexVariant.refl (cn : CNode) : CNode.FreeIndexVariant cn cn :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem CNode.FreeIndexVariant.trans {a b c : CNode} (h₂ : CNode.FreeIndexVariant c b)
    (h₁ : CNode.FreeIndexVariant b a) : CNode.FreeIndexVariant c a :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, fun s => (h₂.2.2 s).trans (h₁.2.2 s)⟩

theorem CNode.FreeIndexVariant.setFreeIndex (cn : CNode) (slot : SeLe4n.Slot) (idx : Nat) :
    CNode.FreeIndexVariant (cn.setFreeIndex slot idx) cn := by
  refine ⟨CNode.setFreeIndex_radixWidth _ _ _, ?_, fun s => ?_⟩
  · unfold CNode.setFreeIndex; cases cn.lookup slot <;> simp
  · by_cases e : slot = s
    · subst e; rw [CNode.lookup_setFreeIndex_self]; cases cn.lookup slot <;> rfl
    · rw [CNode.lookup_setFreeIndex_ne _ _ e]

/-- A capability and its free-index variant agree on every field but the index. -/
theorem Capability.eq_of_withFreeIndexWord_zero {c c' : Capability}
    (h : c'.withFreeIndexWord 0 = c.withFreeIndexWord 0) : c' = c.withFreeIndexWord c'.freeIndexWord := by
  cases c; cases c'
  simp only [Capability.withFreeIndexWord, Capability.mk.injEq] at h ⊢
  simp_all

/-- **`st'` is `st` with free indices rewritten and nothing else**: every field
but the objects is `st`'s, every object but a CNode is where it was, a CNode
is a CNode with the same slots and links (`CNode.derivationVariant`), and every
slot holds the capability it held but for the free index. -/
structure FreeIndexFrame (st' st : SystemState) : Prop where
  fields : st' = { st with objects := st'.objects }
  other : ∀ (oid : SeLe4n.ObjId) (o : KernelObject), (∀ cn, o ≠ KernelObject.cnode cn) →
    (st'.objects[oid]? = some o ↔ st.objects[oid]? = some o)
  cnode : ∀ oid : SeLe4n.ObjId, (∃ cn, st'.objects[oid]? = some (KernelObject.cnode cn)) ↔
    (∃ cn, st.objects[oid]? = some (KernelObject.cnode cn))
  caps : ∀ r : SlotRef, (st'.slotCapAt r).map (·.withFreeIndexWord 0) =
    (st.slotCapAt r).map (·.withFreeIndexWord 0)
  agree : ∀ oid : SeLe4n.ObjId, SystemState.objectAgreesOffDerivationMetadataAt st' st oid
  variant : ∀ (oid : SeLe4n.ObjId) (cn' cn : CNode), st'.objects[oid]? = some (.cnode cn') →
    st.objects[oid]? = some (.cnode cn) → CNode.FreeIndexVariant cn' cn

theorem FreeIndexFrame.refl (st : SystemState) : FreeIndexFrame st st :=
  ⟨rfl, fun _ _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ => rfl,
    fun _ => SystemState.objectAgreesOffDerivationMetadataAt.of_eq rfl,
    fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2; exact .refl _⟩

theorem FreeIndexFrame.trans {st₁ st₂ st₃ : SystemState} (h₂ : FreeIndexFrame st₃ st₂)
    (h₁ : FreeIndexFrame st₂ st₁) : FreeIndexFrame st₃ st₁ := by
  refine ⟨?_, fun oid o ho => (h₂.other oid o ho).trans (h₁.other oid o ho),
    fun oid => (h₂.cnode oid).trans (h₁.cnode oid), fun r => (h₂.caps r).trans (h₁.caps r),
    fun oid => (h₂.agree oid).trans (h₁.agree oid), fun oid c3 c1 h3 h1' => ?_⟩
  · rw [h₂.fields]; conv => lhs; rw [h₁.fields]
  · obtain ⟨c2, h2⟩ := (h₁.cnode oid).mpr ⟨c1, h1'⟩
    exact (h₂.variant oid c3 c2 h3 h2).trans (h₁.variant oid c2 c1 h2 h1')

/-- A free-index write is a store of the CNode it rewrites, which keeps the
index and the kinds, or nothing: every field but the objects is kept. -/
theorem setCapFreeIndex_fields (st : SystemState) (a : CSpaceAddr) (idx : Nat) :
    setCapFreeIndex st a idx = { st with objects := (setCapFreeIndex st a idx).objects } := by
  cases hO : st.objects[a.cnode]? with
  | none => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]
  | some o =>
    cases o with
    | cnode cn =>
      have hS := setCapFreeIndex_eq_storeObject (idx := idx) hO
      unfold storeObject at hS
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
      rw [← hS]
      simp only [hO, Option.isSome_some, ↓reduceIte, storeKeepsKind,
        KernelObject.objectType, BEq.rfl]
    | _ => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]

theorem setCapFreeIndex_freeIndexFrame {st : SystemState} (hInv : st.objects.invExt)
    (a : CSpaceAddr) (idx : Nat) : FreeIndexFrame (setCapFreeIndex st a idx) st := by
  -- off the rewritten CNode every object is kept
  have hNe : ∀ oid, oid ≠ a.cnode → (setCapFreeIndex st a idx).objects[oid]? = st.objects[oid]? :=
    fun oid h => setCapFreeIndex_objects_ne hInv h
  -- where no CNode is, nothing changes
  have hNot : (∀ cn, st.objects[a.cnode]? ≠ some (.cnode cn)) → setCapFreeIndex st a idx = st := by
    intro h
    unfold setCapFreeIndex SystemState.storeCNodeWith
    split
    · next cn e => exact absurd e (h cn)
    · rfl
  refine ⟨setCapFreeIndex_fields st a idx, fun oid o ho => ?_, fun oid => ?_, fun r => ?_,
    setCapFreeIndex_agreesOffDerivationMetadata hInv, fun oid cn' cn h1 h2 => ?_⟩
  · by_cases e : oid = a.cnode
    · subst e
      cases hC : st.objects[a.cnode]? with
      | some o' =>
        cases o' with
        | cnode cn =>
          rw [setCapFreeIndex_objects_self hInv hC]
          constructor
          · intro h; cases h; exact absurd rfl (ho _)
          · intro h; cases h; exact absurd rfl (ho _)
        | _ => rw [hNot (fun cn h => by rw [hC] at h; cases h), hC]
      | none => rw [hNot (fun cn h => by rw [hC] at h; cases h), hC]
    · rw [hNe oid e]
  · by_cases e : oid = a.cnode
    · subst e
      cases hC : st.objects[a.cnode]? with
      | some o' =>
        cases o' with
        | cnode cn =>
          rw [setCapFreeIndex_objects_self hInv hC]
          exact ⟨fun _ => ⟨cn, rfl⟩, fun _ => ⟨_, rfl⟩⟩
        | _ => rw [hNot (fun cn h => by rw [hC] at h; cases h), hC]
      | none => rw [hNot (fun cn h => by rw [hC] at h; cases h), hC]
    · rw [hNe oid e]
  · by_cases e : r.cnode = a.cnode
    · cases hC : st.objects[a.cnode]? with
      | some o' =>
        cases o' with
        | cnode cn =>
          rw [SystemState.slotCapAt_of_object (show st.objects[r.cnode]? = _ by rw [e]; exact hC),
            SystemState.slotCapAt_of_object (show (setCapFreeIndex st a idx).objects[r.cnode]? = _ by
              rw [e]; exact setCapFreeIndex_objects_self hInv hC)]
          show ((cn.setFreeIndex a.slot idx).lookup r.slot).map _ = (cn.lookup r.slot).map _
          by_cases es : a.slot = r.slot
          · rw [← es, CNode.lookup_setFreeIndex_self]
            cases cn.lookup a.slot <;> rfl
          · rw [CNode.lookup_setFreeIndex_ne _ _ es]
        | _ => rw [hNot (fun cn h => by rw [hC] at h; cases h)]
      | none => rw [hNot (fun cn h => by rw [hC] at h; cases h)]
    · rw [SystemState.slotCapAt_eq_bind, SystemState.slotCapAt_eq_bind, hNe _ e]
  · by_cases e : oid = a.cnode
    · subst e
      rw [setCapFreeIndex_objects_self hInv h2] at h1
      cases h1; exact .setFreeIndex _ _ _
    · rw [hNe oid e, h2] at h1; cases h1; exact .refl _

/-- **The pass rewrites free indices and nothing else.** -/
theorem markUntypedsFull_freeIndexFrame (rs : List SlotRef) (st : SystemState)
    (hInv : st.objects.invExt) : FreeIndexFrame (markUntypedsFull st rs) st :=
  (markUntypedsFull_induct (fun s => FreeIndexFrame s st)
    (fun _ a idx hI h => (setCapFreeIndex_freeIndexFrame hI a idx).trans h) rs st hInv
    (FreeIndexFrame.refl st)).1

/-! ### Every untyped capability the pass reaches is full -/

/-- A free-index write leaves every other slot's capability as it was. -/
theorem setCapFreeIndex_slotCapAt_ne {st : SystemState} (hInv : st.objects.invExt)
    {a r : SlotRef} (idx : Nat) (h : r ≠ a) :
    (setCapFreeIndex st a idx).slotCapAt r = st.slotCapAt r := by
  by_cases e : r.cnode = a.cnode
  · cases hC : st.objects[a.cnode]? with
    | some o =>
      cases o with
      | cnode cn =>
        rw [SystemState.slotCapAt_of_object (show st.objects[r.cnode]? = _ by rw [e]; exact hC),
          SystemState.slotCapAt_of_object (show (setCapFreeIndex st a idx).objects[r.cnode]? = _ by
            rw [e]; exact setCapFreeIndex_objects_self hInv hC)]
        exact CNode.lookup_setFreeIndex_ne _ _ (fun es => h (by cases r; cases a; simp_all))
      | _ => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hC]
    | none => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hC]
  · rw [SystemState.slotCapAt_eq_bind, SystemState.slotCapAt_eq_bind,
      setCapFreeIndex_objects_ne hInv e]

/-- A free-frame keeps every untyped. -/
theorem FreeIndexFrame.getUntyped? {st' st : SystemState} (h : FreeIndexFrame st' st) :
    st'.getUntyped? = st.getUntyped? := by
  funext u
  cases h1 : st.getUntyped? u with
  | some ut =>
    have := (SystemState.getUntyped?_eq_some_iff st u ut).mp h1
    exact (SystemState.getUntyped?_eq_some_iff st' u ut).mpr
      ((h.other u _ (fun _ e => by cases e)).mpr this)
  | none =>
    cases h2 : st'.getUntyped? u with
    | none => rfl
    | some ut =>
      have := (SystemState.getUntyped?_eq_some_iff st' u ut).mp h2
      rw [(SystemState.getUntyped?_eq_some_iff st u ut).mpr
        ((h.other u _ (fun _ e => by cases e)).mp this)] at h1
      cases h1

/-- A free-frame keeps every slot's target. -/
theorem FreeIndexFrame.slotTarget {st' st : SystemState} (h : FreeIndexFrame st' st) (r : SlotRef) :
    (st'.slotCapAt r).map Capability.target = (st.slotCapAt r).map Capability.target := by
  have e := congrArg (Option.map Capability.target) (h.caps r)
  simp only [Option.map_map, Function.comp_def] at e
  exact e

/-- Slot `r` holds, if anything naming an untyped, a capability whose free
index is that untyped's size. -/
def untypedCapFullAt (st : SystemState) (r : SlotRef) : Prop :=
  ∀ c u ut, st.slotCapAt r = some c → c.target = .object u → st.getUntyped? u = some ut →
    c.freeIndex = ut.regionSize

/-- One slot of the pass keeps every slot that was full full, and leaves its
own full when its capability, if it names an untyped, sits in a CNode. -/
theorem bootUntypedFullAt_full {st : SystemState} (hInv : st.objects.invExt) (a : SlotRef) :
    (∀ r, untypedCapFullAt st r → untypedCapFullAt (bootUntypedFullAt st a) r) ∧
    ((∀ c u ut, st.slotCapAt a = some c → c.target = .object u → st.getUntyped? u = some ut →
        ∃ cn, st.objects[a.cnode]? = some (.cnode cn)) →
      untypedCapFullAt (bootUntypedFullAt st a) a) := by
  -- the step is the state or one free-index write at `a`
  have hFr : FreeIndexFrame (bootUntypedFullAt st a) st := by
    unfold bootUntypedFullAt; split
    · exact untypedSourceSetFull_of (P := fun s => FreeIndexFrame s st) (.refl st)
        (fun idx => setCapFreeIndex_freeIndexFrame hInv a idx)
    · exact .refl st
  have hU := hFr.getUntyped?
  have hOff : ∀ r, r ≠ a → (bootUntypedFullAt st a).slotCapAt r = st.slotCapAt r := by
    intro r hr
    unfold bootUntypedFullAt; split
    · exact untypedSourceSetFull_of (P := fun s => s.slotCapAt r = st.slotCapAt r) rfl
        (fun idx => setCapFreeIndex_slotCapAt_ne hInv idx hr)
    · rfl
  refine ⟨fun r hr => ?_, fun hIn => ?_⟩
  · by_cases e : r = a
    · subst e
      intro c u ut hc ht hu
      rw [hU] at hu
      -- the slot is written full, or left as it was
      unfold bootUntypedFullAt at hc
      split at hc
      · next cap hL =>
        obtain ⟨cn, hO, hLk⟩ := SystemState.lookupSlotCap_cnode hL
        have hS := SystemState.slotCapAt_of_lookupSlotCap hL
        unfold untypedSourceSetFull at hc
        split at hc
        · next oid hT =>
          split at hc
          · next ut' hut =>
            rw [setCapFreeIndexWord_eq] at hc
            rw [SystemState.slotCapAt_of_object (setCapFreeIndex_objects_self hInv hO)] at hc
            change (cn.setFreeIndex r.slot _).lookup r.slot = some c at hc
            rw [CNode.lookup_setFreeIndex_self, hLk] at hc
            cases hc
            change cap.target = _ at ht
            rw [hT] at ht; cases ht
            rw [hut] at hu; cases hu
            simp only [Capability.withFreeIndex_freeIndex, UntypedObject.regionSizeWord_toNat]
            exact Nat.mod_eq_of_lt (UInt64.toNat_lt _)
          · exact hr c u ut hc ht hu
        · exact hr c u ut hc ht hu
      · exact hr c u ut hc ht hu
    · intro c u ut hc ht hu
      rw [hOff r e] at hc; rw [hU] at hu
      exact hr c u ut hc ht hu
  · intro c u ut hc ht hu
    rw [hU] at hu
    -- the capability at `a` before the step names the same untyped
    obtain ⟨c0, hc0, ht0⟩ : ∃ c0, st.slotCapAt a = some c0 ∧ c0.target = c.target := by
      have e := hFr.slotTarget a
      rw [hc] at e
      cases h0 : st.slotCapAt a with
      | none => rw [h0] at e; cases e
      | some c0 => rw [h0] at e; exact ⟨c0, rfl, (Option.some.inj e).symm⟩
    obtain ⟨cn, hO⟩ := hIn c0 u ut hc0 (ht0.trans ht) hu
    have hL : SystemState.lookupSlotCap st a = some c0 := by
      unfold SystemState.lookupSlotCap SystemState.lookupCNode
      rw [SystemState.slotCapAt_of_object hO] at hc0
      simp only [hO]; exact hc0
    unfold bootUntypedFullAt at hc
    simp only [hL] at hc
    unfold untypedSourceSetFull at hc
    simp only [ht0.trans ht, hu] at hc
    rw [setCapFreeIndexWord_eq,
      SystemState.slotCapAt_of_object (setCapFreeIndex_objects_self hInv hO)] at hc
    change (cn.setFreeIndex a.slot _).lookup a.slot = some c at hc
    have hc0' : cn.lookup a.slot = some c0 := by
      rw [SystemState.slotCapAt_of_object hO] at hc0; exact hc0
    rw [CNode.lookup_setFreeIndex_self, hc0'] at hc
    cases hc
    simp only [Capability.withFreeIndex_freeIndex, UntypedObject.regionSizeWord_toNat]
    exact Nat.mod_eq_of_lt (UInt64.toNat_lt _)

/-- Slot `r`'s capability, if it names an untyped, sits in a CNode. -/
def untypedCapInCNode (st : SystemState) (r : SlotRef) : Prop :=
  ∀ c u ut, st.slotCapAt r = some c → c.target = .object u → st.getUntyped? u = some ut →
    ∃ cn, st.objects[r.cnode]? = some (.cnode cn)

theorem FreeIndexFrame.untypedCapInCNode {st' st : SystemState} (h : FreeIndexFrame st' st)
    {r : SlotRef} (hr : untypedCapInCNode st r) : untypedCapInCNode st' r := by
  intro c u ut hc ht hu
  rw [h.getUntyped?] at hu
  have e := h.slotTarget r
  rw [hc] at e
  cases h0 : st.slotCapAt r with
  | none => rw [h0] at e; cases e
  | some c0 =>
    rw [h0] at e
    exact (h.cnode r.cnode).mpr (hr c0 u ut h0 ((Option.some.inj e).symm.trans ht) hu)

/-- **WS-UC UC8: the pass leaves every untyped capability it reaches full**:
when every slot whose capability names an untyped is listed and sits in a
CNode, every such capability's free index is its untyped's size afterwards. -/
theorem markUntypedsFull_full (rs : List SlotRef) (st : SystemState) (hInv : st.objects.invExt)
    (hIn : ∀ r c u ut, st.slotCapAt r = some c → c.target = .object u →
      st.getUntyped? u = some ut → r ∈ rs ∧ ∃ cn, st.objects[r.cnode]? = some (.cnode cn)) :
    ∀ r, untypedCapFullAt (markUntypedsFull st rs) r := by
  suffices h : ∀ (rs : List SlotRef) (st : SystemState), st.objects.invExt →
      (∀ r ∈ rs, untypedCapInCNode st r) →
      ∀ r, (untypedCapFullAt st r ∨ r ∈ rs) → untypedCapFullAt (markUntypedsFull st rs) r by
    intro r
    refine h rs st hInv (fun r _ c u ut hc ht hu => (hIn r c u ut hc ht hu).2) r ?_
    by_cases hm : r ∈ rs
    · exact .inr hm
    · exact .inl fun c u ut hc ht hu => absurd (hIn r c u ut hc ht hu).1 hm
  intro rs
  induction rs with
  | nil =>
    intro st _ _ r hr
    rcases hr with hr | hr
    · exact hr
    · cases hr
  | cons a rest ih =>
    intro st hInv hC r hr
    show untypedCapFullAt (markUntypedsFull (bootUntypedFullAt st a) rest) r
    have hFr : FreeIndexFrame (bootUntypedFullAt st a) st := by
      unfold bootUntypedFullAt; split
      · exact untypedSourceSetFull_of (P := fun s => FreeIndexFrame s st) (.refl st)
          (fun idx => setCapFreeIndex_freeIndexFrame hInv a idx)
      · exact .refl st
    have hInv' : (bootUntypedFullAt st a).objects.invExt := by
      unfold bootUntypedFullAt; split
      · exact untypedSourceSetFull_of (P := fun s => s.objects.invExt) hInv
          (fun _ => setCapFreeIndex_preserves_objects_invExt hInv)
      · exact hInv
    obtain ⟨hKeep, hSelf⟩ := bootUntypedFullAt_full hInv a
    refine ih _ hInv' (fun r' hr' => hFr.untypedCapInCNode (hC r' (List.mem_cons_of_mem a hr'))) r ?_
    rcases hr with hr | hr
    · exact .inl (hKeep r hr)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl (hSelf (hC r (List.mem_cons_self ..)))
      · exact .inr hr

/-- **WS-UC UC8: the boot stage that hands the configuration's untyped
capabilities out fully used**, run before the linking: every slot the linking
reads (`bootLinkOrder`) whose capability names an untyped has its free index
set to the untyped's size. -/
def markBootUntypedsFull (config : PlatformConfig) (ist : IntermediateState) :
    IntermediateState where
  state := markUntypedsFull ist.state (bootLinkOrder config ist.state)
  hAllTables := (markUntypedsFull_induct SystemState.allTablesInvExtK
    (fun _ _ _ _ h => setCapFreeIndex_preserves_allTablesInvExtK h) _ _
    ist.hAllTables.objects.1 ist.hAllTables).1
  hPerObjectSlots := perObjectSlotsInvariant_holds _
  hLifecycleConsistent := (markUntypedsFull_induct SystemState.bookkeepingAgreesUnbounded
    (fun _ _ _ hInv h => setCapFreeIndex_preserves_bookkeepingAgreesUnbounded hInv h) _ _
    ist.hAllTables.objects.1 ist.hLifecycleConsistent).1

theorem markBootUntypedsFull_state (config : PlatformConfig) (ist : IntermediateState) :
    (markBootUntypedsFull config ist).state =
      markUntypedsFull ist.state (bootLinkOrder config ist.state) := rfl

/-- The stage rewrites free indices and nothing else. -/
theorem markBootUntypedsFull_frame (config : PlatformConfig) (ist : IntermediateState) :
    FreeIndexFrame (markBootUntypedsFull config ist).state ist.state :=
  markUntypedsFull_freeIndexFrame _ _ ist.hAllTables.objects.1

/-- The stage is the state it marked, but for its objects. -/
theorem markBootUntypedsFull_fields (config : PlatformConfig) (ist : IntermediateState) :
    (markBootUntypedsFull config ist).state =
      { ist.state with objects := (markBootUntypedsFull config ist).state.objects } :=
  (markBootUntypedsFull_frame config ist).fields

theorem FreeIndexFrame.getTcb? {st' st : SystemState} (h : FreeIndexFrame st' st) :
    st'.getTcb? = st.getTcb? := by
  funext t
  cases h1 : st.getTcb? t with
  | some tcb =>
    exact (SystemState.getTcb?_eq_some_iff st' t tcb).mpr
      ((h.other _ _ (fun _ e => by cases e)).mpr ((SystemState.getTcb?_eq_some_iff st t tcb).mp h1))
  | none =>
    cases h2 : st'.getTcb? t with
    | none => rfl
    | some tcb =>
      rw [(SystemState.getTcb?_eq_some_iff st t tcb).mpr ((h.other _ _ (fun _ e => by cases e)).mp
        ((SystemState.getTcb?_eq_some_iff st' t tcb).mp h2))] at h1
      cases h1

/-- A free-frame keeps which ids hold an object. -/
theorem FreeIndexFrame.present {st' st : SystemState} (h : FreeIndexFrame st' st)
    (x : SeLe4n.ObjId) : st'.objects[x]? ≠ none ↔ st.objects[x]? ≠ none := by
  have side : ∀ (a b : SystemState), FreeIndexFrame a b ∨ FreeIndexFrame b a →
      a.objects[x]? ≠ none → b.objects[x]? ≠ none := by
    intro a b hab ha
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp ha
    cases o with
    | cnode cn =>
      rcases hab with hab | hab
      · obtain ⟨cn', e⟩ := (hab.cnode x).mp ⟨cn, ho⟩; rw [e]; simp
      · obtain ⟨cn', e⟩ := (hab.cnode x).mpr ⟨cn, ho⟩; rw [e]; simp
    | _ =>
      rcases hab with hab | hab
      · rw [(hab.other x _ (fun _ e => by cases e)).mp ho]; simp
      · rw [(hab.other x _ (fun _ e => by cases e)).mpr ho]; simp
  exact ⟨side st' st (.inl h), side st st' (.inr h)⟩

/-- The stage reads the slots the linking reads, and keeps them. -/
theorem markBootUntypedsFull_bootLinkOrder (config : PlatformConfig) (ist : IntermediateState) :
    bootLinkOrder config (markBootUntypedsFull config ist).state = bootLinkOrder config ist.state := by
  unfold bootLinkOrder rootServerSlotRefs
  rw [(markBootUntypedsFull_frame config ist).getTcb?]

/-! ### Threads and the scheduler: the pass writes neither -/

section Threads
variable (config : PlatformConfig) (ist : IntermediateState)

@[simp] theorem markBootUntypedsFull_scheduler :
    (markBootUntypedsFull config ist).state.scheduler = ist.state.scheduler := by
  rw [markBootUntypedsFull_fields]

@[simp] theorem markBootUntypedsFull_machine :
    (markBootUntypedsFull config ist).state.machine = ist.state.machine := by
  rw [markBootUntypedsFull_fields]

theorem markBootUntypedsFull_getTcb? :
    (markBootUntypedsFull config ist).state.getTcb? = ist.state.getTcb? :=
  (markBootUntypedsFull_frame config ist).getTcb?

theorem markBootUntypedsFull_runLinkOn (c : SeLe4n.Kernel.Concurrency.CoreId)
    (t : SeLe4n.ThreadId) :
    (markBootUntypedsFull config ist).state.runLinkOn c t = ist.state.runLinkOn c t := by
  unfold SystemState.runLinkOn; rw [markBootUntypedsFull_getTcb?]

theorem markBootUntypedsFull_runnableOnSomeCore (t : SeLe4n.ThreadId) :
    SeLe4n.Kernel.runnableOnSomeCore (markBootUntypedsFull config ist).state t =
      SeLe4n.Kernel.runnableOnSomeCore ist.state t := by
  unfold SeLe4n.Kernel.runnableOnSomeCore
  simp only [SystemState.queuedOn_eq_runLinkOn, markBootUntypedsFull_runLinkOn]

theorem markBootUntypedsFull_threadStarted {tid : SeLe4n.ThreadId}
    (h : SeLe4n.Kernel.threadStarted ist.state tid) :
    SeLe4n.Kernel.threadStarted (markBootUntypedsFull config ist).state tid :=
  ⟨(markBootUntypedsFull_runnableOnSomeCore config ist tid).trans h.1,
   by rw [markBootUntypedsFull_getTcb?]; exact h.2⟩

theorem markBootUntypedsFull_stateMono :
    SystemState.StateMono ist.state (markBootUntypedsFull config ist).state :=
  SystemState.StateMono.of_stateFields fun tid => by rw [markBootUntypedsFull_getTcb?]

theorem markBootUntypedsFull_threadStateConsistent
    (h : SeLe4n.Kernel.threadStateConsistent ist.state) :
    SeLe4n.Kernel.threadStateConsistent (markBootUntypedsFull config ist).state := by
  intro oid tcb hO
  have hE : SeLe4n.Kernel.inferThreadState (markBootUntypedsFull config ist).state
      ⟨oid.word⟩ tcb = SeLe4n.Kernel.inferThreadState ist.state ⟨oid.word⟩ tcb := by
    unfold SeLe4n.Kernel.inferThreadState SeLe4n.Kernel.threadQueuedOnSomeCore
      SeLe4n.Kernel.threadRunningOnSomeCore
    rw [markBootUntypedsFull_runnableOnSomeCore]
    simp only [SeLe4n.Kernel.runningOnSomeCore, markBootUntypedsFull_scheduler] <;> rfl
  rw [hE]
  exact h oid tcb (((markBootUntypedsFull_frame config ist).other _ _
    (fun _ e => by cases e)).mp hO)

end Threads

/-! ### Objects: the pass rewrites CNode slots' free indices alone -/

/-- **Every key holds what it held, or a CNode variant of the CNode it held.** -/
theorem FreeIndexFrame.objects_cases {st' st : SystemState} (h : FreeIndexFrame st' st)
    (oid : SeLe4n.ObjId) :
    st'.objects[oid]? = st.objects[oid]? ∨ ∃ cn' cn, st'.objects[oid]? = some (.cnode cn') ∧
      st.objects[oid]? = some (.cnode cn) ∧ CNode.FreeIndexVariant cn' cn := by
  cases hO : st.objects[oid]? with
  | none =>
    left
    cases h2 : st'.objects[oid]? with
    | none => rfl
    | some o => exact absurd hO ((h.present oid).mp (by rw [h2]; simp))
  | some o =>
    cases o with
    | cnode cn =>
      obtain ⟨cn', e⟩ := (h.cnode oid).mpr ⟨cn, hO⟩
      exact .inr ⟨cn', cn, e, rfl, h.variant oid cn' cn e hO⟩
    | _ => exact .inl ((h.other oid _ (fun _ e => by cases e)).mpr hO)

/-- A slot's capability after the pass is its capability before, but for the
free index. -/
theorem FreeIndexFrame.slotCapAt_back {st' st : SystemState} (h : FreeIndexFrame st' st)
    {r : SlotRef} {c : Capability} (hc : st'.slotCapAt r = some c) :
    ∃ c0, st.slotCapAt r = some c0 ∧ c = c0.withFreeIndexWord c.freeIndexWord := by
  have e := h.caps r
  rw [hc] at e
  cases h0 : st.slotCapAt r with
  | none => rw [h0] at e; cases e
  | some c0 =>
    rw [h0] at e
    exact ⟨c0, rfl, Capability.eq_of_withFreeIndexWord_zero (Option.some.inj e)⟩

/-- ...and the other way. -/
theorem FreeIndexFrame.slotCapAt_fwd {st' st : SystemState} (h : FreeIndexFrame st' st)
    {r : SlotRef} {c0 : Capability} (hc : st.slotCapAt r = some c0) :
    ∃ c, st'.slotCapAt r = some c ∧ c = c0.withFreeIndexWord c.freeIndexWord := by
  have e := h.caps r
  rw [hc] at e
  cases h0 : st'.slotCapAt r with
  | none => rw [h0] at e; cases e
  | some c =>
    rw [h0] at e
    exact ⟨c, rfl, Capability.eq_of_withFreeIndexWord_zero (Option.some.inj e)⟩

theorem FreeIndexFrame.slotCapAt_ne_none {st' st : SystemState} (h : FreeIndexFrame st' st)
    (r : SlotRef) : st'.slotCapAt r ≠ none ↔ st.slotCapAt r ≠ none := by
  have e := h.caps r
  constructor <;> intro hn hz <;> rw [hz] at e <;> cases hx : st'.slotCapAt r <;>
    cases hy : st.slotCapAt r <;> simp_all

theorem FreeIndexFrame.namesAt {st' st : SystemState} (h : FreeIndexFrame st' st)
    (r : SlotRef) (o : SeLe4n.ObjId) :
    SystemState.namesAt st'.slotCapAt r o ↔ SystemState.namesAt st.slotCapAt r o := by
  constructor
  · rintro ⟨c, hc, hn⟩
    obtain ⟨c0, h0, e⟩ := h.slotCapAt_back hc
    refine ⟨c0, h0, ?_⟩; rw [e] at hn; exact hn
  · rintro ⟨c0, hc, hn⟩
    obtain ⟨c, h0, e⟩ := h.slotCapAt_fwd hc
    refine ⟨c, h0, ?_⟩; rw [e]; exact hn

theorem FreeIndexFrame.untypedCapAt {st' st : SystemState} (h : FreeIndexFrame st' st)
    (r : SlotRef) (u : SeLe4n.ObjId) :
    SystemState.untypedCapAt st'.slotCapAt st'.getUntyped? r u ↔
      SystemState.untypedCapAt st.slotCapAt st.getUntyped? r u := by
  rw [h.getUntyped?]
  constructor
  · rintro ⟨c, hc, ht, hu⟩
    obtain ⟨c0, h0, e⟩ := h.slotCapAt_back hc
    refine ⟨c0, h0, ?_, hu⟩; rw [e] at ht; exact ht
  · rintro ⟨c0, hc, ht, hu⟩
    obtain ⟨c, h0, e⟩ := h.slotCapAt_fwd hc
    refine ⟨c, h0, ?_, hu⟩; rw [e]; exact ht

theorem FreeIndexFrame.objectPresent {st' st : SystemState} (h : FreeIndexFrame st' st)
    (o : SeLe4n.ObjId) : st'.objectPresent o ↔ st.objectPresent o := by
  have hI : st'.irqSignalLines = st.irqSignalLines := by rw [h.fields]
  unfold SystemState.objectPresent SystemState.irqNodeIssued
  rw [h.present o, hI]

theorem FreeIndexFrame.getReply? {st' st : SystemState} (h : FreeIndexFrame st' st) :
    st'.getReply? = st.getReply? := by
  funext rid
  unfold SystemState.getReply?
  rcases h.objects_cases rid.toObjId with e | ⟨cn', cn, e1, e2, -⟩
  · rw [e]
  · rw [e1, e2]

theorem FreeIndexFrame.getCNode? {st' st : SystemState} (h : FreeIndexFrame st' st)
    (id : SeLe4n.ObjId) (cn' : CNode) (hc : st'.getCNode? id = some cn') :
    ∃ cn, st.getCNode? id = some cn ∧ cn'.radixWidth = cn.radixWidth := by
  rw [SystemState.getCNode?_eq_some_iff] at hc
  rcases h.objects_cases id with e | ⟨c1, c0, e1, e2, hv⟩
  · exact ⟨cn', (SystemState.getCNode?_eq_some_iff _ _ _).mpr (e ▸ hc), rfl⟩
  · rw [e1] at hc; cases hc
    exact ⟨c0, (SystemState.getCNode?_eq_some_iff _ _ _).mpr e2, hv.1⟩

theorem FreeIndexFrame.asidLookup {st' st : SystemState} (h : FreeIndexFrame st' st) :
    st'.asidLookup = st.asidLookup := by
  apply SystemState.asidLookup_congr
  apply SystemState.asidPoolView_congr (by rw [h.fields])
  intro oid
  unfold SystemState.asidPoolAt?
  rcases h.objects_cases oid with e | ⟨cn', cn, e1, e2, -⟩
  · rw [e]
  · rw [e1, e2]

theorem FreeIndexFrame.capTargetKindBacked {st' st : SystemState} (h : FreeIndexFrame st' st)
    (hK : SeLe4n.Kernel.capTargetKindBacked st) : SeLe4n.Kernel.capTargetKindBacked st' := by
  intro oid o slot c hO hc
  obtain ⟨c0, h0, e⟩ := h.slotCapAt_back
    (r := ⟨oid, slot⟩) (by rw [SystemState.slotCapAt_of_object hO]; exact hc)
  rw [e]
  exact (SeLe4n.Kernel.capTargetKindBackedAt_mono (fun rid hr => by rw [h.getReply?]; exact hr) _
    (hK.slotCapAt h0) : SeLe4n.Kernel.capTargetKindBackedAt st' c0.target)

theorem FreeIndexFrame.cnodeCapGeometry {st' st : SystemState} (h : FreeIndexFrame st' st)
    (hK : SeLe4n.Kernel.cnodeCapGeometry st) : SeLe4n.Kernel.cnodeCapGeometry st' := by
  intro oid o slot c hO hc
  obtain ⟨c0, h0, e⟩ := h.slotCapAt_back
    (r := ⟨oid, slot⟩) (by rw [SystemState.slotCapAt_of_object hO]; exact hc)
  rw [e]
  exact (SeLe4n.Kernel.cnodeCapGeometryAt_mono h.getCNode? _ (hK.slotCapAt h0) :
    SeLe4n.Kernel.cnodeCapGeometryAt st' c0)

/-- The boot shape of a CNode reads its radix, its links and its slots'
badges and targets: a free-index variant has it too. -/
theorem bootObjectShape_cnode_of_variant {cn' cn : CNode} (hv : CNode.FreeIndexVariant cn' cn)
    (h : bootObjectShape (.cnode cn)) : bootObjectShape (.cnode cn') := by
  obtain ⟨⟨-, -, hC, -⟩, ⟨hL, -⟩⟩ := h
  obtain ⟨hR, hB, hT⟩ := hC cn rfl
  have hLook : ∀ slot cap, cn'.lookup slot = some cap →
      ∃ c0, cn.lookup slot = some c0 ∧ cap = c0.withFreeIndexWord cap.freeIndexWord := by
    intro slot cap hc
    have e := hv.2.2 slot
    rw [hc] at e
    cases h0 : cn.lookup slot with
    | none => rw [h0] at e; cases e
    | some c0 =>
      rw [h0] at e
      exact ⟨c0, rfl, Capability.eq_of_withFreeIndexWord_zero (Option.some.inj e)⟩
  refine ⟨⟨fun _ e => (by cases e), fun _ e => (by cases e), fun x e => ?_, fun _ e => (by cases e),
    fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e),
    fun _ e => (by cases e), fun _ e => (by cases e)⟩, fun x e => ?_, fun _ e => (by cases e)⟩
  · cases e
    refine ⟨hv.1 ▸ hR, fun slot cap badge hc hb => ?_, fun slot cap rid hc => ?_⟩
    · obtain ⟨c0, h0, e⟩ := hLook slot cap hc
      rw [e] at hb; exact hB slot c0 badge h0 hb
    · obtain ⟨c0, h0, e⟩ := hLook slot cap hc
      rw [e]; exact hT slot c0 rid h0
  · cases e
    have := hL cn rfl
    unfold CNode.linksClear at this ⊢
    rw [hv.2.1]; exact this

theorem markUntypedsFull_liveMappingsRecorded (rs : List SlotRef) (st : SystemState)
    (hInv : st.objects.invExt) (h : st.liveMappingsRecorded) :
    (markUntypedsFull st rs).liveMappingsRecorded :=
  (markUntypedsFull_induct (fun s => s.liveMappingsRecorded)
    (fun _ _ _ hI hP => setCapFreeIndex_preserves_liveMappingsRecorded hI hP) rs st hInv h).1

/-- **The pass keeps the boot shape.** -/
theorem markBootUntypedsFull_bootStartShape (config : PlatformConfig) (ist : IntermediateState)
    (h : bootStartShape ist) : bootStartShape (markBootUntypedsFull config ist) := by
  have hF := markBootUntypedsFull_frame config ist
  have hS := markBootUntypedsFull_scheduler config ist
  obtain ⟨hShape, hFields, ⟨hAsid, hInvA, hUnnamed⟩, hUnt, ⟨rq, re, rp, hSch⟩, hRun,
    ⟨hNodup, hQ⟩, hBind, hMaps⟩ := h
  have hFl := markBootUntypedsFull_fields config ist
  refine ⟨fun oid obj hObj => ?_, by rw [hFl]; exact hFields,
    ⟨fun asid oid hA => ?_, by rw [hF.asidLookup]; exact hInvA, fun oid root hR => ?_⟩,
    untypedRegionsDisjoint_of_untyped_subset hUnt (by rw [hFl])
      (fun oid ut hU => (hF.other _ _ (fun _ e => by cases e)).mp hU),
    ⟨rq, re, rp, hS.trans hSch⟩,
    SystemState.runQueueRefined_of_frame (markBootUntypedsFull_runLinkOn config ist)
      (congrArg SchedulerState.runQueue hS) (congrArg SchedulerState.runQueueEnds hS) hRun,
    ⟨by rw [hS]; exact hNodup, fun tid hm => ?_⟩,
    notificationBindingReciprocal.of_codes (fun k => ?_) hBind, ?_⟩
  · rcases hF.objects_cases oid with e | ⟨cn', cn, e1, e2, hv⟩
    · exact hShape oid obj (e ▸ hObj)
    · rw [e1] at hObj; cases hObj
      exact bootObjectShape_cnode_of_variant hv (hShape oid _ e2)
  · rw [hF.asidLookup] at hA
    obtain ⟨root, hr, ha⟩ := hAsid asid oid hA
    exact ⟨root, (hF.other _ _ (fun _ e => by cases e)).mpr hr, ha⟩
  · exact hUnnamed oid root ((hF.other _ _ (fun _ e => by cases e)).mp hR)
  · rw [hS] at hm
    obtain ⟨tcb, hT, hPos, hPr⟩ := hQ tid hm
    exact ⟨tcb, (hF.other _ _ (fun _ e => by cases e)).mpr hT, hPos, by rw [hS]; exact hPr⟩
  · unfold notificationBindingCodes
    rcases hF.objects_cases k with e | ⟨cn', cn, e1, e2, -⟩
    · rw [e]
    · rw [e1, e2]; rfl
  · rw [markBootUntypedsFull_state]
    exact markUntypedsFull_liveMappingsRecorded _ _ ist.hAllTables.objects.1 hMaps

/-- **The pass keeps what the linking reads of the slots.** -/
theorem markBootUntypedsFull_linkInputs (config : PlatformConfig) (ist : IntermediateState)
    (hListed : bootSlotsListed (bootLinkOrder config ist.state) ist.state)
    (hLive : ∀ r o, SystemState.namesAt ist.state.slotCapAt r o → ist.state.objectPresent o)
    (hUnique : ∀ u r r', SystemState.untypedCapAt ist.state.slotCapAt ist.state.getUntyped? r u →
      SystemState.untypedCapAt ist.state.slotCapAt ist.state.getUntyped? r' u → r = r')
    (hNamedU : ∀ r u, SystemState.namesAt ist.state.slotCapAt r u → ist.state.getUntyped? u ≠ none →
      SystemState.untypedCapAt ist.state.slotCapAt ist.state.getUntyped? r u) :
    let st := (markBootUntypedsFull config ist).state
    bootSlotsListed (bootLinkOrder config st) st ∧
    (∀ r o, SystemState.namesAt st.slotCapAt r o → st.objectPresent o) ∧
    (∀ u r r', SystemState.untypedCapAt st.slotCapAt st.getUntyped? r u →
      SystemState.untypedCapAt st.slotCapAt st.getUntyped? r' u → r = r') ∧
    (∀ r u, SystemState.namesAt st.slotCapAt r u → st.getUntyped? u ≠ none →
      SystemState.untypedCapAt st.slotCapAt st.getUntyped? r u) := by
  intro st
  have hF := markBootUntypedsFull_frame config ist
  refine ⟨fun r hr => ?_, fun r o hn => (hF.objectPresent o).mpr (hLive r o ((hF.namesAt r o).mp hn)),
    fun u r r' h1 h2 => hUnique u r r' ((hF.untypedCapAt r u).mp h1) ((hF.untypedCapAt r' u).mp h2),
    fun r u hn hu => (hF.untypedCapAt r u).mpr (hNamedU r u ((hF.namesAt r u).mp hn)
      (by rw [← hF.getUntyped?]; exact hu))⟩
  rw [markBootUntypedsFull_bootLinkOrder]
  exact hListed r ((hF.slotCapAt_ne_none r).mp hr)

theorem markBootUntypedsFull_asidLookup (config : PlatformConfig) (ist : IntermediateState) :
    (markBootUntypedsFull config ist).state.asidLookup = ist.state.asidLookup :=
  (markBootUntypedsFull_frame config ist).asidLookup

theorem markBootUntypedsFull_declaredWitnessesInstalled (config : PlatformConfig)
    (ist : IntermediateState) (ctx : SeLe4n.Kernel.LabelingContext) :
    declaredWitnessesInstalled (markBootUntypedsFull config ist).state ctx =
      declaredWitnessesInstalled ist.state ctx := by
  unfold declaredWitnessesInstalled
  rw [markBootUntypedsFull_getTcb?]

end SeLe4n.Platform.Boot
