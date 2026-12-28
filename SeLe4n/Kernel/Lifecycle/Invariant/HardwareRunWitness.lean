-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Lifecycle.Invariant.HardwareRun
import SeLe4n.Platform.Boot.UntypedsFull
import SeLe4n.Kernel.Lifecycle.Invariant.CarvePlacement

/-!
# A run that meets the run theorem's hypotheses

`hwCleared_run` is conditional: it takes what each kernel entry owes
(`HwEntryObligation`) and what the run's invariant provides at user level
(`HwUserLevel`).  This module shows the two can be met together on a run where
they say something: a state holding an untyped capability, a reset that lowers
its free index (so bytes become required zero), a map of a writable page, a
kernel store into that page (`PhysicalWrite.storeUserWord`, the store an IPC
transfer records) and a user store through the translation the map made.  After
the reset a byte is required zero, so neither hypothesis holds vacuously.

The reset is the kernel's own loop (`untypedResetLoop`); the store is the
kernel's own record (`recordPhysicalWrites`); the map stores the root with its
new translation, as the map arm's last write does.
-/

namespace SeLe4n.Kernel.HardwareRunWitness

open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency

/-- The CNode holding the untyped capability. -/
noncomputable def cnId : SeLe4n.ObjId := ⟨10⟩
/-- The untyped. -/
noncomputable def utId : SeLe4n.ObjId := ⟨11⟩
/-- The ASID pool. -/
noncomputable def poolId : SeLe4n.ObjId := ⟨12⟩
/-- The address space's root. -/
noncomputable def rootId : SeLe4n.ObjId := ⟨13⟩
/-- The capability's slot. -/
noncomputable def slot0 : SeLe4n.Slot := ⟨0⟩
/-- The address space's ASID: pool slot 0, entry 1. -/
noncomputable def asid : SeLe4n.ASID := ⟨1⟩
/-- The mapped virtual page. -/
noncomputable def vpage : SeLe4n.VAddr := SeLe4n.VAddr.ofWord 0x40000
/-- The mapped physical page, outside the untyped's region. -/
noncomputable def ppage : SeLe4n.PAddr := SeLe4n.PAddr.ofWord 0x10000
/-- Writable permissions. -/
noncomputable def permsW : PagePermissions := { write := true, user := true }

/-- An 8 KiB RAM untyped at 1 GiB. -/
noncomputable def ut : UntypedObject := { regionBase := SeLe4n.PAddr.ofWord 0x40000000, regionSizeWord := 8192 }

/-- The capability to it, full (its free index is its size, as the boot
leaves it). -/
noncomputable def cap : Capability :=
  { Capability.of (.object utId) AccessRightSet.empty with freeIndexWord := 8192 }

/-- The CNode: the capability at slot 0. -/
noncomputable def cn : CNode := CNode.ofSlots 1 [(slot0, cap)]

/-- No entry bound. -/
noncomputable def noEntries : AsidPoolEntries :=
  SeLe4n.WordVec.ofFn (n := asidPoolSize) (fun _ => 0) (SeLe4n.WordVec.fits_of_le (by decide))

/-- The pool: ASID `asid` names the root. -/
noncomputable def pool : AsidPool := { slot := 0, entries := noEntries.write asid (asidEntryWord rootId) }

/-- The root before the map: no translation. -/
noncomputable def root0 : VSpaceRoot := { asid := asid }

/-- The root after the map: `vpage` translates to `ppage`, writable. -/
noncomputable def root1 : VSpaceRoot := root0.withMappings (·.insert vpage (ppage, permsW))

/-- The word the kernel stores into the mapped page. -/
noncomputable def storedWord : UInt64 := 0x5A5A

/-- The starting state: the CNode, the untyped, the pool and the root stored
on the empty state, and the pool made in the ASID table's slot 0. -/
noncomputable def s0 : SystemState :=
  { ((((default : SystemState).withObjectStored cnId (.cnode cn)).withObjectStored utId
      (.untyped ut)).withObjectStored poolId (.asidPool pool)).withObjectStored rootId
      (.vspaceRoot root0) with
    asidPools := AsidPoolTable.empty.makePool 0 poolId }

/-- The capability's address. -/
noncomputable def src : CSpaceAddr := ⟨cnId, slot0⟩

/-- After the reset: the kernel's loop from the capability's free index. -/
noncomputable def r1 : SystemState := untypedResetLoop src ut 0 cap.freeIndexWord s0
/-- The reset's entry exits, its ledger drained. -/
noncomputable def t1 : SystemState := clearPhysicalWrites r1
/-- After the map: the root stored with its new translation. -/
noncomputable def m2 : SystemState := t1.withObjectStored rootId (.vspaceRoot root1)
/-- The map's entry exits. -/
noncomputable def t2 : SystemState := clearPhysicalWrites m2
/-- After the kernel's store into the mapped page. -/
noncomputable def i3 : SystemState := recordPhysicalWrites t2 [.storeUserWord ppage storedWord]
/-- The store's entry exits. -/
noncomputable def t3 : SystemState := clearPhysicalWrites i3

/-- The store's every field but the object table and its bookkeeping is the
state's. -/
theorem withObjectStored_fields (st : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject) :
    (st.withObjectStored id obj).perCoreTlb = st.perCoreTlb ∧
      (st.withObjectStored id obj).tlbShootdown = st.tlbShootdown ∧
      (st.withObjectStored id obj).asidPools = st.asidPools ∧
      (st.withObjectStored id obj).physicalWrites = st.physicalWrites ∧
      (st.withObjectStored id obj).physicalWritesDrained = st.physicalWritesDrained := by
  have h := SystemState.storeObject_eq_withObjectStored st id obj
  generalize st.withObjectStored id obj = st' at h ⊢
  unfold storeObject at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The reset loop keeps the TLBs, the shootdown state and the ASID table. -/
theorem untypedResetLoop_fields (src : CSpaceAddr) (ut : UntypedObject) (units fi : UInt64)
    (st : SystemState) :
    (untypedResetLoop src ut units fi st).perCoreTlb = st.perCoreTlb ∧
      (untypedResetLoop src ut units fi st).tlbShootdown = st.tlbShootdown ∧
      (untypedResetLoop src ut units fi st).asidPools = st.asidPools := by
  induction units, fi, st using untypedResetLoop.induct src ut with
  | case1 units st => rw [untypedResetLoop]; simp only [↓reduceDIte, and_self]
  | case2 units fi st hz hP =>
    rw [untypedResetLoop]; simp only [hz, ↓reduceDIte, hP, ↓reduceIte, and_self]
  | case3 units fi st hz hP ih =>
    rw [untypedResetLoop]
    simp only [hz, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩ <;>
    · unfold untypedResetChunk; rw [setCapFreeIndexWord_eq, SeLe4n.Platform.Boot.setCapFreeIndex_fields]; rfl

/-- The starting state's objects. -/
theorem s0_objects (k : SeLe4n.ObjId) :
    s0.objects[k]? =
      if rootId == k then some (.vspaceRoot root0)
      else if poolId == k then some (.asidPool pool)
      else if utId == k then some (.untyped ut)
      else if cnId == k then some (.cnode cn) else none := by
  show (((((default : SystemState).withObjectStored cnId (.cnode cn)).withObjectStored utId
      (.untyped ut)).withObjectStored poolId (.asidPool pool)).withObjectStored rootId
      (.vspaceRoot root0)).objects[k]? = _
  simp only [SystemState.withObjectStored_objects, ObjectStore.getElem?_insert',
    SystemState.default_objects_getElem?]

/-- The starting state's object table is well formed. -/
theorem s0_invExt : s0.objects.invExt :=
  SystemState.withObjectStored_preserves_objects_invExt _ _ _
    (SystemState.withObjectStored_preserves_objects_invExt _ _ _
      (SystemState.withObjectStored_preserves_objects_invExt _ _ _
        (SystemState.withObjectStored_preserves_objects_invExt _ _ _ default_allTablesInvExtK.1)))

/-- **The shape every state of the run has**: the root `R` at `rootId`, the
pool, the untyped, and the CNode whose one capability names the untyped with
free index `idx`; nothing else; the pool made in slot 0; empty TLBs and no
shootdown in flight. -/
noncomputable def Shape (X : SystemState) (R : VSpaceRoot) (idx : UInt64) : Prop :=
  X.objects.invExt ∧ X.objects[rootId]? = some (.vspaceRoot R) ∧
    X.objects[poolId]? = some (.asidPool pool) ∧ X.objects[utId]? = some (.untyped ut) ∧
    (∃ c : CNode, X.objects[cnId]? = some (.cnode c) ∧
      c.lookup slot0 = some (cap.withFreeIndexWord idx) ∧ ∀ s, s ≠ slot0 → c.lookup s = none) ∧
    (∀ k, k ≠ rootId → k ≠ poolId → k ≠ utId → k ≠ cnId → X.objects[k]? = none) ∧
    X.asidPools = AsidPoolTable.empty.makePool 0 poolId ∧
    X.perCoreTlb = (default : SystemState).perCoreTlb ∧
    X.tlbShootdown = (default : SystemState).tlbShootdown

/-- The CNode's slots: the capability at slot 0, nothing elsewhere. -/
theorem cn_lookup (s : SeLe4n.Slot) : cn.lookup s = if s = slot0 then some cap else none := by
  show (CNode.ofSlots 1 [(slot0, cap)]).slots.get? s = _
  rw [CNode.slots_ofSlots]
  by_cases h : s = slot0
  · subst h; simp [slotListGet, slot0, cnodeRadixFor, SeLe4n.Slot.toNat]
  · simp only [h, ite_false, slotListGet, List.foldl_cons, List.foldl_nil]
    split <;> simp_all [eq_comm]

theorem s0_shape : Shape s0 root0 cap.freeIndexWord := by
  have hk : ∀ k, s0.objects[k]? = _ := s0_objects
  refine ⟨s0_invExt, ?_, ?_, ?_, ⟨cn, ?_, ?_, ?_⟩, ?_, rfl, ?_, ?_⟩
  · rw [hk]; simp
  · rw [hk]; simp [rootId, poolId]
  · rw [hk]; simp [rootId, poolId, utId]
  · rw [hk]; simp [rootId, poolId, utId, cnId]
  · rw [cn_lookup]; rfl
  · intro s hs; rw [cn_lookup]; simp [hs]
  · intro k h1 h2 h3 h4
    rw [hk]
    simp only [beq_iff_eq, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, ite_false]
  · show (((((default : SystemState).withObjectStored cnId (.cnode cn)).withObjectStored utId
      (.untyped ut)).withObjectStored poolId (.asidPool pool)).withObjectStored rootId
      (.vspaceRoot root0)).perCoreTlb = _
    simp only [withObjectStored_fields]
  · show (((((default : SystemState).withObjectStored cnId (.cnode cn)).withObjectStored utId
      (.untyped ut)).withObjectStored poolId (.asidPool pool)).withObjectStored rootId
      (.vspaceRoot root0)).tlbShootdown = _
    simp only [withObjectStored_fields]

/-- The free index the reset leaves. -/
noncomputable def idx : UInt64 := untypedResetLoopIndex src ut 0 cap.freeIndexWord s0

/-- Draining the ledger keeps the shape. -/
theorem Shape.clear {X : SystemState} {R : VSpaceRoot} {i : UInt64} (h : Shape X R i) :
    Shape (clearPhysicalWrites X) R i := h

/-- Recording writes keeps the shape. -/
theorem Shape.record {X : SystemState} {R : VSpaceRoot} {i : UInt64} (ws : List PhysicalWrite)
    (h : Shape X R i) : Shape (recordPhysicalWrites X ws) R i := h

theorem t1_shape : Shape t1 root0 idx := by
  obtain ⟨hInv, hR, hP, hU, ⟨c, hC, hL, hCs⟩, hN, hA, hT, hS⟩ := s0_shape
  obtain ⟨c', hC', hL', hO', hInv'⟩ :=
    untypedResetLoop_capAt src ut cap 0 cap.freeIndexWord s0 c hInv hC hL
  have hNe : ∀ k, k ≠ cnId → t1.objects[k]? = s0.objects[k]? := fun k hk =>
    (untypedResetLoop_objects_ne src ut 0 cap.freeIndexWord s0 hInv hk).1
  obtain ⟨hT1, hS1, hA1⟩ := untypedResetLoop_fields src ut 0 cap.freeIndexWord s0
  refine ⟨hInv', ?_, ?_, ?_, ⟨c', hC', hL', fun s hs => (hO' s hs).trans (hCs s hs)⟩, ?_,
    hA1.trans hA, hT1.trans hT, hS1.trans hS⟩
  · rw [hNe _ (by decide)]; exact hR
  · rw [hNe _ (by decide)]; exact hP
  · rw [hNe _ (by decide)]; exact hU
  · intro k h1 h2 h3 h4; rw [hNe _ h4]; exact hN k h1 h2 h3 h4

theorem m2_shape : Shape m2 root1 idx := by
  obtain ⟨hInv, hR, hP, hU, ⟨c, hC, hL, hCs⟩, hN, hA, hT, hS⟩ := t1_shape
  have hk : ∀ k, m2.objects[k]? = if rootId == k then some (.vspaceRoot root1) else t1.objects[k]? :=
    fun k => by
      show (t1.withObjectStored rootId (.vspaceRoot root1)).objects[k]? = _
      rw [SystemState.withObjectStored_objects, ObjectStore.getElem?_insert']
  obtain ⟨hT1, hS1, hA1, -, -⟩ := withObjectStored_fields t1 rootId (.vspaceRoot root1)
  refine ⟨SystemState.withObjectStored_preserves_objects_invExt _ _ _ hInv, ?_, ?_, ?_,
    ⟨c, ?_, hL, hCs⟩, ?_, hA1.trans hA, hT1.trans hT, hS1.trans hS⟩
  · rw [hk]; simp
  · rw [hk]; simp only [show (rootId == poolId) = false by decide, Bool.false_eq_true, ite_false]; exact hP
  · rw [hk]; simp only [show (rootId == utId) = false by decide, Bool.false_eq_true, ite_false]; exact hU
  · rw [hk]; simp only [show (rootId == cnId) = false by decide, Bool.false_eq_true, ite_false]; exact hC
  · intro k h1 h2 h3 h4
    rw [hk, ite_eq_right (fun e => h1 (eq_of_beq e).symm)]; exact hN k h1 h2 h3 h4

theorem t3_shape : Shape t3 root1 idx := (m2_shape.clear.record _).clear

theorem cap_target (w : UInt64) : (cap.withFreeIndexWord w).target = .object utId :=
  Capability.of_target (.object utId) AccessRightSet.empty

/-- In a state of the shape, the one capability is the CNode's slot 0. -/
theorem Shape.slotCapAt {X : SystemState} {R : VSpaceRoot} {i : UInt64} (h : Shape X R i)
    {r : SlotRef} {c : Capability} (hc : X.slotCapAt r = some c) :
    r.cnode = cnId ∧ r.slot = slot0 ∧ c = cap.withFreeIndexWord i := by
  obtain ⟨-, hR, hP, hU, ⟨cn', hC, hL, hCs⟩, hN, -⟩ := h
  by_cases h1 : r.cnode = rootId
  · rw [SystemState.slotCapAt_of_object (h1 ▸ hR)] at hc; cases hc
  by_cases h2 : r.cnode = poolId
  · rw [SystemState.slotCapAt_of_object (h2 ▸ hP)] at hc; cases hc
  by_cases h3 : r.cnode = utId
  · rw [SystemState.slotCapAt_of_object (h3 ▸ hU)] at hc; cases hc
  by_cases h4 : r.cnode = cnId
  · rw [SystemState.slotCapAt_of_object (h4 ▸ hC)] at hc
    change cn'.lookup r.slot = some c at hc
    by_cases h5 : r.slot = slot0
    · rw [h5, hL] at hc; cases hc; exact ⟨h4, h5, rfl⟩
    · rw [hCs _ h5] at hc; cases hc
  · unfold SystemState.slotCapAt SystemState.getObject? at hc
    rw [hN _ h1 h2 h3 h4] at hc; cases hc

/-- **What a state of the shape requires zero**: the untyped's bytes from the
free index `i` up. -/
theorem Shape.required_iff {X : SystemState} {R : VSpaceRoot} {i : UInt64} (h : Shape X R i)
    (a : SeLe4n.PAddr) :
    clearedRequired X a ↔
      ut.regionBase.toNat + i.toNat ≤ a.toNat ∧ a.toNat < ut.regionBase.toNat + ut.regionSize := by
  constructor
  · rintro ⟨r, c, oid, u, hR, hT, hU, -, hLo, hHi⟩
    obtain ⟨-, -, rfl⟩ := h.slotCapAt hR
    rw [cap_target] at hT; cases hT
    rw [h.2.2.2.1] at hU; cases hU
    exact ⟨hLo, hHi⟩
  · rintro ⟨hLo, hHi⟩
    obtain ⟨-, -, -, hU, ⟨cn', hC, hL, -⟩, -⟩ := h
    exact ⟨⟨cnId, slot0⟩, cap.withFreeIndexWord i, utId, ut,
      (SystemState.slotCapAt_of_object (r := ⟨cnId, slot0⟩) hC).trans hL, cap_target i, hU, rfl,
      hLo, hHi⟩

/-- In a state of the shape, the one root is `R`. -/
theorem Shape.resolve {X : SystemState} {R : VSpaceRoot} {i : UInt64} (h : Shape X R i)
    {a : SeLe4n.ASID} {rid : SeLe4n.ObjId} {root : VSpaceRoot}
    (hr : resolveAsidRoot X a = some (rid, root)) : rid = rootId ∧ root = R := by
  obtain ⟨-, hR, hP, hU, ⟨cn', hC, -⟩, hN, -⟩ := h
  unfold resolveAsidRoot at hr
  split at hr
  · cases hr
  · split at hr
    · next oid _ =>
      split at hr
      · next root' hG =>
        split at hr
        · cases hr
          unfold SystemState.getVSpaceRoot? at hG
          by_cases h1 : rid = rootId
          · subst h1; rw [hR] at hG; cases hG; exact ⟨rfl, rfl⟩
          by_cases h2 : rid = poolId
          · subst h2; rw [hP] at hG; cases hG
          by_cases h3 : rid = utId
          · subst h3; rw [hU] at hG; cases hG
          by_cases h4 : rid = cnId
          · subst h4; rw [hC] at hG; cases hG
          · rw [hN _ h1 h2 h3 h4] at hG; cases hG
        · cases hr
      · cases hr
    · cases hr

/-- In a state of the shape, `asid` resolves to the root. -/
theorem Shape.resolve_asid {X : SystemState} {R : VSpaceRoot} {i : UInt64} (h : Shape X R i)
    (hA : R.asid = asid) : resolveAsidRoot X asid = some (rootId, R) := by
  obtain ⟨-, hR, hP, -, -, -, hT, -⟩ := h
  have hInv : asid ≠ SeLe4n.ASID.invalid := by decide
  have hPs : asid.poolSlot = 0 := by decide
  have h0 : (0 = 0 ∧ 0 < asidPoolCount) := ⟨rfl, by decide⟩
  have hL : X.asidLookup asid = some rootId := by
    unfold SystemState.asidLookup SystemState.asidPoolView SystemState.asidPoolAt?
    rw [hT, hPs, AsidPoolTable.poolAt?_makePool _ _ _ (by decide)]
    simp only [hInv, ite_false, h0, and_self, ite_true, hP]
    simp only [pool, ite_true, AsidPoolEntries.root?_write_self]
    exact asidEntryRoot?_word (by decide)
  unfold resolveAsidRoot SystemState.getVSpaceRoot?
  simp only [hInv, ite_false, hL, hR, hA, ite_true]

theorem root0_lookup (v : SeLe4n.VAddr) : root0.lookup v = none := by
  simp [VSpaceRoot.lookup, VSpaceRoot.mappings, root0]

theorem root1_lookup (v : SeLe4n.VAddr) :
    root1.lookup v = if v = vpage then some (ppage, permsW) else none := by
  unfold root1 VSpaceRoot.lookup
  rw [VSpaceRoot.mappings_withMappings, SeLe4n.GhostMap.getElem?_eq_get?,
    SeLe4n.GhostMap.get?_insert]
  split
  · rfl
  · exact root0_lookup v

/-- The required bytes of a state of the shape lie in the untyped's region, at
or above 1 GiB, clear of the mapped page. -/
theorem Shape.not_required_page {X : SystemState} {R : VSpaceRoot} {i : UInt64}
    (h : Shape X R i) {a : SeLe4n.PAddr} (h2 : a.toNat < ppage.toNat + SeLe4n.pageBytes) :
    ¬ clearedRequired X a := by
  rw [h.required_iff]
  rintro ⟨h1, -⟩
  have hb : ut.regionBase.toNat = 0x40000000 := rfl
  have hp : ppage.toNat = 0x10000 := rfl
  have hpg : SeLe4n.pageBytes = 4096 := rfl
  omega

/-- **What a state of the shape provides at user level**, when its root maps
only the page `ppage`. -/
theorem Shape.userLevel {X : SystemState} {R : VSpaceRoot} {i : UInt64} (h : Shape X R i)
    (hR : ∀ v p pm, R.lookup v = some (p, pm) → p = ppage) :
    tlbInvalidationConsistent_perCore X ∧ shootdownQuiescent X.tlbShootdown ∧
      mappedWritablePagesBelowFreeIndex X := by
  refine ⟨fun c e he => ?_, ?_, fun a rid root v p pm hres hl _ b _ hb => ?_⟩
  · have hE : tlbOnCore X c = TlbState.empty := by
      show X.perCoreTlb.get c = _
      rw [h.2.2.2.2.2.2.2.1]; exact default_tlbOnCore c
    rw [hE] at he; simp [TlbState.empty] at he
  · rw [h.2.2.2.2.2.2.2.2]; exact SeLe4n.Model.default_tlbShootdown_quiescent
  · obtain ⟨-, rfl⟩ := h.resolve hres
    have := hR v p pm hl; subst this
    exact h.not_required_page hb

/-- The run's states, each where a kernel entry exits or the run starts. -/
noncomputable def Inv (X : SystemState) : Prop := X = s0 ∨ X = t1 ∨ X = t2 ∨ X = t3

/-- The run's kernel entries: the reset, the map, the kernel's store. -/
noncomputable def Entry (X Y : SystemState) : Prop := (X = s0 ∧ Y = r1) ∨ (X = t1 ∧ Y = m2) ∨ (X = t2 ∧ Y = i3)

theorem s0_pending : s0.pendingPhysicalWrites = [] := by
  show (if s0.physicalWritesDrained then [] else s0.physicalWrites.toList) = []
  have h1 : s0.physicalWritesDrained = (default : SystemState).physicalWritesDrained := by
    show (((((default : SystemState).withObjectStored cnId (.cnode cn)).withObjectStored utId
      (.untyped ut)).withObjectStored poolId (.asidPool pool)).withObjectStored rootId
      (.vspaceRoot root0)).physicalWritesDrained = _
    simp only [withObjectStored_fields]
  have h2 : s0.physicalWrites = (default : SystemState).physicalWrites := by
    show (((((default : SystemState).withObjectStored cnId (.cnode cn)).withObjectStored utId
      (.untyped ut)).withObjectStored poolId (.asidPool pool)).withObjectStored rootId
      (.vspaceRoot root0)).physicalWrites = _
    simp only [withObjectStored_fields]
  rw [h1, h2]; exact SeLe4n.Model.default_pendingPhysicalWrites

theorem m2_pending : m2.pendingPhysicalWrites = [] := by
  show (if m2.physicalWritesDrained then [] else m2.physicalWrites.toList) = []
  have h1 : m2.physicalWritesDrained = true := by
    show (t1.withObjectStored rootId (.vspaceRoot root1)).physicalWritesDrained = true
    rw [(withObjectStored_fields _ _ _).2.2.2.2]; rfl
  rw [h1]; rfl

theorem i3_pending : i3.pendingPhysicalWrites = [.storeUserWord ppage storedWord] := by
  unfold i3; rw [recordPhysicalWrites_pending]
  show (clearPhysicalWrites m2).pendingPhysicalWrites ++ _ = _
  rw [clearPhysicalWrites_pending]; rfl

/-- **Each entry of the run meets the obligation.** -/
theorem entryObligation : HwEntryObligation Entry Inv := by
  rintro st st' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) - hDr
  · refine ⟨.inr (.inl rfl), fun M hC => ?_⟩
    obtain ⟨hInv, -, -, hU, ⟨c, hO, hL, -⟩, -⟩ := s0_shape
    exact untypedResetLoop_preserves_hwCleared M src ut utId cap c 0 s0 hInv hO hL (cap_target _)
      hU (by decide) (by decide) (by rw [hwView_of_drained hDr]; exact hC)
  · refine ⟨.inr (.inr (.inl rfl)), fun M hC a hR => ?_⟩
    rw [hwView_of_drained m2_pending]
    exact hC a ((t1_shape.required_iff a).mpr ((m2_shape.required_iff a).mp hR))
  · refine ⟨.inr (.inr (.inr rfl)), fun M hC a hR => ?_⟩
    have hR2 : clearedRequired t2 a :=
      (m2_shape.clear.required_iff a).mpr (((m2_shape.clear.record _).required_iff a).mp hR)
    unfold hwView; rw [i3_pending]
    refine hwApplyAll_zero_of_noStore (hC a hR2) ?_
    rintro w hw ⟨p, v, hs, h1, h2⟩
    simp only [List.mem_singleton] at hw; subst hw
    simp only [PhysicalWrite.storedWord?, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    exact m2_shape.clear.not_required_page (by have : SeLe4n.pageBytes = 4096 := rfl; omega) hR2

/-- **The run's invariant provides what user level needs.** -/
theorem userLevel : HwUserLevel Inv := by
  have h0 : ∀ v p pm, root0.lookup v = some (p, pm) → p = ppage := fun v p pm h => by
    rw [root0_lookup] at h; cases h
  have h1 : ∀ v p pm, root1.lookup v = some (p, pm) → p = ppage := fun v p pm h => by
    rw [root1_lookup] at h; split at h
    · cases h; rfl
    · cases h
  rintro X (rfl | rfl | rfl | rfl)
  · exact s0_shape.userLevel h0
  · exact t1_shape.userLevel h0
  · exact m2_shape.clear.userLevel h1
  · exact t3_shape.userLevel h1

/-- The translation the user store goes through: the map's. -/
noncomputable def storeEntry : TlbEntry := { asid := asid, vaddr := vpage, paddr := ppage, perms := permsW }

/-- The bytes the user store writes: one word at the page's start. -/
noncomputable def storeBytes (a : SeLe4n.PAddr) : Prop := ppage.toNat ≤ a.toNat ∧ a.toNat < ppage.toNat + 8

theorem storeAdmitted (c : CoreId) : UserStoreAdmitted t3 c storeEntry :=
  ⟨.inr ⟨rootId, root1, t3_shape.resolve_asid rfl, by rw [root1_lookup]; rfl⟩, rfl⟩

/-- **The run**: the reset, the map and the kernel's store, each a kernel entry
draining its ledger, then a user store through the map's translation. -/
theorem run (M : SeLe4n.GhostMemory) (vals : SeLe4n.PAddr → UInt8) :
    HwRun Entry (s0, M)
      (t3, userStore (hwView (hwView (hwView M r1) m2) i3) storeBytes vals) := by
  refine .tail (.tail (.tail (.tail (.refl _) (.kernel (.inl ⟨rfl, rfl⟩)))
    (.kernel (.inr (.inl ⟨rfl, rfl⟩)))) (.kernel (.inr (.inr ⟨rfl, rfl⟩))))
    (.user (c := bootCoreId) (storeAdmitted bootCoreId) ?_)
  intro a ⟨h1, h2⟩
  show ppage.toNat ≤ a.toNat ∧ a.toNat < ppage.toNat + SeLe4n.pageBytes
  exact ⟨h1, by have : SeLe4n.pageBytes = 4096 := rfl; omega⟩

theorem idx_lt : idx.toNat < 8192 := by
  have hGo : deletePreemptAfter 0 s0 = false := by
    have h1 : s0.physicalWritesDrained = (default : SystemState).physicalWritesDrained := by
      show (((((default : SystemState).withObjectStored cnId (.cnode cn)).withObjectStored utId
        (.untyped ut)).withObjectStored poolId (.asidPool pool)).withObjectStored rootId
        (.vspaceRoot root0)).physicalWritesDrained = _
      simp only [withObjectStored_fields]
    have h2 : s0.physicalWrites = (default : SystemState).physicalWrites := by
      show (((((default : SystemState).withObjectStored cnId (.cnode cn)).withObjectStored utId
        (.untyped ut)).withObjectStored poolId (.asidPool pool)).withObjectStored rootId
        (.vspaceRoot root0)).physicalWrites = _
      simp only [withObjectStored_fields]
    simp only [deletePreemptAfter, h1, h2, deleteWorkUnitLimit_eq, ledgerCapacity_eq,
      deleteUnitLedgerMargin_eq, PhysicalWriteLedger.baseCount]
    decide
  exact untypedResetLoopIndex_lt src ut 0 cap.freeIndexWord s0 (by decide) hGo

/-! ### The retype's page premises R1 and R2 hold along the run

The run's reset is the retype's first half: the retype's page step rests on R1
(the bytes a retype through a slot hands out hold no owned page) and R2 (they
are required zero through that slot alone).  Both hold at every state of the
run, and neither vacuously: the reset leaves the capability with no derivation
child below its region's end, so a retype hands out bytes, and once the map has
run the root owns a page. -/

/-- In a state of the shape whose root maps only `ppage` and owns no table page,
the one owned page is `ppage`. -/
theorem Shape.objectPage {X : SystemState} {R : VSpaceRoot} {i : UInt64} (h : Shape X R i)
    (hR : ∀ v p pm, R.lookup v = some (p, pm) → p = ppage) (hT : R.tableBase = none)
    {a : SeLe4n.PAddr} (hA : X.objectPage a) : (a.word - ppage.word).toNat < SeLe4n.pageBytes := by
  obtain ⟨-, hRt, hP, hU, ⟨cn', hC, -⟩, hN, -⟩ := h
  obtain ⟨oid, o, p, ho, hp, hw⟩ := hA
  by_cases h1 : oid = rootId
  · subst h1; rw [hRt] at ho; cases ho
    rcases hp with hp | ⟨v, pm, hl⟩
    · rw [hT] at hp; cases hp
    · rw [hR v p pm hl] at hw; exact hw
  by_cases h2 : oid = poolId
  · subst h2; rw [hP] at ho; cases ho; exact hp.elim
  by_cases h3 : oid = utId
  · subst h3; rw [hU] at ho; cases ho; exact hp.elim
  by_cases h4 : oid = cnId
  · subst h4; rw [hC] at ho; cases ho; exact hp.elim
  · rw [hN _ h1 h2 h3 h4] at ho; cases ho

/-- **The carve placement at a state of the shape with no carve records**: the
one owned page lies below the untyped's region, and no record exists to lie
above an index. -/
theorem Shape.carvePlacement {X : SystemState} {R : VSpaceRoot} {i : UInt64}
    (h : Shape X R i) (hR : ∀ v p pm, R.lookup v = some (p, pm) → p = ppage)
    (hT : R.tableBase = none) (hK : ∀ u, X.cdt.carves.kids u = []) :
    SeLe4n.Kernel.carvePlacement X := by
  refine ⟨fun u U a hU _ h1 _ hA => ?_, fun _ _ u _ _ _ _ => by rw [hK u]; intro _ hc; cases hc⟩
  have hw := h.objectPage hR hT hA
  have hUt : U = ut := by
    obtain ⟨-, hRt, hP, hU', ⟨cn', hC, -⟩, hN, -⟩ := h
    by_cases h1 : u = rootId
    · subst h1; rw [hRt] at hU; cases hU
    by_cases h2 : u = poolId
    · subst h2; rw [hP] at hU; cases hU
    by_cases h3 : u = utId
    · subst h3; rw [hU'] at hU; cases hU; rfl
    by_cases h4 : u = cnId
    · subst h4; rw [hC] at hU; cases hU
    · rw [hN _ h1 h2 h3 h4] at hU; cases hU
  subst hUt
  have hb : ut.regionBase.toNat = 0x40000000 := rfl
  have hp : ppage.word.toNat = 0x10000 := rfl
  have ha : a.word.toNat = a.toNat := rfl
  have hE : a.word = (a.word - ppage.word) + ppage.word := (UInt64.sub_add_cancel _ _).symm
  have hN := congrArg UInt64.toNat hE
  have hpg : SeLe4n.pageBytes = 4096 := rfl
  have hlt : a.toNat < 2 ^ 64 := a.word.toNat_lt
  rw [UInt64.toNat_add] at hN
  omega

/-- **R2 at every slot of a state of the shape**: one slot holds a capability. -/
theorem Shape.retypeHandOutRequiredAtSourceOnly {X : SystemState} {R : VSpaceRoot} {i : UInt64}
    (h : Shape X R i) (src : CSpaceAddr) : retypeHandOutRequiredAtSourceOnly X src := by
  intro c u U hS _ _ _ _ _ r _ _ _ hRc _ _ _ _ _
  obtain ⟨h1, h2, -⟩ := h.slotCapAt hS
  obtain ⟨h3, h4, -⟩ := h.slotCapAt hRc
  cases r; cases src; simp_all

/-- A store keeps the derivation tree. -/
theorem withObjectStored_cdt (st : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject) :
    (st.withObjectStored id obj).cdt = st.cdt := by
  have h := SystemState.storeObject_eq_withObjectStored st id obj
  generalize st.withObjectStored id obj = st' at h ⊢
  unfold storeObject at h; cases h; rfl

/-- The reset loop keeps the derivation tree. -/
theorem untypedResetLoop_cdt (src : CSpaceAddr) (ut : UntypedObject) (units fi : UInt64)
    (st : SystemState) : (untypedResetLoop src ut units fi st).cdt = st.cdt := by
  induction units, fi, st using untypedResetLoop.induct src ut with
  | case1 units st => rw [untypedResetLoop]; simp only [↓reduceDIte]
  | case2 units fi st hz hP =>
    rw [untypedResetLoop]; simp only [hz, ↓reduceDIte, hP, ↓reduceIte]
  | case3 units fi st hz hP ih =>
    rw [untypedResetLoop]
    simp only [hz, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte]
    refine ih.trans ?_
    unfold untypedResetChunk
    rw [setCapFreeIndexWord_eq, SeLe4n.Platform.Boot.setCapFreeIndex_fields]; rfl

/-- **No state of the run records a carve.** -/
theorem kids_nil (X : SystemState) (hX : Inv X) (u : SeLe4n.ObjId) : X.cdt.carves.kids u = [] := by
  have h0 : s0.cdt.carves.kids u = [] := by
    have e : s0.cdt = (default : SystemState).cdt := by
      unfold s0; simp only [withObjectStored_cdt]
    rw [e]
    show CapDerivationTree.empty.carves.kids u = []
    rw [CapDerivationTree.empty_carves]; rfl
  have hc : ∀ Y : SystemState, (clearPhysicalWrites Y).cdt = Y.cdt := fun _ => rfl
  have hr : ∀ (Y : SystemState) ws, (recordPhysicalWrites Y ws).cdt = Y.cdt := fun _ _ => rfl
  have h1 : t1.cdt = s0.cdt := by
    unfold t1 r1; rw [hc, untypedResetLoop_cdt]
  have h2 : t2.cdt = s0.cdt := by
    unfold t2 m2; rw [hc, withObjectStored_cdt, h1]
  have h3 : t3.cdt = s0.cdt := by
    unfold t3 i3; rw [hc, hr, h2]
  rcases hX with rfl | rfl | rfl | rfl
  · exact h0
  · rw [h1]; exact h0
  · rw [h2]; exact h0
  · rw [h3]; exact h0

/-- **The page premises' carve placement and R2 hold at every state of the run,
at every slot.** -/
theorem carvePlacement_and_requiredAtSourceOnly (X : SystemState) (hX : Inv X) :
    SeLe4n.Kernel.carvePlacement X ∧ ∀ src, retypeHandOutRequiredAtSourceOnly X src := by
  have h0 : ∀ v p pm, root0.lookup v = some (p, pm) → p = ppage := fun v p pm h => by
    rw [root0_lookup] at h; cases h
  have h1 : ∀ v p pm, root1.lookup v = some (p, pm) → p = ppage := fun v p pm h => by
    rw [root1_lookup] at h; split at h
    · cases h; rfl
    · cases h
  have hT0 : root0.tableBase = none := rfl
  have hT1 : root1.tableBase = none := rfl
  have hK := kids_nil X hX
  rcases hX with rfl | rfl | rfl | rfl
  · exact ⟨s0_shape.carvePlacement h0 hT0 hK, s0_shape.retypeHandOutRequiredAtSourceOnly⟩
  · exact ⟨t1_shape.carvePlacement h0 hT0 hK, t1_shape.retypeHandOutRequiredAtSourceOnly⟩
  · exact ⟨m2_shape.clear.carvePlacement h1 hT1 hK, m2_shape.clear.retypeHandOutRequiredAtSourceOnly⟩
  · exact ⟨t3_shape.carvePlacement h1 hT1 hK, t3_shape.retypeHandOutRequiredAtSourceOnly⟩

/-- **The placement says something on the run**: after the map the root owns a
page, and a retype through the capability hands out bytes, from its free index
to its region's end. -/
theorem objectPage_and_retypeFreeIndex_below_end :
    t3.objectPage ppage ∧ ∃ c, t3.slotCapAt src = some c ∧
      ut.regionBase.toNat + retypeFreeIndex t3 src c < ut.regionBase.toNat + ut.regionSize := by
  obtain ⟨-, hRt, -, -, ⟨cn', hC, hL, -⟩, -⟩ := t3_shape
  refine ⟨⟨rootId, _, ppage, hRt, .inr ⟨vpage, permsW, by rw [root1_lookup]; rfl⟩, by decide⟩,
    cap.withFreeIndexWord idx, (SystemState.slotCapAt_of_object (r := src) hC).trans hL, ?_⟩
  have hle : retypeFreeIndex t3 src (cap.withFreeIndexWord idx) ≤ idx.toNat := by
    rw [retypeFreeIndex_eq_ite]; split
    · exact Nat.le_of_eq (Capability.withFreeIndexWord_freeIndex _ _)
    · exact Nat.zero_le _
  have := idx_lt
  have hs : ut.regionSize = 8192 := rfl
  omega

/-! ## A carved untyped: the placement with a record

The run above records no carve, so the placement's first half holds there with
nothing to say.  The state below holds a frame carved from the untyped's first
page, recorded as its child, and the capability's free index past it: the
frame's page lies inside the untyped's region, and the placement places it in
the record, below the index. -/

/-- The carved frame. -/
noncomputable def frId : SeLe4n.ObjId := ⟨14⟩
/-- The frame, at the untyped's base. -/
noncomputable def fr : FrameObject := { base := SeLe4n.PAddr.ofWord 0x40000000 }
/-- The capability with its free index past the frame. -/
noncomputable def capW : Capability := cap.withFreeIndexWord 4096
/-- The CNode holding that capability. -/
noncomputable def cnW : CNode := CNode.ofSlots 1 [(slot0, capW)]
/-- The frame's record: offset 0, one page. -/
noncomputable def frChild : UntypedChild := ⟨frId, 0, 4096⟩

/-- **The carved state**: the CNode, the untyped and the frame, with the
frame recorded as the untyped's child. -/
noncomputable def w : SystemState :=
  ((((default : SystemState).withObjectStored cnId (.cnode cnW)).withObjectStored utId
    (.untyped ut)).withObjectStored frId (.frame fr)).recordCarve utId frChild

theorem w_objects (k : SeLe4n.ObjId) :
    w.objects[k]? =
      if frId == k then some (.frame fr)
      else if utId == k then some (.untyped ut)
      else if cnId == k then some (.cnode cnW) else none := by
  show ((((default : SystemState).withObjectStored cnId (.cnode cnW)).withObjectStored utId
      (.untyped ut)).withObjectStored frId (.frame fr)).objects[k]? = _
  simp only [SystemState.withObjectStored_objects, ObjectStore.getElem?_insert',
    SystemState.default_objects_getElem?]

theorem w_kids (u : SeLe4n.ObjId) : w.cdt.carves.kids u = if u = utId then [frChild] else [] := by
  have e : w.cdt.carves = ((((default : SystemState).withObjectStored cnId (.cnode cnW)).withObjectStored
      utId (.untyped ut)).withObjectStored frId (.frame fr)).cdt.carves.record utId frChild := by
    show (CapDerivationTree.withCarves _ _).carves = _
    rw [CapDerivationTree.withCarves_carves]
  rw [e, withObjectStored_cdt, withObjectStored_cdt, withObjectStored_cdt]
  show (CapDerivationTree.empty.carves.record utId frChild).kids u = _
  rw [CapDerivationTree.empty_carves]
  unfold CarveRecords.record CarveRecords.empty
  by_cases h : u = utId <;> simp [h]

theorem cnW_lookup (s : SeLe4n.Slot) : cnW.lookup s = if s = slot0 then some capW else none := by
  show (CNode.ofSlots 1 [(slot0, capW)]).slots.get? s = _
  rw [CNode.slots_ofSlots]
  by_cases h : s = slot0
  · subst h; simp [slotListGet, slot0, cnodeRadixFor, SeLe4n.Slot.toNat]
  · simp only [h, ite_false, slotListGet, List.foldl_cons, List.foldl_nil]
    split <;> simp_all [eq_comm]

/-- The carved state's one capability. -/
theorem w_slotCapAt {r : SlotRef} {c : Capability} (hc : w.slotCapAt r = some c) : c = capW := by
  have hk := w_objects r.cnode
  by_cases h1 : frId = r.cnode
  · rw [SystemState.slotCapAt_of_object (o := .frame fr) (by rw [hk]; simp [h1])] at hc; cases hc
  by_cases h2 : utId = r.cnode
  · rw [SystemState.slotCapAt_of_object (o := .untyped ut) (by rw [hk]; simp [h1, h2])] at hc
    cases hc
  by_cases h3 : cnId = r.cnode
  · rw [SystemState.slotCapAt_of_object (o := .cnode cnW) (by rw [hk]; simp [h1, h2, h3])] at hc
    change cnW.lookup r.slot = some c at hc
    rw [cnW_lookup] at hc; split at hc
    · cases hc; rfl
    · cases hc
  · unfold SystemState.slotCapAt SystemState.getObject? at hc
    rw [hk] at hc; simp [h1, h2, h3] at hc

/-- **The placement holds at the carved state**: the frame's page is the
untyped's first page, inside its record, and the record ends at the
capability's free index. -/
theorem w_carvePlacement : SeLe4n.Kernel.carvePlacement w := by
  refine ⟨fun u U a hU _ h1 h2 hA => ?_, fun r c u U hc hT hU => ?_⟩
  · have hu : u = utId := by
      rw [w_objects] at hU
      by_cases e1 : frId = u
      · simp [e1] at hU
      by_cases e2 : utId = u
      · exact e2.symm
      · simp [e1, e2] at hU
    subst hu
    have hUt : U = ut := by rw [w_objects] at hU; simp [show frId ≠ utId by decide] at hU; exact hU.symm
    subst hUt
    refine ⟨frChild, by rw [w_kids]; simp, ?_⟩
    obtain ⟨oid, o, p, ho, hp, hw⟩ := hA
    rw [w_objects] at ho
    by_cases e1 : frId = oid
    · simp only [e1, beq_self_eq_true, ite_true, Option.some.injEq] at ho
      subst ho
      change p = fr.base at hp
      subst hp
      have hb : ut.regionBase.toNat = 0x40000000 := rfl
      have hp : fr.base.word.toNat = 0x40000000 := rfl
      have ha : a.word.toNat = a.toNat := rfl
      have hE : a.word = (a.word - fr.base.word) + fr.base.word := (UInt64.sub_add_cancel _ _).symm
      have hN := congrArg UInt64.toNat hE
      have hpg : SeLe4n.pageBytes = 4096 := rfl
      have hlt : a.toNat < 2 ^ 64 := a.word.toNat_lt
      rw [UInt64.toNat_add] at hN
      show _ + 0 ≤ _ ∧ _ < _ + 0 + 4096
      omega
    · by_cases e2 : utId = oid
      · simp [e1, e2] at ho; subst ho; exact hp.elim
      by_cases e3 : cnId = oid
      · simp [e1, e2, e3] at ho; subst ho; exact hp.elim
      · simp [e1, e2, e3] at ho
  · rw [w_slotCapAt hc]
    rw [w_kids]; split
    · intro ch hch
      simp only [List.mem_singleton] at hch; subst hch
      show 0 + 4096 ≤ capW.freeIndex
      rw [capW, Capability.withFreeIndexWord_freeIndex]; decide
    · intro ch hch; cases hch

/-- **The placement says something at the carved state**: the untyped records
a child, an owned page lies inside its region, and the capability's free index
lies below the region's end, so a retype through it hands out bytes. -/
theorem w_placement_nonvacuous :
    w.cdt.carves.kids utId ≠ [] ∧
      w.objectPage fr.base ∧ ut.regionBase.toNat ≤ fr.base.toNat ∧
      fr.base.toNat < ut.regionBase.toNat + ut.regionSize ∧
      ∃ r c, w.slotCapAt r = some c ∧ c.target = .object utId ∧ c.freeIndex < ut.regionSize := by
  refine ⟨by rw [w_kids]; simp, ⟨frId, .frame fr, fr.base, by rw [w_objects]; simp, rfl,
    by decide⟩, by decide, by decide, ⟨cnId, slot0⟩, capW, ?_, cap_target _, ?_⟩
  · rw [SystemState.slotCapAt_of_object (o := .cnode cnW) (by rw [w_objects]; simp [frId, utId, cnId])]
    exact (cnW_lookup slot0).trans (by simp)
  · rw [capW, Capability.withFreeIndexWord_freeIndex]; decide

/-- **WS-UC UC8.2: the run theorem's hypotheses can be met together, on a run
where they say something.**  The run holds a reset, a map, a kernel store into
the mapped page and a user store through the map's translation; each kernel
entry meets `HwEntryObligation` and the run's invariant meets `HwUserLevel`;
the run starts with nothing required zero and ends with a byte required zero,
which `hwCleared_run` then shows the hardware holds at zero. -/
theorem hwRun_hypotheses_satisfiable :
    ∃ (entry : SystemState → SystemState → Prop) (I : SystemState → Prop)
      (x y : SystemState × SeLe4n.GhostMemory),
      HwEntryObligation entry I ∧ HwUserLevel I ∧ HwRun entry x y ∧ I x.1 ∧
        x.1.pendingPhysicalWrites = [] ∧ hwCleared x.1 x.2 ∧
        (∃ a, clearedRequired y.1 a) ∧ hwCleared y.1 y.2 := by
  let M : SeLe4n.GhostMemory := SeLe4n.GhostFn.ofFn fun _ => 0xFF
  have hC0 : hwCleared s0 M := fun a hR => by
    rw [s0_shape.required_iff] at hR
    have : cap.freeIndexWord.toNat = 8192 := rfl
    have hs : ut.regionSize = 8192 := rfl
    omega
  have hRun := run M (fun _ => 0)
  refine ⟨Entry, Inv, _, _, entryObligation, userLevel, hRun, .inl rfl, s0_pending, hC0, ?_,
    (hwCleared_run entryObligation userLevel hRun (.inl rfl) s0_pending hC0).2.2⟩
  refine ⟨SeLe4n.PAddr.ofWord (0x40000000 + 8191), (t3_shape.required_iff _).mpr ⟨?_, ?_⟩⟩
  · have := idx_lt; have hb : ut.regionBase.toNat = 0x40000000 := rfl
    have ha : (SeLe4n.PAddr.ofWord (0x40000000 + 8191)).toNat = 0x40000000 + 8191 := rfl
    omega
  · have hb : ut.regionBase.toNat = 0x40000000 := rfl
    have hs : ut.regionSize = 8192 := rfl
    have ha : (SeLe4n.PAddr.ofWord (0x40000000 + 8191)).toNat = 0x40000000 + 8191 := rfl
    omega

end SeLe4n.Kernel.HardwareRunWitness
