-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Architecture.TableEntryAgreement
import SeLe4n.Kernel.Architecture.MappingCoverage
import SeLe4n.Kernel.Architecture.TableReferences

/-!
# Reading a translation from its leaf entry

The words a page's leaf entry holds — its descriptor and, in the second word,
its mapping epoch (WS-SX SX53.3 part 3.5.4) — are what the address space's
translation table holds for the page (`VSpaceRoot.leavesAgree`).  The kernel
reads them there, as seL4's `lookupPTSlot` does, rather than in a table beside
the address space: `leafDescriptorAt` and `leafEpochAt` read entry
`leafEntryIndex vaddr` of the leaf table the root's level-3 slot names, and read
`0` where the root holds no such table.  A record is live exactly while its
leaf entry holds a valid descriptor and the record's epoch (`leafEntryLive`).
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-! ## A record's page, read at its leaf

A capability's record is live while its address space still maps the address
to the frame and the leaf entry still holds a valid descriptor and the
record's epoch (`leafEntryLive`).  The finalising teardown only ever clears
leaf words: it zeroes whole entries, drops slots by their place in the walk
and erases objects, so a leaf entry it leaves valid holds the words it held
before (`leafWordsFall`), and a record it finds not live stays not live. -/

/-- **Whether `vaddr`'s leaf entry is valid and holds the epoch `e`**: one walk
to the leaf, both words read there.  Epoch `0` names no capability's mapping
(the tag hands out epochs from `1`, and the boot's own leaves carry `0`), so a
record naming it is never live. -/
@[inline] def leafEntryLive (st : SystemState) (rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) (e : UInt64) : Bool :=
  e != 0 &&
  if parentSlotPresent st rootId 4 (leafEntryIndex vaddr) then
    match st.getPageTable? (parentSlotTable st rootId 4 (leafEntryIndex vaddr)) with
    | some t =>
      t.entries.descriptorWord (leafEntryIndex vaddr) != 0 &&
        t.entries.secondWord (leafEntryIndex vaddr) == e
    | none => false
  else false

/-- `leafEntryLive` on the address's word: one walk to the leaf, the page
number one shift of the word (`leafEntryLive_eq_word`). -/
@[inline] def leafEntryLiveW (st : SystemState) (rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) (e : UInt64) : Bool :=
  let i := vaddr.word >>> 12
  e != 0 &&
  if parentSlotPresentW st rootId 4 i then
    match st.getPageTable? (parentSlotTableW st rootId 4 i) with
    | some t => t.entries.descriptorWordW i != 0 && t.entries.secondWordW i == e
    | none => false
  else false

@[csimp] theorem leafEntryLive_eq_word : @leafEntryLive = @leafEntryLiveW := by
  funext st rootId vaddr e
  unfold leafEntryLive leafEntryLiveW
  simp only [parentSlotPresentW_eq st rootId _ (by decide : 1 ≤ (4 : UInt64).toNat),
    parentSlotTableW_eq st rootId _ (by decide : 1 ≤ (4 : UInt64).toNat),
    TableEntries.descriptorWordW_eq, TableEntries.secondWordW_eq, leafEntryIndex_word]
  rfl

theorem leafEntryLive_eq (st : SystemState) (rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr)
    (e : UInt64) :
    leafEntryLive st rootId vaddr e =
      (e != 0 && (leafDescriptorAt st rootId vaddr != 0 && leafEpochAt st rootId vaddr == e)) := by
  unfold leafEntryLive leafDescriptorAt leafEpochAt
  congr 1
  by_cases hP : parentSlotPresent st rootId 4 (leafEntryIndex vaddr) = true
  · simp only [if_pos hP]
    cases st.getPageTable? (parentSlotTable st rootId 4 (leafEntryIndex vaddr)) <;> rfl
  · simp only [if_neg hP]; rfl

/-- **The leaf words of the root at `rootId` only fall from `st` to `st'`**: an
entry valid after holds the words it held before. -/
def leafWordsFall (st st' : SystemState) (rootId : SeLe4n.ObjId) : Prop :=
  ∀ v, leafDescriptorAt st' rootId v ≠ 0 →
    leafDescriptorAt st' rootId v = leafDescriptorAt st rootId v ∧
      leafEpochAt st' rootId v = leafEpochAt st rootId v

theorem leafWordsFall.refl (st : SystemState) (rootId : SeLe4n.ObjId) :
    leafWordsFall st st rootId := fun _ _ => ⟨rfl, rfl⟩

theorem leafWordsFall.trans {s1 s2 s3 : SystemState} {rootId : SeLe4n.ObjId}
    (h₁ : leafWordsFall s1 s2 rootId) (h₂ : leafWordsFall s2 s3 rootId) :
    leafWordsFall s1 s3 rootId := fun v hD =>
  let h := h₂ v hD
  let h' := h₁ v (h.1 ▸ hD)
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- **A record live after a falling step was live before it.** -/
theorem leafEntryLive_of_fall {st st' : SystemState} {rootId : SeLe4n.ObjId}
    (hF : leafWordsFall st st' rootId) {v : SeLe4n.VAddr} {e : UInt64}
    (h : leafEntryLive st' rootId v e = true) : leafEntryLive st rootId v e = true := by
  rw [leafEntryLive_eq] at h ⊢
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h ⊢
  obtain ⟨hD, hE⟩ := hF v h.2.1
  exact ⟨h.1, hD ▸ h.2.1, hE ▸ h.2.2⟩

/-- **A leaf translation present after the words fell was there before.** -/
theorem leafTranslationAt?_of_fall {st st' : SystemState} {rootId : SeLe4n.ObjId}
    (hF : leafWordsFall st st' rootId) {v : SeLe4n.VAddr} {x : SeLe4n.PAddr × PagePermissions}
    (h : leafTranslationAt? st' rootId v = some x) : leafTranslationAt? st rootId v = some x := by
  unfold leafTranslationAt? at h ⊢
  by_cases hD : leafDescriptorAt st' rootId v = 0
  · simp [hD] at h
  · rw [← (hF v hD).1]; exact h

/-- A root's slots only fall: a slot it holds after, it held before, naming the
same table. -/
def tablesFall (r r' : VSpaceRoot) : Prop :=
  ∀ l i, VSpaceRoot.slotPresentIn l i r'.tables = true →
    VSpaceRoot.slotPresentIn l i r.tables = true ∧
      VSpaceRoot.slotTableIn l i r'.tables = VSpaceRoot.slotTableIn l i r.tables

/-- A table's entries only fall: an entry valid after holds the words it held
before. -/
def entriesFall (a b : TableEntries) : Prop :=
  ∀ j, le64At b.bytes (TableEntries.entryOffset j) ≠ 0 →
    le64At b.bytes (TableEntries.entryOffset j) = le64At a.bytes (TableEntries.entryOffset j) ∧
      le64At b.bytes (TableEntries.entryOffset j + 8) =
        le64At a.bytes (TableEntries.entryOffset j + 8)

/-- **Every root and every page table only falls**: each after was the same
kind of object before, its slots and its valid entries kept. -/
def objectsFall (st st' : SystemState) : Prop :=
  (∀ (id : SeLe4n.ObjId) (r' : VSpaceRoot), st'.objects[id]? = some (KernelObject.vspaceRoot r') →
    ∃ r, st.objects[id]? = some (KernelObject.vspaceRoot r) ∧ tablesFall r r') ∧
  (∀ (id : SeLe4n.ObjId) (t' : PageTableObject), st'.objects[id]? = some (KernelObject.pageTable t') →
    ∃ t, st.objects[id]? = some (KernelObject.pageTable t) ∧ entriesFall t.entries t'.entries)

theorem tablesFall.refl (r : VSpaceRoot) : tablesFall r r := fun _ _ h => ⟨h, rfl⟩

theorem tablesFall_congr {r r' r'' : VSpaceRoot} (h : r'.tables = r''.tables)
    (hF : tablesFall r r'') : tablesFall r r' := by
  intro l i hP; rw [h] at hP ⊢; exact hF l i hP

theorem tablesFall_of_eq {r r' : VSpaceRoot} (h : r'.tables = r.tables) : tablesFall r r' := by
  intro l i hP; rw [h] at hP ⊢; exact ⟨hP, rfl⟩

/-- A slot list filtered by place in the walk holds a place exactly where the
filter keeps it and the list held it... -/
theorem slotPresentIn_filter_key (k : Nat → Nat → Bool) (l i : Nat) :
    ∀ ts : List PageTableSlot,
      VSpaceRoot.slotPresentIn l i (ts.filter fun s => k s.level s.index) =
        (k l i && VSpaceRoot.slotPresentIn l i ts)
  | [] => by simp [VSpaceRoot.slotPresentIn]
  | s :: rest => by
    have ih := slotPresentIn_filter_key k l i rest
    by_cases hm : s.level = l ∧ s.index = i
    · obtain ⟨rfl, rfl⟩ := hm
      cases hk : k s.level s.index <;>
        simp [hk, VSpaceRoot.slotPresentIn, ih]
    · have hm' : (s.level == l && s.index == i) = false := by
        cases h1 : s.level == l <;> cases h2 : s.index == i <;> simp_all
      cases hk : k s.level s.index <;>
        simp [hk, VSpaceRoot.slotPresentIn, ih, hm']

/-- ...and names the table the list named there. -/
theorem slotTableIn_filter_key (k : Nat → Nat → Bool) (l i : Nat) (hk : k l i = true) :
    ∀ ts : List PageTableSlot,
      VSpaceRoot.slotTableIn l i (ts.filter fun s => k s.level s.index) =
        VSpaceRoot.slotTableIn l i ts
  | [] => rfl
  | s :: rest => by
    have ih := slotTableIn_filter_key k l i hk rest
    by_cases hm : s.level = l ∧ s.index = i
    · obtain ⟨rfl, rfl⟩ := hm
      simp [hk, VSpaceRoot.slotTableIn]
    · have hm' : (s.level == l && s.index == i) = false := by
        cases h1 : s.level == l <;> cases h2 : s.index == i <;> simp_all
      cases hk' : k s.level s.index <;>
        simp [hk', VSpaceRoot.slotTableIn, ih, hm']

/-- **A root whose slots were filtered by their place in the walk only falls.** -/
theorem tablesFall_of_filter_key {r r' : VSpaceRoot} (k : Nat → Nat → Bool)
    (h : r'.tables = r.tables.filter fun s => k s.level s.index) : tablesFall r r' := by
  intro l i hP
  rw [h, slotPresentIn_filter_key] at hP
  simp only [Bool.and_eq_true] at hP
  rw [h, slotTableIn_filter_key k l i hP.1]
  exact ⟨hP.2, rfl⟩

/-- **The detach's root only falls**: it drops slots by their place alone. -/
theorem tablesFall_withoutTablesBeneath (r : VSpaceRoot) (inst : PageTableInstall)
    (table : SeLe4n.ObjId) : tablesFall r (r.withoutTablesBeneath inst table) :=
  tablesFall_of_filter_key
    (fun l i => !(l == inst.level && i == inst.index) &&
      !(decide (inst.level < l) && i >>> (9 * (l - inst.level)) == inst.index)) rfl

theorem entriesFall.refl (a : TableEntries) : entriesFall a a := fun _ _ => ⟨rfl, rfl⟩

theorem objectsFall_of_objects {st st' : SystemState}
    (h : ∀ (id : SeLe4n.ObjId) (o : KernelObject), st'.objects[id]? = some o →
      st.objects[id]? = some o) : objectsFall st st' :=
  ⟨fun _ r' hr => ⟨r', h _ _ hr, tablesFall.refl r'⟩,
    fun _ t' ht => ⟨t', h _ _ ht, entriesFall.refl _⟩⟩

/-- **A step that leaves every key as it was, or holding neither a root nor a
page table, only falls.** -/
theorem objectsFall_of_each {st st' : SystemState}
    (h : ∀ id : SeLe4n.ObjId, st'.objects[id]? = st.objects[id]? ∨
      ((∀ r, st'.objects[id]? ≠ some (KernelObject.vspaceRoot r)) ∧
        ∀ t, st'.objects[id]? ≠ some (KernelObject.pageTable t))) :
    objectsFall st st' := by
  refine ⟨fun id r' hr => ?_, fun id t' ht => ?_⟩
  · rcases h id with e | ⟨hR, -⟩
    · exact ⟨r', e ▸ hr, tablesFall.refl r'⟩
    · exact absurd hr (hR r')
  · rcases h id with e | ⟨-, hT⟩
    · exact ⟨t', e ▸ ht, entriesFall.refl _⟩
    · exact absurd ht (hT t')

/-- **A zeroed entry only falls.** -/
theorem entriesFall_writeEntry_zero (a : TableEntries) (k : Nat) :
    entriesFall a (a.writeEntry k 0 0) := by
  intro j hD
  by_cases hj : j % 512 = k % 512
  · exfalso; apply hD
    have hs : TableEntries.entryOffset j = TableEntries.entryOffset k := by
      unfold TableEntries.entryOffset; rw [hj]
    rw [hs]; exact (a.writeEntry_entryIs_self k 0 0).1
  · have hd : TableEntries.entryOffset j + 16 ≤ TableEntries.entryOffset k ∨
        TableEntries.entryOffset k + 16 ≤ TableEntries.entryOffset j := by
      unfold TableEntries.entryOffset; omega
    exact ⟨a.le64At_writeEntry_of_disjoint k _ 0 0 (by omega),
      a.le64At_writeEntry_of_disjoint k _ 0 0 (by omega)⟩

theorem objectsFall.refl (st : SystemState) : objectsFall st st :=
  objectsFall_of_objects fun _ _ h => h

theorem tablesFall.trans {r1 r2 r3 : VSpaceRoot} (h₁ : tablesFall r1 r2) (h₂ : tablesFall r2 r3) :
    tablesFall r1 r3 := fun l i hP =>
  let h := h₂ l i hP
  let h' := h₁ l i h.1
  ⟨h'.1, h.2.trans h'.2⟩

theorem entriesFall.trans {a b c : TableEntries} (h₁ : entriesFall a b) (h₂ : entriesFall b c) :
    entriesFall a c := fun j hD =>
  let h := h₂ j hD
  let h' := h₁ j (h.1 ▸ hD)
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem objectsFall.trans {s1 s2 s3 : SystemState} (h₁ : objectsFall s1 s2)
    (h₂ : objectsFall s2 s3) : objectsFall s1 s3 := by
  refine ⟨fun id r3 h3 => ?_, fun id t3 h3 => ?_⟩
  · obtain ⟨r2, h2, f2⟩ := h₂.1 id r3 h3
    obtain ⟨r1, h1, f1⟩ := h₁.1 id r2 h2
    exact ⟨r1, h1, f1.trans f2⟩
  · obtain ⟨t2, h2, f2⟩ := h₂.2 id t3 h3
    obtain ⟨t1, h1, f1⟩ := h₁.2 id t2 h2
    exact ⟨t1, h1, f1.trans f2⟩

/-- **A store of an object of the kind the key held, which only falls,
only falls.** -/
theorem objectsFall_storeObject {st st' : SystemState} {oid : SeLe4n.ObjId}
    {old new : KernelObject} (hInv : st.objects.invExt)
    (hOld : st.objects[oid]? = some old)
    (hStore : storeObject oid new st = .ok ((), st'))
    (hR : ∀ r', new = .vspaceRoot r' → ∃ r, old = .vspaceRoot r ∧ tablesFall r r')
    (hT : ∀ t', new = .pageTable t' → ∃ t, old = .pageTable t ∧ entriesFall t.entries t'.entries) :
    objectsFall st st' := by
  refine ⟨fun id r' h => ?_, fun id t' h => ?_⟩
  · by_cases hE : id = oid
    · subst hE
      rw [storeObject_objects_eq _ _ _ _ hInv hStore] at h
      obtain ⟨r, rfl, hF⟩ := hR r' (Option.some.inj h)
      exact ⟨r, hOld, hF⟩
    · rw [storeObject_objects_ne' _ _ _ _ ((), st') hE hInv hStore] at h
      exact ⟨r', h, tablesFall.refl r'⟩
  · by_cases hE : id = oid
    · subst hE
      rw [storeObject_objects_eq _ _ _ _ hInv hStore] at h
      obtain ⟨t, rfl, hF⟩ := hT t' (Option.some.inj h)
      exact ⟨t, hOld, hF⟩
    · rw [storeObject_objects_ne' _ _ _ _ ((), st') hE hInv hStore] at h
      exact ⟨t', h, entriesFall.refl _⟩

/-- **An entry write of the invalid entry only falls**: it writes a root's top
level, which no leaf read reads, or zeroes one entry of a table. -/
theorem objectsFall_writeSlotEntry_zero {rootId : SeLe4n.ObjId} {level index : Nat}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : writeSlotEntry rootId level index 0 0 st = .ok ((), st')) : objectsFall st st' := by
  rcases writeSlotEntry_cases h with rfl | ⟨root, -, hR, hS⟩ | ⟨t, -, -, hT, hS⟩
  · exact objectsFall.refl _
  · refine objectsFall_storeObject hInv hR hS (fun r' h' => ?_) (fun _ h' => by cases h')
    cases h'
    exact ⟨root, rfl, tablesFall_of_eq (tables_withTopEntry _ _ _ _)⟩
  · refine objectsFall_storeObject hInv hT hS (fun _ h' => by cases h') (fun t' h' => ?_)
    cases h'
    exact ⟨t, rfl, entriesFall_writeEntry_zero _ _⟩

/-- **Where every object only falls, every root's leaf words only fall.** -/
theorem leafWordsFall_of_objectsFall {st st' : SystemState} (h : objectsFall st st')
    (rootId : SeLe4n.ObjId) : leafWordsFall st st' rootId := by
  intro v hD
  have hSlot : ∀ k, parentSlotPresent st' rootId 4 k = true →
      parentSlotPresent st rootId 4 k = true ∧
        parentSlotTable st' rootId 4 k = parentSlotTable st rootId 4 k := by
    intro k hP
    unfold parentSlotPresent at hP
    unfold parentSlotPresent parentSlotTable
    cases hG' : st'.getVSpaceRoot? rootId with
    | none => rw [hG'] at hP; cases hP
    | some r' =>
      rw [hG'] at hP
      obtain ⟨r, hr, hT⟩ := h.1 rootId r' ((SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hG')
      rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr]
      exact hT _ _ hP
  unfold leafDescriptorAt at hD
  unfold leafDescriptorAt leafEpochAt
  by_cases hP : parentSlotPresent st' rootId 4 (leafEntryIndex v) = true
  · obtain ⟨hP0, hT0⟩ := hSlot _ hP
    simp only [hP, hP0, if_true] at hD ⊢
    rw [hT0] at hD ⊢
    cases hT' : st'.getPageTable? (parentSlotTable st rootId 4 (leafEntryIndex v)) with
    | none => rw [hT'] at hD; exact absurd rfl hD
    | some t' =>
      rw [hT'] at hD
      obtain ⟨t, ht, hE⟩ := h.2 _ t' ((SystemState.getPageTable?_eq_some_iff _ _ _).1 hT')
      rw [(SystemState.getPageTable?_eq_some_iff _ _ _).2 ht]
      exact hE _ hD
  · simp only [hP, Bool.false_eq_true, if_false] at hD
    exact absurd rfl hD


/-- **Where the root keeps its slots and every table one of its slots names
keeps its valid entries, its leaf words only fall.**  The per-root form of
`leafWordsFall_of_objectsFall`, for a step that may add objects elsewhere. -/
theorem leafWordsFall_of_slotTables {st st' : SystemState} {rootId : SeLe4n.ObjId}
    (hR : ∀ r', st'.objects[rootId]? = some (KernelObject.vspaceRoot r') →
      ∃ r, st.objects[rootId]? = some (KernelObject.vspaceRoot r) ∧ tablesFall r r')
    (hTab : ∀ (r' : VSpaceRoot) (s : PageTableSlot) (t' : PageTableObject),
      st'.objects[rootId]? = some (KernelObject.vspaceRoot r') → s ∈ r'.tables → s.level = 3 →
      st'.objects[s.table]? = some (KernelObject.pageTable t') →
      ∃ t, st.objects[s.table]? = some (KernelObject.pageTable t) ∧
        entriesFall t.entries t'.entries) :
    leafWordsFall st st' rootId := by
  intro v hD
  have hSlot : ∀ k, parentSlotPresent st' rootId 4 k = true →
      parentSlotPresent st rootId 4 k = true ∧
        parentSlotTable st' rootId 4 k = parentSlotTable st rootId 4 k := by
    intro k hP
    unfold parentSlotPresent at hP
    unfold parentSlotPresent parentSlotTable
    cases hG' : st'.getVSpaceRoot? rootId with
    | none => rw [hG'] at hP; cases hP
    | some r' =>
      rw [hG'] at hP
      obtain ⟨r, hr, hT⟩ := hR r' ((SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hG')
      rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr]
      exact hT _ _ hP
  unfold leafDescriptorAt at hD
  unfold leafDescriptorAt leafEpochAt
  by_cases hP : parentSlotPresent st' rootId 4 (leafEntryIndex v) = true
  · obtain ⟨r', s, hr', hs, hsl, hst⟩ := parentSlotTable_mem_level hP
    obtain ⟨hP0, hT0⟩ := hSlot _ hP
    simp only [hP, hP0, if_true] at hD ⊢
    rw [hT0] at hD ⊢ hst
    cases hT' : st'.getPageTable? (parentSlotTable st rootId 4 (leafEntryIndex v)) with
    | none => rw [hT'] at hD; exact absurd rfl hD
    | some t' =>
      rw [hT'] at hD
      have ht' := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT'
      rw [← hst] at ht'
      obtain ⟨t, ht, hE⟩ := hTab r' s t' hr' hs hsl ht'
      rw [hst] at ht
      rw [(SystemState.getPageTable?_eq_some_iff _ _ _).2 ht]
      exact hE _ hD
  · simp only [hP, Bool.false_eq_true, if_false] at hD
    exact absurd rfl hD

/-- **A root that holds no slot has no live leaf entry.** -/
theorem leafEntryLive_of_no_tables {st : SystemState} {rootId : SeLe4n.ObjId} {r : VSpaceRoot}
    (hr : st.objects[rootId]? = some (KernelObject.vspaceRoot r)) (ht : r.tables = [])
    (v : SeLe4n.VAddr) (e : UInt64) : leafEntryLive st rootId v e = false := by
  rw [leafEntryLive_eq]
  have : leafDescriptorAt st rootId v = 0 := by
    unfold leafDescriptorAt parentSlotPresent
    rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr]
    simp [ht, VSpaceRoot.slotPresentIn]
  simp [this]


/-- **An entry write above the leaves keeps every root's leaf words**: on a
state whose tables are each named by one slot, the table it writes is named by
a slot one level up from `level`, not a leaf slot, so no leaf read reaches it,
and a root's own top level is no leaf. -/
theorem writeSlotEntry_leafWordsFall_of_ne_leaf {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hInv : st.objects.invExt)
    (hTR : tableRefsRecorded st) (hl : level ≠ 4)
    (h : writeSlotEntry rootId level index d e st = .ok ((), st')) (rid : SeLe4n.ObjId) :
    leafWordsFall st st' rid := by
  refine leafWordsFall_of_slotTables (fun r' hr' => ?_) (fun r' s t' hr' hs hsl ht' => ?_)
  · obtain ⟨r, hr, hEq⟩ := writeSlotEntry_root_back hInv h hr'
    exact ⟨r, hr, tablesFall_of_eq (by rw [← hEq])⟩
  · obtain ⟨r, hr, hEq⟩ := writeSlotEntry_root_back hInv h hr'
    have hs0 : s ∈ r.tables := by rw [← hEq]; exact hs
    rcases writeSlotEntry_cases h with rfl | ⟨root, -, -, hS⟩ | ⟨t, hl1, hP, -, hS⟩
    · exact ⟨t', ht', entriesFall.refl _⟩
    · have hne : s.table ≠ rootId := fun hx => by
        rw [hx, storeObject_objects_eq _ _ _ _ hInv hS] at ht'; cases ht'
      exact ⟨t', (storeObject_objects_ne _ _ _ _ _ hne hInv hS).symm.trans ht',
        entriesFall.refl _⟩
    · by_cases hx : s.table = parentSlotTable st rootId level index
      · exfalso
        obtain ⟨root0, s0, hr0, hs0', hl0, ht0⟩ := parentSlotTable_mem_level hP
        have hE := (hTR.unique hr hs0 hr0 hs0' (hx.trans ht0.symm)).2
        subst hE
        omega
      · exact ⟨t', (storeObject_objects_ne _ _ _ _ _ hx hInv hS).symm.trans ht',
          entriesFall.refl _⟩

/-- **A leaf entry's write makes at most its own entry newly live**: on a state
whose tables are each named by one slot, a leaf entry live after the write of
entry `k` of the leaf table under `rootId` is that entry, holding the written
epoch, or another entry, live before.  The written table is named by one slot of
one root (`tableRefsRecorded.unique`), so no other root reads it, and the write
keeps every other entry's words (`TableEntries.le64At_writeEntry_of_disjoint`). -/
theorem writeSlotEntry_leafEntryLive {rootId : SeLe4n.ObjId} {k : Nat} {d e : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt) (hTR : tableRefsRecorded st)
    (h : writeSlotEntry rootId 4 k d e st = .ok ((), st')) {rid : SeLe4n.ObjId}
    {v : SeLe4n.VAddr} {e' : UInt64} (hL : leafEntryLive st' rid v e' = true) :
    (rid = rootId ∧ leafEntryIndex v = k ∧ e' = e) ∨
      (¬ (rid = rootId ∧ leafEntryIndex v = k) ∧ leafEntryLive st rid v e' = true) := by
  have hNo : st' = st →
      ¬ (parentSlotPresent st rootId 4 k = true ∧
        ∃ t, st.objects[parentSlotTable st rootId 4 k]? = some (.pageTable t)) →
      (rid = rootId ∧ leafEntryIndex v = k ∧ e' = e) ∨
        (¬ (rid = rootId ∧ leafEntryIndex v = k) ∧ leafEntryLive st rid v e' = true) := by
    intro hS hN
    subst hS
    refine .inr ⟨fun ⟨hr, hj⟩ => ?_, hL⟩
    rw [hr] at hL; rw [← hj] at hN
    apply hN
    unfold leafEntryLive at hL
    simp only [Bool.and_eq_true] at hL
    obtain ⟨-, hL⟩ := hL
    by_cases hP' : parentSlotPresent st' rootId 4 (leafEntryIndex v) = true
    · rw [if_pos hP'] at hL
      cases hT' : st'.getPageTable? (parentSlotTable st' rootId 4 (leafEntryIndex v)) with
      | none => rw [hT'] at hL; cases hL
      | some t => exact ⟨hP', t, (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT'⟩
    · rw [if_neg hP'] at hL; cases hL
  have main : ∀ t : PageTableObject, parentSlotPresent st rootId 4 k = true →
      st.objects[parentSlotTable st rootId 4 k]? = some (.pageTable t) →
      storeObject (parentSlotTable st rootId 4 k) (.pageTable (t.withEntry k d e)) st =
        .ok ((), st') →
      (rid = rootId ∧ leafEntryIndex v = k ∧ e' = e) ∨
        (¬ (rid = rootId ∧ leafEntryIndex v = k) ∧ leafEntryLive st rid v e' = true) := by
    intro t hP hT hS
    have hRoot : ∀ r', st'.objects[rid]? = some (KernelObject.vspaceRoot r') →
        st.objects[rid]? = some (KernelObject.vspaceRoot r') := by
      intro r' hr'
      have hne : rid ≠ parentSlotTable st rootId 4 k := fun hx => by
        rw [hx, storeObject_objects_eq _ _ _ _ hInv hS] at hr'; cases hr'
      rwa [storeObject_objects_ne _ _ _ _ _ hne hInv hS] at hr'
    have hSlot : ∀ j, parentSlotPresent st' rid 4 j = true →
        parentSlotPresent st rid 4 j = true ∧
          parentSlotTable st' rid 4 j = parentSlotTable st rid 4 j := by
      intro j hP'
      unfold parentSlotPresent at hP'
      unfold parentSlotPresent parentSlotTable
      cases hG' : st'.getVSpaceRoot? rid with
      | none => rw [hG'] at hP'; cases hP'
      | some r' =>
        rw [hG'] at hP'
        have hr := hRoot r' ((SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hG')
        rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr]
        exact ⟨hP', rfl⟩
    unfold leafEntryLive at hL ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hL ⊢
    obtain ⟨hE0, hL⟩ := hL
    by_cases hP' : parentSlotPresent st' rid 4 (leafEntryIndex v) = true
    · obtain ⟨hP0, hT0⟩ := hSlot _ hP'
      rw [if_pos hP', hT0] at hL
      cases hT' : st'.getPageTable? (parentSlotTable st rid 4 (leafEntryIndex v)) with
      | none => rw [hT'] at hL; cases hL
      | some t' =>
        rw [hT'] at hL
        dsimp only at hL
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
          TableEntries.descriptorWord, TableEntries.secondWord] at hL
        have ht' := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT'
        by_cases hx : parentSlotTable st rid 4 (leafEntryIndex v) = parentSlotTable st rootId 4 k
        · rw [hx, storeObject_objects_eq _ _ _ _ hInv hS] at ht'
          cases ht'
          obtain ⟨r1, s1, hr1, hs1, hl1, hi1, ht1⟩ := parentSlotTable_spec hP0
          obtain ⟨r2, s2, hr2, hs2, hl2, hi2, ht2⟩ := parentSlotTable_spec hP
          obtain ⟨hrr, hss⟩ := hTR.unique hr1 hs1 hr2 hs2 (by rw [ht1, ht2, hx])
          subst hrr hss
          have hi : leafEntryIndex v >>> 9 = k >>> 9 := hi1.symm.trans hi2
          by_cases hm : leafEntryIndex v % 512 = k % 512
          · left
            have hjk : leafEntryIndex v = k := by
              rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hi
              omega
            refine ⟨rfl, hjk, ?_⟩
            obtain ⟨-, hEp⟩ := hL
            rw [entries_withEntry, hjk] at hEp
            have := (TableEntries.writeEntry_entryIs_self t.entries k d e).2
            rw [this] at hEp
            exact hEp.symm
          · right
            refine ⟨fun ⟨_, hj⟩ => hm (by rw [hj]), hE0, ?_⟩
            rw [if_pos hP0, hx, (SystemState.getPageTable?_eq_some_iff _ _ _).2 hT]
            dsimp only
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
              TableEntries.descriptorWord, TableEntries.secondWord]
            have hd : TableEntries.entryOffset (leafEntryIndex v) + 16 ≤ TableEntries.entryOffset k ∨
                TableEntries.entryOffset k + 16 ≤ TableEntries.entryOffset (leafEntryIndex v) := by
              unfold TableEntries.entryOffset; omega
            rw [entries_withEntry, TableEntries.le64At_writeEntry_of_disjoint _ _ _ _ _ (by omega),
              TableEntries.le64At_writeEntry_of_disjoint _ _ _ _ _ (by omega)] at hL
            exact hL
        · right
          refine ⟨fun ⟨hr, hj⟩ => hx (by rw [hr, hj]), hE0, ?_⟩
          rw [storeObject_objects_ne _ _ _ _ _ hx hInv hS] at ht'
          rw [if_pos hP0, (SystemState.getPageTable?_eq_some_iff _ _ _).2 ht']
          dsimp only
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
            TableEntries.descriptorWord, TableEntries.secondWord]
          exact hL
    · rw [if_neg hP'] at hL; cases hL
  unfold writeSlotEntry at h
  rw [if_neg (by decide)] at h
  by_cases hP : parentSlotPresent st rootId 4 k = true
  · rw [if_pos hP] at h
    cases hT0 : st.getPageTable? (parentSlotTable st rootId 4 k) with
    | none =>
      rw [hT0] at h
      refine hNo (by cases h; rfl) (fun ⟨_, t, ht⟩ => ?_)
      rw [(SystemState.getPageTable?_eq_some_iff _ _ _).2 ht] at hT0; cases hT0
    | some t =>
      rw [hT0] at h
      exact main t hP ((SystemState.getPageTable?_eq_some_iff _ _ _).1 hT0) h
  · rw [if_neg hP] at h
    exact hNo (by cases h; rfl) (fun ⟨h1, _⟩ => hP h1)

/-! ## Tables installed nowhere

seL4 keeps a page table no address space holds empty: the unmap clears it
(`PageTableObject.uninstalled`) and the retype makes it clear.  So installing
one makes no leaf entry live (`clearTablesInvalid`). -/

/-- **A leaf entry's write is read back**: where the root holds the leaf table
of `v`, writing `v`'s leaf entry makes `v`'s descriptor the word written. -/
theorem leafDescriptorAt_writeSlotEntry_self {rootId : SeLe4n.ObjId} {v : SeLe4n.VAddr}
    {d e : UInt64} {st st' : SystemState} (hInv : st.objects.invExt)
    (hP : parentSlotPresent st rootId 4 (leafEntryIndex v) = true)
    (hT : ∃ t, st.objects[parentSlotTable st rootId 4 (leafEntryIndex v)]? = some (.pageTable t))
    (h : writeSlotEntry rootId 4 (leafEntryIndex v) d e st = .ok ((), st')) :
    leafDescriptorAt st' rootId v = d := by
  obtain ⟨t, ht⟩ := hT
  unfold writeSlotEntry at h
  rw [if_neg (by decide), if_pos hP, (SystemState.getPageTable?_eq_some_iff _ _ _).2 ht] at h
  obtain ⟨r, s, hr, -, -, -, -⟩ := parentSlotTable_spec hP
  have hne : rootId ≠ parentSlotTable st rootId 4 (leafEntryIndex v) := fun hx => by
    rw [← hx, hr] at ht; cases ht
  have hr' : st'.objects[rootId]? = some (.vspaceRoot r) := by
    rw [storeObject_objects_ne _ _ _ _ _ hne hInv h]; exact hr
  have hP' : parentSlotPresent st' rootId 4 (leafEntryIndex v) = true := by
    unfold parentSlotPresent at hP ⊢
    rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr'] at ⊢
    rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr] at hP
    exact hP
  have hTbl : parentSlotTable st' rootId 4 (leafEntryIndex v) =
      parentSlotTable st rootId 4 (leafEntryIndex v) := by
    unfold parentSlotTable
    rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr',
      (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr]
  unfold leafDescriptorAt
  rw [if_pos hP', hTbl, (SystemState.getPageTable?_eq_some_iff _ _ _).2
    (storeObject_objects_eq _ _ _ _ hInv h)]
  dsimp only
  rw [entries_withEntry]
  exact (TableEntries.writeEntry_entryIs_self t.entries _ d e).1

/-- **A leaf entry's write leaves every other leaf entry as it was**: no other
address of the root and no address of another root reads a new descriptor. -/
theorem leafDescriptorAt_writeSlotEntry_ne {rootId : SeLe4n.ObjId} {k : Nat} {d e : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt) (hTR : tableRefsRecorded st)
    (h : writeSlotEntry rootId 4 k d e st = .ok ((), st')) {rid : SeLe4n.ObjId}
    {v : SeLe4n.VAddr} (hNe : ¬ (rid = rootId ∧ leafEntryIndex v = k)) :
    leafDescriptorAt st' rid v = leafDescriptorAt st rid v := by
  unfold writeSlotEntry at h
  rw [if_neg (by decide)] at h
  by_cases hP : parentSlotPresent st rootId 4 k = true
  · rw [if_pos hP] at h
    cases hT0 : st.getPageTable? (parentSlotTable st rootId 4 k) with
    | none => rw [hT0] at h; cases h; rfl
    | some t =>
      rw [hT0] at h
      have hT := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT0
      -- the root at `rid` reads the same in both states
      have hG : st'.getVSpaceRoot? rid = st.getVSpaceRoot? rid := by
        by_cases hx : rid = (parentSlotTable st rootId 4 k)
        · have h1 : st.getVSpaceRoot? rid = none := by
            cases hg : st.getVSpaceRoot? rid with
            | none => rfl
            | some r =>
              have := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hg
              rw [hx, hT] at this; cases this
          have h2 : st'.getVSpaceRoot? rid = none := by
            cases hg : st'.getVSpaceRoot? rid with
            | none => rfl
            | some r =>
              have := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hg
              rw [hx, storeObject_objects_eq _ _ _ _ hInv h] at this; cases this
          rw [h1, h2]
        · cases hg : st.getVSpaceRoot? rid with
          | none =>
            cases hg' : st'.getVSpaceRoot? rid with
            | none => rfl
            | some r =>
              have := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hg'
              rw [storeObject_objects_ne _ _ _ _ _ hx hInv h] at this
              rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 this] at hg; cases hg
          | some r =>
            have := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hg
            rw [← storeObject_objects_ne _ _ _ _ _ hx hInv h] at this
            exact (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 this
      have hPeq : parentSlotPresent st' rid 4 (leafEntryIndex v) =
          parentSlotPresent st rid 4 (leafEntryIndex v) := by
        unfold parentSlotPresent; rw [hG]
      have hTeq : parentSlotTable st' rid 4 (leafEntryIndex v) =
          parentSlotTable st rid 4 (leafEntryIndex v) := by
        unfold parentSlotTable; rw [hG]
      unfold leafDescriptorAt
      rw [hPeq, hTeq]
      by_cases hP0 : parentSlotPresent st rid 4 (leafEntryIndex v) = true
      · rw [if_pos hP0, if_pos hP0]
        by_cases hx : parentSlotTable st rid 4 (leafEntryIndex v) = (parentSlotTable st rootId 4 k)
        · obtain ⟨r1, s1, hr1, hs1, -, hi1, ht1⟩ := parentSlotTable_spec hP0
          obtain ⟨r2, s2, hr2, hs2, -, hi2, ht2⟩ := parentSlotTable_spec hP
          obtain ⟨hrr, hss⟩ := hTR.unique hr1 hs1 hr2 hs2 (by rw [ht1, ht2, hx])
          subst hrr hss
          have hi : leafEntryIndex v >>> 9 = k >>> 9 := hi1.symm.trans hi2
          have hm : leafEntryIndex v % 512 ≠ k % 512 := fun hm => hNe ⟨rfl, by
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hi; omega⟩
          rw [hx, (SystemState.getPageTable?_eq_some_iff _ _ _).2
            (storeObject_objects_eq _ _ _ _ hInv h), (SystemState.getPageTable?_eq_some_iff _ _ _).2 hT]
          dsimp only
          simp only [TableEntries.descriptorWord]
          have hd : TableEntries.entryOffset (leafEntryIndex v) + 16 ≤ TableEntries.entryOffset k ∨
              TableEntries.entryOffset k + 16 ≤ TableEntries.entryOffset (leafEntryIndex v) := by
            unfold TableEntries.entryOffset; omega
          rw [entries_withEntry, TableEntries.le64At_writeEntry_of_disjoint _ _ _ _ _ (by omega)]
        · have hO := storeObject_objects_ne _ _ _ _ _ (Ne.symm (Ne.symm hx)) hInv h
          unfold SystemState.getPageTable?
          rw [hO]
      · rw [if_neg hP0, if_neg hP0]
  · rw [if_neg hP] at h; cases h; rfl

/-- **A step that keeps every table installed nowhere, with its entries, keeps
every such table cleared.** -/
theorem clearTablesInvalid_of_detachedKept {st st' : SystemState} (h : clearTablesInvalid st)
    (hK : ∀ (id : SeLe4n.ObjId) (t' : PageTableObject),
      st'.objects[id]? = some (KernelObject.pageTable t') → t'.installedIn = none →
      ∃ t, st.objects[id]? = some (KernelObject.pageTable t) ∧ t.installedIn = none ∧
        t.entries = t'.entries) :
    clearTablesInvalid st' := by
  intro id t' ht' hn j
  obtain ⟨t, ht, hn0, hE⟩ := hK id t' ht' hn
  rw [← hE]; exact h id t ht hn0 j

/-- **A step under which every table after was that table before keeps every
table installed nowhere cleared.** -/
theorem clearTablesInvalid_of_tablesKept {st st' : SystemState} (h : clearTablesInvalid st)
    (hK : ∀ (id : SeLe4n.ObjId) (t' : PageTableObject),
      st'.objects[id]? = some (KernelObject.pageTable t') →
      st.objects[id]? = some (KernelObject.pageTable t')) :
    clearTablesInvalid st' :=
  clearTablesInvalid_of_detachedKept h fun id t' ht' hn => ⟨t', hK id t' ht', hn, rfl⟩

/-- **An entry write keeps every table installed nowhere cleared**: it writes a
root's top level or a table a root's slot names, which is installed
(`tableRefsRecorded`). -/
theorem clearTablesInvalid_writeSlotEntry {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hInv : st.objects.invExt)
    (hTR : tableRefsRecorded st) (h : clearTablesInvalid st)
    (hW : writeSlotEntry rootId level index d e st = .ok ((), st')) : clearTablesInvalid st' := by
  rcases writeSlotEntry_cases hW with rfl | ⟨root, -, hR, hS⟩ | ⟨t, -, hP, hT, hS⟩
  · exact h
  · refine clearTablesInvalid_of_tablesKept h fun id t' ht' => ?_
    have hne : id ≠ rootId := fun hx => by
      rw [hx, storeObject_objects_eq _ _ _ _ hInv hS] at ht'; cases ht'
    rwa [storeObject_objects_ne _ _ _ _ _ hne hInv hS] at ht'
  · refine clearTablesInvalid_of_detachedKept h fun id t' ht' hn => ?_
    by_cases hx : id = parentSlotTable st rootId level index
    · exfalso
      rw [hx, storeObject_objects_eq _ _ _ _ hInv hS] at ht'
      cases ht'
      obtain ⟨root0, s0, hr0, hs0, -, ht0⟩ := parentSlotTable_mem_level hP
      obtain ⟨pt, hpt, hi⟩ := hTR rootId root0 s0 hr0 hs0
      rw [ht0, hT] at hpt; cases hpt
      rw [installedIn_withEntry] at hn
      rw [hn] at hi; cases hi
    · exact ⟨t', by rwa [storeObject_objects_ne _ _ _ _ _ hx hInv hS] at ht', hn, rfl⟩

theorem clearTablesInvalid_of_objects_eq {st st' : SystemState}
    (hO : st'.objects = st.objects) (h : clearTablesInvalid st) : clearTablesInvalid st' :=
  fun id t ht => h id t (hO ▸ ht)

/-- **A root store keeps every table installed nowhere cleared**: it writes no
table. -/
theorem clearTablesInvalid_storeRoot {rid : SeLe4n.ObjId} {r : VSpaceRoot} {st st' : SystemState}
    (hInv : st.objects.invExt) (hS : storeObject rid (.vspaceRoot r) st = .ok ((), st'))
    (h : clearTablesInvalid st) : clearTablesInvalid st' := by
  refine clearTablesInvalid_of_tablesKept h fun id t' ht' => ?_
  have hne : id ≠ rid := fun hx => by
    rw [hx, storeObject_objects_eq _ _ _ _ hInv hS] at ht'; cases ht'
  rwa [storeObject_objects_ne _ _ _ _ _ hne hInv hS] at ht'

/-- **A write of the invalid entry keeps every table installed nowhere
cleared**, whichever table it writes: a cleared table written invalid stays
cleared. -/
theorem clearTablesInvalid_writeSlotEntry_zero {rootId : SeLe4n.ObjId} {level index : Nat}
    {st st' : SystemState} (hInv : st.objects.invExt) (h : clearTablesInvalid st)
    (hW : writeSlotEntry rootId level index 0 0 st = .ok ((), st')) : clearTablesInvalid st' := by
  rcases writeSlotEntry_cases hW with rfl | ⟨root, -, -, hS⟩ | ⟨t, -, -, hT, hS⟩
  · exact h
  · exact clearTablesInvalid_storeRoot hInv hS h
  · intro id t' ht' hn j
    by_cases hx : id = parentSlotTable st rootId level index
    · rw [hx, storeObject_objects_eq _ _ _ _ hInv hS] at ht'
      cases ht'
      rw [installedIn_withEntry] at hn
      rw [entries_withEntry]
      by_cases hj : index % 512 = j % 512
      · have hs := TableEntries.writeEntry_entryIs_self t.entries index 0 0
        unfold TableEntries.entryIs TableEntries.entryOffset at hs ⊢
        rw [← hj]; exact hs
      · exact (TableEntries.entryIs_writeEntry_ne _ _ _ _ _ hj).2 (h _ t hT hn j)
    · exact h id t' (by rwa [storeObject_objects_ne _ _ _ _ _ hx hInv hS] at ht') hn j

theorem slotPresentIn_append (l i : Nat) (a b : List PageTableSlot) :
    VSpaceRoot.slotPresentIn l i (a ++ b) =
      (VSpaceRoot.slotPresentIn l i a || VSpaceRoot.slotPresentIn l i b) := by
  induction a with
  | nil => simp [VSpaceRoot.slotPresentIn]
  | cons s rest ih => simp only [List.cons_append, VSpaceRoot.slotPresentIn, ih, Bool.or_assoc]

theorem slotTableIn_append_of_present {l i : Nat} {a : List PageTableSlot}
    (b : List PageTableSlot) (h : VSpaceRoot.slotPresentIn l i a = true) :
    VSpaceRoot.slotTableIn l i (a ++ b) = VSpaceRoot.slotTableIn l i a := by
  induction a with
  | nil => simp [VSpaceRoot.slotPresentIn] at h
  | cons s rest ih =>
    simp only [List.cons_append, VSpaceRoot.slotTableIn]
    cases hm : (s.level == l && s.index == i)
    · simp only [VSpaceRoot.slotPresentIn, hm, Bool.false_or] at h
      simp only [Bool.false_eq_true, if_false]; exact ih h
    · simp

theorem slotTableIn_append_of_absent {l i : Nat} {a : List PageTableSlot}
    (b : List PageTableSlot) (h : VSpaceRoot.slotPresentIn l i a = false) :
    VSpaceRoot.slotTableIn l i (a ++ b) = VSpaceRoot.slotTableIn l i b := by
  induction a with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, VSpaceRoot.slotTableIn]
    cases hm : (s.level == l && s.index == i)
    · simp only [VSpaceRoot.slotPresentIn, hm, Bool.false_or] at h
      simp only [Bool.false_eq_true, if_false]; exact ih h
    · simp [VSpaceRoot.slotPresentIn, hm] at h

/-- **A root that gains a slot naming a cleared table keeps every root's leaf
words falling**: a leaf read through the new slot reads the cleared table, whose
every entry is invalid, and any other read reads what it read before. -/
theorem leafWordsFall_of_slotAdded {s s2 : SystemState} {rootId tableId : SeLe4n.ObjId}
    {root : VSpaceRoot} {level index : Nat} (hInv : s.objects.invExt)
    (hR : s.objects[rootId]? = some (.vspaceRoot root))
    (hClear : ∀ t, s.objects[tableId]? = some (.pageTable t) → ∀ j, t.entries.entryIs j 0 0)
    (hS : storeObject rootId (.vspaceRoot (root.withTableSlot level index tableId)) s = .ok ((), s2))
    (rid : SeLe4n.ObjId) : leafWordsFall s s2 rid := by
  have hNe : ∀ k, k ≠ rootId → s2.objects[k]? = s.objects[k]? := fun k hk =>
    storeObject_objects_ne _ _ _ _ _ hk hInv hS
  have hAt := storeObject_objects_eq _ _ _ _ hInv hS
  have hPT : ∀ (id : SeLe4n.ObjId) (t : PageTableObject), s2.objects[id]? = some (KernelObject.pageTable t) → s.objects[id]? = some (KernelObject.pageTable t) := by
    intro id t h
    by_cases hk : id = rootId
    · rw [hk, hAt] at h; cases h
    · rwa [hNe id hk] at h
  intro v hD
  unfold leafDescriptorAt at hD
  unfold leafDescriptorAt leafEpochAt
  by_cases hP : parentSlotPresent s2 rid 4 (leafEntryIndex v) = true
  · have hcase : (parentSlotPresent s rid 4 (leafEntryIndex v) = true ∧
        parentSlotTable s2 rid 4 (leafEntryIndex v) = parentSlotTable s rid 4 (leafEntryIndex v)) ∨
        parentSlotTable s2 rid 4 (leafEntryIndex v) = tableId := by
      unfold parentSlotPresent at hP
      unfold parentSlotPresent parentSlotTable
      by_cases hk : rid = rootId
      · subst hk
        rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hAt] at hP ⊢
        rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hR]
        simp only [VSpaceRoot.withTableSlot] at hP ⊢
        rw [slotPresentIn_append] at hP
        cases h0 : VSpaceRoot.slotPresentIn (4 - 1) (leafEntryIndex v >>> 9) root.tables
        · right
          rw [slotTableIn_append_of_absent _ h0]
          rw [h0, Bool.false_or] at hP
          simp only [VSpaceRoot.slotPresentIn, Bool.or_false] at hP
          simp only [VSpaceRoot.slotTableIn, hP, if_true, PageTableSlot.table_ofNat]
        · left; exact ⟨rfl, slotTableIn_append_of_present _ h0⟩
      · left
        have hG : s2.getVSpaceRoot? rid = s.getVSpaceRoot? rid := by
          unfold SystemState.getVSpaceRoot?; rw [hNe rid hk]
        rw [hG] at hP ⊢; exact ⟨hP, rfl⟩
    rcases hcase with ⟨hP0, hT0⟩ | hT0
    · simp only [hP, hP0, if_true] at hD ⊢
      rw [hT0] at hD ⊢
      cases hT' : s2.getPageTable? (parentSlotTable s rid 4 (leafEntryIndex v)) with
      | none => rw [hT'] at hD; exact absurd rfl hD
      | some t' =>
        rw [hT'] at hD
        have ht := hPT _ _ ((SystemState.getPageTable?_eq_some_iff _ _ _).1 hT')
        rw [(SystemState.getPageTable?_eq_some_iff _ _ _).2 ht]
        exact ⟨rfl, rfl⟩
    · exfalso
      simp only [hP, if_true] at hD
      rw [hT0] at hD
      cases hT' : s2.getPageTable? tableId with
      | none => rw [hT'] at hD; exact hD rfl
      | some t' =>
        rw [hT'] at hD
        exact hD (hClear t' (hPT _ _ ((SystemState.getPageTable?_eq_some_iff _ _ _).1 hT')) _).1
  · simp only [hP, Bool.false_eq_true, if_false] at hD
    exact absurd rfl hD

/-! ## The leaf entry is the translation

With the leaf agreement (`leafEntriesAgree`), every translation's walk
complete (`mappingsCovered`) and every slot's table recorded
(`tableRefsRecorded`), the descriptor the walk reaches for a page-aligned
address is the descriptor of the root's translation there, and zero where it
has none: the leaf entry is the translation, and a read of it is a read of the
root's translation. -/

/-- **Where the root holds the page's leaf slot, the page's leaf descriptor is
its translation's**: the leaf agreement alone, no walk completeness. -/
theorem leafDescriptorAt_eq_mapping_of_slot {st : SystemState} {rootId : SeLe4n.ObjId}
    {root : VSpaceRoot} {v : SeLe4n.VAddr}
    (hR : st.objects[rootId]? = some (.vspaceRoot root)) (hB : root.tableBase.isSome = true)
    (hLeaf : leafEntriesAgree st) (hRefs : tableRefsRecorded st)
    (hAl : v.toNat % SeLe4n.pageBytes = 0)
    (hS : ∃ p ∈ root.tables, p.level = 3 ∧ p.index = leafEntryIndex v >>> 9) :
    leafDescriptorAt st rootId v = mappingDescriptorWord root v := by
  obtain ⟨q, hq, hql, hqi⟩ := hS
  have hP : parentSlotPresent st rootId 4 (leafEntryIndex v) = true := by
    unfold parentSlotPresent
    rw [(SystemState.getVSpaceRoot?_eq_some_iff st rootId root).2 hR]
    exact slotPresentIn_of_mem hq (by rw [hql]) hqi
  unfold leafDescriptorAt
  rw [if_pos hP]
  obtain ⟨root', s, hR', hs, hl, hi, ht⟩ := parentSlotTable_spec hP
  rw [hR] at hR'; cases hR'
  rw [← ht]
  obtain ⟨pt, hpt, -⟩ := hRefs rootId root s hR hs
  rw [(SystemState.getPageTable?_eq_some_iff st _ _).2 hpt]
  obtain ⟨-, hL⟩ := hLeaf rootId root hR hB
  have hE := hL s hs (by rw [hl]) pt hpt (leafEntryIndex v % 512) (Nat.mod_lt _ (by decide))
  rw [hi, shiftRight9_mul_add, leafPageVAddr_leafEntryIndex hAl] at hE
  exact ((entryIs_mod _ _ _ _).1 hE).1


/-- **A complete walk to a page reaches its leaf table**: the level-3 slot the
walk passes through is present, and the table it names is a page table
(`tableRefsRecorded`), so the leaf entry write lands. -/
theorem leafWalkReady {st : SystemState} {rootId : SeLe4n.ObjId} {root : VSpaceRoot}
    {v : SeLe4n.VAddr} (hR : st.objects[rootId]? = some (.vspaceRoot root))
    (hRefs : tableRefsRecorded st) (hW : root.walkComplete v = true)
    (hAl : v.toNat % SeLe4n.pageBytes = 0) :
    parentSlotPresent st rootId 4 (leafEntryIndex v) = true ∧
      ∃ t, st.objects[parentSlotTable st rootId 4 (leafEntryIndex v)]? = some (.pageTable t) := by
  have hP : parentSlotPresent st rootId 4 (leafEntryIndex v) = true := by
    obtain ⟨s, hs, hsl, hsi⟩ := (walkComplete_iff root v).1 hW 3 (by decide)
    unfold parentSlotPresent
    rw [(SystemState.getVSpaceRoot?_eq_some_iff st rootId root).2 hR]
    refine slotPresentIn_of_mem hs (by rw [hsl]) ?_
    rw [hsi, ← indexOf_three_leafPageVAddr _ (leafEntryIndex_lt v), leafPageVAddr_leafEntryIndex hAl]
  refine ⟨hP, ?_⟩
  obtain ⟨root', s, hR', hs, -, -, ht⟩ := parentSlotTable_spec hP
  rw [hR] at hR'; cases hR'
  obtain ⟨pt, hpt, -⟩ := hRefs rootId root s hR hs
  exact ⟨pt, ht ▸ hpt⟩

/-- **A root store that keeps the root's slots keeps every slot recorded.** -/
theorem tableRefsRecorded_storeRoot_tables {st st0 st' : SystemState} {rootId : SeLe4n.ObjId}
    {root root' : VSpaceRoot} (hInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hR : st.objects[rootId]? = some (.vspaceRoot root)) (hTab : root'.tables = root.tables)
    (h0 : st0.objects = st.objects)
    (hS : storeObject rootId (.vspaceRoot root') st0 = .ok ((), st')) :
    tableRefsRecorded st' := by
  have hInv0 : st0.objects.invExt := h0 ▸ hInv
  refine tableRefsRecorded_of_views hRefs (fun id r' hr => ?_) (fun id pt hpt => ?_)
  · by_cases hEq : id = rootId
    · subst hEq
      rw [storeObject_objects_eq _ _ _ _ hInv0 hS] at hr; cases hr
      exact ⟨root, hR, fun s hs => hTab ▸ hs⟩
    · rw [storeObject_objects_ne _ _ _ _ _ hEq hInv0 hS, h0] at hr
      exact ⟨r', hr, fun _ hs => hs⟩
  · have hNe : id ≠ rootId := fun e => by rw [e, hR] at hpt; cases hpt
    refine ⟨pt, ?_, rfl⟩
    rw [storeObject_objects_ne _ _ _ _ _ hNe hInv0 hS, h0]; exact hpt


/-- **A leaf read reads the roots' slots and the page tables alone.** -/
theorem leafDescriptorAt_congr {st st' : SystemState}
    (hR : ∀ x, (st'.getVSpaceRoot? x).map VSpaceRoot.tables = (st.getVSpaceRoot? x).map VSpaceRoot.tables)
    (hP : ∀ x, st'.getPageTable? x = st.getPageTable? x) (rid : SeLe4n.ObjId) (v : SeLe4n.VAddr) :
    leafDescriptorAt st' rid v = leafDescriptorAt st rid v := by
  have h1 : parentSlotPresent st' rid 4 (leafEntryIndex v) = parentSlotPresent st rid 4 (leafEntryIndex v) := by
    have := hR rid; unfold parentSlotPresent
    cases ha : st'.getVSpaceRoot? rid <;> cases hb : st.getVSpaceRoot? rid <;> simp_all
  have h2 : parentSlotTable st' rid 4 (leafEntryIndex v) = parentSlotTable st rid 4 (leafEntryIndex v) := by
    have := hR rid; unfold parentSlotTable
    cases ha : st'.getVSpaceRoot? rid <;> cases hb : st.getVSpaceRoot? rid <;> simp_all
  unfold leafDescriptorAt; rw [h1, h2, hP]

/-- **A root store that keeps the root's slots keeps every leaf read.** -/
theorem leafDescriptorAt_storeRoot_tables {st st0 st' : SystemState} {rootId : SeLe4n.ObjId}
    {root root' : VSpaceRoot} (hInv : st.objects.invExt)
    (hR : st.objects[rootId]? = some (.vspaceRoot root)) (hTab : root'.tables = root.tables)
    (h0 : st0.objects = st.objects)
    (hS : storeObject rootId (.vspaceRoot root') st0 = .ok ((), st')) (rid : SeLe4n.ObjId)
    (v : SeLe4n.VAddr) : leafDescriptorAt st' rid v = leafDescriptorAt st rid v := by
  have hInv0 : st0.objects.invExt := h0 ▸ hInv
  have hO : ∀ x, x ≠ rootId → st'.objects[x]? = st.objects[x]? := fun x hx => by
    rw [storeObject_objects_ne _ _ _ _ _ hx hInv0 hS, h0]
  refine leafDescriptorAt_congr (fun x => ?_) (fun x => ?_) rid v
  · by_cases hx : x = rootId
    · subst hx
      simp only [SystemState.getVSpaceRoot?, storeObject_objects_eq _ _ _ _ hInv0 hS, hR,
        Option.map_some, hTab]
    · simp only [SystemState.getVSpaceRoot?, hO x hx]
  · by_cases hx : x = rootId
    · subst hx
      simp only [SystemState.getPageTable?, storeObject_objects_eq _ _ _ _ hInv0 hS, hR]
    · simp only [SystemState.getPageTable?, hO x hx]

/-- **A root rewritten in its slot with its tables kept keeps every leaf
entry**, at any load of the object table (the key is present, so the store
writes in place). -/
theorem leafDescriptorAt_storeVSpaceRootWith {st : SystemState} {rootId : SeLe4n.ObjId}
    {root : VSpaceRoot} (hR : st.objects[rootId]? = some (.vspaceRoot root))
    {f : VSpaceRoot → VSpaceRoot} (hTab : (f root).tables = root.tables)
    (rid : SeLe4n.ObjId) (v : SeLe4n.VAddr) :
    leafDescriptorAt (st.storeVSpaceRootWith rootId f) rid v = leafDescriptorAt st rid v := by
  have hK := ObjectStore.findsKey_of_getElem? hR
  have hO := SystemState.storeVSpaceRootWith_objects hR f
  refine leafDescriptorAt_congr (fun x => ?_) (fun x => ?_) rid v
  · by_cases hx : rootId = x
    · subst hx
      simp only [SystemState.getVSpaceRoot?, hO, ObjectStore.getElem?_insert_self_of_findsKey _ hK,
        hR, Option.map_some, hTab]
    · simp only [SystemState.getVSpaceRoot?, hO, ObjectStore.getElem?_insert_ne_of_findsKey _ _ hK hx]
  · by_cases hx : rootId = x
    · subst hx
      simp only [SystemState.getPageTable?, hO, ObjectStore.getElem?_insert_self_of_findsKey _ hK, hR]
    · simp only [SystemState.getPageTable?, hO, ObjectStore.getElem?_insert_ne_of_findsKey _ _ hK hx]

/-- **A leaf entry's write is read back**, at any load of the object table:
where the root holds the leaf table of `v`, writing `v`'s leaf entry makes
`v`'s descriptor the word written. -/
theorem leafDescriptorAt_writeSlotEntryState_self {rootId : SeLe4n.ObjId} {v : SeLe4n.VAddr}
    {d e : UInt64} {st : SystemState}
    (hP : parentSlotPresent st rootId 4 (leafEntryIndex v) = true)
    (hT : ∃ t, st.objects[parentSlotTable st rootId 4 (leafEntryIndex v)]? = some (.pageTable t)) :
    leafDescriptorAt (writeSlotEntryState rootId 4 (leafEntryIndex v) d e st) rootId v = d := by
  obtain ⟨t, ht⟩ := hT
  obtain ⟨r, -, hr, -, -, -, -⟩ := parentSlotTable_spec hP
  have hK := ObjectStore.findsKey_of_getElem? ht
  have hne : parentSlotTable st rootId 4 (leafEntryIndex v) ≠ rootId := fun hx => by
    rw [hx, hr] at ht; cases ht
  have hO : (writeSlotEntryState rootId 4 (leafEntryIndex v) d e st).objects =
      st.objects.insert (parentSlotTable st rootId 4 (leafEntryIndex v))
        (.pageTable (t.withEntry (leafEntryIndex v) d e)) := by
    unfold writeSlotEntryState
    rw [if_neg (by decide), if_pos hP]
    exact SystemState.storePageTableWith_objects ht _
  have hr' : (writeSlotEntryState rootId 4 (leafEntryIndex v) d e st).objects[rootId]? =
      some (.vspaceRoot r) := by
    rw [hO, ObjectStore.getElem?_insert_ne_of_findsKey _ _ hK hne]; exact hr
  have hP' : parentSlotPresent (writeSlotEntryState rootId 4 (leafEntryIndex v) d e st) rootId 4
      (leafEntryIndex v) = true := by
    unfold parentSlotPresent at hP ⊢
    rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr']
    rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr] at hP
    exact hP
  have hTbl : parentSlotTable (writeSlotEntryState rootId 4 (leafEntryIndex v) d e st) rootId 4
      (leafEntryIndex v) = parentSlotTable st rootId 4 (leafEntryIndex v) := by
    unfold parentSlotTable
    rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr',
      (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr]
  unfold leafDescriptorAt
  rw [if_pos hP', hTbl, (SystemState.getPageTable?_eq_some_iff _ _ _).2
    (by rw [hO, ObjectStore.getElem?_insert_self_of_findsKey _ hK])]
  dsimp only
  rw [entries_withEntry]
  exact (TableEntries.writeEntry_entryIs_self t.entries _ d e).1

end SeLe4n.Kernel.Architecture
