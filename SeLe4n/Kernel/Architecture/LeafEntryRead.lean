-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Architecture.TableEntryAgreement

/-!
# Reading a translation from its leaf entry

The words a page's leaf entry holds — its descriptor and, in the second word,
its mapping epoch (WS-SX SX53.3 part 3.5.4) — are what the address space's
proof-only view holds for the page (`VSpaceRoot.leavesAgree`).  The kernel
reads them there, as seL4's `lookupPTSlot` does: `leafDescriptorAt` and
`leafEpochAt` read entry `leafEntryIndex vaddr` of the leaf table the walk to
the address finds, and read `0` where it finds no such table; together they are
the position's `entryWords` (`leafWords_eq`).  A record is live exactly while
its leaf entry holds a valid descriptor and the record's epoch
(`leafEntryLive`).
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- **The two leaf words of an address are the entry the walk to it reads.** -/
theorem leafWords_eq (st : SystemState) (rootId : SeLe4n.ObjId) (v : SeLe4n.VAddr) :
    (leafDescriptorAt st rootId v, leafEpochAt st rootId v) =
      entryWords st rootId 4 (leafEntryIndex v) := by
  rw [entryWords_succ _ _ (by omega)]
  unfold leafDescriptorAt leafEpochAt tableWords parentSlotPresent parentSlotTable
  by_cases h0 : walkTable st rootId 3 (leafEntryIndex v >>> 9) = 0
  · simp [h0]
  · simp only [Nat.reduceSub, h0, ne_eq, not_false_eq_true, bne_iff_ne, ↓reduceIte]
    cases st.getPageTable? ⟨walkTable st rootId 3 (leafEntryIndex v >>> 9)⟩ <;> rfl

theorem leafDescriptorAt_eq_words (st : SystemState) (rootId : SeLe4n.ObjId) (v : SeLe4n.VAddr) :
    leafDescriptorAt st rootId v = (entryWords st rootId 4 (leafEntryIndex v)).1 :=
  congrArg Prod.fst (leafWords_eq st rootId v)

theorem leafEpochAt_eq_words (st : SystemState) (rootId : SeLe4n.ObjId) (v : SeLe4n.VAddr) :
    leafEpochAt st rootId v = (entryWords st rootId 4 (leafEntryIndex v)).2 :=
  congrArg Prod.snd (leafWords_eq st rootId v)

/-! ## A record's page, read at its leaf

A capability's record is live while its address space still maps the address
to the frame and the leaf entry still holds a valid descriptor and the
record's epoch (`leafEntryLive`).  The finalising teardown only ever clears
leaf words: it zeroes whole entries and erases objects, so a leaf entry it leaves valid holds the words it held
before (`leafWordsFall`), and a record it finds not live stays not live. -/

/-- **Whether `vaddr`'s leaf entry is valid and holds the epoch `e`.**  Epoch
`0` names no capability's mapping (the tag hands out epochs from `1`, and the
boot's own leaves carry `0`), so a record naming it is never live.  The kernel
reads both words with one walk (`leafEntryLive_eq_word`). -/
noncomputable def leafEntryLive (st : SystemState) (rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) (e : UInt64) : Bool :=
  e != 0 && (leafDescriptorAt st rootId vaddr != 0 && leafEpochAt st rootId vaddr == e)

/-- `leafEntryLive` on the address's word: one walk to the leaf, the page
number one shift of the word (`leafEntryLive_eq_word`). -/
@[inline] def leafEntryLiveW (st : SystemState) (rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) (e : UInt64) : Bool :=
  let i := vaddr.word >>> 12
  if e == 0 then false
  else
    let table := walkTableW st rootId 3 (i >>> 9)
    if table == 0 then false
    else match st.getPageTable? ⟨table⟩ with
      | some t => t.entries.descriptorWordW i != 0 && t.entries.secondWordW i == e
      | none => false

theorem leafEntryLive_eq (st : SystemState) (rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr)
    (e : UInt64) :
    leafEntryLive st rootId vaddr e =
      (e != 0 && (leafDescriptorAt st rootId vaddr != 0 && leafEpochAt st rootId vaddr == e)) :=
  rfl

@[csimp] theorem leafEntryLive_eq_word : @leafEntryLive = @leafEntryLiveW := by
  funext st rootId vaddr e
  rw [leafEntryLive_eq, leafDescriptorAt_eq_words, leafEpochAt_eq_words,
    entryWords_succ _ _ (by omega)]
  unfold leafEntryLiveW tableWords
  simp only [walkTableW_leaf, TableEntries.descriptorWordW_eq, TableEntries.secondWordW_eq,
    leafEntryIndex_word, Nat.reduceSub, beq_iff_eq]
  by_cases he : e = 0
  · simp [he]
  · by_cases h0 : walkTable st rootId 3 (leafEntryIndex vaddr >>> 9) = 0
    · simp [he, h0]
    · simp only [he, h0, ↓reduceIte]
      cases st.getPageTable? ⟨walkTable st rootId 3 (leafEntryIndex vaddr >>> 9)⟩ <;> simp [he]

/-- A leaf entry is live exactly where its entry holds a valid descriptor and
the record's epoch, not `0`. -/
theorem leafEntryLive_iff {st : SystemState} {rootId : SeLe4n.ObjId} {v : SeLe4n.VAddr}
    {e : UInt64} : leafEntryLive st rootId v e = true ↔
      e ≠ 0 ∧ (entryWords st rootId 4 (leafEntryIndex v)).1 ≠ 0 ∧
        (entryWords st rootId 4 (leafEntryIndex v)).2 = e := by
  rw [leafEntryLive_eq, leafDescriptorAt_eq_words, leafEpochAt_eq_words]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]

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

/-- **A step that keeps or clears every leaf entry of a root lets its leaf words
only fall.** -/
theorem leafWordsFall_of_words {st st' : SystemState} {rootId : SeLe4n.ObjId}
    (h : ∀ i, entryWords st' rootId 4 i = entryWords st rootId 4 i ∨
      entryWords st' rootId 4 i = (0, 0)) : leafWordsFall st st' rootId := by
  intro v hD
  rw [leafDescriptorAt_eq_words] at hD
  simp only [leafDescriptorAt_eq_words, leafEpochAt_eq_words]
  rcases h (leafEntryIndex v) with hE | hE
  · rw [hE]; exact ⟨rfl, rfl⟩
  · rw [hE] at hD; exact absurd rfl hD

/-- A table's entries only fall: an entry after holds the words it held before,
or is invalid. -/
def entriesFall (a b : TableEntries) : Prop :=
  ∀ j, (b.descriptorWord j, b.secondWord j) = (a.descriptorWord j, a.secondWord j) ∨
    (b.descriptorWord j, b.secondWord j) = (0, 0)

/-- A root's top level only falls: it gains no table page, and its entries only
fall. -/
def rootFalls (r r' : VSpaceRoot) : Prop :=
  r'.tableBased = true → r.tableBased = true ∧ entriesFall r.topEntries r'.topEntries

/-- **Every root and every page table only falls**: each after was the same
kind of object before, its entries kept or invalid. -/
def objectsFall (st st' : SystemState) : Prop :=
  (∀ (id : SeLe4n.ObjId) (r' : VSpaceRoot), st'.objects[id]? = some (KernelObject.vspaceRoot r') →
    ∃ r, st.objects[id]? = some (KernelObject.vspaceRoot r) ∧ rootFalls r r') ∧
  (∀ (id : SeLe4n.ObjId) (t' : PageTableObject), st'.objects[id]? = some (KernelObject.pageTable t') →
    ∃ t, st.objects[id]? = some (KernelObject.pageTable t) ∧ entriesFall t.entries t'.entries)

theorem entriesFall.refl (a : TableEntries) : entriesFall a a := fun _ => .inl rfl

theorem rootFalls_of_eq {r r' : VSpaceRoot} (hB : r'.tableBased = r.tableBased)
    (hE : r'.topEntries = r.topEntries) : rootFalls r r' :=
  fun h => ⟨hB ▸ h, hE ▸ entriesFall.refl _⟩

theorem rootFalls.refl (r : VSpaceRoot) : rootFalls r r := rootFalls_of_eq rfl rfl

/-- **A cleared table only falls.** -/
theorem entriesFall_of_clear (a : TableEntries) {b : TableEntries} (h : ∀ j, b.entryIs j 0 0) :
    entriesFall a b := fun j =>
  have := (TableEntries.entryIs_iff _ _ _ _).1 (h j)
  .inr (Prod.ext this.1 this.2)

theorem objectsFall_of_objects {st st' : SystemState}
    (h : ∀ (id : SeLe4n.ObjId) (o : KernelObject), st'.objects[id]? = some o →
      st.objects[id]? = some o) : objectsFall st st' :=
  ⟨fun _ r' hr => ⟨r', h _ _ hr, rootFalls.refl r'⟩,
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
    · exact ⟨r', e ▸ hr, rootFalls.refl r'⟩
    · exact absurd hr (hR r')
  · rcases h id with e | ⟨-, hT⟩
    · exact ⟨t', e ▸ ht, entriesFall.refl _⟩
    · exact absurd ht (hT t')

/-- **A zeroed entry only falls.** -/
theorem entriesFall_writeEntry_zero (a : TableEntries) (k : Nat) :
    entriesFall a (a.writeEntry k 0 0) := by
  intro j
  by_cases hj : k % 512 = j % 512
  · have := (TableEntries.entryIs_iff _ _ _ _).1
      ((entryIs_mod _ j _ _).1 (hj ▸ (entryIs_mod _ k _ _).2 (a.writeEntry_entryIs_self k 0 0)))
    exact .inr (Prod.ext this.1 this.2)
  · have := TableEntries.words_writeEntry_ne a 0 0 hj
    exact .inl (Prod.ext this.1 this.2)

theorem objectsFall.refl (st : SystemState) : objectsFall st st :=
  objectsFall_of_objects fun _ _ h => h

theorem entriesFall.trans {a b c : TableEntries} (h₁ : entriesFall a b) (h₂ : entriesFall b c) :
    entriesFall a c := fun j => by
  rcases h₂ j with h | h
  · rw [h]; exact h₁ j
  · exact .inr h

theorem rootFalls.trans {r1 r2 r3 : VSpaceRoot} (h₁ : rootFalls r1 r2) (h₂ : rootFalls r2 r3) :
    rootFalls r1 r3 := fun h =>
  let ⟨b, e⟩ := h₂ h
  let ⟨b', e'⟩ := h₁ b
  ⟨b', e'.trans e⟩

theorem objectsFall.trans {s1 s2 s3 : SystemState} (h₁ : objectsFall s1 s2)
    (h₂ : objectsFall s2 s3) : objectsFall s1 s3 := by
  refine ⟨fun id r3 h3 => ?_, fun id t3 h3 => ?_⟩
  · obtain ⟨r2, h2, f2⟩ := h₂.1 id r3 h3
    obtain ⟨r1, h1, f1⟩ := h₁.1 id r2 h2
    exact ⟨r1, h1, f1.trans f2⟩
  · obtain ⟨t2, h2, f2⟩ := h₂.2 id t3 h3
    obtain ⟨t1, h1, f1⟩ := h₁.2 id t2 h2
    exact ⟨t1, h1, f1.trans f2⟩

/-- A store reads back at its own key, on any store. -/
theorem storeObject_get_self {st st' : SystemState} {oid : SeLe4n.ObjId} {o : KernelObject}
    (h : storeObject oid o st = .ok ((), st')) : st'.objects[oid]? = some o := by
  unfold storeObject at h; cases h
  exact (ObjectStore.getElem?_insert' _ _ _ _).trans (ite_eq_left (beq_self_eq_true oid))

/-- A store leaves every other key's read, on any store. -/
theorem storeObject_get_other {st st' : SystemState} {oid id : SeLe4n.ObjId} {o : KernelObject}
    (hNe : id ≠ oid) (h : storeObject oid o st = .ok ((), st')) :
    st'.objects[id]? = st.objects[id]? := by
  unfold storeObject at h; cases h
  exact (ObjectStore.getElem?_insert' _ _ _ _).trans
    (ite_eq_right fun e => hNe (eq_of_beq e).symm)

/-- **A store of an object of the kind the key held, which only falls,
only falls.** -/
theorem objectsFall_storeObject {st st' : SystemState} {oid : SeLe4n.ObjId}
    {old new : KernelObject}
    (hOld : st.objects[oid]? = some old)
    (hStore : storeObject oid new st = .ok ((), st'))
    (hR : ∀ r', new = .vspaceRoot r' → ∃ r, old = .vspaceRoot r ∧ rootFalls r r')
    (hT : ∀ t', new = .pageTable t' → ∃ t, old = .pageTable t ∧ entriesFall t.entries t'.entries) :
    objectsFall st st' := by
  refine ⟨fun id r' h => ?_, fun id t' h => ?_⟩
  · by_cases hE : id = oid
    · subst hE
      rw [storeObject_get_self hStore] at h
      obtain ⟨r, rfl, hF⟩ := hR r' (Option.some.inj h)
      exact ⟨r, hOld, hF⟩
    · rw [storeObject_get_other hE hStore] at h
      exact ⟨r', h, rootFalls.refl r'⟩
  · by_cases hE : id = oid
    · subst hE
      rw [storeObject_get_self hStore] at h
      obtain ⟨t, rfl, hF⟩ := hT t' (Option.some.inj h)
      exact ⟨t, hOld, hF⟩
    · rw [storeObject_get_other hE hStore] at h
      exact ⟨t', h, entriesFall.refl _⟩

attribute [local irreducible] TableEntries.writeEntry TableEntries.secondWord
  TableEntries.descriptorWord

/-- **An entry write of the invalid entry only falls**: it zeroes one entry of a
root's top level or of a table. -/
theorem objectsFall_writeSlotEntry_zero {rootId : SeLe4n.ObjId} {level index : Nat}
    {st st' : SystemState}
    (h : writeSlotEntry rootId level index 0 0 st = .ok ((), st')) : objectsFall st st' := by
  rcases writeSlotEntry_cases h with rfl | ⟨root, -, hR, hS⟩ | ⟨t, -, -, hT, hS⟩
  · exact objectsFall.refl _
  · refine objectsFall_storeObject hR hS (fun r' h' => ?_) (fun _ h' => by cases h')
    refine ⟨root, rfl, ?_⟩
    rw [← KernelObject.vspaceRoot.inj h']
    exact fun hb => ⟨hb, entriesFall_writeEntry_zero _ _⟩
  · refine objectsFall_storeObject hT hS (fun _ h' => by cases h') (fun t' h' => ?_)
    refine ⟨t, rfl, ?_⟩
    rw [← KernelObject.pageTable.inj h']
    exact entriesFall_writeEntry_zero _ _

/-- A top level that only falls. -/
theorem topWords_fall {r r' : VSpaceRoot} (h : rootFalls r r') (j : Nat) :
    topWords r' j = topWords r j ∨ topWords r' j = (0, 0) := by
  cases hb : r'.tableBased with
  | false => exact .inr (topWords_of_not_based hb j)
  | true =>
    obtain ⟨hb0, hE⟩ := h hb
    unfold topWords
    rw [hb, hb0]
    by_cases hj : j < 512
    · rw [decide_eq_true hj]; exact hE j
    · rw [decide_eq_false hj]; exact .inr rfl

/-- **Where every object only falls, every entry a walk reads is kept or
invalid.** -/
theorem objectsFall_words {st st' : SystemState} (h : objectsFall st st') (rootId : SeLe4n.ObjId)
    (l i : Nat) (h1 : 1 ≤ l) :
    entryWords st' rootId l i = entryWords st rootId l i ∨ entryWords st' rootId l i = (0, 0) := by
  refine entryWords_fall (fun r j => ?_) (fun w j => ?_) rootId l i h1
  · rw [entryWords_one, entryWords_one]
    cases hR : st'.getVSpaceRoot? r with
    | none => exact .inr rfl
    | some r' =>
      obtain ⟨r0, hr0, hF⟩ := h.1 r r' ((SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR)
      rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr0]
      exact topWords_fall hF j
  · unfold tableWords
    split
    · exact .inl rfl
    · cases hT : st'.getPageTable? ⟨w⟩ with
      | none => exact .inr rfl
      | some t' =>
        obtain ⟨t, ht, hF⟩ := h.2 _ t' ((SystemState.getPageTable?_eq_some_iff _ _ _).1 hT)
        rw [(SystemState.getPageTable?_eq_some_iff _ _ _).2 ht]
        exact hF j

/-- Where every object only falls, each walk is kept or finds nothing. -/
theorem objectsFall_walk {st st' : SystemState} (h : objectsFall st st') (rootId : SeLe4n.ObjId)
    (l i : Nat) : walkTable st' rootId l i = walkTable st rootId l i ∨
      walkTable st' rootId l i = 0 :=
  walkTable_fall (objectsFall_words h) rootId l i

/-- **Once an entry is invalid, no walk finds a table there.**  An earlier table
of the walk may have been the one written, and then too the walk falls to
nothing. -/
theorem walkTable_writeSlotEntry_zero {rootId : SeLe4n.ObjId} {level index : Nat}
    {st st' : SystemState}
    (h : writeSlotEntry rootId level index 0 0 st = .ok ((), st')) :
    walkTable st' rootId level index = 0 := by
  have hF := objectsFall_writeSlotEntry_zero h
  match level, h with
  | 0, _ => unfold walkTable; split <;> rfl
  | 1, h =>
    simp only [writeSlotEntry, Nat.le_refl, ↓reduceIte] at h
    cases hR : st.getVSpaceRoot? rootId with
    | none => rw [hR] at h; cases h; exact walkTable_of_root_none hR _ _
    | some root =>
      rw [hR] at h
      rw [walkTable_eq_words (by omega) (by omega), entryWords_one,
        (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 (storeObject_get_self h)]
      dsimp only
      unfold topWords
      split
      · exact (congrArg UInt64.toUInt32 (TableEntries.words_writeEntry_self _ _ _ _).2).trans
              SeLe4n.ObjId.zero_toUInt32
      · rfl
  | l + 2, h =>
    by_cases hl : l + 2 ≤ 3
    · rw [show l + 2 = (l + 1) + 1 from rfl, walkTable_succ (by omega) (by omega)]
      rcases objectsFall_walk hF rootId (l + 1) (index >>> 9) with hW | hW
      · rw [hW]
        simp only [writeSlotEntry, show ¬ l + 2 ≤ 1 by omega, ↓reduceIte, parentSlotPresent,
          parentSlotTable, show l + 2 - 1 = l + 1 from rfl, bne_iff_ne, ne_eq] at h
        generalize walkTable st rootId (l + 1) (index >>> 9) = w at h
        unfold nextTableWord
        by_cases h0 : w = 0
        · rw [ite_eq_left h0]
        · rw [ite_eq_right h0]
          rw [ite_eq_left h0] at h
          cases hT : st.getPageTable? ⟨w⟩ with
          | none => rw [hT] at h; cases h; rw [hT]
          | some t =>
            rw [hT] at h
            rw [(SystemState.getPageTable?_eq_some_iff _ _ _).2
              (storeObject_get_self h)]
            exact (congrArg UInt64.toUInt32 (TableEntries.words_writeEntry_self _ _ _ _).2).trans
              SeLe4n.ObjId.zero_toUInt32
      · rw [hW, nextTableWord_zero]
    · unfold walkTable
      split
      · rw [ite_eq_right hl]
      · rfl

/-- A table a record's walk finds sits at level 1 or below. -/
theorem tableHeldAt_level {st : SystemState} {inst : PageTableInstall} {tableId : SeLe4n.ObjId}
    (h : tableHeldAt st inst tableId = true) : 1 ≤ inst.level := by
  rcases Nat.eq_zero_or_pos inst.level with h0 | h0
  · unfold tableHeldAt walkTable at h
    rw [h0] at h
    cases hR : st.getVSpaceRoot? inst.root <;> simp [hR, walkTableFrom_zero] at h
  · exact h0

/-- **After the unmap of an installed table no walk finds a table where it
was.** -/
theorem pageTableUnmap_walk_zero {tableId : SeLe4n.ObjId} {st st' : SystemState}
    {table : PageTableObject} {inst : PageTableInstall}
    {root : VSpaceRoot} (hT : st.getPageTable? tableId = some table)
    (hI : table.installedIn = some inst) (hR : st.getVSpaceRoot? inst.root = some root)
    (hLive : tableHeldAt st inst tableId = true)
    (h : pageTableUnmap tableId st = .ok ((), st')) :
    walkTable st' inst.root inst.level inst.index = 0 := by
  simp only [pageTableUnmap, hT, hI, hR, hLive, ↓reduceIte] at h
  cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
  | error e => rw [hS1] at h; cases h
  | ok p =>
    obtain ⟨⟨⟩, st1⟩ := p
    rw [hS1] at h
    dsimp only at h
    cases h2 : storeObject inst.root (.vspaceRoot (root.withoutSubtree inst))
        (performDetachWrites st1 root inst tableId) with
    | error e => rw [h2] at h; cases h
    | ok p2 =>
      obtain ⟨⟨⟩, st2⟩ := p2
      rw [h2] at h
      exact walkTable_writeSlotEntry_zero h

/-- **Where every object only falls and every table keeps its install record,
every table a walk finds is still recorded.** -/
theorem tableRefsRecorded_of_objectsFall {st st' : SystemState} (h : tableRefsRecorded st)
    (hF : objectsFall st st')
    (hP : ∀ (id : SeLe4n.ObjId) (pt : PageTableObject), st.objects[id]? = some (.pageTable pt) →
      ∃ pt', st'.objects[id]? = some (.pageTable pt') ∧ pt'.installedIn = pt.installedIn) :
    tableRefsRecorded st' :=
  tableRefsRecorded_of_fall h (fun r l i h0 => (objectsFall_walk hF r l i).resolve_right h0)
    (fun _ _ _ _ pt hp => hP _ pt hp)

/-- **A root whose top level is all invalid has every walk stop short.** -/
theorem walkTable_of_top_clear {st : SystemState} {rootId : SeLe4n.ObjId} {r : VSpaceRoot}
    (hr : st.objects[rootId]? = some (KernelObject.vspaceRoot r))
    (hE : ∀ j, r.topEntries.entryIs j 0 0) (l i : Nat) : walkTable st rootId l i = 0 := by
  have hTop : ∀ j, entryWords st rootId 1 j = (0, 0) := fun j => by
    rw [entryWords_one, (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr]
    dsimp only
    unfold topWords
    split
    · have := (TableEntries.entryIs_iff _ _ _ _).1 (hE j)
      exact Prod.ext this.1 this.2
    · rfl
  refine walkTable_of_words_zero fun h1 => ?_
  by_cases hl : l = 1
  · subst hl; exact hTop i
  · exact entryWords_beneath_zero (l₀ := 1) (i₀ := i >>> (9 * (l - 1))) (by omega)
      (fun j => by rw [walkTable_of_words_zero (fun _ => hTop _), tableWords_zero]) (by omega)
      ⟨by omega, rfl⟩

/-- **An object stored at a key no object held, no root holding a table, moves
no walk**: every table a walk finds was recorded in an object, so it is not the
new one. -/
theorem walkTable_of_freshObject {st st' : SystemState} {k : SeLe4n.ObjId} {obj : KernelObject}
    (hRefs : tableRefsRecorded st) (hFresh : st.objects[k]? = none)
    (hK : st'.objects[k]? = some obj) (hNe : ∀ j, j ≠ k → st'.objects[j]? = st.objects[j]?)
    (hTop : ∀ root, obj = .vspaceRoot root → ∀ j, root.topEntries.entryIs j 0 0)
    (r : SeLe4n.ObjId) (l i : Nat) : walkTable st' r l i = walkTable st r l i := by
  by_cases hr : r = k
  · subst hr
    have hN : st.getVSpaceRoot? r = none := by simp [SystemState.getVSpaceRoot?, hFresh]
    rw [walkTable_of_root_none hN]
    cases hG : st'.getVSpaceRoot? r with
    | none => exact walkTable_of_root_none hG l i
    | some R =>
      have hR := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hG
      exact walkTable_of_top_clear hR (hTop R (Option.some.inj (hK.symm.trans hR))) l i
  · refine walkTable_of_words (entryWords_congr_at ?_ (fun l i h0 j => ?_) l i)
    · unfold SystemState.getVSpaceRoot?; rw [hNe r hr]
    · obtain ⟨pt, _, hp, -⟩ := hRefs r l i h0
      have hx : (⟨walkTable st r l i⟩ : SeLe4n.ObjId) ≠ k := fun e => by
        rw [e, hFresh] at hp; cases hp
      unfold tableWords SystemState.getPageTable?
      rw [hNe _ hx]

/-- **Where every object only falls, every root's leaf words only fall.** -/
theorem leafWordsFall_of_objectsFall {st st' : SystemState} (h : objectsFall st st')
    (rootId : SeLe4n.ObjId) : leafWordsFall st st' rootId :=
  leafWordsFall_of_words fun i => objectsFall_words h rootId 4 i (by omega)

/-- **Where the root's top level and every table its walks find only fall, its
leaf words only fall.**  The per-root form of `leafWordsFall_of_objectsFall`,
for a step that may add objects elsewhere. -/
theorem leafWordsFall_of_walkTables {st st' : SystemState} {rootId : SeLe4n.ObjId}
    (hR : ∀ r', st'.objects[rootId]? = some (KernelObject.vspaceRoot r') →
      ∃ r, st.objects[rootId]? = some (KernelObject.vspaceRoot r) ∧ rootFalls r r')
    (hTab : ∀ (l i : Nat) (t' : PageTableObject), (st'.getVSpaceRoot? rootId).isSome = true →
      walkTable st rootId l i ≠ 0 →
      st'.objects[(⟨walkTable st rootId l i⟩ : SeLe4n.ObjId)]? = some (KernelObject.pageTable t') →
      ∃ t, st.objects[(⟨walkTable st rootId l i⟩ : SeLe4n.ObjId)]? =
        some (KernelObject.pageTable t) ∧ entriesFall t.entries t'.entries) :
    leafWordsFall st st' rootId := by
  cases hS : (st'.getVSpaceRoot? rootId).isSome with
  | false =>
    exact leafWordsFall_of_words fun i =>
      .inr (entryWords_of_no_root (by simpa using hS) 4 i (by omega))
  | true =>
  refine leafWordsFall_of_words fun i => entryWords_fall_at (fun j => ?_) (fun l i h0 j => ?_) 4 i
    (by omega)
  · rw [entryWords_one, entryWords_one]
    cases hG : st'.getVSpaceRoot? rootId with
    | none => exact .inr rfl
    | some r' =>
      obtain ⟨r0, hr0, hF⟩ := hR r' ((SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hG)
      rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr0]
      exact topWords_fall hF j
  · unfold tableWords
    rw [ite_eq_right h0, ite_eq_right h0]
    cases hT : st'.getPageTable? ⟨walkTable st rootId l i⟩ with
    | none => exact .inr rfl
    | some t' =>
      obtain ⟨t, ht, hF⟩ := hTab l i t' hS h0 ((SystemState.getPageTable?_eq_some_iff _ _ _).1 hT)
      rw [(SystemState.getPageTable?_eq_some_iff _ _ _).2 ht]
      exact hF j

/-- **A root whose top level is all invalid has no live leaf entry.** -/
theorem leafEntryLive_of_top_clear {st : SystemState} {rootId : SeLe4n.ObjId} {r : VSpaceRoot}
    (hr : st.objects[rootId]? = some (KernelObject.vspaceRoot r))
    (hE : ∀ j, r.topEntries.entryIs j 0 0)
    (v : SeLe4n.VAddr) (e : UInt64) : leafEntryLive st rootId v e = false := by
  cases hL : leafEntryLive st rootId v e with
  | false => rfl
  | true =>
    rw [leafEntryLive_iff, entryWords_succ _ _ (by omega), walkTable_of_top_clear hr hE,
      tableWords_zero] at hL
    exact absurd rfl hL.2.1

/-- **An install lets every root's leaf words only fall**: it writes no leaf
entry, and every leaf entry of the table it installs is invalid. -/
theorem TableInstalled.leafWordsFall {st st' : SystemState} {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {level : Nat} {table : PageTableObject}
    (h : TableInstalled st st' tableId rootId vaddr level table) (rid : SeLe4n.ObjId) :
    leafWordsFall st st' rid := by
  have hLv := (walkMissingLevel?_some h.missing).1
  refine leafWordsFall_of_words fun i => ?_
  by_cases hP : rid = rootId ∧ atOrBeneath level (PageTableSlot.indexOf level vaddr) 4 i
  · obtain ⟨rfl, hAB⟩ := hP
    exact .inr (h.beneath 4 i (by omega) hAB)
  · exact .inl (h.words rid 4 i (by omega) hP)

/-- **A clear entry that only falls stays clear.** -/
theorem entriesFall.clear {a b : TableEntries} (h : entriesFall a b)
    (hA : ∀ j, a.entryIs j 0 0) (j : Nat) : b.entryIs j 0 0 := by
  have hA' := (TableEntries.entryIs_iff _ _ _ _).1 (hA j)
  refine (TableEntries.entryIs_iff _ _ _ _).2 ?_
  rcases h j with hE | hE
  · exact ⟨(congrArg Prod.fst hE).trans hA'.1, (congrArg Prod.snd hE).trans hA'.2⟩
  · exact ⟨congrArg Prod.fst hE, congrArg Prod.snd hE⟩

/-- **A leaf entry's write makes at most its own entry newly live**: on a state
whose walks each find a table of their own, a leaf entry live after the write
of entry `k` under `rootId` is that entry, holding the written epoch, or
another entry, live before (`writeSlotEntry_words`). -/
theorem writeSlotEntry_leafEntryLive {rootId : SeLe4n.ObjId} {k : Nat} {d e : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt) (hTR : tableRefsRecorded st)
    (h : writeSlotEntry rootId 4 k d e st = .ok ((), st')) {rid : SeLe4n.ObjId}
    {v : SeLe4n.VAddr} {e' : UInt64} (hL : leafEntryLive st' rid v e' = true) :
    (rid = rootId ∧ leafEntryIndex v = k ∧ e' = e) ∨
      (¬ (rid = rootId ∧ leafEntryIndex v = k) ∧ leafEntryLive st rid v e' = true) := by
  obtain ⟨hKeep, hIs, hNo⟩ := writeSlotEntry_words hInv (by omega) (by omega)
    (fun h0 r l i hE => hTR.unique h0 hE) h
  rw [leafEntryLive_iff] at hL
  by_cases hP : rid = rootId ∧ leafEntryIndex v = k
  · obtain ⟨rfl, rfl⟩ := hP
    by_cases hr : entryReached st rid 4 (leafEntryIndex v)
    · rw [hIs hr] at hL; exact .inl ⟨rfl, rfl, hL.2.2.symm⟩
    · rw [hNo hr] at hL; exact absurd rfl hL.2.1
  · refine .inr ⟨hP, ?_⟩
    rw [hKeep rid 4 _ (by omega) (fun hB => hP ⟨hB.1, by simpa [atOrBeneath] using hB.2⟩)] at hL
    rwa [leafEntryLive_iff]

/-- **A leaf entry's write is read back**: where the walk finds the leaf table
of `v`, writing `v`'s leaf entry makes `v`'s descriptor the word written. -/
theorem leafDescriptorAt_writeSlotEntry_self {rootId : SeLe4n.ObjId} {v : SeLe4n.VAddr}
    {d e : UInt64} {st st' : SystemState} (hInv : st.objects.invExt) (hTR : tableRefsRecorded st)
    (hP : walkTable st rootId 3 (leafEntryIndex v >>> 9) ≠ 0)
    (h : writeSlotEntry rootId 4 (leafEntryIndex v) d e st = .ok ((), st')) :
    leafDescriptorAt st' rootId v = d := by
  obtain ⟨-, hIs, -⟩ := writeSlotEntry_words hInv (by omega) (by omega)
    (fun h0 r l i hE => hTR.unique h0 hE) h
  rw [leafDescriptorAt_eq_words, hIs]
  unfold entryReached
  rw [ite_eq_right (by omega)]
  refine ⟨hP, ?_⟩
  obtain ⟨p, hp⟩ := hTR.isTable hP
  rw [show st.getPageTable? ⟨walkTable st rootId (4 - 1) (leafEntryIndex v >>> 9)⟩ = some p from
    (SystemState.getPageTable?_eq_some_iff _ _ _).2 hp]
  rfl

/-- **Writing a leaf entry invalid leaves it invalid**, on any state: the write
only lets walks stop short, and the entry it zeroes is the one the walk to `v`
read. -/
theorem leafDescriptorAt_writeSlotEntry_zero {rootId : SeLe4n.ObjId} {v : SeLe4n.VAddr}
    {st st' : SystemState}
    (h : writeSlotEntry rootId 4 (leafEntryIndex v) 0 0 st = .ok ((), st')) :
    leafDescriptorAt st' rootId v = 0 := by
  refine Classical.byContradiction fun hD => ?_
  have hF := (leafWordsFall_of_objectsFall (objectsFall_writeSlotEntry_zero h) rootId v hD).1
  rcases writeSlotEntry_cases h with rfl | ⟨-, hl, -, -⟩ | ⟨t, -, hP, hT, hS⟩
  · obtain ⟨t, ht⟩ : ∃ t, st'.getPageTable? (parentSlotTable st' rootId 4 (leafEntryIndex v)) =
        some t ∧ parentSlotPresent st' rootId 4 (leafEntryIndex v) = true := by
      unfold leafDescriptorAt at hD
      split at hD
      · next hP =>
        cases hT : st'.getPageTable? (parentSlotTable st' rootId 4 (leafEntryIndex v)) with
        | none => rw [hT] at hD; exact absurd rfl hD
        | some t => exact ⟨t, rfl, hP⟩
      · exact absurd rfl hD
    have hRead := storeObject_get_self (st := st') (st' := st')
      (oid := _) (o := (.pageTable (t.withEntry (leafEntryIndex v) 0 0))) (by
        unfold writeSlotEntry at h
        rw [ite_eq_right (by omega), ite_eq_left ht.2, ht.1] at h; exact h)
    unfold leafDescriptorAt at hD
    rw [ite_eq_left ht.2, (SystemState.getPageTable?_eq_some_iff _ _ _).2 hRead] at hD
    exact hD (TableEntries.words_writeEntry_self t.entries _ 0 0).1
  · omega
  · have hO := storeObject_get_self hS
    rw [leafDescriptorAt_eq_words, entryWords_succ _ _ (by omega)] at hD
    have hW : walkTable st' rootId 3 (leafEntryIndex v >>> 9) =
        walkTable st rootId 3 (leafEntryIndex v >>> 9) := by
      have h0 : walkTable st' rootId 3 (leafEntryIndex v >>> 9) ≠ 0 := by
        intro h0; rw [h0, tableWords_zero] at hD; exact hD rfl
      exact (objectsFall_walk (objectsFall_writeSlotEntry_zero h) _ _ _).resolve_right h0
    rw [hW] at hD
    unfold tableWords at hD
    split at hD
    · exact hD rfl
    · rw [show st'.getPageTable? ⟨walkTable st rootId 3 (leafEntryIndex v >>> 9)⟩ =
        some (t.withEntry (leafEntryIndex v) 0 0) from
        (SystemState.getPageTable?_eq_some_iff _ _ _).2 hO] at hD
      exact hD (TableEntries.words_writeEntry_self t.entries _ 0 0).1

/-- **A leaf entry's write leaves every other leaf entry as it was**: no other
address of the root and no address of another root reads a new descriptor. -/
theorem leafDescriptorAt_writeSlotEntry_ne {rootId : SeLe4n.ObjId} {k : Nat} {d e : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt) (hTR : tableRefsRecorded st)
    (h : writeSlotEntry rootId 4 k d e st = .ok ((), st')) {rid : SeLe4n.ObjId}
    {v : SeLe4n.VAddr} (hNe : ¬ (rid = rootId ∧ leafEntryIndex v = k)) :
    leafDescriptorAt st' rid v = leafDescriptorAt st rid v := by
  obtain ⟨hKeep, -, -⟩ := writeSlotEntry_words hInv (by omega) (by omega)
    (fun h0 r l i hE => hTR.unique h0 hE) h
  rw [leafDescriptorAt_eq_words, leafDescriptorAt_eq_words,
    hKeep rid 4 _ (by omega) (fun hB => hNe ⟨hB.1, by simpa [atOrBeneath] using hB.2⟩)]

/-- **A leaf entry's write keeps the table every walk finds**: the walks read
only the levels above it, whose tables no leaf table is. -/
theorem walkTable_writeSlotEntry_leaf {rootId : SeLe4n.ObjId} {k : Nat} {d e : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt) (hTR : tableRefsRecorded st)
    (h : writeSlotEntry rootId 4 k d e st = .ok ((), st')) (rid : SeLe4n.ObjId) (l i : Nat) :
    walkTable st' rid l i = walkTable st rid l i := by
  obtain ⟨hKeep, -, -⟩ := writeSlotEntry_words hInv (by omega) (by omega)
    (fun h0 r l i hE => hTR.unique h0 hE) h
  by_cases hl : l ≤ 3
  · exact walkTable_of_words fun h1 => hKeep rid l i h1 fun hB => by
      have := hB.2.1; omega
  · have hOut : ∀ s : SystemState, walkTable s rid l i = 0 := fun s =>
      Classical.byContradiction fun h0 => hl (walkTable_level h0).2
    rw [hOut, hOut]

/-- **A leaf entry's write keeps every table a walk finds recorded.** -/
theorem tableRefsRecorded_writeSlotEntry_leaf {rootId : SeLe4n.ObjId} {k : Nat} {d e : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt) (hTR : tableRefsRecorded st)
    (h : writeSlotEntry rootId 4 k d e st = .ok ((), st')) : tableRefsRecorded st' := by
  refine tableRefsRecorded_of_fall hTR
    (fun r l i _ => walkTable_writeSlotEntry_leaf hInv hTR h r l i) (fun r l i _ pt hp => ?_)
  rcases writeSlotEntry_objects_at hInv h (⟨walkTable st r l i⟩ : SeLe4n.ObjId) with
    hE | ⟨hl, -⟩ | ⟨-, -, -, p, hq, hq'⟩
  · exact ⟨pt, hE.trans hp, rfl⟩
  · omega
  · rw [hp] at hq; cases hq; exact ⟨_, hq', rfl⟩

/-- **A store over no page table, under which the objects only fall, keeps
every table a walk finds recorded.** -/
theorem tableRefsRecorded_storeOther {st st' : SystemState} {oid : SeLe4n.ObjId}
    {obj : KernelObject} (hTR : tableRefsRecorded st) (hInv : st.objects.invExt)
    (hF : objectsFall st st') (hOld : ∀ pt, st.objects[oid]? ≠ some (.pageTable pt))
    (hS : storeObject oid obj st = .ok ((), st')) : tableRefsRecorded st' :=
  tableRefsRecorded_of_objectsFall hTR hF fun id pt hp =>
    ⟨pt, (storeObject_objects_ne _ _ _ _ _ (fun e => hOld pt (by rw [← e]; exact hp))
      hInv hS).trans hp, rfl⟩

/-- **A leaf entry that is not invalid lies in a table the walk finds.** -/
theorem walkTable_of_leafDescriptor {st : SystemState} {rootId : SeLe4n.ObjId}
    {v : SeLe4n.VAddr} (h : leafDescriptorAt st rootId v ≠ 0) :
    walkTable st rootId 3 (leafEntryIndex v >>> 9) ≠ 0 := by
  intro h0
  rw [leafDescriptorAt_eq_words, entryWords_succ _ _ (by omega), h0, tableWords_zero] at h
  exact h rfl

/-! ## Tables installed nowhere

seL4 keeps a page table no address space holds empty: the unmap clears it
(`PageTableObject.uninstalled`) and the retype makes it clear.  So installing
one makes no leaf entry live (`clearTablesInvalid`). -/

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
root's top level or a table a walk finds, which is installed
(`tableRefsRecorded`). -/
theorem clearTablesInvalid_writeSlotEntry {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hInv : st.objects.invExt)
    (hTR : tableRefsRecorded st) (h : clearTablesInvalid st)
    (hW : writeSlotEntry rootId level index d e st = .ok ((), st')) : clearTablesInvalid st' := by
  refine clearTablesInvalid_of_detachedKept h fun id t' ht' hn => ?_
  rcases writeSlotEntry_objects_at hInv hW id with hE | ⟨-, -, R, -, hR⟩ |
    ⟨-, h0, hid, p, hp, hp'⟩
  · exact ⟨t', hE ▸ ht', hn, rfl⟩
  · rw [hR] at ht'; cases ht'
  · have ht := KernelObject.pageTable.inj (Option.some.inj (hp'.symm.trans ht'))
    subst ht hid
    exact absurd rfl (hTR.not_found hp hn _ _ _ h0)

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

/-! ## The leaf entry is the translation

With the leaf agreement (`leafEntriesAgree`), the descriptor the walk reaches
for a page-aligned address is the descriptor of the root's translation there,
and zero where it has none: the leaf entry is the translation, and a read of it
is a read of the root's translation. -/

/-- **A page's leaf descriptor is its translation's.** -/
theorem leafDescriptorAt_eq_mapping {st : SystemState} {rootId : SeLe4n.ObjId}
    {root : VSpaceRoot} {v : SeLe4n.VAddr}
    (hR : st.objects[rootId]? = some (.vspaceRoot root)) (hB : root.tableBased = true)
    (hLeaf : leafEntriesAgree st) (hAl : v.toNat % SeLe4n.pageBytes = 0) :
    leafDescriptorAt st rootId v = mappingDescriptorWord root v := by
  rw [leafDescriptorAt_eq_words, (hLeaf rootId root hR hB).2 v hAl]; rfl

/-- **A walk that stops nowhere finds the page's leaf table.** -/
theorem leafWalkReady {st : SystemState} {rootId : SeLe4n.ObjId} {v : SeLe4n.VAddr}
    (hW : walkMissingLevel? st rootId v = none) :
    walkTable st rootId 3 (leafEntryIndex v >>> 9) ≠ 0 := by
  have := (walkMissingLevel?_none_iff _ _ _).1 hW
  rwa [show PageTableSlot.indexOf 3 v = leafEntryIndex v >>> 9 from by
    unfold PageTableSlot.indexOf leafEntryIndex PageTableSlot.shift
    rw [← Nat.shiftRight_add]] at this

/-- A map keeps the root's table page and top level. -/
theorem _root_.SeLe4n.Model.VSpaceRoot.mapPage_top_eq (root root' : VSpaceRoot)
    (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (hMap : root.mapPage vaddr paddr perms = some root') :
    root'.tableBased = root.tableBased ∧ root'.topEntries = root.topEntries := by
  rw [VSpaceRoot.mapPage_eq_some hMap]; exact ⟨rfl, rfl⟩

/-- **A root store that keeps the root's top level keeps every entry a walk
reads.** -/
theorem entryWords_storeRoot {st st0 st' : SystemState} {rootId : SeLe4n.ObjId}
    {root root' : VSpaceRoot} (hInv : st.objects.invExt)
    (hR : st.objects[rootId]? = some (.vspaceRoot root))
    (hB : root'.tableBased = root.tableBased) (hE : root'.topEntries = root.topEntries)
    (h0 : st0.objects = st.objects)
    (hS : storeObject rootId (.vspaceRoot root') st0 = .ok ((), st')) (rid : SeLe4n.ObjId)
    (l i : Nat) (h1 : 1 ≤ l) : entryWords st' rid l i = entryWords st rid l i := by
  have hInv0 : st0.objects.invExt := h0 ▸ hInv
  have hAt := storeObject_objects_eq _ _ _ _ hInv0 hS
  have hNe : ∀ x, x ≠ rootId → st'.objects[x]? = st.objects[x]? := fun x hx => by
    rw [storeObject_objects_ne _ _ _ _ _ hx hInv0 hS, h0]
  refine entryWords_congr (fun x => ?_) (fun w j => ?_) rid l i h1
  · unfold SystemState.getVSpaceRoot?
    by_cases hx : x = rootId
    · subst hx; rw [hAt, hR]; simp only [Option.map_some, hB, hE]
    · rw [hNe x hx]
  · unfold tableWords SystemState.getPageTable?
    by_cases hx : (⟨w⟩ : SeLe4n.ObjId) = rootId
    · rw [hx, hAt, hR]
    · rw [hNe _ hx]

/-- **A root store that keeps the root's top level keeps every table a walk
finds recorded.** -/
theorem tableRefsRecorded_storeRoot {st st0 st' : SystemState} {rootId : SeLe4n.ObjId}
    {root root' : VSpaceRoot} (hInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hR : st.objects[rootId]? = some (.vspaceRoot root))
    (hB : root'.tableBased = root.tableBased) (hE : root'.topEntries = root.topEntries)
    (h0 : st0.objects = st.objects)
    (hS : storeObject rootId (.vspaceRoot root') st0 = .ok ((), st')) :
    tableRefsRecorded st' := by
  have hW : ∀ r l i, walkTable st' r l i = walkTable st r l i := fun r l i =>
    walkTable_of_words (entryWords_storeRoot hInv hR hB hE h0 hS r l i)
  refine tableRefsRecorded_of_fall hRefs (fun r l i _ => hW r l i) (fun r l i _ pt hpt => ?_)
  have hNe : (⟨walkTable st r l i⟩ : SeLe4n.ObjId) ≠ rootId := fun e => by
    rw [e, hR] at hpt; cases hpt
  refine ⟨pt, ?_, rfl⟩
  rw [storeObject_objects_ne _ _ _ _ _ hNe (h0 ▸ hInv) hS, h0]; exact hpt

/-- **A root store that keeps the root's top level keeps every leaf read.** -/
theorem leafDescriptorAt_storeRoot {st st0 st' : SystemState} {rootId : SeLe4n.ObjId}
    {root root' : VSpaceRoot} (hInv : st.objects.invExt)
    (hR : st.objects[rootId]? = some (.vspaceRoot root))
    (hB : root'.tableBased = root.tableBased) (hE : root'.topEntries = root.topEntries)
    (h0 : st0.objects = st.objects)
    (hS : storeObject rootId (.vspaceRoot root') st0 = .ok ((), st')) (rid : SeLe4n.ObjId)
    (v : SeLe4n.VAddr) : leafDescriptorAt st' rid v = leafDescriptorAt st rid v := by
  rw [leafDescriptorAt_eq_words, leafDescriptorAt_eq_words,
    entryWords_storeRoot hInv hR hB hE h0 hS rid 4 _ (by omega)]

end SeLe4n.Kernel.Architecture
