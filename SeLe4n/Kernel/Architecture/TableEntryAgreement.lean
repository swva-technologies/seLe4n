-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Architecture.TableReferences

/-!
# The table entries agree with the tables and the translations

WS-SX SX53.3 parts 3.3 and 3.5.3: an address space's page tables are its
entries alone, as in seL4, and every entry a walk reads (`entryWords`) says one
thing in both its words and in the proof-only view.

* An entry above the leaves holds the table descriptor of the table object its
  second word names, and is invalid where it names none (`tableLinkEntriesAgree`),
  as a seL4 page directory holds the PDEs of its page tables.  A table whose
  install record is clear has every entry invalid, so the install, which writes
  only the parent's entry, leaves the new table agreeing (`clearTablesInvalid`).
* A leaf entry holds the descriptor of its page's translation
  (`mappingDescriptorWord`, the word the descriptor store `mappingStore?`
  writes) and the epoch recorded for the page, or two zero words where the
  address space translates nothing; every translation sits at a page boundary,
  the key a hardware walk reaches (`VSpaceRoot.leavesAgree`).  An address the
  walk finds no leaf table for reads an invalid entry, so an address space
  translates only addresses it holds a leaf table for (`walk_of_mapped`).

The agreement is both (`tableEntriesAgree`).

The clauses read the entries the walks read, not every table object's array: a
table its record names but no walk finds (a stale record, left by the
finalisation's detach, as seL4's `finaliseCap` leaves a detached table's memory
as it was) keeps its old words while seLe4n's hardening zeroes its page, until
its own unmap clears both or its untyped is reset or retyped.

Not a whole-kernel invariant: each theorem here names the transition it
covers (`pageTableMap_preserves_tableEntriesAgree`,
`pageTableUnmap_preserves_tableEntriesAgree`,
`leafEntriesAgree_storeRootThenLeaf` beneath the frame map and unmap); the
detach, the frame steps, the retype, the delete and the root-server stage are
covered in `SeLe4n.Kernel.TableEntryDetach`, `SeLe4n.Kernel.TableEntryLifecycle`
and `SeLe4n.Platform.Boot.BootTableCoverage`.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- **The descriptor naming the table object `w`**: the table descriptor of its
page, invalid where `w` is `0` or no page table. -/
noncomputable def linkDescriptor (st : SystemState) (w : UInt64) : UInt64 :=
  if w = 0 then 0
  else match st.getPageTable? ⟨w⟩ with
    | some t => tableDescriptorValue t.base
    | none => 0

/-- **No page table is the object with id `0`**, the word an entry naming no
table holds. -/
def noNullTable (st : SystemState) : Prop :=
  ∀ t : PageTableObject, st.objects[(⟨0⟩ : SeLe4n.ObjId)]? ≠ some (.pageTable t)

/-- **Every entry a walk reads above the leaves holds the descriptor of the
table its second word names**, and every table installed nowhere has every
entry invalid. -/
def tableLinkEntriesAgree (st : SystemState) : Prop :=
  (∀ (rootId : SeLe4n.ObjId) (l i : Nat), 1 ≤ l → l ≤ 3 →
    (entryWords st rootId l i).1 = linkDescriptor st (entryWords st rootId l i).2) ∧
  clearTablesInvalid st ∧ noNullTable st

/-- **The epoch word `root` records for `vaddr`**: the epoch of its mapping
there (`VSpaceRoot.mappingEpochs`, written by the tag), or zero where it maps
nothing or records no epoch.  Read only where the root maps the address, so an
epoch the proof-only view holds at an unmapped address (a configured root's,
which no check can read) is no word.  A name the leaf clause states over; the
tag writes the epoch it hands out, so it is not compiled. -/
noncomputable def mappingEpochWord (root : VSpaceRoot) (vaddr : SeLe4n.VAddr) : UInt64 :=
  match root.mappings[vaddr]?, root.mappingEpochs[vaddr]? with
  | some _, some n => n
  | _, _ => 0

/-- The two words the proof-only view gives the leaf entry of `vaddr`. -/
noncomputable def mappingWords (root : VSpaceRoot) (vaddr : SeLe4n.VAddr) : UInt64 × UInt64 :=
  (mappingDescriptorWord root vaddr, mappingEpochWord root vaddr)

/-- **The address space's leaf entries agree with its translations**: every
translation sits at a page boundary, and the leaf entry of every page holds the
descriptor of its translation, or zero where there is none, and in its second
word the epoch recorded for the page (WS-SX SX53.3 part 3.5.4, a seLe4n
hardening beyond seL4's PTE). -/
def _root_.SeLe4n.Model.VSpaceRoot.leavesAgree (st : SystemState) (rootId : SeLe4n.ObjId)
    (root : VSpaceRoot) : Prop :=
  root.tableBased = true →
    (∀ (v : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions),
      root.mappings[v]? = some e → v.toNat % SeLe4n.pageBytes = 0) ∧
    ∀ v : SeLe4n.VAddr, v.toNat % SeLe4n.pageBytes = 0 →
      entryWords st rootId 4 (leafEntryIndex v) = mappingWords root v

/-- **Every address space's leaf entries agree with its translations.** -/
def leafEntriesAgree (st : SystemState) : Prop :=
  ∀ (rootId : SeLe4n.ObjId) (root : VSpaceRoot),
    st.objects[rootId]? = some (.vspaceRoot root) → root.leavesAgree st rootId

/-- **The table entries agree**: with the tables above the leaves, every table
installed nowhere invalid (`tableLinkEntriesAgree`), and with the translations
at the leaves (`leafEntriesAgree`). -/
def tableEntriesAgree (st : SystemState) : Prop :=
  tableLinkEntriesAgree st ∧ leafEntriesAgree st

/-! ## The words -/

theorem topEntries_withTopEntry (r : VSpaceRoot) (j : Nat) (d e : UInt64) :
    (r.withTopEntry j d e).topEntries = r.topEntries.writeEntry j d e := by cases r; rfl

theorem entries_withEntry (t : PageTableObject) (j : Nat) (d e : UInt64) :
    (t.withEntry j d e).entries = t.entries.writeEntry j d e := by cases t; rfl

theorem installedIn_withEntry (t : PageTableObject) (j : Nat) (d e : UInt64) :
    (t.withEntry j d e).installedIn = t.installedIn := by
  unfold PageTableObject.withEntry PageTableObject.installedIn
  dsimp only

theorem base_withEntry (t : PageTableObject) (j : Nat) (d e : UInt64) :
    (t.withEntry j d e).base = t.base := by
  unfold PageTableObject.withEntry; dsimp only

theorem tableBase_withTopEntry (r : VSpaceRoot) (j : Nat) (d e : UInt64) :
    (r.withTopEntry j d e).tableBase = r.tableBase := by
  unfold VSpaceRoot.tableBase VSpaceRoot.withTopEntry; rfl

/-- An entry is read at its index's nine low bits. -/
theorem entryIs_mod (t : TableEntries) (j : Nat) (d e : UInt64) :
    t.entryIs (j % 512) d e ↔ t.entryIs j d e := by
  unfold TableEntries.entryIs TableEntries.entryOffset
  rw [Nat.mod_mod]

/-- The descriptor word reads the root's translation at the address alone. -/
theorem mappingDescriptorWord_congr {r r' : VSpaceRoot} {v : SeLe4n.VAddr}
    (h : r'.mappings[v]? = r.mappings[v]?) :
    mappingDescriptorWord r' v = mappingDescriptorWord r v := by
  unfold mappingDescriptorWord VSpaceRoot.lookup
  rw [h]

/-- The descriptor word of an address with no translation is zero. -/
theorem mappingDescriptorWord_of_none {r : VSpaceRoot} {v : SeLe4n.VAddr}
    (h : r.mappings[v]? = none) : mappingDescriptorWord r v = 0 := by
  unfold mappingDescriptorWord VSpaceRoot.lookup
  rw [h]

/-- The descriptor word of a translated address is not zero. -/
theorem mappingDescriptorWord_ne_zero {r : VSpaceRoot} {v : SeLe4n.VAddr}
    {e : SeLe4n.PAddr × PagePermissions} (h : r.mappings[v]? = some e) :
    mappingDescriptorWord r v ≠ 0 := by
  unfold mappingDescriptorWord VSpaceRoot.lookup
  rw [h]; exact userPageDescriptorValue_ne_zero _ _

/-- The epoch word reads the root's translation and epoch at the address
alone. -/
theorem mappingEpochWord_congr {r r' : VSpaceRoot} {v : SeLe4n.VAddr}
    (hM : r'.mappings[v]? = r.mappings[v]?)
    (h : r'.mappingEpochs[v]? = r.mappingEpochs[v]?) :
    mappingEpochWord r' v = mappingEpochWord r v := by
  unfold mappingEpochWord
  rw [hM, h]

/-- The epoch word of an address with no epoch is zero. -/
theorem mappingEpochWord_of_none {r : VSpaceRoot} {v : SeLe4n.VAddr}
    (h : r.mappingEpochs[v]? = none) : mappingEpochWord r v = 0 := by
  unfold mappingEpochWord
  rw [h]; cases r.mappings[v]? <;> rfl

/-- The epoch word of an address with no translation is zero. -/
theorem mappingEpochWord_of_unmapped {r : VSpaceRoot} {v : SeLe4n.VAddr}
    (h : r.mappings[v]? = none) : mappingEpochWord r v = 0 := by
  unfold mappingEpochWord
  rw [h]

/-- The epoch word of a mapped address with an epoch is the epoch. -/
theorem mappingEpochWord_of_some {r : VSpaceRoot} {v : SeLe4n.VAddr} {e : SeLe4n.PAddr × PagePermissions}
    {n : UInt64} (hM : r.mappings[v]? = some e) (h : r.mappingEpochs[v]? = some n) :
    mappingEpochWord r v = n := by
  unfold mappingEpochWord
  rw [hM, h]

/-- **Where a root maps nothing, both words are zero.** -/
theorem mappingWords_of_unmapped {r : VSpaceRoot} {v : SeLe4n.VAddr}
    (h : r.mappings[v]? = none) : mappingWords r v = (0, 0) :=
  Prod.ext (mappingDescriptorWord_of_none h) (mappingEpochWord_of_unmapped h)

/-- Both words read the root's translation and epoch at the address alone. -/
theorem mappingWords_congr {r r' : VSpaceRoot} {v : SeLe4n.VAddr}
    (hM : r'.mappings[v]? = r.mappings[v]?)
    (h : r'.mappingEpochs[v]? = r.mappingEpochs[v]?) : mappingWords r' v = mappingWords r v :=
  Prod.ext (mappingDescriptorWord_congr hM) (mappingEpochWord_congr hM h)

/-- A page whose words are zero is not translated. -/
theorem unmapped_of_mappingWords {r : VSpaceRoot} {v : SeLe4n.VAddr}
    (h : mappingWords r v = (0, 0)) : r.mappings[v]? = none := by
  cases hM : r.mappings[v]? with
  | none => rfl
  | some e => exact absurd (congrArg Prod.fst h) (mappingDescriptorWord_ne_zero hM)

/-- The leaf entry of an address is beneath a position exactly when the walk to
the address passes it. -/
theorem atOrBeneath_leaf_iff {l i : Nat} (h3 : l ≤ 3) (v : SeLe4n.VAddr) :
    atOrBeneath l i 4 (leafEntryIndex v) ↔ PageTableSlot.indexOf l v = i := by
  unfold atOrBeneath leafEntryIndex PageTableSlot.indexOf
  rw [← Nat.shiftRight_add]
  have : 12 + 9 * (4 - l) = PageTableSlot.shift l := by
    unfold PageTableSlot.shift; omega
  rw [this]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

theorem addressBeneath_iff {l i : Nat} (h3 : l ≤ 3) (v : SeLe4n.VAddr) :
    addressBeneath l i v = true ↔ atOrBeneath l i 4 (leafEntryIndex v) := by
  rw [atOrBeneath_leaf_iff h3]; simp [addressBeneath]

/-- Two pages with one page number are one page. -/
theorem leafEntryIndex_inj {v w : SeLe4n.VAddr} (hv : v.toNat % SeLe4n.pageBytes = 0)
    (hw : w.toNat % SeLe4n.pageBytes = 0) (h : leafEntryIndex v = leafEntryIndex w) : v = w := by
  apply SeLe4n.VAddr.ext
  unfold leafEntryIndex at h
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h
  unfold SeLe4n.pageBytes at hv hw
  show v.toNat = w.toNat
  omega

/-- **An address space translates only pages it holds a leaf table for.** -/
theorem walk_of_mapped {st : SystemState} (h : leafEntriesAgree st) {rootId : SeLe4n.ObjId}
    {root : VSpaceRoot} (hR : st.objects[rootId]? = some (.vspaceRoot root))
    (hB : root.tableBased = true) {v : SeLe4n.VAddr} {e : SeLe4n.PAddr × PagePermissions}
    (hM : root.mappings[v]? = some e) :
    walkTable st rootId 3 (leafEntryIndex v >>> 9) ≠ 0 := by
  intro h0
  obtain ⟨hAl, hL⟩ := h rootId root hR hB
  have := hL v (hAl v e hM)
  rw [entryWords_succ _ _ (by omega), h0, tableWords_zero] at this
  rw [unmapped_of_mappingWords this.symm] at hM; cases hM

/-! ## Steps that keep the entries -/

/-- The descriptor of a table whose page a step keeps is as it was. -/
theorem linkDescriptor_congr {st st' : SystemState} {w : UInt64}
    (h : w ≠ 0 → (st'.getPageTable? ⟨w⟩).map (·.base) = (st.getPageTable? ⟨w⟩).map (·.base)) :
    linkDescriptor st' w = linkDescriptor st w := by
  unfold linkDescriptor
  split
  · rfl
  · rename_i h0
    have := h h0
    cases ha : st'.getPageTable? ⟨w⟩ <;> cases hb : st.getPageTable? ⟨w⟩ <;>
      simp_all

/-- **Every address space's leaf entries agree after a step that keeps them**:
each root had its top page, translations and epochs, and its leaf entries read
the words they read. -/
theorem leafEntriesAgree_of_words {st st' : SystemState} (h : leafEntriesAgree st)
    (hR : ∀ (id : SeLe4n.ObjId) (r' : VSpaceRoot), st'.objects[id]? = some (.vspaceRoot r') →
      ∃ r, st.objects[id]? = some (.vspaceRoot r) ∧ r'.tableBased = r.tableBased ∧
        r'.mappings = r.mappings ∧ r'.mappingEpochs = r.mappingEpochs)
    (hW : ∀ id i, (st'.getVSpaceRoot? id).isSome = true →
      entryWords st' id 4 i = entryWords st id 4 i) : leafEntriesAgree st' := by
  intro rid r' hr' hB'
  obtain ⟨r, hr, hTB, hM, hEp⟩ := hR rid r' hr'
  obtain ⟨hAl, hL⟩ := h rid r hr (hTB ▸ hB')
  refine ⟨fun v e hv => hAl v e (hM ▸ hv), fun v hv => ?_⟩
  rw [hW rid _ (by rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr']; rfl), hL v hv]
  exact (mappingWords_congr (by rw [hM]) (by rw [hEp])).symm

/-- **What a step must keep for every walk to read what it read**: every root
left had its top page and top level, and every table a walk from such a root
finds has the entries and the page it had. -/
structure WalksKept (st st' : SystemState) : Prop where
  roots : ∀ (id : SeLe4n.ObjId) (r' : VSpaceRoot), st'.objects[id]? = some (.vspaceRoot r') →
    ∃ r, st.objects[id]? = some (.vspaceRoot r) ∧ r'.tableBased = r.tableBased ∧
      r'.topEntries = r.topEntries
  tables : ∀ (id : SeLe4n.ObjId) (l i : Nat), (st'.getVSpaceRoot? id).isSome = true →
    walkTable st id l i ≠ 0 → ∀ t, st.objects[(⟨walkTable st id l i⟩ : SeLe4n.ObjId)]? =
      some (.pageTable t) → ∃ t', st'.objects[(⟨walkTable st id l i⟩ : SeLe4n.ObjId)]? =
        some (.pageTable t') ∧ t'.entries = t.entries ∧ t'.base = t.base

/-- Every entry a walk from a root left by such a step reads is as it was. -/
theorem WalksKept.words {st st' : SystemState} (h : WalksKept st st')
    (hRefs : tableRefsRecorded st) {id : SeLe4n.ObjId}
    (hS : (st'.getVSpaceRoot? id).isSome = true) (l i : Nat) (h1 : 1 ≤ l) :
    entryWords st' id l i = entryWords st id l i := by
  refine entryWords_congr_at ?_ (fun l i h0 j => ?_) l i h1
  · cases hR : st'.getVSpaceRoot? id with
    | none => rw [hR] at hS; cases hS
    | some r' =>
      obtain ⟨r, hr, hB, hE⟩ := h.roots id r' ((SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR)
      rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr]
      simp only [Option.map_some, hB, hE]
  · obtain ⟨t, ht⟩ := hRefs.isTable h0
    obtain ⟨t', ht', hE, -⟩ := h.tables id l i hS h0 t ht
    unfold tableWords
    rw [(SystemState.getPageTable?_eq_some_iff _ _ _).2 ht,
      (SystemState.getPageTable?_eq_some_iff _ _ _).2 ht']
    simp only [hE]

/-- An id that holds no root has every entry invalid. -/
theorem entryWords_of_no_root {st : SystemState} {id : SeLe4n.ObjId}
    (h : st.getVSpaceRoot? id = none) (l i : Nat) (h1 : 1 ≤ l) : entryWords st id l i = (0, 0) := by
  by_cases hl : l = 1
  · subst hl; rw [entryWords_one, h]
  · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    rw [entryWords_succ _ _ (by omega), walkTable_of_root_none h, tableWords_zero]

@[simp] theorem linkDescriptor_zero (st : SystemState) : linkDescriptor st 0 = 0 := by
  simp [linkDescriptor]

/-- **A step that keeps the walks keeps the link agreement**, when every table
left had its entries and, where it is installed nowhere, was installed
nowhere. -/
theorem tableLinkEntriesAgree_of_frame {st st' : SystemState} (h : tableLinkEntriesAgree st)
    (hRefs : tableRefsRecorded st) (hK : WalksKept st st')
    (hP : ∀ (id : SeLe4n.ObjId) (t' : PageTableObject), st'.objects[id]? = some (.pageTable t') →
      ∃ t, st.objects[id]? = some (.pageTable t) ∧ t'.entries = t.entries ∧
        (t'.installedIn = none → t.installedIn = none)) : tableLinkEntriesAgree st' := by
  obtain ⟨hL, hC, hZ⟩ := h
  refine ⟨fun id l i h1 h3 => ?_, fun id t' ht' hI j => ?_, fun t' ht' => ?_⟩
  · cases hR : st'.getVSpaceRoot? id with
    | none => rw [entryWords_of_no_root hR l i h1]; simp
    | some r' =>
      have hS : (st'.getVSpaceRoot? id).isSome = true := by rw [hR]; rfl
      rw [hK.words hRefs hS l i h1, hL id l i h1 h3, ← walkTable_eq_words h1 h3]
      refine (linkDescriptor_congr fun h0 => ?_).symm
      obtain ⟨t, ht⟩ := hRefs.isTable h0
      obtain ⟨t', ht', -, hB⟩ := hK.tables id l i hS h0 t ht
      rw [(SystemState.getPageTable?_eq_some_iff _ _ _).2 ht,
        (SystemState.getPageTable?_eq_some_iff _ _ _).2 ht']
      simp [hB]
  · obtain ⟨t, ht, hE, hN⟩ := hP id t' ht'
    rw [hE]; exact hC id t ht (hN hI) j
  · obtain ⟨t, ht, -⟩ := hP _ t' ht'
    exact hZ t ht

/-- **A step that keeps the walks keeps the leaf agreement**, when every root
left had its translations and epochs. -/
theorem leafEntriesAgree_of_frame {st st' : SystemState} (h : leafEntriesAgree st)
    (hRefs : tableRefsRecorded st) (hK : WalksKept st st')
    (hR : ∀ (id : SeLe4n.ObjId) (r' : VSpaceRoot), st'.objects[id]? = some (.vspaceRoot r') →
      ∃ r, st.objects[id]? = some (.vspaceRoot r) ∧ r'.tableBased = r.tableBased ∧
        r'.mappings = r.mappings ∧ r'.mappingEpochs = r.mappingEpochs) : leafEntriesAgree st' :=
  leafEntriesAgree_of_words h hR fun _ _ hS => hK.words hRefs hS _ _ (by omega)

/-- **A step that keeps the walks, every root's translations and epochs, and
every table's entries and clear record, keeps the agreement.** -/
theorem tableEntriesAgree_of_frame {st st' : SystemState} (h : tableEntriesAgree st)
    (hRefs : tableRefsRecorded st) (hK : WalksKept st st')
    (hR : ∀ (id : SeLe4n.ObjId) (r' : VSpaceRoot), st'.objects[id]? = some (.vspaceRoot r') →
      ∃ r, st.objects[id]? = some (.vspaceRoot r) ∧ r'.tableBased = r.tableBased ∧
        r'.mappings = r.mappings ∧ r'.mappingEpochs = r.mappingEpochs)
    (hP : ∀ (id : SeLe4n.ObjId) (t' : PageTableObject), st'.objects[id]? = some (.pageTable t') →
      ∃ t, st.objects[id]? = some (.pageTable t) ∧ t'.entries = t.entries ∧
        (t'.installedIn = none → t.installedIn = none)) : tableEntriesAgree st' :=
  ⟨tableLinkEntriesAgree_of_frame h.1 hRefs hK hP, leafEntriesAgree_of_frame h.2 hRefs hK hR⟩

/-! ## The table install -/

attribute [local irreducible] TableEntries.writeEntry TableEntries.secondWord
  TableEntries.descriptorWord

/-- **The install keeps the link agreement**: the one entry it writes holds the
new table's descriptor and names it, every entry beneath is one of the new
table's, which is invalid, and every other entry is as it was. -/
theorem pageTableMap_preserves_tableLinkEntriesAgree {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hRefs : tableRefsRecorded st) (hA : tableLinkEntriesAgree st)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) : tableLinkEntriesAgree st' := by
  obtain ⟨hL, hC, hZ⟩ := hA
  obtain ⟨level, table, hT⟩ := pageTableMap_installed hObjInv hRefs hC h
  have hId : tableId.word ≠ 0 := fun e => hZ table (by
    rw [show (⟨0⟩ : SeLe4n.ObjId) = tableId from congrArg SeLe4n.ObjId.mk e.symm]; exact hT.before)
  refine ⟨fun r l i h1 h3 => ?_, fun id t' ht' hI j => ?_, fun t' ht' => ?_⟩
  · by_cases hP : r = rootId ∧ atOrBeneath level (PageTableSlot.indexOf level vaddr) l i
    · obtain ⟨rfl, hAB⟩ := hP
      by_cases hlt : level < l
      · rw [hT.beneath l i hlt hAB]; simp
      · obtain rfl : l = level := by have := hAB.1; omega
        obtain rfl : i = PageTableSlot.indexOf l vaddr := by simpa [atOrBeneath] using hAB
        rw [hT.entry]
        show tableDescriptorValue table.base = linkDescriptor st' tableId.word
        unfold linkDescriptor
        rw [if_neg hId, show st'.getPageTable? ⟨tableId.word⟩ = some _ from
          (SystemState.getPageTable?_eq_some_iff _ _ _).2 hT.after]
        rfl
    · rw [hT.words r l i h1 hP, hL r l i h1 h3, ← walkTable_eq_words h1 h3]
      refine (linkDescriptor_congr fun h0 => ?_).symm
      obtain ⟨p, hp⟩ := hRefs.isTable h0
      obtain ⟨p', hp', -, hB⟩ := hT.tables (hRefs.not_found hT.before hT.clear _ _ _ h0) hp
      rw [(SystemState.getPageTable?_eq_some_iff _ _ _).2 hp,
        (SystemState.getPageTable?_eq_some_iff _ _ _).2 hp']
      simp [hB]
  · by_cases hk : id = tableId
    · subst hk; rw [hT.after] at ht'; cases ht'; cases hI
    · rcases hT.others id hk with hE | ⟨-, -, R, -, hR⟩ | ⟨hl, h0, hid, p, hp, hp'⟩
      · exact hC id t' (hE ▸ ht') hI j
      · rw [hR] at ht'; cases ht'
      · rw [hp'] at ht'; cases ht'
        subst hid
        exact absurd rfl (hRefs.not_found hp hI _ _ _ h0)
  · have hk : (⟨0⟩ : SeLe4n.ObjId) ≠ tableId := fun e => hId (congrArg SeLe4n.ObjId.word e).symm
    rcases hT.others _ hk with hE | ⟨-, -, R, -, hR⟩ | ⟨-, -, -, p, hp, -⟩
    · exact hZ t' (hE ▸ ht')
    · rw [hR] at ht'; cases ht'
    · exact hZ p hp

/-- Every root an install leaves had its top page, translations and epochs. -/
theorem TableInstalled.roots {st st' : SystemState} {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {level : Nat} {table : PageTableObject}
    (h : TableInstalled st st' tableId rootId vaddr level table) (id : SeLe4n.ObjId)
    (r' : VSpaceRoot) (hr : st'.objects[id]? = some (.vspaceRoot r')) :
    ∃ r, st.objects[id]? = some (.vspaceRoot r) ∧ r'.tableBased = r.tableBased ∧
      r'.mappings = r.mappings ∧ r'.mappingEpochs = r.mappingEpochs := by
  have hk : id ≠ tableId := by intro e; rw [e, h.after] at hr; cases hr
  rcases h.others id hk with hE | ⟨-, -, R, hR, hR'⟩ | ⟨-, -, -, p, -, hp'⟩
  · exact ⟨r', hE ▸ hr, rfl, rfl, rfl⟩
  · rw [hR'] at hr; cases hr
    exact ⟨R, hR, rfl, rfl, rfl⟩
  · rw [hp'] at hr; cases hr

/-- **The install keeps the leaf agreement**: no page beneath the position it
fills was translated, since the walk to one stopped there, and every leaf entry
of the new table is invalid. -/
theorem pageTableMap_preserves_leafEntriesAgree {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hRefs : tableRefsRecorded st) (hC : clearTablesInvalid st) (hA : leafEntriesAgree st)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) : leafEntriesAgree st' := by
  obtain ⟨level, table, hT⟩ := pageTableMap_installed hObjInv hRefs hC h
  obtain ⟨hLv, hMiss, -⟩ := walkMissingLevel?_some hT.missing
  refine leafEntriesAgree_of_words hA hT.roots fun id i _ => ?_
  by_cases hP : id = rootId ∧ atOrBeneath level (PageTableSlot.indexOf level vaddr) 4 i
  · obtain ⟨rfl, hAB⟩ := hP
    rw [hT.beneath 4 i (by omega) hAB, entryWords_beneath_zero (by omega)
      (fun j => by rw [hMiss, tableWords_zero]) (by omega) hAB]
  · exact hT.words id 4 i (by omega) hP

/-- **The install keeps the table entries' agreement.** -/
theorem pageTableMap_preserves_tableEntriesAgree {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) : tableEntriesAgree st' :=
  ⟨pageTableMap_preserves_tableLinkEntriesAgree hObjInv hRefs hA.1 h,
    pageTableMap_preserves_leafEntriesAgree hObjInv hRefs hA.1.2.1 hA.2 h⟩

/-! ## The table removal -/

/-- **The removal of a table, the translations beneath it with it, keeps an
address space's leaf agreement**: every entry beneath the position is invalid
after it, every other is as it was. -/
theorem leavesAgree_withoutSubtree {st st' : SystemState} {root r' : VSpaceRoot}
    {inst : PageTableInstall} (hL : root.leavesAgree st inst.root) (h3 : inst.level ≤ 3)
    (hB : r'.tableBased = root.tableBased)
    (hM : r'.mappings = (root.withoutSubtree inst).mappings)
    (hE : r'.mappingEpochs = (root.withoutSubtree inst).mappingEpochs)
    (hKept : ∀ i, ¬ atOrBeneath inst.level inst.index 4 i →
      entryWords st' inst.root 4 i = entryWords st inst.root 4 i)
    (hGone : ∀ i, atOrBeneath inst.level inst.index 4 i → entryWords st' inst.root 4 i = (0, 0)) :
    r'.leavesAgree st' inst.root := by
  intro hB'
  obtain ⟨hAl, hW⟩ := hL (hB ▸ hB')
  refine ⟨fun v e hv => hAl v e (withoutSubtree_mappings_sub (hM ▸ hv)), fun v hv => ?_⟩
  cases hAB : addressBeneath inst.level inst.index v with
  | true =>
    rw [hGone _ ((addressBeneath_iff h3 v).1 hAB), mappingWords_of_unmapped]
    rw [hM]; exact withoutSubtree_mappings_beneath hAB
  | false =>
    rw [hKept _ (fun h => by rw [(addressBeneath_iff h3 v).2 h] at hAB; cases hAB), hW v hv]
    exact (mappingWords_congr (by rw [hM]; exact withoutSubtree_mappings_of_not hAB)
      (by rw [hE]; exact withoutSubtree_mappingEpochs_of_not hAB)).symm

/-- **The unmap keeps the table entries' agreement**: a live removal clears the
one entry naming the table and takes every translation beneath it out of the
root, so every entry it changes is invalid and translates nothing; a stale
record's removal writes only a table no walk finds. -/
theorem pageTableUnmap_preserves_tableEntriesAgree {tableId : SeLe4n.ObjId}
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hA : tableEntriesAgree st) (h : pageTableUnmap tableId st = .ok ((), st')) :
    tableEntriesAgree st' := by
  obtain ⟨⟨hL, hC, hZ⟩, hF⟩ := hA
  have hClr : ∀ (t : PageTableObject) j, t.uninstalled.entries.entryIs j 0 0 := fun t j =>
    TableEntries.clearAll_entryIs t.entries j
  rcases pageTableUnmap_removed hObjInv hRefs h with rfl | ⟨t, inst, hT, hI, hT', hK, hN⟩ |
    ⟨t, inst, root, hRem⟩
  · exact ⟨⟨hL, hC, hZ⟩, hF⟩
  · have hW := entryWords_of_table_unfound hT hT' hK hN
    refine ⟨⟨fun r l i h1 h3 => ?_, fun id t' ht' hI' j => ?_, fun t' ht' => ?_⟩, ?_⟩
    · rw [hW r l i h1, hL r l i h1 h3, ← walkTable_eq_words h1 h3]
      refine (linkDescriptor_congr fun h0 => ?_).symm
      have hk : (⟨walkTable st r l i⟩ : SeLe4n.ObjId) ≠ tableId :=
        fun e => hN r l i h0 (congrArg SeLe4n.ObjId.word e)
      unfold SystemState.getPageTable?
      rw [hK _ hk]
    · by_cases hk : id = tableId
      · subst hk; rw [hT'] at ht'; cases ht'; exact hClr t j
      · exact hC id t' (hK id hk ▸ ht') hI' j
    · by_cases hk : (⟨0⟩ : SeLe4n.ObjId) = tableId
      · exact hZ t (hk ▸ hT)
      · exact hZ t' (hK _ hk ▸ ht')
    · refine leafEntriesAgree_of_words hF (fun id r' hr' => ⟨r', ?_, rfl, rfl, rfl⟩)
        (fun id i _ => hW id 4 i (by omega))
      have hk : id ≠ tableId := by intro e; rw [e, hT'] at hr'; cases hr'
      exact hK id hk ▸ hr'
  · have hLv := walkTable_level (hRem.held.1 ▸ hRem.held.2)
    refine ⟨⟨fun r l i h1 h3 => ?_, fun id t' ht' hI' j => ?_, fun t' ht' => ?_⟩,
      fun rid r' hr' => ?_⟩
    · by_cases hP : r = inst.root ∧ atOrBeneath inst.level inst.index l i
      · obtain ⟨rfl, hAB⟩ := hP
        rw [hRem.cleared l i hAB]; simp
      · rw [hRem.words r l i h1 hP, hL r l i h1 h3, ← walkTable_eq_words h1 h3]
        refine (linkDescriptor_congr fun h0 => ?_).symm
        obtain ⟨p, hp⟩ := hRefs.isTable h0
        obtain ⟨p', hp', -, hB⟩ := hRem.tables (fun e => hP (by
          obtain ⟨rfl, rfl, rfl⟩ := hRefs.found_is_record hRem.before hRem.record h0 e
          exact ⟨rfl, atOrBeneath_self _ _⟩)) hp
        rw [(SystemState.getPageTable?_eq_some_iff _ _ _).2 hp,
          (SystemState.getPageTable?_eq_some_iff _ _ _).2 hp']
        simp [hB]
    · by_cases hk : id = tableId
      · subst hk; rw [hRem.after] at ht'; cases ht'; exact hClr t j
      · have hkr : id ≠ inst.root := by
          intro e; subst e
          rcases hRem.rootAfter with hR | ⟨-, hR⟩ <;> rw [hR] at ht' <;> cases ht'
        rcases hRem.others id hk hkr with hE | ⟨hl, h0, hid, p, hp, hp'⟩
        · exact hC id t' (hE ▸ ht') hI' j
        · rw [hp'] at ht'; cases ht'
          subst hid
          exact absurd rfl (hRefs.not_found hp hI' _ _ _ h0)
    · have hk : (⟨0⟩ : SeLe4n.ObjId) ≠ tableId := fun e =>
        hRem.held.2 (congrArg SeLe4n.ObjId.word e).symm
      have hkr : (⟨0⟩ : SeLe4n.ObjId) ≠ inst.root := by
        intro e; rw [e] at ht'
        rcases hRem.rootAfter with hR | ⟨-, hR⟩ <;> rw [hR] at ht' <;> cases ht'
      rcases hRem.others _ hk hkr with hE | ⟨-, -, -, p, hp, -⟩
      · exact hZ t' (hE ▸ ht')
      · exact hZ p hp
    · by_cases hr : rid = inst.root
      · subst hr
        have hOwn := hF inst.root root hRem.rootBefore
        have hKept := fun i (hN : ¬ atOrBeneath inst.level inst.index 4 i) =>
          hRem.words inst.root 4 i (by omega) (fun h => hN h.2)
        rcases hRem.rootAfter with hR | ⟨-, hR⟩ <;> rw [hR] at hr' <;> cases hr' <;>
          exact leavesAgree_withoutSubtree hOwn hLv.2 rfl rfl rfl hKept (hRem.cleared 4)
      · have hk : rid ≠ tableId := by intro e; rw [e, hRem.after] at hr'; cases hr'
        have hr0 : st.objects[rid]? = some (.vspaceRoot r') := by
          rcases hRem.others rid hk hr with hE | ⟨-, -, -, p, -, hp'⟩
          · exact hE ▸ hr'
          · rw [hp'] at hr'; cases hr'
        intro hB
        obtain ⟨hAl, hLe⟩ := hF rid r' hr0 hB
        exact ⟨hAl, fun v hv => (hRem.words rid 4 _ (by omega) (fun h => hr h.1)).trans (hLe v hv)⟩

/-! ## The leaf entry's write -/

/-- WS-SX SX53.3 part 3.5.2: **a leaf entry's write keeps the link agreement**
when every table a walk finds records its place: the table written is found one
level above the leaves and nowhere else, so no entry above the leaves is one of
its own; it is installed, so the clause on tables installed nowhere does not
read it, and it keeps its page. -/
theorem tableLinkEntriesAgree_writeSlotEntry_leaf {rootId : SeLe4n.ObjId} {index : Nat}
    {d e : UInt64} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hRefs : tableRefsRecorded st) (hA : tableLinkEntriesAgree st)
    (h : writeSlotEntry rootId 4 index d e st = .ok ((), st')) : tableLinkEntriesAgree st' := by
  obtain ⟨hL, hC, hZ⟩ := hA
  obtain ⟨hW, -, -⟩ := writeSlotEntry_words hObjInv (by omega) (by omega)
    (fun h0 r l i hE => hRefs.unique h0 hE) h
  have hAt := writeSlotEntry_objects_at hObjInv h
  refine ⟨fun r l i h1 h3 => ?_, fun id t' ht' hI j => ?_, fun t' ht' => ?_⟩
  · rw [hW r l i h1 (fun hB => by have := hB.2.1; omega), hL r l i h1 h3]
    refine (linkDescriptor_congr fun _ => ?_).symm
    unfold SystemState.getPageTable?
    rcases hAt ⟨(entryWords st r l i).2⟩ with hE | ⟨hl, -⟩ | ⟨-, -, -, p, hp, hp'⟩
    · rw [hE]
    · omega
    · rw [hp, hp']; rfl
  · rcases hAt id with hE | ⟨hl, -⟩ | ⟨-, h0, hid, p, hp, hp'⟩
    · exact hC id t' (hE ▸ ht') hI j
    · omega
    · rw [hp'] at ht'; cases ht'
      subst hid
      exact absurd rfl (hRefs.not_found hp hI _ _ _ h0)
  · rcases hAt ⟨0⟩ with hE | ⟨hl, -⟩ | ⟨-, -, -, p, hp, -⟩
    · exact hZ t' (hE ▸ ht')
    · omega
    · exact hZ p hp

/-- WS-SX SX53.3 part 3.5.3: **a frame map's, unmap's or tag's write keeps the
leaf agreement**: the root stored with its translation or epoch at `v` changed
and nothing else (`hOther`), then the leaf entry of `v` written with the new
translation's descriptor and the new epoch word (`hD`).  The entry written is
the one the leaf clause reads for `v`; where the walk finds no leaf table the
write is nothing, and the address space translates nothing at `v` (`hNone`).
Every other root and leaf entry is as it was. -/
theorem leafEntriesAgree_storeRootThenLeaf {rootId : SeLe4n.ObjId} {r r' : VSpaceRoot}
    {v : SeLe4n.VAddr} {d x : UInt64} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hRefs : tableRefsRecorded st) (hLeaf : leafEntriesAgree st)
    (hR : st.objects[rootId]? = some (.vspaceRoot r))
    (hB : r'.tableBased = r.tableBased) (hTop : r'.topEntries = r.topEntries)
    (hOther : ∀ w, w ≠ v → r'.mappings[w]? = r.mappings[w]? ∧
      r'.mappingEpochs[w]? = r.mappingEpochs[w]?)
    (hAl : r.tableBased = true → v.toNat % SeLe4n.pageBytes = 0)
    (hD : r.tableBased = true → walkTable st rootId 3 (leafEntryIndex v >>> 9) ≠ 0 →
      mappingWords r' v = (d, x))
    (hNone : r.tableBased = true → walkTable st rootId 3 (leafEntryIndex v >>> 9) = 0 →
      r'.mappings[v]? = none)
    (h : storeThenWriteEntry rootId (.vspaceRoot r') rootId 4 (leafEntryIndex v) d x st =
      .ok ((), st')) : leafEntriesAgree st' := by
  obtain ⟨st1, hS, hW⟩ := storeThenWriteEntry_ok h
  have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hS
  have hO1 : st1.objects[rootId]? = some (.vspaceRoot r') := storeObject_objects_eq _ _ _ _ hObjInv hS
  have hN1 : ∀ k, k ≠ rootId → st1.objects[k]? = st.objects[k]? := fun k hk =>
    storeObject_objects_ne _ _ _ _ _ hk hObjInv hS
  have hE1 : ∀ a l i, 1 ≤ l → entryWords st1 a l i = entryWords st a l i := by
    refine entryWords_congr (fun a => ?_) (fun w i => ?_)
    · unfold SystemState.getVSpaceRoot?
      by_cases hk : a = rootId
      · subst hk; rw [hO1, hR]; simp only [Option.map_some, hB, hTop]
      · rw [hN1 a hk]
    · unfold tableWords SystemState.getPageTable?
      by_cases hk : (⟨w⟩ : SeLe4n.ObjId) = rootId
      · rw [hk, hO1, hR]
      · rw [hN1 _ hk]
  have hW1 : ∀ a l i, walkTable st1 a l i = walkTable st a l i :=
    fun a l i => walkTable_of_words (hE1 a l i)
  obtain ⟨hKeep, hIs, -⟩ := writeSlotEntry_words hI1 (by omega) (by omega)
    (fun h0 a l i hE => by rw [hW1] at h0; rw [hW1, hW1] at hE; exact hRefs.unique h0 hE) hW
  have hAt := writeSlotEntry_objects_at hI1 hW
  have hBack : ∀ (id : SeLe4n.ObjId) (R : VSpaceRoot),
      st'.objects[id]? = some (.vspaceRoot R) → st1.objects[id]? = some (.vspaceRoot R) := by
    intro id R hid
    rcases hAt id with hE | ⟨hl, -⟩ | ⟨-, -, -, p, -, hp'⟩
    · exact hE ▸ hid
    · omega
    · rw [hp'] at hid; cases hid
  intro rid R hRid hBR
  have hR1 := hBack rid R hRid
  have hSame : ∀ i, (rid = rootId → i ≠ leafEntryIndex v) →
      entryWords st' rid 4 i = entryWords st rid 4 i := fun i hi =>
    (hKeep rid 4 i (by omega) (fun hB => hi hB.1 (by simpa [atOrBeneath] using hB.2))).trans
      (hE1 rid 4 i (by omega))
  by_cases hr : rid = rootId
  · subst hr
    rw [hO1] at hR1; cases hR1
    have hBr : r.tableBased = true := hB ▸ hBR
    obtain ⟨hAlign, hL⟩ := hLeaf rid r hR hBr
    refine ⟨fun w e hw => ?_, fun w hw => ?_⟩
    · by_cases hwv : w = v
      · subst hwv; exact hAl hBr
      · exact hAlign w e ((hOther w hwv).1 ▸ hw)
    · by_cases hwv : w = v
      · subst hwv
        by_cases h0 : walkTable st rid 3 (leafEntryIndex w >>> 9) = 0
        · rw [mappingWords_of_unmapped (hNone hBr h0), entryWords_succ _ _ (by omega)]
          have : walkTable st' rid 3 (leafEntryIndex w >>> 9) = 0 := by
            rw [← h0, ← hW1]
            exact walkTable_of_words fun h1 => hKeep _ _ _ h1 (fun hB => by have := hB.2.1; omega)
          rw [this, tableWords_zero]
        · rw [hD hBr h0]
          refine hIs ?_
          unfold entryReached
          rw [if_neg (by omega), hW1]
          refine ⟨h0, ?_⟩
          obtain ⟨p, hp⟩ := hRefs.isTable h0
          have hk : (⟨walkTable st rid 3 (leafEntryIndex w >>> 9)⟩ : SeLe4n.ObjId) ≠ rid := by
            intro e; rw [e, hR] at hp; cases hp
          rw [show st1.getPageTable? ⟨walkTable st rid (4 - 1) (leafEntryIndex w >>> 9)⟩ = some p from
            (SystemState.getPageTable?_eq_some_iff _ _ _).2 ((hN1 _ hk).trans hp)]
          rfl
      · rw [hSame _ (fun _ e => hwv (leafEntryIndex_inj hw (hAl hBr) e)), hL w hw]
        exact (mappingWords_congr (hOther w hwv).1 (hOther w hwv).2).symm
  · rw [hN1 rid hr] at hR1
    obtain ⟨hAlign, hL⟩ := hLeaf rid R hR1 hBR
    exact ⟨hAlign, fun w hw => (hSame _ (fun e => absurd e hr)).trans (hL w hw)⟩

end SeLe4n.Kernel.Architecture
