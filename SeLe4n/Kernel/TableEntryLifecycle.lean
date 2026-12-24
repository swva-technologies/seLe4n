-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.TableEntryDetach
import SeLe4n.Kernel.TableRecordLifecycle

/-!
# The frame steps, the retype and the delete keep the table entries agreeing

WS-SX SX53.3 part 3.3, second half: `Architecture.tableEntriesAgree` kept by
the writers the first half left out.

* The epoch tag writes a root's epochs, a frame and a CNode, and nothing a walk
  reads above the leaves: every root keeps its table page, its top level and its
  translations, and every page table is left as it was (`tableLinksKept`).  The
  frame map, the unmap and the remap change one translation, then write the
  page's leaf entry to its descriptor, or to the invalid entry (WS-SX SX53.3
  part 3.5.2), which is the one entry the leaf clause reads at that address
  (WS-SX SX53.3 part 3.5.3, `tableFactsKept_storeRootThenLeaf`): they keep every
  table recorded and the agreement (`tableFactsKept`).  The map writes only
  where the walk finds a leaf table (`asidTranslationReady`) and inserts only a
  page-aligned address, and the unmap only removes one, so every translation
  stays page aligned.
* The carve stores its child at an id no object held: a root with a fresh top
  level and no translation, or a table installed nowhere with every entry
  invalid (`CarveRequest.object_pageTable_clear`); no walk finds the id, since
  every table a walk finds is a page table (`tableRefsRecorded`).
* The finalising delete: the slot delete writes a CNode or a thread; the
  finalisation's detach is covered by
  `detachPageTablesState_orphaned_preserves_tableEntriesAgree`, and its unmap
  pass is a frame step; the retire erases a page table only through its own
  final capability, after its detach (`slotRetireTarget_pageTable`), so no walk
  finds it, and no walk starts from a retired root.  The zombie and the revoke
  loops are those steps repeated.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

-- ============================================================================
-- Steps that keep every table link
-- ============================================================================

/-- **A step that keeps every table link, every translation and every epoch**:
every root after it was a root before it, on the same table page with the same
top level, the same translations and the same epochs
(WS-SX SX53.3 part 3.5.4: the leaf clause reads them), and every page table is
the same object before and after. -/
def tableLinksKept (st st' : SystemState) : Prop :=
  (∀ (id : SeLe4n.ObjId) (r' : VSpaceRoot), st'.objects[id]? = some (.vspaceRoot r') →
    ∃ r, st.objects[id]? = some (.vspaceRoot r) ∧
      r'.tableBased = r.tableBased ∧ r'.topEntries = r.topEntries ∧ r'.mappings = r.mappings ∧
      r'.mappingEpochs = r.mappingEpochs) ∧
  (∀ (id : SeLe4n.ObjId) (t : PageTableObject),
    st'.objects[id]? = some (.pageTable t) ↔ st.objects[id]? = some (.pageTable t))

theorem tableLinksKept.trans {s1 s2 s3 : SystemState} (h₁ : tableLinksKept s1 s2)
    (h₂ : tableLinksKept s2 s3) : tableLinksKept s1 s3 := by
  refine ⟨fun id r3 h3 => ?_, fun id t => (h₂.2 id t).trans (h₁.2 id t)⟩
  obtain ⟨r2, h2, a1, a2, a3, a4⟩ := h₂.1 id r3 h3
  obtain ⟨r1, h1, b1, b2, b3, b4⟩ := h₁.1 id r2 h2
  exact ⟨r1, h1, a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩

theorem tableLinksKept_of_objects {st st' : SystemState} (h : st'.objects = st.objects) :
    tableLinksKept st st' := by
  refine ⟨fun id r' hr' => ⟨r', h ▸ hr', rfl, rfl, rfl, rfl⟩, fun id t => ?_⟩
  rw [h]

/-- Two states holding the same page tables at an id read the same table
there. -/
theorem getPageTable?_eq_of_iff {st st' : SystemState} {x : SeLe4n.ObjId}
    (h : ∀ t, st'.objects[x]? = some (.pageTable t) ↔ st.objects[x]? = some (.pageTable t)) :
    st'.getPageTable? x = st.getPageTable? x := by
  cases hp : st.getPageTable? x with
  | some t =>
    exact (SystemState.getPageTable?_eq_some_iff _ _ t).2
      ((h t).2 ((SystemState.getPageTable?_eq_some_iff _ _ t).1 hp))
  | none =>
    cases hp' : st'.getPageTable? x with
    | none => rfl
    | some t =>
      rw [(SystemState.getPageTable?_eq_some_iff _ _ t).2
        ((h t).1 ((SystemState.getPageTable?_eq_some_iff _ _ t).1 hp'))] at hp
      cases hp

/-- A step keeping every table link reads the same page table at every id. -/
theorem tableLinksKept.getPageTable? {st st' : SystemState} (h : tableLinksKept st st')
    (x : SeLe4n.ObjId) : st'.getPageTable? x = st.getPageTable? x :=
  getPageTable?_eq_of_iff (h.2 x)

/-- **A step keeping every table link and every translation keeps the
agreement.** -/
theorem tableEntriesAgree_of_tableLinksKept {st st' : SystemState} (hK : tableLinksKept st st')
    (hRefs : tableRefsRecorded st) (h : tableEntriesAgree st) : tableEntriesAgree st' :=
  tableEntriesAgree_of_frame h hRefs
    ⟨fun id r' hr' => let ⟨r, hr, hB, hE, _⟩ := hK.1 id r' hr'; ⟨r, hr, hB, hE⟩,
      fun _ _ _ _ _ t ht => ⟨t, (hK.2 _ t).2 ht, rfl, rfl⟩⟩
    (fun id r' hr' => let ⟨r, hr, hB, _, hM, hEp⟩ := hK.1 id r' hr'; ⟨r, hr, hB, hM, hEp⟩)
    (fun x t' ht' => ⟨t', (hK.2 x t').1 ht', rfl, fun h => h⟩)

/-- **A store over no page table, of no page table, and of a root only where
the root it replaces had the same table page, top level, translations and
epochs, keeps every table link.** -/
theorem tableLinksKept_store {st st' : SystemState} {oid : SeLe4n.ObjId} {obj : KernelObject}
    (hObjInv : st.objects.invExt) (hOld : ∀ pt, st.objects[oid]? ≠ some (.pageTable pt))
    (hNew : ∀ pt, obj ≠ .pageTable pt)
    (hObj : ∀ r', obj = .vspaceRoot r' → ∃ r, st.objects[oid]? = some (.vspaceRoot r) ∧
      r'.tableBased = r.tableBased ∧ r'.topEntries = r.topEntries ∧
      r'.mappings = r.mappings ∧ r'.mappingEpochs = r.mappingEpochs)
    (hStore : storeObject oid obj st = .ok ((), st')) : tableLinksKept st st' := by
  refine ⟨fun id r' hr' => ?_, fun id t => ?_⟩
  · by_cases hEq : id = oid
    · subst hEq
      rw [storeObject_objects_eq _ _ _ _ hObjInv hStore] at hr'
      exact hObj r' (Option.some.inj hr')
    · rw [storeObject_objects_ne _ _ _ _ _ hEq hObjInv hStore] at hr'
      exact ⟨r', hr', rfl, rfl, rfl, rfl⟩
  · by_cases hEq : id = oid
    · subst hEq
      rw [storeObject_objects_eq _ _ _ _ hObjInv hStore]
      exact ⟨fun e => absurd (Option.some.inj e) (hNew t), fun e => absurd e (hOld t)⟩
    · rw [storeObject_objects_ne _ _ _ _ _ hEq hObjInv hStore]

/-- **Objects agreeing off the derivation links keep every table link**: they
differ only in CNodes and threads. -/
theorem tableLinksKept_of_agree {st st' : SystemState}
    (h : SystemState.objectsAgreeOffDerivationLinks st' st) : tableLinksKept st st' := by
  refine ⟨fun id r' hr' => ⟨r', (vspaceRoot_iff_of_agree h id r').1 hr', rfl, rfl, rfl, rfl⟩,
    fun oid t => ?_⟩
  rcases h oid with hE | ⟨cn, cn', h1, h2, -⟩ | ⟨u, u', h1, h2, -⟩
  · rw [hE]
  all_goals exact ⟨fun hp => by first | (rw [h1] at hp; cases hp) | (rw [h2] at hp; cases hp),
    fun hp => by first | (rw [h1] at hp; cases hp) | (rw [h2] at hp; cases hp)⟩

/-- **A finalisation write keeps every table link**: it writes no root and no
page table. -/
theorem tableLinksKept_of_finaliseWriteAny {st st' : SystemState} (h : finaliseWriteAny st st') :
    tableLinksKept st st' :=
  ⟨fun id r' hr' => ⟨r', (h.roots_iff id r').1 hr', rfl, rfl, rfl, rfl⟩, fun _ t =>
    ⟨fun hp => h.keeps' hp (not_finaliseWritableAny_pageTable t),
     fun hp => h.keeps hp (not_finaliseWritableAny_pageTable t)⟩⟩

/-- **A step keeping every table link keeps every table recorded**: every walk
reads what it read, and every page table is the one it was. -/
theorem tableRefsRecorded_of_tableLinksKept {st st' : SystemState} (hK : tableLinksKept st st')
    (h : tableRefsRecorded st) : tableRefsRecorded st' :=
  tableRefsRecorded_of_objectsFall h
    ⟨fun id r' hr' => let ⟨r, hr, hB, hE, _⟩ := hK.1 id r' hr'; ⟨r, hr, rootFalls_of_eq hB hE⟩,
      fun id t' ht' => ⟨t', (hK.2 id t').1 ht', entriesFall.refl _⟩⟩
    (fun id t ht => ⟨t, (hK.2 id t).2 ht, rfl⟩)

-- ============================================================================
-- Steps that keep the tables recorded and the agreement
-- ============================================================================

/-- **A step that keeps every table recorded and the agreement**: from a state
whose tables record their places and whose table entries agree, it reaches one
where both still hold.  A leaf entry write is one: it changes a
leaf table's entries, so it keeps no table link, but the agreement reads no
leaf table's entries. -/
def tableFactsKept (st st' : SystemState) : Prop :=
  tableRefsRecorded st → tableEntriesAgree st → tableRefsRecorded st' ∧ tableEntriesAgree st'

theorem tableFactsKept.refl (st : SystemState) : tableFactsKept st st :=
  fun hR hA => ⟨hR, hA⟩

theorem tableFactsKept.trans {s1 s2 s3 : SystemState} (h₁ : tableFactsKept s1 s2)
    (h₂ : tableFactsKept s2 s3) : tableFactsKept s1 s3 :=
  fun hR hA => let h := h₁ hR hA; h₂ h.1 h.2

theorem tableFactsKept.of_tableLinksKept {st st' : SystemState} (hK : tableLinksKept st st') :
    tableFactsKept st st' :=
  fun hR hA => ⟨tableRefsRecorded_of_tableLinksKept hK hR, tableEntriesAgree_of_tableLinksKept hK hR hA⟩

theorem tableFactsKept_of_objects {st st' : SystemState} (h : st'.objects = st.objects) :
    tableFactsKept st st' :=
  tableFactsKept.of_tableLinksKept (tableLinksKept_of_objects h)

/-- **A root stored over itself with its table page and top level kept and its
translation or epoch at `v` alone changed, then the leaf entry of `v` written
with the new translation's descriptor and the new epoch word, keeps every table
recorded and the agreement**: the root store changes nothing a walk reads, the
entry write lands in a leaf table no entry above the leaves is one of
(`tableLinkEntriesAgree_writeSlotEntry_leaf`), and the two together keep the
leaves agreeing (`leafEntriesAgree_storeRootThenLeaf`). -/
theorem tableFactsKept_storeRootThenLeaf {st st' : SystemState} {rootId : SeLe4n.ObjId}
    {r r' : VSpaceRoot} {v : SeLe4n.VAddr} {d x : UInt64}
    (hObjInv : st.objects.invExt) (hR : st.objects[rootId]? = some (.vspaceRoot r))
    (hB : r'.tableBased = r.tableBased) (hE : r'.topEntries = r.topEntries)
    (hOther : ∀ w, w ≠ v → r'.mappings[w]? = r.mappings[w]? ∧
      r'.mappingEpochs[w]? = r.mappingEpochs[w]?)
    (hAl : leafEntriesAgree st → r.tableBased = true → v.toNat % SeLe4n.pageBytes = 0)
    (hD : leafEntriesAgree st → r.tableBased = true →
      walkTable st rootId 3 (leafEntryIndex v >>> 9) ≠ 0 → mappingWords r' v = (d, x))
    (hNone : leafEntriesAgree st → r.tableBased = true →
      walkTable st rootId 3 (leafEntryIndex v >>> 9) = 0 → r'.mappings[v]? = none)
    (h : storeThenWriteEntry rootId (.vspaceRoot r') rootId 4 (leafEntryIndex v) d x st =
      .ok ((), st')) :
    tableFactsKept st st' ∧ st'.objects.invExt := by
  obtain ⟨st1, hS, hW⟩ := storeThenWriteEntry_ok h
  have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hS
  have hO1 := storeObject_objects_eq _ _ _ _ hObjInv hS
  have hN1 : ∀ k, k ≠ rootId → st1.objects[k]? = st.objects[k]? := fun k hk =>
    storeObject_objects_ne _ _ _ _ _ hk hObjInv hS
  have hRoot1 : ∀ (id : SeLe4n.ObjId) (R' : VSpaceRoot), st1.objects[id]? = some (.vspaceRoot R') →
      ∃ R, st.objects[id]? = some (.vspaceRoot R) ∧ R'.tableBased = R.tableBased ∧
        R'.topEntries = R.topEntries := by
    intro id R' hR'
    by_cases hid : id = rootId
    · subst hid; rw [hO1] at hR'; cases hR'; exact ⟨r, hR, hB, hE⟩
    · exact ⟨R', by rw [← hN1 id hid]; exact hR', rfl, rfl⟩
  have hTab1 : ∀ (id : SeLe4n.ObjId) (t : PageTableObject),
      st1.objects[id]? = some (.pageTable t) ↔ st.objects[id]? = some (.pageTable t) := by
    intro id t
    by_cases hid : id = rootId
    · subst hid; rw [hO1, hR]; constructor <;> (intro e; cases e)
    · rw [hN1 id hid]
  refine ⟨fun hRefs hA => ?_, writeSlotEntry_preserves_objects_invExt hI1 hW⟩
  have hRefs1 : tableRefsRecorded st1 := tableRefsRecorded_storeRoot hObjInv hRefs hR hB hE rfl hS
  have hLink1 : tableLinkEntriesAgree st1 :=
    tableLinkEntriesAgree_of_frame hA.1 hRefs
      ⟨hRoot1, fun _ _ _ _ _ t ht => ⟨t, (hTab1 _ t).2 ht, rfl, rfl⟩⟩
      (fun x t' ht' => ⟨t', (hTab1 x t').1 ht', rfl, fun h => h⟩)
  exact ⟨tableRefsRecorded_writeSlotEntry_leaf hI1 hRefs1 hW,
    tableLinkEntriesAgree_writeSlotEntry_leaf hI1 hRefs1 hLink1 hW,
    leafEntriesAgree_storeRootThenLeaf hObjInv hRefs hA.2 hR hB hE hOther (hAl hA.2) (hD hA.2)
      (hNone hA.2) h⟩

/-- **What an unmap leaves at the leaves**: its root keeps its table page and
top level, its translation and epoch at the address are gone and every other is
as it was. -/
theorem unmapPage_leafFacts (root : VSpaceRoot) (vaddr : SeLe4n.VAddr) :
    (∀ w, w ≠ vaddr → (root.unmapPage vaddr).mappings[w]? = root.mappings[w]? ∧
        (root.unmapPage vaddr).mappingEpochs[w]? = root.mappingEpochs[w]?) ∧
      (root.unmapPage vaddr).mappings[vaddr]? = none := by
  have hM : ∀ w, (root.unmapPage vaddr).mappings[w]? =
      if w = vaddr then none else root.mappings[w]? := fun w => by
    simp only [VSpaceRoot.unmapPage, VSpaceRoot.mappings_withEpochs,
      VSpaceRoot.mappings_withMappings, SeLe4n.GhostMap.getElem?_eq_get?]
    rfl
  have hE : ∀ w, (root.unmapPage vaddr).mappingEpochs[w]? =
      if w = vaddr then none else root.mappingEpochs[w]? := fun w => by
    simp only [VSpaceRoot.unmapPage, VSpaceRoot.mappingEpochs_withEpochs,
      VSpaceRoot.mappingEpochs_withMappings, SeLe4n.GhostMap.getElem?_eq_get?]
    rfl
  exact ⟨fun w hw => ⟨by rw [hM, if_neg hw], by rw [hE, if_neg hw]⟩, by rw [hM, if_pos rfl]⟩

/-- **An unmap's store and leaf write keep every table recorded and the
agreement**: the root loses its translation at a page-aligned address and the
page's leaf entry becomes invalid. -/
theorem tableFactsKept_unmapThenLeaf {st st' : SystemState} {rootId : SeLe4n.ObjId}
    {r : VSpaceRoot} {v : SeLe4n.VAddr} (hObjInv : st.objects.invExt)
    (hR : st.objects[rootId]? = some (.vspaceRoot r)) (hAl : v.toNat % SeLe4n.pageBytes = 0)
    (h : storeThenWriteEntry rootId (.vspaceRoot (r.unmapPage v)) rootId 4 (leafEntryIndex v) 0 0
      st = .ok ((), st')) :
    tableFactsKept st st' ∧ st'.objects.invExt :=
  have hU := unmapPage_leafFacts r v
  tableFactsKept_storeRootThenLeaf (r' := r.unmapPage v) hObjInv hR rfl rfl hU.1 (fun _ _ => hAl)
    (fun _ _ _ => mappingWords_of_unmapped hU.2) (fun _ _ _ => hU.2) h

-- ============================================================================
-- The frame map, unmap, remap and epoch tag
-- ============================================================================

/-- **The map keeps every table recorded and the agreement** where the walk to
the address finds a leaf table (`asidTranslationReady`, checked once by the map
arm): it adds the root's translation at the address, then writes the page's leaf
entry with the translation's descriptor. -/
theorem vspaceMapPage_tableFactsKept {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hReady : asidTranslationReady st asid vaddr = true)
    (h : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    tableFactsKept st st' ∧ st'.objects.invExt := by
  obtain ⟨rootId, root, root', stS, hRes, hM, hStore, hW, -⟩ := vspaceMapPage_ok_parts hObjInv h
  obtain ⟨-, hObj, -⟩ := resolveAsidRoot_some_implies_obj st asid rootId root hRes
  obtain ⟨hB, hE⟩ := VSpaceRoot.mapPage_top_eq root root' vaddr paddr perms hM
  have hWalk : walkTable st rootId 3 (leafEntryIndex vaddr >>> 9) ≠ 0 := by
    unfold asidTranslationReady at hReady
    rw [hRes] at hReady
    exact leafWalkReady (Option.isNone_iff_eq_none.1 hReady)
  have hEq := VSpaceRoot.mapPage_eq_some hM
  have hEpV : root'.mappingEpochs[vaddr]? = none := by
    rw [hEq]
    simp only [VSpaceRoot.mappingEpochs_withEpochs, VSpaceRoot.mappingEpochs_withMappings,
      SeLe4n.GhostMap.getElem?_eq_get?, SeLe4n.GhostMap.get?_erase_self]
  have hMs : ∀ w, root'.mappings[w]? =
      if w = vaddr then some (paddr, perms) else root.mappings[w]? := fun w => by
    rw [hEq]
    simp only [VSpaceRoot.mappings_withEpochs, VSpaceRoot.mappings_withMappings,
      SeLe4n.GhostMap.getElem?_eq_get?]
    rfl
  have hOther : ∀ w, w ≠ vaddr → root'.mappings[w]? = root.mappings[w]? ∧
      root'.mappingEpochs[w]? = root.mappingEpochs[w]? := fun w hw =>
    ⟨by rw [hMs, if_neg hw], by
      rw [hEq]
      simp only [VSpaceRoot.mappingEpochs_withEpochs, VSpaceRoot.mappingEpochs_withMappings,
        SeLe4n.GhostMap.getElem?_eq_get?]
      exact SeLe4n.GhostMap.get?_erase_ne _ (Ne.symm hw)⟩
  have hD : mappingWords root' vaddr = (userPageDescriptorValue paddr perms, 0) := by
    refine Prod.ext ?_ (mappingEpochWord_of_none hEpV)
    show mappingDescriptorWord root' vaddr = _
    unfold mappingDescriptorWord VSpaceRoot.lookup
    rw [hMs, if_pos rfl]
  have hO0 := recordPhysicalWrites_objects st
    (descriptorStore? st rootId vaddr (userPageDescriptorValue paddr perms)).toList
  have hSW : storeThenWriteEntry rootId (.vspaceRoot root') rootId 4 (leafEntryIndex vaddr)
      (userPageDescriptorValue paddr perms) 0 (recordPhysicalWrites st
        (descriptorStore? st rootId vaddr (userPageDescriptorValue paddr perms)).toList) =
      .ok ((), st') := by
    unfold storeThenWriteEntry; rw [hStore]; exact hW
  obtain ⟨k, hI⟩ := tableFactsKept_storeRootThenLeaf (by rw [hO0]; exact hObjInv)
    (by rw [hO0]; exact hObj) hB hE hOther (fun _ _ => VSpaceRoot.mapPage_vaddrAligned hM)
    (fun _ _ _ => hD)
    (fun _ _ h0 => absurd ((walkTable_of_objects_eq hO0 _ _ _).symm.trans h0) hWalk) hSW
  exact ⟨(tableFactsKept_of_objects hO0).trans k, hI⟩

/-- **The map keeps the table entries' agreement** where the walk finds a leaf
table. -/
theorem vspaceMapPage_preserves_tableEntriesAgree {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hReady : asidTranslationReady st asid vaddr = true)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) : tableEntriesAgree st' :=
  ((vspaceMapPage_tableFactsKept hObjInv hReady h).1 hRefs hA).2

/-- **The unmap keeps every table recorded and the agreement**: it removes a
translation and its epoch, then writes the page's leaf entry invalid. -/
theorem vspaceUnmapPage_tableFactsKept {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hObjInv : st.objects.invExt)
    (h : vspaceUnmapPage asid vaddr st = .ok ((), st')) :
    tableFactsKept st st' ∧ st'.objects.invExt := by
  unfold vspaceUnmapPage at h
  cases hRes : resolveAsidRoot st asid with
  | none => rw [hRes] at h; cases h
  | some p =>
  obtain ⟨rootId, root⟩ := p
  rw [hRes] at h
  simp only at h
  obtain ⟨-, hObj, -⟩ := resolveAsidRoot_some_implies_obj st asid rootId root hRes
  split at h
  · cases h
  · next hC =>
    have hAl : vaddr.toNat % SeLe4n.pageBytes = 0 := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or,
        Decidable.not_not] at hC
      exact hC.1
    have hO0 := recordPhysicalWrites_objects st (descriptorStore? st rootId vaddr 0).toList
    obtain ⟨k, hI⟩ := tableFactsKept_unmapThenLeaf (by rw [hO0]; exact hObjInv)
      (by rw [hO0]; exact hObj) hAl h
    exact ⟨(tableFactsKept_of_objects hO0).trans k, hI⟩

/-- **The unmap keeps the table entries' agreement.** -/
theorem vspaceUnmapPage_preserves_tableEntriesAgree {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : vspaceUnmapPage asid vaddr st = .ok ((), st')) : tableEntriesAgree st' :=
  ((vspaceUnmapPage_tableFactsKept hObjInv h).1 hRefs hA).2

/-- **The roots the ASID resolves to map the address**: what the epoch tag
reads, which the map before it leaves (`vspaceMapPage_resolveAsidRoot_mapped`),
with a well-formed epoch table. -/
def asidRootMaps (st : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) : Prop :=
  ∀ rootId root, resolveAsidRoot st asid = some (rootId, root) →
    ∃ e, root.mappings[vaddr]? = some e

/-- WS-SX SX53.3 part 3.5.4: **the epoch tag keeps every table recorded and the
agreement** where the root its ASID resolves to maps the address: it stores the
root with the epoch beside the translation, then writes the page's leaf entry
with the translation's descriptor and the epoch (the one entry the leaf clause
reads at that address), then the frame. -/
theorem tagFrameMapping_tableFactsKept {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {frameId : SeLe4n.ObjId} {perms : PagePermissions} {st st' : SystemState} {e : UInt64}
    (hObjInv : st.objects.invExt) (hMapped : asidRootMaps st asid vaddr)
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) :
    tableFactsKept st st' ∧ st'.objects.invExt := by
  obtain ⟨f, rootId, root, st1, stW, hRes, hObj, -, -, -, h1, hW, h2, -, hIW, hFW⟩ :=
    tagFrameMapping_ok_objects asid vaddr frameId hObjInv h
  obtain ⟨m, hm⟩ := hMapped rootId root hRes
  have hEp : ∀ w, (root.withEpochs (·.insert vaddr (f.mapEpoch + 1))).mappingEpochs[w]? =
      if vaddr == w then some (f.mapEpoch + 1) else root.mappingEpochs[w]? := fun w => by
    simp only [VSpaceRoot.mappingEpochs_withEpochs, SeLe4n.GhostMap.getElem?_eq_get?]
    by_cases hw : vaddr = w
    · subst hw; simp
    · rw [SeLe4n.GhostMap.get?_insert_ne _ _ hw, if_neg (fun hb => hw (eq_of_beq hb))]
  have hNe : ∀ w, w ≠ vaddr → (vaddr == w) = false := fun w hw =>
    Bool.eq_false_iff.mpr fun hb => hw (eq_of_beq hb).symm
  have hSW : storeThenWriteEntry rootId
      (.vspaceRoot (root.withEpochs (·.insert vaddr (f.mapEpoch + 1))))
      rootId 4 (leafEntryIndex vaddr) (leafDescriptorAt st rootId vaddr) (f.mapEpoch + 1) st =
      .ok ((), stW) := by
    unfold storeThenWriteEntry; rw [h1]; exact hW
  obtain ⟨k1, -⟩ := tableFactsKept_storeRootThenLeaf
    (r' := root.withEpochs (·.insert vaddr (f.mapEpoch + 1)))
    (d := leafDescriptorAt st rootId vaddr) hObjInv hObj rfl rfl
    (fun w hw => ⟨rfl, by rw [hEp, hNe w hw]; rfl⟩)
    (fun hL hB => (hL rootId root hObj hB).1 vaddr m hm)
    (fun hL hB _ => Prod.ext
      ((mappingDescriptorWord_congr (r := root) rfl).trans
        (leafDescriptorAt_eq_mapping hObj hB hL ((hL rootId root hObj hB).1 vaddr m hm)).symm)
      (mappingEpochWord_of_some hm (by rw [hEp]; simp)))
    (fun hL hB h0 => absurd h0 (walk_of_mapped hL hObj hB hm)) hSW
  exact ⟨k1.trans (tableFactsKept.of_tableLinksKept (tableLinksKept_store hIW
      (fun pt e => by rw [hFW] at e; cases e) (fun _ e => by cases e) (fun _ e => by cases e) h2)),
    storeObject_preserves_objects_invExt _ _ _ _ hIW h2⟩

/-- **The epoch tag keeps the table entries agreeing with the table links and
the translations** where the root its ASID resolves to maps the address. -/
theorem tagFrameMapping_preserves_tableEntriesAgree {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {frameId : SeLe4n.ObjId} {perms : PagePermissions} {st st' : SystemState} {e : UInt64}
    (hObjInv : st.objects.invExt) (hMapped : asidRootMaps st asid vaddr)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) : tableEntriesAgree st' :=
  ((tagFrameMapping_tableFactsKept hObjInv hMapped h).1 hRefs hA).2

/-- **The live frame map keeps every table recorded and the agreement**: the
map, the epoch tag and the capability's record. -/
theorem vspaceMapFromFrameCap_tableFactsKept (tid : SeLe4n.ThreadId)
    (ec : Concurrency.CoreId) (args : Architecture.SyscallArgDecode.VSpaceMapArgs)
    {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hReady : asidTranslationReady st args.asid args.vaddr = true)
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) : tableFactsKept st st' := by
  obtain ⟨frameSlot, frameCap, frame, st1, -, -, -, -, hMap, epoch, st2, hT, hRec⟩ :=
    vspaceMapFromFrameCap_ok tid ec args st st' h
  obtain ⟨stB, hB, hO1⟩ :=
    vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_objects _ _ _ _ _ st st1 hMap
  obtain ⟨kB, hIB⟩ := vspaceMapPage_tableFactsKept hObjInv hReady hB
  have k1 := kB.trans (tableFactsKept_of_objects hO1)
  have hI1 : st1.objects.invExt := hO1 ▸ hIB
  obtain ⟨rid0, root0, root', hRes0, hMp, hResB⟩ :=
    vspaceMapPage_resolveAsidRoot_mapped st stB _ _ _ _ hObjInv hB
  have hEq0 := VSpaceRoot.mapPage_eq_some hMp
  subst hEq0
  have hP : st1.asidPools = stB.asidPools := by
    rw [vspaceMapPageCheckedWithShootdownFromStatePerCore_asidPools _ _ _ _ _ hMap,
      vspaceMapPage_asidPools _ _ _ _ hB]
  have hRes1 : resolveAsidRoot st1 args.asid = resolveAsidRoot stB args.asid := by
    unfold resolveAsidRoot
    have hG : ∀ oid, st1.getVSpaceRoot? oid = stB.getVSpaceRoot? oid := fun oid => by
      unfold SystemState.getVSpaceRoot?; rw [hO1]
    simp only [hG, SystemState.asidLookup_of_objects_eq hP hO1]
  have hMapped : asidRootMaps st1 args.asid args.vaddr := fun rid r hr => by
    rw [hRes1, hResB] at hr
    cases hr
    refine ⟨(frame.base, args.perms), ?_⟩
    simp only [VSpaceRoot.mappings_withEpochs, VSpaceRoot.mappings_withMappings,
      SeLe4n.GhostMap.getElem?_eq_get?, SeLe4n.GhostMap.get?_insert_self]
  obtain ⟨k2, hI2⟩ := tagFrameMapping_tableFactsKept hI1 hMapped hT
  obtain ⟨cn, cap, hCn, -, h3⟩ := cspaceRecordFrameMapping_ok_decompose _ _ st2 st' hRec
  have hCno := (SystemState.getCNode?_eq_some_iff _ _ cn).1 hCn
  exact (k1.trans k2).trans (tableFactsKept.of_tableLinksKept
    (tableLinksKept_store hI2 (fun pt e => by rw [hCno] at e; cases e)
      (fun _ e => by cases e) (fun _ e => by cases e) h3))

/-- **The live frame map keeps the table entries agreeing with the table links
and the translations.** -/
theorem vspaceMapFromFrameCap_preserves_tableEntriesAgree (tid : SeLe4n.ThreadId)
    (ec : Concurrency.CoreId) (args : Architecture.SyscallArgDecode.VSpaceMapArgs)
    {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hReady : asidTranslationReady st args.asid args.vaddr = true)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) : tableEntriesAgree st' :=
  (vspaceMapFromFrameCap_tableFactsKept tid ec args hObjInv hReady h hRefs hA).2

/-- **The live `.vspaceUnmap` arm keeps every table recorded and the
agreement**: its objects are the unmap's. -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_tableFactsKept
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    {st st' : SystemState} (hObjInv : st.objects.invExt)
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : tableFactsKept st st' := by
  obtain ⟨stU, hU, hO⟩ := vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_objects ec asid vaddr
    st st' h
  exact (vspaceUnmapPage_tableFactsKept hObjInv hU).1.trans (tableFactsKept_of_objects hO)

/-- **The live `.vspaceUnmap` arm keeps the table entries agreeing with the
table links and the translations.** -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_tableEntriesAgree
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : tableEntriesAgree st' :=
  (vspaceUnmapPageWithShootdownAndIcacheBroadcast_tableFactsKept ec asid vaddr hObjInv h
    hRefs hA).2

/-- **The live `.vspaceMap` arm, map or remap, keeps the table entries agreeing
with the table links**: a remap is the unmap of the address the frame
capability records, then a fresh map. -/
theorem vspaceMapOrRemapFromFrameCap_preserves_tableEntriesAgree {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {args : Architecture.SyscallArgDecode.VSpaceMapArgs}
    {st st' : SystemState} (hW : teardownWellFormed st) (hRefs : tableRefsRecorded st)
    (hA : tableEntriesAgree st)
    (h : vspaceMapOrRemapFromFrameCap tid ec args st = .ok ((), st')) : tableEntriesAgree st' := by
  have hReady := vspaceMapOrRemapFromFrameCap_ok_ready h
  rcases vspaceMapOrRemapFromFrameCap_cases h with hM | ⟨st0, hU, hM⟩
  · exact (vspaceMapFromFrameCap_tableFactsKept tid ec args hW.1 hReady hM hRefs hA).2
  · have hW0 := vspaceUnmap_preserves_teardownWellFormed hW hU
    exact ((vspaceUnmapPageWithShootdownAndIcacheBroadcast_tableFactsKept ec _ _ hW.1 hU).trans
      (vspaceMapFromFrameCap_tableFactsKept tid ec args hW0.1
        ((vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_ready hW.1 hRefs hU _).trans hReady)
        hM) hRefs hA).2

/-- **One page's unmap, as the teardown runs it, keeps every table recorded and
the agreement.** -/
theorem unmapPageState_tableFactsKept (ec : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (st : SystemState) (hW : teardownWellFormed st) :
    tableFactsKept st (unmapPageState ec asid vaddr st) := by
  cases hR : Architecture.resolveAsidRoot st asid with
  | none => unfold unmapPageState; rw [hR]; exact tableFactsKept.refl st
  | some p =>
  obtain ⟨rid, r⟩ := p
  cases hT : (vaddr.pageOffset != 0 || Architecture.leafDescriptorAt st rid vaddr == 0) with
  | true => unfold unmapPageState; rw [hR]; simp only [hT, ↓reduceIte]; exact tableFactsKept.refl st
  | false =>
  obtain ⟨hO, -⟩ := unmapPageState_tables (ec := ec) hR hT
  obtain ⟨-, hObj, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st asid rid r hR
  have hAlignedPage : vaddr.toNat % SeLe4n.pageBytes = 0 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hT
    exact hT.1
  have hO0 := Architecture.recordPhysicalWrites_objects st
    (Architecture.descriptorStore? st rid vaddr 0).toList
  have hS := storeObject_eq_storeObjectState rid (.vspaceRoot (r.unmapPage vaddr))
    (Architecture.recordPhysicalWrites st (Architecture.descriptorStore? st rid vaddr 0).toList)
  obtain ⟨k, -⟩ := tableFactsKept_unmapThenLeaf (by rw [hO0]; exact hW.1)
    (by rw [hO0]; exact hObj) hAlignedPage
    (storeThenWriteEntry_of_store (rootId := rid) (level := 4)
      (index := Architecture.leafEntryIndex vaddr) (d := 0) (e := 0) hS)
  exact ((tableFactsKept_of_objects hO0).trans k).trans (tableFactsKept_of_objects hO)

/-- **The live pages' unmap keeps every table recorded and the agreement.** -/
theorem unmapLivePagesState_tableFactsKept (ec : Concurrency.CoreId) :
    ∀ (ps : List MappedPage) (st : SystemState), teardownWellFormed st →
      tableFactsKept st (unmapLivePagesState ec ps st)
  | [], st, _ => tableFactsKept.refl st
  | p :: rest, st, hW => by
    unfold unmapLivePagesState
    split
    · next hL =>
      obtain ⟨rid, r, hR, hU⟩ := mappedPageLive_unmapPage hL
      have hW1 := (unmapPageState_wellFormed (ec := ec) hW hR hU).1
      exact (unmapPageState_tableFactsKept ec p.asid p.vaddr st hW).trans
        (unmapLivePagesState_tableFactsKept ec rest _ hW1)
    · exact unmapLivePagesState_tableFactsKept ec rest st hW

-- ============================================================================
-- The retype
-- ============================================================================

/-- **A store at an id no object held and no entry names, of a root with every
top entry invalid and no translation, of a table installed nowhere with every
entry invalid, or of anything else, keeps the agreement**: every walk reads what
it read, and one from the new root finds nothing. -/
theorem tableEntriesAgree_storeFresh {st st' : SystemState} {oid : SeLe4n.ObjId}
    {obj : KernelObject} (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hA : tableEntriesAgree st) (hNone : st.objects[oid]? = none)
    (hNull : oid.word ≠ 0)
    (hRoot : ∀ r, obj = .vspaceRoot r → (∀ j, r.topEntries.entryIs j 0 0) ∧
      ∀ v : SeLe4n.VAddr, r.mappings[v]? = none)
    (hTab : ∀ t, obj = .pageTable t → t.installedIn = none ∧ ∀ j, t.entries.entryIs j 0 0)
    (hStore : storeObject oid obj st = .ok ((), st')) : tableEntriesAgree st' := by
  have hEq := storeObject_objects_eq _ _ _ _ hObjInv hStore
  have hNe : ∀ k, k ≠ oid → st'.objects[k]? = st.objects[k]? := fun k hk =>
    storeObject_objects_ne _ _ _ _ _ hk hObjInv hStore
  have hFind : ∀ r l i, walkTable st r l i ≠ 0 → (⟨walkTable st r l i⟩ : SeLe4n.ObjId) ≠ oid :=
    fun r l i h0 e => by obtain ⟨p, hp⟩ := hRefs.isTable h0; rw [e, hNone] at hp; cases hp
  have hWalk := walkTable_of_freshObject hRefs hNone hEq hNe (fun r hr => (hRoot r hr).1)
  have hTop0 : ∀ j, entryWords st' oid 1 j = (0, 0) := fun j => by
    rw [entryWords_one]
    cases hG : st'.getVSpaceRoot? oid with
    | none => rfl
    | some r =>
      have hr := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hG
      rw [hEq] at hr
      obtain ⟨hd, he⟩ := (TableEntries.entryIs_iff _ _ _ _).1 ((hRoot r (Option.some.inj hr)).1 j)
      show topWords r j = _
      unfold topWords
      split
      · rw [hd, he]
      · rfl
  have hWords : ∀ r l i, 1 ≤ l → entryWords st' r l i = entryWords st r l i := by
    intro r l i h1
    by_cases hl : l = 1
    · subst hl
      by_cases hk : r = oid
      · rw [hk, hTop0, entryWords_of_no_root (by unfold SystemState.getVSpaceRoot?; rw [hNone])
          1 i (by omega)]
      · rw [entryWords_one, entryWords_one]; unfold SystemState.getVSpaceRoot?; rw [hNe r hk]
    · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
      rw [entryWords_succ _ _ (by omega), entryWords_succ _ _ (by omega), hWalk]
      by_cases h0 : walkTable st r m (i >>> 9) = 0
      · rw [h0, tableWords_zero, tableWords_zero]
      · unfold tableWords SystemState.getPageTable?; rw [hNe _ (hFind _ _ _ h0)]
  obtain ⟨⟨hL, hC, hZ⟩, hF⟩ := hA
  refine ⟨⟨fun r l i h1 h3 => ?_, fun id t ht hI j => ?_, fun t ht => ?_⟩, fun rootId r hr => ?_⟩
  · rw [hWords r l i h1, hL r l i h1 h3, ← walkTable_eq_words h1 h3]
    refine (linkDescriptor_congr fun h0 => ?_).symm
    unfold SystemState.getPageTable?; rw [hNe _ (hFind _ _ _ h0)]
  · by_cases hk : id = oid
    · subst hk
      rw [hEq] at ht
      exact (hTab t (Option.some.inj ht)).2 j
    · rw [hNe id hk] at ht
      exact hC id t ht hI j
  · rw [hNe _ fun e => hNull (congrArg SeLe4n.ObjId.word e).symm] at ht
    exact hZ t ht
  · by_cases hk : rootId = oid
    · subst hk
      rw [hEq] at hr
      obtain ⟨-, hM⟩ := hRoot r (Option.some.inj hr)
      intro _
      refine ⟨fun v e hv => (by rw [hM v] at hv; cases hv), fun v _ => ?_⟩
      rw [hWords _ _ _ (by omega), mappingWords_of_unmapped (hM v), entryWords_of_no_root
        (by unfold SystemState.getVSpaceRoot?; rw [hNone]) 4 _ (by omega)]
    · rw [hNe rootId hk] at hr
      intro hB
      obtain ⟨hAl, hW⟩ := hF rootId r hr hB
      exact ⟨hAl, fun v hv => (hWords _ _ _ (by omega)).trans (hW v hv)⟩

/-- **A store over no root and no page table, of neither, keeps the
agreement.** -/
theorem tableEntriesAgree_storeOther {st st' : SystemState} {oid : SeLe4n.ObjId}
    {obj : KernelObject} (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hA : tableEntriesAgree st) (hOld : ∀ pt, st.objects[oid]? ≠ some (.pageTable pt))
    (hNewT : ∀ pt, obj ≠ .pageTable pt) (hNewR : ∀ r, obj ≠ .vspaceRoot r)
    (hStore : storeObject oid obj st = .ok ((), st')) : tableEntriesAgree st' :=
  tableEntriesAgree_of_tableLinksKept
    (tableLinksKept_store hObjInv hOld hNewT (fun r e => absurd e (hNewR r)) hStore) hRefs hA

/-- **The carve keeps the table entries agreeing with the table links**: its
untyped's watermark, its child at an id no object held (a root with a fresh top
level, or a clear table), the free index and the capability insert
in CNodes, the scrub of memory alone, and the derivation edge's link words. -/
theorem untypedRetypeObject_preserves_tableEntriesAgree {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {req : CarveRequest} {st st' : SystemState}
    (hInv : st.objects.invExt) (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (hIdFresh : carveIdFresh st src childId)
    (h : untypedRetypeObject src childId dst req st = .ok ((), st')) : tableEntriesAgree st' := by
  obtain ⟨utCap, untypedId, ut, st1, st2, _, _, _, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hIdFresh h
  have hFresh := untypedStage_childId_fresh src untypedId childId _ _ st st1 hRt
  obtain ⟨ut₀, ut', cap, stUt, _, stCh, cn, hUt, _, _, _, _, _, _, _, _, _, hStUt, hStCh, hOCh,
    hStIdx⟩ := untypedStage_ok_stores st st1 src untypedId childId _ _ hInv hRt
  have hNe : childId ≠ untypedId := by
    intro h; rw [h, hUt] at hFresh; simp at hFresh
  have hChildNone : stUt.objects[childId]? = none := by
    rw [storeObject_objects_ne _ _ _ _ _ hNe hInv hStUt]
    cases h : st.objects[childId]? with
    | none => rfl
    | some _ => rw [h] at hFresh; simp at hFresh
  have hInvUt := storeObject_preserves_objects_invExt _ _ _ _ hInv hStUt
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hInvUt hStCh
  have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInvCh hStIdx
  have r1 := tableRefsRecorded_store hRefs hInv hUt (fun _ e => by cases e)
    (fun _ e => by cases e) (fun _ e => by cases e) hStUt
  have a1 := tableEntriesAgree_storeOther hInv hRefs hA (fun pt e => by rw [hUt] at e; cases e)
    (fun _ e => by cases e) (fun _ e => by cases e) hStUt
  have r2 := tableRefsRecorded_storeFresh r1 hInvUt hChildNone
    (CarveRequest.object_rootTopClear _ _ _ _ _) hStCh
  have a2 := tableEntriesAgree_storeFresh hInvUt r1 a1 hChildNone hIdFresh.2.2.2
    (fun r hr => ⟨CarveRequest.object_rootTopClear _ _ _ _ _ r hr, by
      cases req <;> simp only [CarveRequest.object, KernelObject.vspaceRoot.injEq,
        reduceCtorEq] at hr
      subst hr
      exact fun v => VSpaceRoot.mappings_vacant_of_ghost rfl v⟩)
    (fun t ht => CarveRequest.object_pageTable_clear ht) hStCh
  have r3 := tableRefsRecorded_store r2 hInvCh hOCh (fun _ e => by cases e)
    (fun _ e => by cases e) (fun _ e => by cases e) hStIdx
  have a3 := tableEntriesAgree_storeOther hInvCh r2 a2 (fun pt e => by rw [hOCh] at e; cases e)
    (fun _ e => by cases e) (fun _ e => by cases e) hStIdx
  have hZ := CarveRequest.scrub_objects st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap)) req
  have hInvZ : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).objects.invExt := by
    rw [hZ]; exact hInv1
  have rZ := tableRefsRecorded_of_objects hZ r3
  have aZ := tableEntriesAgree_of_tableLinksKept (tableLinksKept_of_objects hZ) r3 a3
  obtain ⟨cnI, hCn, _, _, hS⟩ := cspaceInsertSlot_ok_decompose _ _ dst _ hIns
  have hCnO := (SystemState.getCNode?_eq_some_iff _ _ cnI).mp hCn
  have r4 := tableRefsRecorded_store rZ hInvZ hCnO (fun _ e => by cases e)
    (fun _ e => by cases e) (fun _ e => by cases e) hS
  have a4 := tableEntriesAgree_storeOther hInvZ rZ aZ (fun pt e => by rw [hCnO] at e; cases e)
    (fun _ e => by cases e) (fun _ e => by cases e) hS
  have hInv2 := storeObject_preserves_objects_invExt _ _ _ _ hInvZ hS
  exact tableEntriesAgree_of_tableLinksKept
    (tableLinksKept_of_agree (SystemState.cdtAddChild_agreeObjects hInv2 src dst .retype).1) r4 a4

/-- **The live `.untypedRetype` arm keeps the table entries agreeing with the
table links.** -/
theorem untypedRetypeFromCap_preserves_tableEntriesAgree {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {srcAddr : SeLe4n.CPtr} {root? : Option SeLe4n.CPtr}
    {args? : Except KernelError SeLe4n.Kernel.Architecture.SyscallArgDecode.UntypedRetypeArgs}
    {st st' : SystemState} (hReady : st.retypeReady) (hInv : st.objects.invExt)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : untypedRetypeFromCap tid ec srcAddr root? args? st = .ok ((), st')) :
    tableEntriesAgree st' :=
  ((untypedRetypeFromCap_chain hReady h).preserves
    (P := fun s => s.objects.invExt ∧ tableRefsRecorded s ∧ tableEntriesAgree s)
    (fun hP hF hS => ⟨untypedRetypeObject_preserves_objects_invExt hP.1 hF hS,
      untypedRetypeObject_preserves_tableRefsRecorded hP.1 hF hP.2.1 hS,
      untypedRetypeObject_preserves_tableEntriesAgree hP.1 hP.2.1 hP.2.2 hF hS⟩)
    (fun _ hP => hP) ⟨hInv, hRefs, hA⟩).2.2

-- ============================================================================
-- The delete
-- ============================================================================

/-- **The slot delete keeps every table link**: it writes a CNode or a thread
where one stands, then derivation links. -/
theorem cspaceDeleteSlot_tableLinksKept {addr : CSpaceAddr} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (h : cspaceDeleteSlot addr st = .ok ((), st')) :
    tableLinksKept st st' := by
  obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  obtain ⟨o, hO, hH, hS⟩ := cspaceDeleteSlotCore_ok hC
  have hNR : ∀ r, o.removeSlotCap addr.slot ≠ .vspaceRoot r := by
    intro r h; cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap]
  have hNP : ∀ pt, o.removeSlotCap addr.slot ≠ .pageTable pt := by
    intro pt h; cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap]
  have k1 := tableLinksKept_store hObjInv
    (fun pt e => by rw [hO] at e; cases e; simp [KernelObject.holdsSlots] at hH)
    hNP (fun r hr => absurd hr (hNR r)) hS
  have hInvC := storeObject_preserves_objects_invExt st _ _ _ hObjInv hS
  exact k1.trans (tableLinksKept_of_agree ((spliceDeletedCdtNode_reach stC addr).agree hInvC))

/-- **The finalisation keeps the table entries agreeing with the table links**:
its detach (`detachPageTablesState_orphaned_preserves_tableEntriesAgree`), then
its unmap pass, which keeps every table recorded and the agreement. -/
theorem finaliseDestroyedCapabilities_preserves_tableEntriesAgree (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) {st st' : SystemState}
    (hW : teardownWellFormed st) (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    tableEntriesAgree st' := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  unfold finaliseDestroyedCapabilitiesState
  obtain ⟨hW1, -, -⟩ := detachPageTablesState_wellFormed (pageTablesOrphaned named st) st hW
  obtain ⟨hA1, hR1⟩ := detachPageTablesState_orphaned_preserves_tableEntriesAgree named hW hRefs hA
  exact (unmapLivePagesState_tableFactsKept ec _ _ hW1 hR1 hA1).2

/-- **The retire keeps the table entries' agreement when no walk finds what it
retires**: an interrupt node's retire writes no object; the release and the
finalisation write no root and no page table; the object retire leaves every
root and table it does not erase as it was, and erases a page table only at its
target; no walk starts from a root it erases. -/
theorem retireFinalisedObject_preserves_tableEntriesAgree (ec : Concurrency.CoreId)
    (target recorder : UInt64) (st : SystemState) (hInv : st.objects.invExt)
    (hX : retireTargetsIrqNode target = false → target ≠ 0 →
      ∀ r l i, walkTable st r l i ≠ 0 → walkTable st r l i ≠ target)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st) :
    tableEntriesAgree (retireFinalisedObject ec target recorder st) := by
  rcases retireFinalisedObject_cases ec target recorder st with ⟨-, hR⟩ | ⟨hIrq, hR⟩ <;> rw [hR]
  · exact tableEntriesAgree_of_tableLinksKept (tableLinksKept_of_objects (retireIrqNode_objects _ _))
      hRefs hA
  have hFr := finaliseReleased_frame target st hInv
  generalize finaliseFinalObject target (releaseFinalRegistration target st) = sf at hFr ⊢
  have hKf := tableLinksKept_of_finaliseWriteAny hFr.write
  have hRoot : ∀ (id : SeLe4n.ObjId) (r : VSpaceRoot),
      (retireFinalObject ec target recorder sf).objects[id]? = some (.vspaceRoot r) →
      st.objects[id]? = some (.vspaceRoot r) := fun id r h =>
    (hFr.write.roots_iff id r).1 (retireFinalObject_back ec target recorder sf hFr.invExt h
      (fun _ e => by cases e))
  refine tableEntriesAgree_of_frame hA hRefs
    ⟨fun id r hr => ⟨r, hRoot id r hr, rfl, rfl⟩, fun r l i _ h0 t ht => ⟨t, ?_, rfl, rfl⟩⟩
    (fun id r hr => ⟨r, hRoot id r hr, rfl, rfl, rfl⟩)
    (fun id t ht => ⟨t, (hKf.2 id t).1 (retireFinalObject_back ec target recorder sf hFr.invExt ht
      (fun _ e => by cases e)), rfl, fun h => h⟩)
  have hpf := (hKf.2 _ t).2 ht
  by_cases hz : target = 0
  · subst hz; rw [retireFinalObject_zero]; exact hpf
  rcases (retireFinalObject_frame ec target recorder sf hFr.invExt).2.2.2.2 ⟨walkTable st r l i⟩ with
    e | ⟨hx, -, -⟩ | ⟨U, U', -, hU, -, -⟩ | ⟨_, p, -, -, -, -, hp, -, -⟩
  · rw [e]; exact hpf
  · exact absurd (SeLe4n.ObjId.mk.inj hx) (hX hIrq hz r l i h0)
  · rw [hpf] at hU; cases hU
  · rw [hpf] at hp; cases hp

/-- **`.cspaceDelete` keeps the table entries agreeing with the table links**:
the slot delete writes a CNode or a thread, the finalisation detaches the
tables the destroyed capability named and unmaps the pages, and the retire
erases a page table only where no walk finds it
(`finaliseDestroyedCapabilities_retireUnnamed`). -/
theorem cspaceDeleteSlotFinalising_preserves_tableEntriesAgree (ec : Concurrency.CoreId)
    (addr : CSpaceAddr) {st st' : SystemState} (hW : teardownWellFormed st)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) : tableEntriesAgree st' := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  have hR1 := (cspaceDeleteSlot_tables hW.1 hD).1 hRefs
  have hW1 := cspaceDeleteSlot_preserves_teardownWellFormed hW hD
  have hA1 := tableEntriesAgree_of_tableLinksKept (cspaceDeleteSlot_tableLinksKept hW.1 hD) hRefs hA
  have hA2 := finaliseDestroyedCapabilities_preserves_tableEntriesAgree ec _ _ hW1 hR1 hA1 hF
  obtain ⟨hI2, -, -⟩ := finaliseDestroyedCapabilities_ok_frame ec _ _ st1 st2 hW1.1 hF
  exact retireFinalisedObject_preserves_tableEntriesAgree ec _ _ st2 hI2
    (finaliseDestroyedCapabilities_retireUnnamed ec addr hW hRefs hD hF)
    (finaliseDestroyedCapabilities_preserves_tableRefsRecorded ec _ _ hW1 hR1 hF) hA2

/-- **An exchange of two slots keeps every table link**: it writes CNodes and
threads where they stand, then derivation links. -/
theorem exchangeSlots_tableLinksKept {st : SystemState} (hInv : st.objects.invExt)
    (a b : SlotRef) : tableLinksKept st (st.exchangeSlots a b) := by
  refine SystemState.exchangeSlots_closed (tableLinksKept st) ?_ (fun _ _ h => h)
    (fun s s' hI hQ hR => hQ.trans (tableLinksKept_of_agree (hR.agree hI))) hInv a b
    (tableLinksKept_of_objects rfl)
  intro s s' r o cap hI hQ hO hH _ hS
  exact hQ.trans (tableLinksKept_store hI
    (fun pt e => by rw [hO] at e; cases e; simp [KernelObject.holdsSlots] at hH)
    (fun x hx => by cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.insertSlotCap])
    (fun x hx => by cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.insertSlotCap])
    hS)

/-- What the delete loops carry: the teardown's well-formedness, every
table recorded, and the agreement. -/
private def tableEntriesCarried (s : SystemState) : Prop :=
  teardownWellFormed s ∧ tableRefsRecorded s ∧ tableEntriesAgree s

private theorem tableEntriesCarried_delete (ec : Concurrency.CoreId) (c : CSpaceAddr)
    (s s' : SystemState) (hQ : tableEntriesCarried s)
    (hD : cspaceDeleteSlotFinalising ec c s = .ok ((), s')) : tableEntriesCarried s' :=
  ⟨cspaceDeleteSlotFinalising_preserves_teardownWellFormed ec hQ.1 hD,
    cspaceDeleteSlotFinalising_preserves_tableRefsRecorded ec c hQ.1 hQ.2.1 hD,
    cspaceDeleteSlotFinalising_preserves_tableEntriesAgree ec c hQ.1 hQ.2.1 hQ.2.2 hD⟩

private theorem tableEntriesCarried_finalise (target : UInt64) (s : SystemState)
    (hQ : tableEntriesCarried s) : tableEntriesCarried (finaliseFinalObject target s) :=
  ⟨(finaliseFinalObject_preserves_teardownWellFormed target s hQ.1).1,
    finaliseFinalObject_preserves_tableRefsRecorded target s hQ.1.1 hQ.2.1,
    tableEntriesAgree_of_tableLinksKept
      (tableLinksKept_of_finaliseWriteAny (finaliseFinalObject_frame target s hQ.1.1).write)
      hQ.2.1 hQ.2.2⟩

private theorem tableEntriesCarried_exchange (a b : SlotRef) (s : SystemState)
    (hQ : tableEntriesCarried s) (_ : s.slotNamesHolder a) (_ : s.slotNamesHolder b) :
    tableEntriesCarried (s.exchangeSlots a b) :=
  ⟨(exchangeSlots_teardown hQ.1 a b).1, exchangeSlots_preserves_tableRefsRecorded hQ.1.1 a b hQ.2.1,
    tableEntriesAgree_of_tableLinksKept (exchangeSlots_tableLinksKept hQ.1.1 a b) hQ.2.1 hQ.2.2⟩

/-- **The zombie delete keeps the table entries agreeing with the table
links**: each of its steps is a finalising delete, an object's
finalisation or an exchange of two slots. -/
theorem cspaceDeleteSlotZombie_preserves_tableEntriesAgree (ec : Concurrency.CoreId)
    (addr : CSpaceAddr) {st st' : SystemState} (hW : teardownWellFormed st)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) : tableEntriesAgree st' :=
  (cspaceDeleteSlotZombie_closed tableEntriesCarried (tableEntriesCarried_delete ec)
    tableEntriesCarried_finalise tableEntriesCarried_exchange ⟨hW, hRefs, hA⟩ h).2.2

/-- **The finalising revocation keeps the table entries agreeing with the table
links**: each of its steps is a finalising delete, an object's
finalisation or an exchange of two slots. -/
theorem cspaceRevokeCdtFinalising_preserves_tableEntriesAgree (ec : Concurrency.CoreId)
    (addr : CSpaceAddr) {st st' : SystemState} (hW : teardownWellFormed st)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) : tableEntriesAgree st' :=
  (cspaceRevokeCdtFinalising_closed tableEntriesCarried (tableEntriesCarried_delete ec)
    tableEntriesCarried_finalise tableEntriesCarried_exchange ⟨hW, hRefs, hA⟩ h).2.2

end SeLe4n.Kernel
