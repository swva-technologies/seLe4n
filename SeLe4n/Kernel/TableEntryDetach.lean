-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Architecture.TableEntryAgreement
import SeLe4n.Kernel.TableRecordLifecycle

/-!
# The table detach keeps the table entries agreeing

WS-SX SX53.3 part 3.3: the finalisation's table detach
(`detachPageTablesState`) takes each orphaned table out of its address space as
seL4's `unmapPageTable` does: the translations beneath the orphan leave the
root, then the entry naming the orphan in its parent is stored invalid.  Every
entry at or beneath that position then reads invalid, since the walk to it stops
there, and every other entry is as it was
(`detachStep_preserves_tableEntriesAgree`).  An orphan an earlier one took out
with its subtree is found by no walk by then, and clearing its entry again
changes nothing the walks read.

The orphan itself is left as it was, its entries and its record stale, as
seL4's `finaliseCap` clears nothing in a table it detaches
(`finaliseDestroyedCapabilities_keepsRecords`).  A stale orphan is never
installed again: the table install reads only a table installed nowhere
(`pageTableMap_refuses_recorded`, `pageTableMap_installs_clear`), so an orphan
is retired, or stays stale until an untyped reset or a retype builds a new
table there, every entry invalid (`CarveRequest.object_pageTable_clear`).

Not a whole-kernel invariant: this module covers the detach
(`detachPageTablesState_preserves_tableEntriesAgree`); the table install and
unmap are in `SeLe4n.Kernel.Architecture.TableEntryAgreement`, and the other
writers in `SeLe4n.Kernel.TableEntryLifecycle`.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open Architecture

/-- **The position a table record names is one a walk can read**: a level above
the leaves, a top-level one naming one of the top level's 512 entries. -/
def installPositionValid (inst : PageTableInstall) : Prop :=
  1 ≤ inst.level ∧ inst.level ≤ 3 ∧ (inst.level = 1 → inst.index < 512)

/-- **One orphan's detach keeps the agreement**: the root loses the
translations beneath the orphan's position, and the entry written there is
invalid, so every entry at or beneath the position reads invalid and translates
nothing, and every other entry is as it was. -/
theorem detachStep_preserves_tableEntriesAgree {c : SystemState}
    {o : SeLe4n.ObjId × PageTableInstall} (hW : teardownWellFormed c)
    (hRefs : tableRefsRecorded c) (hA : tableEntriesAgree c) (hPos : installPositionValid o.2) :
    tableEntriesAgree (detachPageTablesState [o] c) := by
  have hClr := detachPageTablesState_clearTablesInvalid [o] c hW.1 hA.1.2.1
  have hTabs := (detachPageTables_ok_frame [o] c _ hW.1 (detachPageTables_eq_ok_state [o] c)).2.1
  cases hG : c.getVSpaceRoot? o.2.root with
  | none =>
    have hEq : detachPageTablesState [o] c = c := by unfold detachPageTablesState; rw [hG]; rfl
    rw [hEq]; exact hA
  | some R =>
  have hR := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hG
  have hEq : detachPageTablesState [o] c = writeSlotEntryState o.2.root o.2.level o.2.index 0 0
      (storeObjectState o.2.root (.vspaceRoot (R.withoutSubtree o.2))
        (performDetachWrites c R o.2 o.1)) := by
    unfold detachPageTablesState; rw [hG]; rfl
  have hI0 : (performDetachWrites c R o.2 o.1).objects.invExt := by
    rw [performDetachWrites_objects]; exact hW.1
  have hS := storeObject_eq_storeObjectState o.2.root (.vspaceRoot (R.withoutSubtree o.2))
    (performDetachWrites c R o.2 o.1)
  have hE := writeSlotEntry_eq_state o.2.root o.2.level o.2.index 0 0
    (storeObjectState o.2.root (.vspaceRoot (R.withoutSubtree o.2))
      (performDetachWrites c R o.2 o.1))
  rw [← hEq] at hE
  generalize detachPageTablesState [o] c = c2 at hE hClr hTabs ⊢
  clear hEq
  generalize storeObjectState o.2.root (.vspaceRoot (R.withoutSubtree o.2))
    (performDetachWrites c R o.2 o.1) = c1 at hS hE
  have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hI0 hS
  have hS1 := storeObject_objects_eq _ _ _ _ hI0 hS
  have hO1 : ∀ k, k ≠ o.2.root → c1.objects[k]? = c.objects[k]? := fun k hk => by
    rw [storeObject_objects_ne _ _ _ _ _ hk hI0 hS, performDetachWrites_objects]
  have hWords := entryWords_storeRoot hW.1 hR (withoutSubtree_tableBased R o.2)
    (withoutSubtree_topEntries R o.2) (performDetachWrites_objects c R o.2 o.1) hS
  have hWalk : ∀ r l i, walkTable c1 r l i = walkTable c r l i :=
    fun r l i => walkTable_of_words (hWords r l i)
  obtain ⟨h1, h3, hTop⟩ := hPos
  obtain ⟨hKeep, hSelf, hOut⟩ := writeSlotEntry_words hI1 h1 hTop
    (fun h0 r l i hq => by
      rw [hWalk] at h0; rw [hWalk, hWalk] at hq; exact hRefs.unique h0 hq) hE
  have hKept : ∀ r l i, 1 ≤ l → ¬ (r = o.2.root ∧ atOrBeneath o.2.level o.2.index l i) →
      entryWords c2 r l i = entryWords c r l i :=
    fun r l i hl hN => (hKeep r l i hl hN).trans (hWords r l i hl)
  have hZero : entryWords c2 o.2.root o.2.level o.2.index = (0, 0) := by
    by_cases hr : entryReached c1 o.2.root o.2.level o.2.index
    · exact hSelf hr
    · exact hOut hr
  have hGone : ∀ l i, atOrBeneath o.2.level o.2.index l i →
      entryWords c2 o.2.root l i = (0, 0) := by
    intro l i hAB
    by_cases hlt : o.2.level < l
    · exact entryWords_beneath_zero h1
        (fun j => by
          rw [walkTable_eq_words h1 h3, hZero]
          simp only [SeLe4n.ObjId.zero_toUInt32]
          rw [tableWords_zero]) hlt hAB
    · have hl : l = o.2.level := by have := hAB.1; omega
      subst hl
      have hi : i = o.2.index := by simpa [atOrBeneath] using hAB
      rw [hi]; exact hZero
  have hAt := writeSlotEntry_objects_at hI1 hE
  refine ⟨⟨fun r l i hl1 hl3 => ?_, hClr, fun t' ht' => ?_⟩, fun rid r' hr' => ?_⟩
  · by_cases hP : r = o.2.root ∧ atOrBeneath o.2.level o.2.index l i
    · obtain ⟨rfl, hAB⟩ := hP
      rw [hGone l i hAB]; simp
    · rw [hKept r l i hl1 hP, hA.1.1 r l i hl1 hl3, ← walkTable_eq_words hl1 hl3]
      refine (linkDescriptor_congr fun h0 => ?_).symm
      obtain ⟨p, hp⟩ := hRefs.isTable h0
      rcases hTabs ⟨walkTable c r l i⟩ with hq | ⟨⟨x, hx⟩, -⟩ | ⟨t, t', ht, ht', hq⟩
      · unfold SystemState.getPageTable?; rw [hq]
      · rw [hp] at hx; cases hx
      · rw [(SystemState.getPageTable?_eq_some_iff _ _ _).2 ht,
          (SystemState.getPageTable?_eq_some_iff _ _ _).2 ht', ← hq]
        rfl
  · obtain ⟨t, ht, -⟩ := hTabs.pageTable_back ht'
    exact hA.1.2.2 t ht
  · by_cases hr : rid = o.2.root
    · subst hr
      have hL := hA.2 _ R hR
      have hOwn : ∀ r' : VSpaceRoot, r'.tableBased = R.tableBased →
          r'.mappings = (R.withoutSubtree o.2).mappings →
          r'.mappingEpochs = (R.withoutSubtree o.2).mappingEpochs →
          r'.leavesAgree c2 o.2.root := fun r' hB hM hEp =>
        leavesAgree_withoutSubtree hL h3 hB hM hEp
          (fun i hN => hKept _ 4 i (by omega) fun h => hN h.2) (hGone 4)
      rcases hAt o.2.root with hq | ⟨-, -, Q, hQ, hQ'⟩ | ⟨-, -, -, p, hp, -⟩
      · rw [hq, hS1] at hr'; cases hr'; exact hOwn _ rfl rfl rfl
      · rw [hS1] at hQ; cases hQ
        rw [hQ'] at hr'; cases hr'
        exact hOwn _ (by unfold VSpaceRoot.withTopEntry; rfl) (mappings_withTopEntry _ _ _ _)
          (mappingEpochs_withTopEntry _ _ _ _)
      · rw [hS1] at hp; cases hp
    · have hr0 : c.objects[rid]? = some (.vspaceRoot r') := by
        rcases hAt rid with hq | ⟨-, hk, -⟩ | ⟨-, -, -, p, -, hp'⟩
        · rw [← hO1 rid hr, ← hq]; exact hr'
        · exact absurd hk hr
        · rw [hp'] at hr'; cases hr'
      intro hB
      obtain ⟨hAl, hL⟩ := hA.2 rid r' hr0 hB
      exact ⟨hAl, fun v hv => (hKept rid 4 _ (by omega) fun h => hr h.1).trans (hL v hv)⟩

/-- The detach of a list is the detach of its first orphan, then of the
rest. -/
theorem detachPageTablesState_cons (o : SeLe4n.ObjId × PageTableInstall)
    (rest : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState) :
    detachPageTablesState (o :: rest) st =
      detachPageTablesState rest (detachPageTablesState [o] st) := by
  rw [detachPageTablesState, detachPageTablesState]
  cases st.getVSpaceRoot? o.2.root <;> rfl

/-- **The detach keeps every table recorded**: it only lets entries fall and
rewrites a table's entries alone. -/
theorem detachPageTablesState_preserves_tableRefsRecorded
    (os : List (SeLe4n.ObjId × PageTableInstall)) {st : SystemState} (hW : teardownWellFormed st)
    (hRefs : tableRefsRecorded st) : tableRefsRecorded (detachPageTablesState os st) :=
  tableRefsRecorded_of_teardown (detachPageTablesState_wellFormed os st hW).2.2.1
    (detachPageTables_ok_frame os st _ hW.1 (detachPageTables_eq_ok_state os st)).2.1 hRefs

/-- **The table detach keeps the table entries' agreement**, where each
orphan's record names a position a walk can read. -/
theorem detachPageTablesState_preserves_tableEntriesAgree :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState), teardownWellFormed st →
      tableRefsRecorded st → tableEntriesAgree st → (∀ o ∈ os, installPositionValid o.2) →
      tableEntriesAgree (detachPageTablesState os st)
  | [], _, _, _, hA, _ => hA
  | o :: rest, st, hW, hRefs, hA, hPos => by
    rw [detachPageTablesState_cons]
    exact detachPageTablesState_preserves_tableEntriesAgree rest _
      (detachPageTablesState_wellFormed [o] st hW).1
      (detachPageTablesState_preserves_tableRefsRecorded [o] hW hRefs)
      (detachStep_preserves_tableEntriesAgree hW hRefs hA (hPos o List.mem_cons_self))
      (fun o' ho' => hPos o' (List.mem_cons_of_mem _ ho'))

/-- **Every orphan the finalisation reads is found where its record says**:
`pageTablesOrphaned` keeps only tables the walk to their recorded position
finds. -/
theorem pageTablesOrphaned_live {named : List SeLe4n.ObjId} {s : SystemState}
    {o : SeLe4n.ObjId × PageTableInstall} (h : o ∈ pageTablesOrphaned named s) :
    walkTable s o.2.root o.2.level o.2.index ≠ 0 := by
  have hLive : ∀ (id : SeLe4n.ObjId) (inst : PageTableInstall) (p : PageTableObject),
      s.getPageTable? id = some p → p.installedIn = some inst → pageTableInstallLive s id = true →
      walkTable s inst.root inst.level inst.index ≠ 0 := by
    intro id inst p hp hi hl
    unfold pageTableInstallLive at hl
    rw [hp] at hl; dsimp only at hl; rw [hi] at hl; dsimp only at hl
    unfold tableHeldAt at hl
    simp only [Bool.and_eq_true, bne_iff_ne] at hl
    exact hl.1
  unfold pageTablesOrphaned at h
  suffices hS : ∀ (l : List SeLe4n.ObjId) (acc : List (SeLe4n.ObjId × PageTableInstall)),
      (∀ q ∈ acc, walkTable s q.2.root q.2.level q.2.index ≠ 0) →
      ∀ q ∈ l.foldl (fun acc id =>
        if acc.any (·.1 == id) then acc
        else
          match s.getPageTable? id with
          | some p =>
            match p.installedIn with
            | some inst => if pageTableInstallLive s id then (id, inst) :: acc else acc
            | none => acc
          | none => acc) acc,
        walkTable s q.2.root q.2.level q.2.index ≠ 0 from
    hS named [] (fun _ h => by cases h) o h
  intro l
  induction l with
  | nil => intro acc hA; exact hA
  | cons id rest ih =>
    intro acc hA
    simp only [List.foldl_cons]
    refine ih _ ?_
    split
    · exact hA
    · split
      · next p hp =>
        split
        · next inst hi =>
          split
          · next hl =>
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hLive _ _ p hp hi hl
            · exact hA q hq
          · exact hA
        · exact hA
      · exact hA

/-- **The finalisation's detach keeps the table entries' agreement**: every
orphan it reads is found by a walk, so its record names a position one can
read. -/
theorem detachPageTablesState_orphaned_preserves_tableEntriesAgree (named : List SeLe4n.ObjId)
    {st : SystemState} (hW : teardownWellFormed st) (hRefs : tableRefsRecorded st)
    (hA : tableEntriesAgree st) :
    tableEntriesAgree (detachPageTablesState (pageTablesOrphaned named st) st) ∧
      tableRefsRecorded (detachPageTablesState (pageTablesOrphaned named st) st) :=
  ⟨detachPageTablesState_preserves_tableEntriesAgree _ st hW hRefs hA fun _ ho =>
      have h0 := pageTablesOrphaned_live ho
      ⟨(walkTable_level h0).1, (walkTable_level h0).2,
        fun e => walkTable_one_index_lt (st := st) (by rw [← e]; exact h0)⟩,
    detachPageTablesState_preserves_tableRefsRecorded _ hW hRefs⟩

-- ============================================================================
-- A detached table stays stale; only a clear table is installed
-- ============================================================================

/-- **The table install reads only a table installed nowhere**: its guard
refuses a table whose record names a position. -/
theorem pageTableMap_ok_installedIn_none {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    ∃ t, st.getPageTable? tableId = some t ∧ t.installedIn = none := by
  obtain ⟨t, -, -, -, hT, -, hI, -⟩ := pageTableMap_ok tableId rootId vaddr st st' h
  exact ⟨t, hT, by simp only [PageTableObject.installedIn, hI]; rfl⟩

/-- **A table whose record names a position is never installed again**: the detach
leaves an orphan's record naming the position it was detached from, so the install
refuses the orphan until a reset or a retype builds a new table there. -/
theorem pageTableMap_refuses_recorded {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st : SystemState} {t : PageTableObject} (hT : st.getPageTable? tableId = some t)
    (hI : t.installedIn ≠ none) (st' : SystemState) :
    pageTableMap tableId rootId vaddr st ≠ .ok ((), st') := fun h => by
  obtain ⟨t', hT', hN⟩ := pageTableMap_ok_installedIn_none h
  rw [hT] at hT'
  cases hT'
  exact hI hN

/-- **The table install installs only a clear table**: one installed nowhere,
which, where every table installed nowhere has every entry invalid, has every
entry invalid. -/
theorem pageTableMap_installs_clear {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hClear : clearTablesInvalid st)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    ∃ t, st.getPageTable? tableId = some t ∧ t.installedIn = none ∧
      ∀ j, t.entries.entryIs j 0 0 := by
  obtain ⟨t, hT, hN⟩ := pageTableMap_ok_installedIn_none h
  exact ⟨t, hT, hN, hClear tableId t ((SystemState.getPageTable?_eq_some_iff _ _ _).1 hT) hN⟩

/-- **A write of roots and page-table entries keeps every table's record**. -/
theorem vspaceObjectOnlyWrite.installedIn_back {st st' : SystemState}
    (h : vspaceObjectOnlyWrite st st') {oid : SeLe4n.ObjId} {t' : PageTableObject}
    (ht : st'.objects[oid]? = some (.pageTable t')) :
    ∃ t, st.objects[oid]? = some (.pageTable t) ∧ t'.installedIn = t.installedIn := by
  obtain ⟨t, h1, hq⟩ := h.pageTable_back ht
  refine ⟨t, h1, ?_⟩
  rw [← hq]
  rfl

/-- **The finalisation clears no table's record**: as seL4's `finaliseCap`
clears nothing in a page table it detaches, every table after it carries the
record it carried before, so an orphan's record still names the position it
was detached from. -/
theorem finaliseDestroyedCapabilities_keepsRecords {ec : Concurrency.CoreId}
    {named : List SeLe4n.ObjId} {pages : List MappedPage} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st'))
    {oid : SeLe4n.ObjId} {t' : PageTableObject} (ht : st'.objects[oid]? = some (.pageTable t')) :
    ∃ t, st.objects[oid]? = some (.pageTable t) ∧ t'.installedIn = t.installedIn :=
  (finaliseDestroyedCapabilities_ok_frame ec named pages st st' hInv h).2.1.installedIn_back ht

/-- **A retype builds a table clear**: installed nowhere, with every entry
invalid. -/
theorem untypedNextPageTable_clear (ut : UntypedObject) (idx : Nat) :
    (untypedNextPageTable ut idx).installedIn = none ∧
      ∀ j, (untypedNextPageTable ut idx).entries.entryIs j 0 0 :=
  ⟨rfl, fun j => TableEntries.fresh_entryIs () j⟩

/-- **Every table a carve makes is clear.** -/
theorem CarveRequest.object_pageTable_clear {childId : SeLe4n.ObjId}
    {ut : UntypedObject} {idx : Nat} {req : CarveRequest} {t : PageTableObject}
    (h : req.object childId ut idx = .pageTable t) :
    t.installedIn = none ∧ ∀ j, t.entries.entryIs j 0 0 := by
  cases req <;> simp only [CarveRequest.object, KernelObject.pageTable.injEq] at h
  all_goals first
    | (subst h; exact untypedNextPageTable_clear ut idx)
    | (cases h)

end SeLe4n.Kernel
