-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Platform.Boot.BootTableCoverage
import SeLe4n.Platform.Boot.InitialThreads

/-!
# The checked boot establishes the table facts

WS-SX SX53.3 part 3.4: the boot's started stage (`bootFromPlatformCheckedStartedFor`)
ends in a state where every table a walk finds records the position it is found
at (`bootFromPlatformCheckedStartedFor_tableRefsRecorded`) and every table entry
agrees with the table or the translation it stands for
(`bootFromPlatformCheckedStartedFor_tableEntriesAgree`), the last with its
leaf clause (WS-SX SX53.3 part 3.5.3).

Up to the root-server stage no page table exists and every address space holds
no table (`tablesAbsent`): a configured root passes `bootSafeUserVSpaceRootCheck`
(no mapping, every top-level entry invalid), the kernel's root passes
`bootSafeVSpaceRootCheck` (no table page), and the idle threads, the starts and
the interrupt nodes store threads and CNodes.  The root-server stage keeps the
two facts (`SeLe4n.Platform.Boot.RootServerCoverage`,
`SeLe4n.Platform.Boot.BootTableCoverage`), and the linking writes derivation
links alone.

These are facts of the boot's result, the base case of the per-transition
preservation theorems; they are not a whole-kernel invariant.
-/

namespace SeLe4n.Platform.Boot

open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Kernel.Architecture

-- ============================================================================
-- No table before the root-server stage
-- ============================================================================

/-- **No page table, and every address space holds no table**: where it has a
table page, it has no translation and every top-level entry is invalid. -/
def tablesAbsent (st : SystemState) : Prop :=
  (∀ (id : SeLe4n.ObjId) (t : PageTableObject), st.objects[id]? ≠ some (.pageTable t)) ∧
  ∀ (id : SeLe4n.ObjId) (r : VSpaceRoot), st.objects[id]? = some (.vspaceRoot r) →
    r.tableBased = true → (∀ v : SeLe4n.VAddr, r.mappings[v]? = none) ∧
      ∀ j, r.topEntries.entryIs j 0 0

/-- **No walk finds a table where none exists.** -/
theorem tablesAbsent.walk {st : SystemState} (h : tablesAbsent st) (rootId : SeLe4n.ObjId)
    (l i : Nat) : walkTable st rootId l i = 0 := by
  cases hR : st.getVSpaceRoot? rootId with
  | none => exact walkTable_of_root_none hR l i
  | some r =>
    cases hB : r.tableBased with
    | false => exact walkTable_of_not_based hR hB l i
    | true =>
      have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
      exact walkTable_of_top_clear hRo (h.2 rootId r hRo hB).2 l i

/-- **A state with no table meets the table facts.** -/
theorem tableFacts_of_tablesAbsent {st : SystemState} (h : tablesAbsent st) :
    tableRefsRecorded st ∧ tableEntriesAgree st := by
  have hE : ∀ id l i, 1 ≤ l → entryWords st id l i = (0, 0) := fun id l i h1 => by
    by_cases hl : l = 1
    · subst hl
      rw [entryWords_one]
      cases hR : st.getVSpaceRoot? id with
      | none => rfl
      | some r =>
        have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
        dsimp only
        cases hB : r.tableBased with
        | false => exact topWords_of_not_based hB i
        | true =>
          have := (TableEntries.entryIs_iff _ _ _ _).1 ((h.2 id r hRo hB).2 i)
          unfold topWords
          split
          · exact Prod.ext this.1 this.2
          · rfl
    · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
      rw [entryWords_succ _ _ (by omega), h.walk, tableWords_zero]
  refine ⟨fun id l i h0 => absurd (h.walk id l i) h0,
    ⟨fun id l i h1 _ => ?_, fun id t ht => absurd ht (h.1 id t), fun t => h.1 _ t⟩,
    fun id r hr hB => ⟨fun v e hv => ?_, fun v _ => ?_⟩⟩
  · rw [hE id l i h1]; exact (linkDescriptor_zero st).symm
  · rw [(h.2 id r hr hB).1 v] at hv; cases hv
  · rw [hE id 4 _ (by decide), mappingWords_of_unmapped ((h.2 id r hr hB).1 v)]

/-- **A step that stores only objects other than page tables, and only roots
with no table page, keeps the state free of tables.** -/
theorem tablesAbsent_of_objects {st st' : SystemState} (h : tablesAbsent st)
    (hS : ∀ (k : SeLe4n.ObjId) (o : KernelObject), st'.objects[k]? = some o → st.objects[k]? = some o ∨
      ((∀ t, o ≠ .pageTable t) ∧ ∀ r : VSpaceRoot, o = .vspaceRoot r → r.tableBase = none)) :
    tablesAbsent st' := by
  refine ⟨fun id t ht => ?_, fun id r hr => ?_⟩
  · rcases hS id _ ht with hO | ⟨hN, -⟩
    · exact h.1 id t hO
    · exact hN t rfl
  · rcases hS id _ hr with hO | ⟨-, hN⟩
    · exact h.2 id r hO
    · have hB := hN r rfl
      exact fun h' => by simp [VSpaceRoot.tableBase, h'] at hB

/-- An object other than a thread's root or a table. -/
private theorem storesNoTable_of_tcb {o : KernelObject} (t : TCB) (h : o = .tcb t) :
    (∀ p, o ≠ .pageTable p) ∧ ∀ r : VSpaceRoot, o = .vspaceRoot r → r.tableBase = none := by
  subst h; exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩

/-- **The configured objects hold no table**: the object check refuses every
page table, and admits a root only with no mapping and every top-level
entry invalid (`bootSafeUserVSpaceRootCheck`). -/
theorem bootFromPlatform_tablesAbsent (config : PlatformConfig)
    (hCfg : config.initialObjects.all (fun entry => bootSafeObjectCheck entry.obj) = true) :
    tablesAbsent (bootFromPlatform config).state := by
  have hE : ∀ (k : SeLe4n.ObjId) (o : KernelObject), (bootFromPlatform config).state.objects[k]? = some o →
      ∃ e ∈ config.initialObjects, e.obj = o ∧ bootSafeObjectCheck o = true := fun k o hk => by
    obtain ⟨e, he, -, rfl⟩ := bootFromPlatform_objects_of_config config k o hk
    exact ⟨e, he, rfl, List.all_eq_true.mp hCfg e he⟩
  refine ⟨fun id t ht => ?_, fun id r hr => ?_⟩
  · obtain ⟨-, -, -, hc⟩ := hE id _ ht
    cases hc
  · obtain ⟨e, -, hO, hc⟩ := hE id _ hr
    obtain ⟨-, -, hTop⟩ :=
      (SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeUserVSpaceRootCheck_iff r).1 hc
    exact fun _ => ⟨fun v => e.hMappings r hO v, hTop⟩

/-- The kernel's root holds no table page, and the install stores
it alone. -/
theorem installBootVSpaceRoot_tablesAbsent (ist : IntermediateState) (id : SeLe4n.ObjId)
    (vsr : VSpaceRoot) (hB : vsr.tableBase = none)
    (h : tablesAbsent ist.state) : tablesAbsent (installBootVSpaceRoot ist id vsr).state := by
  refine tablesAbsent_of_objects h fun k o hk => ?_
  by_cases hEq : id = k
  · subst hEq
    rw [installBootVSpaceRoot_objects_lookup] at hk
    cases hk
    exact .inr ⟨fun _ e => (by cases e), fun r e => by cases e; exact hB⟩
  · rw [installBootVSpaceRoot_objects_ne _ _ _ _ hEq] at hk
    exact .inl hk

/-- The idle threads are threads, and their contexts contexts. -/
theorem foldl_storeIdleThread_tablesAbsent (L : List SeLe4n.Kernel.Concurrency.CoreId)
    (ist : IntermediateState) (h : tablesAbsent ist.state) :
    tablesAbsent (L.foldl storeIdleThread ist).state := by
  refine tablesAbsent_of_objects h fun k o hk => ?_
  rcases foldl_storeIdleThread_objects_cases L ist k o hk with hPre | ⟨c, -, hO⟩ | ⟨c, -, hO⟩
  · exact .inl hPre
  · exact .inr (storesNoTable_of_tcb _ hO)
  · subst hO; exact .inr ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩

/-- WS-SX SX60.1: a bind rewrites a thread and a context. -/
theorem bindInitialContext_tablesAbsent (ist : IntermediateState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId)
    (h : tablesAbsent ist.state) : tablesAbsent (bindInitialContext ist tid scId).state := by
  refine tablesAbsent_of_objects h fun k o hk => ?_
  rcases bindInitialContextOnCore_objects_cases ist.state tid scId ist.hAllTables.objects.1 k o hk with
    hPre | ⟨_, -, -, hO⟩ | ⟨_, -, -, hO⟩
  · exact .inl hPre
  · exact .inr (storesNoTable_of_tcb _ hO)
  · subst hO; exact .inr ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩

/-- A start rewrites a thread. -/
theorem startInitialThread_tablesAbsent (ist : IntermediateState) (tid : SeLe4n.ThreadId)
    (h : tablesAbsent ist.state) : tablesAbsent (startInitialThreadUnbound ist tid).state := by
  refine tablesAbsent_of_objects h fun k o hk => ?_
  rcases startInitialThreadOnCore_objects_cases ist.state tid ist.hAllTables.objects.1 k o hk with
    hPre | ⟨_, t', -, hO, -⟩
  · exact .inl hPre
  · exact .inr (storesNoTable_of_tcb _ hO)

/-- The interrupt nodes are CNodes. -/
theorem installIrqNodes_tablesAbsent (n : Nat) (hn : n ≤ InterruptLineSet.capacity)
    (ist : IntermediateState)
    (h : tablesAbsent ist.state) : tablesAbsent (installIrqNodes n ist).state := by
  refine tablesAbsent_of_objects h fun k o hk => ?_
  rw [installIrqNodes_objects hn] at hk
  split at hk
  · cases hk; exact .inr ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
  · exact .inl hk

-- ============================================================================
-- The linking
-- ============================================================================

/-- **The linking keeps the table facts**: it writes derivation links
alone, so every root and every page table is as it was. -/
theorem linkBootCapabilities_tableFacts (config : PlatformConfig) (ist : IntermediateState)
    (h : tableRefsRecorded ist.state ∧ tableEntriesAgree ist.state) :
    tableRefsRecorded (linkBootCapabilities config ist).state ∧
      tableEntriesAgree (linkBootCapabilities config ist).state := by
  have hA := linkBootCapabilities_agree config ist
  exact ⟨tableRefsRecorded_of_agree hA h.1,
    tableEntriesAgree_of_tableLinksKept (tableLinksKept_of_agree hA) h.1 h.2⟩

/-- WS-UC UC8: **the boot pass keeps the table facts**: it rewrites capability
free indices in CNodes, and no walk reads a CNode. -/
theorem markBootUntypedsFull_tableFacts (config : PlatformConfig) (ist : IntermediateState)
    (h : tableRefsRecorded ist.state ∧ tableEntriesAgree ist.state) :
    tableRefsRecorded (markBootUntypedsFull config ist).state ∧
      tableEntriesAgree (markBootUntypedsFull config ist).state := by
  have hF := markBootUntypedsFull_frame config ist
  have hPT : ∀ (oid : SeLe4n.ObjId) (pt : PageTableObject),
      (markBootUntypedsFull config ist).state.objects[oid]? = some (.pageTable pt) ↔
        ist.state.objects[oid]? = some (.pageTable pt) :=
    fun oid pt => hF.other oid _ (fun _ e => by cases e)
  have hVS : ∀ (oid : SeLe4n.ObjId) (r : VSpaceRoot),
      (markBootUntypedsFull config ist).state.objects[oid]? = some (.vspaceRoot r) ↔
        ist.state.objects[oid]? = some (.vspaceRoot r) :=
    fun oid r => hF.other oid _ (fun _ e => by cases e)
  have hK : tableLinksKept ist.state (markBootUntypedsFull config ist).state :=
    ⟨fun id r' hr' => ⟨r', (hVS id r').1 hr', rfl, rfl, rfl, rfl⟩, hPT⟩
  have hR := tableRefsRecorded_of_objectsFall h.1
    ⟨fun id r' hr => ⟨r', (hVS id r').1 hr, rootFalls.refl r'⟩,
      fun id t' ht => ⟨t', (hPT id t').1 ht, entriesFall.refl _⟩⟩
    (fun id pt hp => ⟨pt, (hPT id pt).2 hp, rfl⟩)
  exact ⟨hR, tableEntriesAgree_of_tableLinksKept hK h.1 h.2⟩

-- ============================================================================
-- The checked boot
-- ============================================================================

/-- **The checked boot's result holds no table**: the configured objects pass
the object check, the kernel's root passes its own (no table page), and
enabling interrupts writes no object. -/
theorem bootFromPlatformChecked_tablesAbsent (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformChecked config = .ok ist) : tablesAbsent ist.state := by
  obtain ⟨-, hSafe, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  obtain ⟨-, hRoot⟩ := bootFromPlatformChecked_ok_vspaceGates config ist h
  have hB := bootFromPlatform_tablesAbsent config hSafe
  rcases hShape with ⟨-, rfl⟩ | ⟨entry, hE, rfl⟩
  · exact tablesAbsent_of_objects hB fun k o hk => by
      rw [bootEnableInterruptsOp_objects_eq] at hk; exact .inl hk
  · unfold bootVSpaceRootSafe at hRoot
    rw [hE] at hRoot
    have hI := installBootVSpaceRoot_tablesAbsent _ entry.id entry.root
      (SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeVSpaceRootCheck_noTablePage hRoot) hB
    exact tablesAbsent_of_objects hI fun k o hk => by
      rw [bootEnableInterruptsOp_objects_eq] at hk; exact .inl hk

/-- **The started stage meets the table facts**: no table exists through
the interrupt nodes, the root-server stage keeps the facts, and the linking
writes derivation links alone. -/
theorem bootFromPlatformCheckedStartedFor_tableFacts
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    tableRefsRecorded ist.state ∧ tableEntriesAgree ist.state := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hBaseAbsent : tablesAbsent base.state ∧ config.wellFormed = true := by
    cases hChecked : bootFromPlatformChecked config with
    | error e =>
      rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config e hChecked] at hBase
      cases hBase
    | ok ist0 =>
      rw [bootFromPlatformCheckedWithIdleThreadsFor_map_ok cores config ist0 hChecked
        (bootFromPlatformCheckedWithIdleThreadsFor_ok_affinitiesDeclared cores config base hBase)
        (bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config base hBase)] at hBase
      injection hBase with hBase
      subst hBase
      exact ⟨foldl_storeIdleThread_tablesAbsent _ _ (bootFromPlatformChecked_tablesAbsent config ist0 hChecked),
        (bootFromPlatformChecked_ok_shape config ist0 hChecked).1⟩
  have hStarted := startInitialThreads_induct₂ (fun i => tablesAbsent i.state)
    (fun i tid scId _ hP => bindInitialContext_tablesAbsent i tid scId hP)
    (fun i tid _ hP => startInitialThread_tablesAbsent i tid hP) _ _ _ hStart hBaseAbsent.1
  have hI := tableFacts_of_tablesAbsent
    (installIrqNodes_tablesAbsent (irqNodeLineCount config)
      (by unfold irqNodeLineCount; omega) started hStarted)
  have hShapeI := installIrqNodes_bootStartShape
    (bootFromPlatformCheckedStartedFor_irqNodesFresh cores config base started hBase hStart)
    (startInitialThreads_induct₂ bootStartShape
      (fun ist tid scId hb hP => bindInitialContext_preserves_bootStartShape ist tid scId hb hP)
      (fun ist tid hs hP => startInitialThread_preserves_bootStartShape ist tid hs hP)
      _ _ _ hStart (bootFromPlatformCheckedWithIdleThreadsFor_bootStartShape cores config base hBase))
  exact linkBootCapabilities_tableFacts config _ (markBootUntypedsFull_tableFacts config _
    ⟨installRootServer_preserves_tableRefsRecorded config _ hI.1,
      installRootServer_preserves_tableEntriesAgree config _ hI.1
        (rootServerBufferAligned_of_wellFormed hBaseAbsent.2) hI.2⟩)

/-- **Every table a walk of the boot's result finds records where it is found.** -/
theorem bootFromPlatformCheckedStartedFor_tableRefsRecorded
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    tableRefsRecorded ist.state :=
  (bootFromPlatformCheckedStartedFor_tableFacts cores config ist h).1

/-- **The table entries of the boot's address spaces agree.** -/
theorem bootFromPlatformCheckedStartedFor_tableEntriesAgree
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    tableEntriesAgree ist.state :=
  (bootFromPlatformCheckedStartedFor_tableFacts cores config ist h).2

end SeLe4n.Platform.Boot
