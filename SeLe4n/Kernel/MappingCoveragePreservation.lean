-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.MappingRecordPreservation
import SeLe4n.Kernel.Architecture.MappingCoverage

/-!
# The kernel's steps keep every mapping's tables

WS-SX SX53.3 part 3.2: the kernel-level steps that write an address space's
translations or tables keep `Architecture.mappingsCovered`.  The live frame map
(`vspaceMapFromFrameCap`) maps only where the walk is complete — its readiness
check, seL4's `lookupPTSlot` finding the leaf table — then tags the epoch, which
the fact does not read, and records the mapping on the capability.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

/-- **The epoch tag keeps the fact**: it writes the root's epoch table, which
the fact does not read, a leaf entry and the frame. -/
theorem tagFrameMapping_preserves_mappingsCovered {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {frameId : SeLe4n.ObjId} {perms : PagePermissions} {st st' : SystemState} {e : UInt64}
    (hObjInv : st.objects.invExt) (hInv : mappingsCovered st)
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) : mappingsCovered st' := by
  obtain ⟨f, rootId, root, st1, stW, -, hObj, -, -, -, h1, hW, h2, hI1, hIW, -⟩ :=
    tagFrameMapping_ok_objects asid vaddr frameId hObjInv h
  have hC1 := mappingsCovered_store hInv hObjInv
    (fun r hr => by cases hr; exact (hInv _ _ hObj : root.mappingsCovered)) h1
  exact mappingsCovered_store (mappingsCovered_writeSlotEntry hI1 hC1 hW) hIW
    (fun r hr => by cases hr) h2

/-- **The live frame map keeps the fact.** -/
theorem vspaceMapFromFrameCap_preserves_mappingsCovered (tid : SeLe4n.ThreadId)
    (ec : Concurrency.CoreId) (args : Architecture.SyscallArgDecode.VSpaceMapArgs)
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hInv : mappingsCovered st)
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) : mappingsCovered st' := by
  obtain ⟨frameSlot, frameCap, frame, st1, -, -, -, hReady, -, hMap, epoch, st2, hT, hRec⟩ :=
    vspaceMapFromFrameCap_ok tid ec args st st' h
  obtain ⟨stB, hB, hO1⟩ :=
    vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_objects _ _ _ _ _ st st1 hMap
  have hCB := vspaceMapPage_preserves_mappingsCovered hObjInv hInv hReady hB
  have hIB : stB.objects.invExt := by
    unfold vspaceMapPage at hB
    split at hB
    · cases hB
    · split at hB
      · cases hB
      · split at hB
        · cases hB
        · split at hB
          · cases hB
          · obtain ⟨s1, hS, hWE⟩ := Architecture.storeThenWriteEntry_ok hB
            exact Architecture.writeSlotEntry_preserves_objects_invExt
              (storeObject_preserves_objects_invExt _ _ _ _
                ((recordPhysicalWrites_objects _ _).symm ▸ hObjInv) hS) hWE
  have hC1 : mappingsCovered st1 := fun r rt hr => hCB r rt (hO1 ▸ hr)
  have hI1 : st1.objects.invExt := hO1 ▸ hIB
  have hC2 := tagFrameMapping_preserves_mappingsCovered hI1 hC1 hT
  have hI2 := (tagFrameMapping_ok_frame _ _ _ st1 st2 epoch hI1 hT).1
  obtain ⟨cn, cap, -, -, h3⟩ := cspaceRecordFrameMapping_ok_decompose _ _ st2 st' hRec
  exact mappingsCovered_store hC2 hI2 (fun r hr => by cases hr) h3

/-- **The detach keeps the fact**: each orphan's root is stored without the
orphan's subtree (`withoutSubtree_mappingsCovered`), its parent entry written
invalid, and the ledger and ASID flush write no object. -/
theorem detachPageTablesState_preserves_mappingsCovered :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState), st.objects.invExt →
      mappingsCovered st →
      mappingsCovered (detachPageTablesState os st) ∧ (detachPageTablesState os st).objects.invExt
  | [], _, hI, hC => ⟨hC, hI⟩
  | o :: rest, st, hI, hC => by
    unfold detachPageTablesState
    cases hG : st.getVSpaceRoot? o.2.root with
    | none => exact detachPageTablesState_preserves_mappingsCovered rest st hI hC
    | some root =>
      simp only
      have hObj := (SystemState.getVSpaceRoot?_eq_some_iff st o.2.root root).mp hG
      have hS := storeObject_eq_storeObjectState o.2.root (.vspaceRoot (root.withoutSubtree o.2 o.1))
        (Architecture.performDetachWrites st root o.2 o.1)
      have hI0 : (Architecture.performDetachWrites st root o.2 o.1).objects.invExt := by
        rw [Architecture.performDetachWrites_objects]; exact hI
      have hC1 := mappingsCovered_storeRoot hC hI (Architecture.performDetachWrites_objects _ _ _ _)
        (withoutSubtree_mappingsCovered (hC _ _ hObj)) hS
      have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hI0 hS
      have hWE := Architecture.writeSlotEntry_eq_state o.2.root o.2.level o.2.index 0 0
        (storeObjectState o.2.root (.vspaceRoot (root.withoutSubtree o.2 o.1))
          (Architecture.performDetachWrites st root o.2 o.1))
      exact detachPageTablesState_preserves_mappingsCovered rest _
        (Architecture.writeSlotEntry_preserves_objects_invExt hI1 hWE)
        (mappingsCovered_writeSlotEntry hI1 hC1 hWE)

/-- **One page's unmap keeps the fact**: it stores the root without the page
(`unmapPage_mappingsCovered`) and writes the page's leaf entry invalid. -/
theorem unmapPageState_preserves_mappingsCovered (ec : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (st : SystemState) (hI : st.objects.invExt) (hC : mappingsCovered st) :
    mappingsCovered (unmapPageState ec asid vaddr st) ∧
      (unmapPageState ec asid vaddr st).objects.invExt := by
  cases hR : Architecture.resolveAsidRoot st asid with
  | none => unfold unmapPageState; rw [hR]; exact ⟨hC, hI⟩
  | some p =>
  obtain ⟨rid, r⟩ := p
  cases hT : (vaddr.pageOffset != 0 || Architecture.leafDescriptorAt st rid vaddr == 0) with
  | true => unfold unmapPageState; rw [hR]; simp only [hT, ↓reduceIte]; exact ⟨hC, hI⟩
  | false =>
  obtain ⟨hO, -⟩ := unmapPageState_tables (ec := ec) hR hT
  obtain ⟨-, hObj, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st asid rid r hR
  have hI0 : (Architecture.recordPhysicalWrites st
      (Architecture.descriptorStore? st (r.unmapPage vaddr) vaddr 0).toList).objects.invExt := by
    rw [Architecture.recordPhysicalWrites_objects]; exact hI
  have hS := storeObject_eq_storeObjectState rid (.vspaceRoot (r.unmapPage vaddr))
    (Architecture.recordPhysicalWrites st
      (Architecture.descriptorStore? st (r.unmapPage vaddr) vaddr 0).toList)
  have hC1 := mappingsCovered_storeRoot hC hI (Architecture.recordPhysicalWrites_objects _ _)
    (unmapPage_mappingsCovered (hC _ _ hObj)) hS
  have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hI0 hS
  have hWE := Architecture.writeSlotEntry_eq_state rid 4 (Architecture.leafEntryIndex vaddr) 0 0
    (storeObjectState rid (.vspaceRoot (r.unmapPage vaddr))
      (Architecture.recordPhysicalWrites st
        (Architecture.descriptorStore? st (r.unmapPage vaddr) vaddr 0).toList))
  have hC2 := mappingsCovered_writeSlotEntry hI1 hC1 hWE
  refine ⟨fun id R h => hC2 id R (hO ▸ h), ?_⟩
  rw [hO]
  exact Architecture.writeSlotEntry_preserves_objects_invExt hI1 hWE

/-- **The live pages' unmap keeps the fact.** -/
theorem unmapLivePagesState_preserves_mappingsCovered (ec : Concurrency.CoreId) :
    ∀ (ps : List MappedPage) (st : SystemState), st.objects.invExt → mappingsCovered st →
      mappingsCovered (unmapLivePagesState ec ps st)
  | [], _, _, hC => hC
  | p :: rest, st, hI, hC => by
    unfold unmapLivePagesState
    split
    · obtain ⟨h1, hI1⟩ := unmapPageState_preserves_mappingsCovered ec p.asid p.vaddr st hI hC
      exact unmapLivePagesState_preserves_mappingsCovered ec rest _ hI1 h1
    · exact unmapLivePagesState_preserves_mappingsCovered ec rest st hI hC

/-- **The finalisation keeps every mapping's tables**: the detach stores each
orphan's root without the orphan's subtree, translations and slots together,
and the page unmaps remove translations alone. -/
theorem finaliseDestroyedCapabilities_preserves_mappingsCovered (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) {st st' : SystemState}
    (hW : teardownWellFormed st) (hInv : mappingsCovered st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) : mappingsCovered st' := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  unfold finaliseDestroyedCapabilitiesState
  obtain ⟨hC1, hI1⟩ := detachPageTablesState_preserves_mappingsCovered
    (pageTablesOrphaned named st) st hW.1 hInv
  exact unmapLivePagesState_preserves_mappingsCovered ec pages _ hI1 hC1

/-- **The finalisation keeps every slot's table recorded there**: it writes
roots, each keeping a subset of its slots, and the parent entries it clears
(seL4's `unmapPageTable` clears the parent entry; the deeper tables' records go
stale and no slot names them), and a table it writes keeps its record. -/
theorem finaliseDestroyedCapabilities_preserves_tableRefsRecorded (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) {st st' : SystemState}
    (hW : teardownWellFormed st) (hInv : tableRefsRecorded st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    tableRefsRecorded st' := by
  obtain ⟨-, hOnly, -⟩ := finaliseDestroyedCapabilities_ok_frame ec named pages st st' hW.1 h
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  unfold finaliseDestroyedCapabilitiesState at hOnly ⊢
  obtain ⟨hW1, hS1, -⟩ := detachPageTablesState_wellFormed (pageTablesOrphaned named st) st hW
  obtain ⟨-, hSF, -⟩ := unmapLivePagesState_clears ec pages _ hW1
  intro r R' s hR' hs
  obtain ⟨R, hR, -, -, -, hT, -⟩ := (hS1.trans hSF) r R' hR'
  obtain ⟨pt, hpt, hi⟩ := hInv r R s hR (hT s hs)
  rcases hOnly s.table with e | ⟨⟨x, hx⟩, -⟩ | ⟨t, t', ht, ht', hq⟩
  · exact ⟨pt, by rw [e]; exact hpt, hi⟩
  · rw [hpt] at hx; cases hx
  · rw [hpt] at ht; cases ht
    exact ⟨t', ht', by rw [← hi, ← hq]; rfl⟩

end SeLe4n.Kernel
