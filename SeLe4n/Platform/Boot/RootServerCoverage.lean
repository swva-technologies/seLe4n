-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Platform.Boot.RootServer
import SeLe4n.Kernel.Architecture.MappingCoverage

/-!
# The root server's stage covers its mapping

WS-SX SX53.3 part 3.2: the boot's root-server stage (`installRootServer`)
installs the level-1 to level-3 tables on the walk to the IPC buffer, each
recorded at the slot that names it (`rootServerTable`, `rootServerTableSlot`),
and then maps the buffer, as seL4's `create_it_pt_cap` installs the initial
thread's tables before `create_ipcbuf_frame_cap` maps its buffer.  So the stage
keeps every mapping's tables (`installRootServer_preserves_mappingsCovered`) and
every slot's record (`installRootServer_preserves_tableRefsRecorded`): the
address space it writes held no slot, and so, by the fact before, no mapping.
-/

namespace SeLe4n.Platform.Boot

open SeLe4n.Model
open SeLe4n.Model.Builder
open SeLe4n.Kernel
open SeLe4n.Kernel.Architecture

/-- The walk to the buffer address is complete in the stage's address space. -/
theorem rootServerVSpace_walkComplete (r : RootServerReservation) (vs : VSpaceRoot) :
    (rootServerVSpace r vs).walkComplete r.bufferVAddr = true := by
  rw [walkComplete_iff]
  intro l hl
  simp only [VSpaceRoot.translationLevels, List.mem_cons, List.not_mem_nil, or_false] at hl
  refine ⟨rootServerTableSlot r l, ?_, ?_, ?_⟩
  · simp only [rootServerVSpace, VSpaceRoot.tables_withEpochs, VSpaceRoot.tables_withMappings,
      rootServerTableLinks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hl with rfl | rfl | rfl <;> simp
  · rcases hl with rfl | rfl | rfl <;> rfl
  · simp only [rootServerTableSlot,
      PageTableSlot.index_ofNat _ _ (PageTableSlot.indexOf_lt _ _)]

/-- What the stage stores, when it runs: its objects over the state's. -/
theorem installRootServer_objects_when_run (config : PlatformConfig) (ist : IntermediateState) :
    (installRootServer config ist).state.objects = ist.state.objects ∨
    ∃ (r : RootServerReservation) (t : TCB) (cn : CNode) (vs : VSpaceRoot),
      ist.state.objects[r.thread.toObjId]? = some (.tcb t) ∧
      ist.state.objects[t.cspaceRoot]? = some (.cnode cn) ∧
      ist.state.objects[t.vspaceRoot]? = some (.vspaceRoot vs) ∧
      rootServerInstallable ist.state r t cn vs = true ∧
      ∀ k, (installRootServer config ist).state.objects[k]? =
        rootServerObjects r t cn vs (fun k => ist.state.objects[k]?) k := by
  unfold installRootServer
  split
  · exact .inl rfl
  · next r _ =>
    rcases installRootServerAt_cases r ist with e | ⟨t, cn, vs, hT, hC, hV, hI, e⟩
    · rw [e]; exact .inl rfl
    · refine .inr ⟨r, t, cn, vs, hT, hC, hV, hI, fun k => ?_⟩
      rw [e, recordBootPhysicalWrites_objects, createEntries_rootServerEntries_objects hT hC hV hI]

/-- An address space with a table page and no slot maps nothing, where every
mapping has its tables. -/
theorem mappings_none_of_noSlots {vs : VSpaceRoot} (hC : vs.mappingsCovered)
    (hB : vs.tableBase.isSome = true) (hT : vs.tables = []) (v : SeLe4n.VAddr) :
    vs.mappings[v]? = none := by
  cases hv : vs.mappings[v]? with
  | none => rfl
  | some e =>
    have hW := (walkComplete_iff vs v).1 (hC hB v e hv) 1 (by simp [VSpaceRoot.translationLevels])
    obtain ⟨s, hs, -⟩ := hW
    rw [hT] at hs; cases hs

/-- **The root server's stage keeps every mapping's tables**: the address space
it writes held no slot and so no mapping, and gains the three tables on the walk
to the buffer with the buffer's translation. -/
theorem installRootServer_preserves_mappingsCovered (config : PlatformConfig)
    (ist : IntermediateState) (hC : mappingsCovered ist.state) :
    mappingsCovered (installRootServer config ist).state := by
  rcases installRootServer_objects_when_run config ist with hO | ⟨r, t, cn, vs, hT, hCn, hV, hI, hObj⟩
  · intro k R hr; rw [hO] at hr; exact hC k R hr
  obtain ⟨-, -, hBase, hNoSlot, -⟩ := rootServerInstallable_spec hI
  intro k R hr
  rw [hObj k] at hr
  unfold rootServerObjects at hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · cases hr
    intro _ v e hv
    by_cases hEq : r.bufferVAddr = v
    · subst hEq; exact rootServerVSpace_walkComplete r vs
    · rw [rootServerVSpace_mappings, SeLe4n.GhostMap.getElem?_eq_get?,
        SeLe4n.GhostMap.get?_insert_ne _ _ hEq, ← SeLe4n.GhostMap.getElem?_eq_get?,
        mappings_none_of_noSlots (hC _ vs hV) hBase hNoSlot v] at hv
      cases hv
  split at hr
  · cases hr
  split at hr
  · cases hr
  · exact hC k R hr

/-- **The root server's stage keeps every slot's table recorded**: its three
slots name the three tables it records there, every other slot names a table
the stage does not write (its four ids held nothing, and the address space,
CNode and thread it rewrites are no tables). -/
theorem installRootServer_preserves_tableRefsRecorded (config : PlatformConfig)
    (ist : IntermediateState) (hR : tableRefsRecorded ist.state) :
    tableRefsRecorded (installRootServer config ist).state := by
  rcases installRootServer_objects_when_run config ist with hO | ⟨r, t, cn, vs, hT, hCn, hV, hI, hObj⟩
  · intro k R s hr hs; rw [hO] at hr ⊢; exact hR k R s hr hs
  · exact rootServerObjects_tableRefsRecorded hT hCn hV hI hObj hR

end SeLe4n.Platform.Boot
