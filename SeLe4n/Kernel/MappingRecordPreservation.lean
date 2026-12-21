-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.API
import SeLe4n.Kernel.Capability.Invariant.Preservation.MappingRecords

/-! # The API arms keep the live mappings recorded

`SystemState.liveMappingsRecorded` (`Model/MappingRecords.lean`) says every
mapping an address space makes under a mapping epoch is recorded on a
capability to its frame.  This module proves that the arms defined over
`Kernel.API` keep it: the `.vspaceMap` arm, which adds a mapping and records it
on the capability that made it
(`vspaceMapFromFrameCap_preserves_liveMappingsRecorded`); the unmap and the
instruction-page unify, which only remove or keep mappings; the page-table
writes, which keep every object's kind and mapping view; and the reset, which
writes one free index.  The capability arms (copy, mint, move, the reply-cap
mint, the finalising delete, the revocation and the zombie delete) are in
`Capability/Invariant/Preservation/MappingRecords.lean`.  A write that keeps
each object's kind and mapping view keeps it too
(`SystemState.liveMappingsRecorded.of_kindPreservingWrite`).  The steps of
the other arms (the IPC paths with their capability transfer, the thread,
scheduling-context, notification, service, audit and fault arms, the scheduling
point, the timer tick and the retype) are each a `MappingStage`
(`Kernel/MappingRecordStage/*.lean`), and the thread-space set is proven in
`Capability/Invariant/Preservation/SetSpaceMappingRecords.lean`.  The
dispatchers and the kernel entries compose them
(`Kernel/MappingRecordStage/Dispatch.lean`, `Kernel/MappingRecordStage/Entry.lean`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- §1  The map's page-table write
-- ============================================================================

/-- **One page-table map, exactly**: the root the ASID resolves to takes the new
translation, a key holding a page table still holds one (WS-SX SX53.3 part
3.5.2: the page's leaf entry is written in its table), and no other key moves. -/
theorem vspaceMapPage_ok_objects {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} {st st' : SystemState}
    (hObjInv : st.objects.invExt)
    (h : Architecture.vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    ∃ (rootId : SeLe4n.ObjId) (root root' : VSpaceRoot),
      Architecture.resolveAsidRoot st asid = some (rootId, root) ∧
      root.mapPage vaddr paddr perms = some root' ∧
      st'.objects.invExt ∧ st'.objects[rootId]? = some (.vspaceRoot root') ∧
      (∀ k, k ≠ rootId → (∀ t, st.objects[k]? ≠ some (KernelObject.pageTable t)) →
        st'.objects[k]? = st.objects[k]?) ∧
      (∀ (k : SeLe4n.ObjId) (t : PageTableObject), st.objects[k]? = some (.pageTable t) →
        ∃ t', st'.objects[k]? = some (.pageTable t')) := by
  unfold Architecture.vspaceMapPage at h
  cases hRes : Architecture.resolveAsidRoot st asid with
  | none => rw [hRes] at h; cases h
  | some pr =>
    obtain ⟨rootId, root⟩ := pr
    rw [hRes] at h
    simp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hMpF : root.mapPageFresh (Architecture.leafDescriptorAt st rootId vaddr) vaddr paddr perms with
        | none => rw [hMpF] at h; cases h
        | some root' =>
          rw [hMpF] at h
          have hMp := Architecture.mapPage_of_mapPageFresh hMpF
          simp only at h
          obtain ⟨s1, hS, hW⟩ := Architecture.storeThenWriteEntry_ok h
          have hI0 : (Architecture.recordPhysicalWrites st
              (Architecture.descriptorStore? st root' vaddr (Architecture.userPageDescriptorValue paddr perms)).toList).objects.invExt := hObjInv
          have hI1 := storeObject_preserves_objects_invExt (Architecture.recordPhysicalWrites st _)
            _ _ _ hI0 hS
          have hAt1 := storeObject_objects_eq (Architecture.recordPhysicalWrites st _) _ _ _ hI0 hS
          have hNe1 : ∀ k, k ≠ rootId → s1.objects[k]? = st.objects[k]? := fun k hk =>
            storeObject_objects_ne (Architecture.recordPhysicalWrites st _) _ _ k _ hk hI0 hS
          refine ⟨rootId, root, root', rfl, hMp,
            Architecture.writeSlotEntry_preserves_objects_invExt hI1 hW,
            (Architecture.writeSlotEntry_deep_root_iff (by decide) hI1 hW rootId root').2 hAt1,
            fun k hk hX => ?_, fun k t hT => ?_⟩
          · rw [Architecture.writeSlotEntry_deep_eq_of_not_table (by decide) hI1 hW
              (fun t h => hX t ((hNe1 k hk).symm.trans h))]
            exact hNe1 k hk
          · have hk : k ≠ rootId := fun e => by
              subst e
              obtain ⟨-, hO, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st asid k root hRes
              rw [hO] at hT; cases hT
            rcases Architecture.writeSlotEntry_deep_objects (by decide) hI1 hW k with hE | ⟨t1, -, hT1⟩
            · exact ⟨t, hE.trans ((hNe1 k hk).trans hT)⟩
            · exact ⟨_, hT1⟩

section
open SeLe4n.Kernel.Architecture

/-- **A store over no page table, of a root holding only slots the root it
replaces held, or of anything else, keeps every slot recorded.** -/
theorem tableRefsRecorded_storeKeepingSlots {st st' : SystemState} {oid : SeLe4n.ObjId}
    {obj : KernelObject} (hInv : tableRefsRecorded st) (hObjInv : st.objects.invExt)
    (hOld : ∀ pt, st.objects[oid]? ≠ some (.pageTable pt))
    (hObj : ∀ R', obj = .vspaceRoot R' →
      ∃ R, st.objects[oid]? = some (.vspaceRoot R) ∧ ∀ s ∈ R'.tables, s ∈ R.tables)
    (hStore : storeObject oid obj st = .ok ((), st')) : tableRefsRecorded st' := by
  intro r R' s hr hs
  have hKeep : ∀ (k : SeLe4n.ObjId) (pt : PageTableObject),
      st.objects[k]? = some (.pageTable pt) → st'.objects[k]? = some (.pageTable pt) := by
    intro k pt hp
    have hNe : k ≠ oid := fun e => hOld pt (e ▸ hp)
    rw [storeObject_objects_ne _ _ _ _ _ hNe hObjInv hStore]; exact hp
  by_cases hEq : r = oid
  · subst hEq
    rw [storeObject_objects_eq _ _ _ _ hObjInv hStore] at hr
    obtain ⟨R, hR, hSub⟩ := hObj R' (Option.some.inj hr)
    obtain ⟨pt, hpt, hi⟩ := hInv r R s hR (hSub s hs)
    exact ⟨pt, hKeep _ pt hpt, hi⟩
  · rw [storeObject_objects_ne _ _ _ _ _ hEq hObjInv hStore] at hr
    obtain ⟨pt, hpt, hi⟩ := hInv r R' s hr hs
    exact ⟨pt, hKeep _ pt hpt, hi⟩

/-- **The map keeps every slot recorded**: it rewrites the root's translations
and no slot. -/
theorem vspaceMapPage_preserves_tableRefsRecorded {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hInv : tableRefsRecorded st)
    (h : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) : tableRefsRecorded st' := by
  unfold vspaceMapPage at h
  cases hRes : resolveAsidRoot st asid with
  | none => rw [hRes] at h; cases h
  | some p =>
  obtain ⟨rootId, root⟩ := p
  rw [hRes] at h
  simp only at h
  obtain ⟨-, hObj, -⟩ := resolveAsidRoot_some_implies_obj st asid rootId root hRes
  split at h
  · cases h
  · split at h
    · cases h
    · cases hMF : root.mapPageFresh (leafDescriptorAt st rootId vaddr) vaddr paddr perms with
      | none => rw [hMF] at h; cases h
      | some root' =>
        rw [hMF] at h
        have hM := mapPage_of_mapPageFresh hMF
        have hT : root'.tables = root.tables :=
          VSpaceRoot.mapPage_tables_eq root root' vaddr paddr perms hM
        have hInv0 : (recordPhysicalWrites st (descriptorStore? st root' vaddr (userPageDescriptorValue paddr perms)).toList).objects.invExt := by
          rw [recordPhysicalWrites_objects]; exact hObjInv
        simp only at h
        obtain ⟨s1, hS, hWE⟩ := storeThenWriteEntry_ok h
        exact tableRefsRecorded_writeSlotEntry
          (storeObject_preserves_objects_invExt _ _ _ _ hInv0 hS)
          (tableRefsRecorded_storeKeepingSlots (st := recordPhysicalWrites st _)
            (by unfold tableRefsRecorded; rw [recordPhysicalWrites_objects]; exact hInv) hInv0
            (fun pt e => by rw [recordPhysicalWrites_objects, hObj] at e; cases e)
            (fun R' hR' => ⟨root, by rw [recordPhysicalWrites_objects]; exact hObj, by
              cases hR'; rw [hT]; exact fun s hs => hs⟩) hS) hWE

/-- **The unmap keeps every slot recorded**: it removes a translation and no
slot. -/
theorem vspaceUnmapPage_preserves_tableRefsRecorded {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hInv : tableRefsRecorded st)
    (h : vspaceUnmapPage asid vaddr st = .ok ((), st')) : tableRefsRecorded st' := by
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
  generalize hU : root.unmapPage vaddr = root' at h
  have hT : root'.tables = root.tables := by rw [← hU]; rfl
  have hInv0 : (recordPhysicalWrites st (descriptorStore? st root' vaddr 0).toList).objects.invExt := by
    rw [recordPhysicalWrites_objects]; exact hObjInv
  obtain ⟨s1, hS, hWE⟩ := storeThenWriteEntry_ok h
  exact tableRefsRecorded_writeSlotEntry
    (storeObject_preserves_objects_invExt _ _ _ _ hInv0 hS)
    (tableRefsRecorded_storeKeepingSlots (st := recordPhysicalWrites st _)
      (by unfold tableRefsRecorded; rw [recordPhysicalWrites_objects]; exact hInv) hInv0
      (fun pt e => by rw [recordPhysicalWrites_objects, hObj] at e; cases e)
      (fun R' hR' => ⟨root, by rw [recordPhysicalWrites_objects]; exact hObj, by
        cases hR'; rw [hT]; exact fun s hs => hs⟩) hS) hWE

/-- **The map keeps every table installed nowhere cleared**: it stores the root
and writes a leaf entry of a table the root's slot names, which is installed. -/
theorem vspaceMapPage_preserves_clearTablesInvalid {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hTR : tableRefsRecorded st) (hC : clearTablesInvalid st)
    (h : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) : clearTablesInvalid st' := by
  unfold vspaceMapPage at h
  cases hRes : resolveAsidRoot st asid with
  | none => rw [hRes] at h; cases h
  | some p =>
  obtain ⟨rootId, root⟩ := p
  rw [hRes] at h
  simp only at h
  obtain ⟨-, hObj, -⟩ := resolveAsidRoot_some_implies_obj st asid rootId root hRes
  split at h
  · cases h
  · split at h
    · cases h
    · cases hMF : root.mapPageFresh (leafDescriptorAt st rootId vaddr) vaddr paddr perms with
      | none => rw [hMF] at h; cases h
      | some root' =>
        rw [hMF] at h
        have hM := mapPage_of_mapPageFresh hMF
        have hT : root'.tables = root.tables :=
          VSpaceRoot.mapPage_tables_eq root root' vaddr paddr perms hM
        have hInv0 : (recordPhysicalWrites st (descriptorStore? st root' vaddr (userPageDescriptorValue paddr perms)).toList).objects.invExt := by
          rw [recordPhysicalWrites_objects]; exact hObjInv
        simp only at h
        obtain ⟨s1, hS, hWE⟩ := storeThenWriteEntry_ok h
        exact clearTablesInvalid_writeSlotEntry
          (storeObject_preserves_objects_invExt _ _ _ _ hInv0 hS)
          (tableRefsRecorded_storeKeepingSlots (st := recordPhysicalWrites st _)
            (by unfold tableRefsRecorded; rw [recordPhysicalWrites_objects]; exact hTR) hInv0
            (fun pt e => by rw [recordPhysicalWrites_objects, hObj] at e; cases e)
            (fun R' hR' => ⟨root, by rw [recordPhysicalWrites_objects]; exact hObj, by
              cases hR'; rw [hT]; exact fun s hs => hs⟩) hS)
          (clearTablesInvalid_storeRoot hInv0 hS
            (clearTablesInvalid_of_objects_eq (recordPhysicalWrites_objects _ _) hC)) hWE

/-- **The map makes no leaf entry newly live**: it writes its own page's leaf
entry with epoch `0`, which names no capability's mapping, and keeps every other
leaf entry's words (`writeSlotEntry_leafEntryLive`); its store of the root keeps
the root's slots. -/
theorem vspaceMapPage_ok_leafEntryLive {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hTR : tableRefsRecorded st)
    (h : vspaceMapPage asid vaddr paddr perms st = .ok ((), st'))
    {rid : SeLe4n.ObjId} {v : SeLe4n.VAddr} {e : UInt64}
    (hL : leafEntryLive st' rid v e = true) : leafEntryLive st rid v e = true := by
  unfold vspaceMapPage at h
  cases hRes : resolveAsidRoot st asid with
  | none => rw [hRes] at h; cases h
  | some p =>
  obtain ⟨rootId, root⟩ := p
  rw [hRes] at h
  simp only at h
  obtain ⟨-, hObj, -⟩ := resolveAsidRoot_some_implies_obj st asid rootId root hRes
  split at h
  · cases h
  · split at h
    · cases h
    · cases hMF : root.mapPageFresh (leafDescriptorAt st rootId vaddr) vaddr paddr perms with
      | none => rw [hMF] at h; cases h
      | some root' =>
        rw [hMF] at h
        have hM := mapPage_of_mapPageFresh hMF
        have hT : root'.tables = root.tables :=
          VSpaceRoot.mapPage_tables_eq root root' vaddr paddr perms hM
        have hInv0 : (recordPhysicalWrites st (descriptorStore? st root' vaddr (userPageDescriptorValue paddr perms)).toList).objects.invExt := by
          rw [recordPhysicalWrites_objects]; exact hObjInv
        simp only at h
        obtain ⟨s1, hS, hWE⟩ := storeThenWriteEntry_ok h
        have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hInv0 hS
        have hTR1 := tableRefsRecorded_storeKeepingSlots (st := recordPhysicalWrites st _)
            (by unfold tableRefsRecorded; rw [recordPhysicalWrites_objects]; exact hTR) hInv0
            (fun pt e => by rw [recordPhysicalWrites_objects, hObj] at e; cases e)
            (fun R' hR' => ⟨root, by rw [recordPhysicalWrites_objects]; exact hObj, by
              cases hR'; rw [hT]; exact fun s hs => hs⟩) hS
        rcases writeSlotEntry_leafEntryLive hI1 hTR1 hWE hL with ⟨-, -, he⟩ | ⟨-, hL1⟩
        · subst he
          rw [leafEntryLive_eq] at hL
          simp at hL
        · have hF0 : objectsFall st (recordPhysicalWrites st (descriptorStore? st root' vaddr (userPageDescriptorValue paddr perms)).toList) :=
            objectsFall_of_objects fun id o ho => by rwa [recordPhysicalWrites_objects] at ho
          have hF1 := objectsFall_storeObject hInv0
            (by rw [recordPhysicalWrites_objects]; exact hObj) hS
            (fun r' hr' => by cases hr'; exact ⟨root, rfl, tablesFall_of_eq hT⟩)
            (fun _ h' => by cases h')
          exact leafEntryLive_of_fall (leafWordsFall_of_objectsFall (hF0.trans hF1) rid) hL1

end

/-- **The verified map the `.vspaceMap` arm runs writes the objects its
page-table write does**: the guards write nothing, and the flush, the shootdown
round, the drain and the fill write only TLB and shootdown state. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_objects
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions) (st st' : SystemState)
    (hStep : Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec asid vaddr
      paddr perms st = .ok ((), st')) :
    ∃ stB, Architecture.vspaceMapPage asid vaddr paddr perms st = .ok ((), stB) ∧
      st'.objects = stB.objects := by
  unfold Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore at hStep
  cases hS : Architecture.vspaceMapPageCheckedWithShootdownFromState ec asid vaddr paddr
      perms st with
  | error e => rw [hS] at hStep; cases hStep
  | ok pr =>
    obtain ⟨u, stM⟩ := pr; cases u
    rw [hS] at hStep
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
    have hTail : st'.objects = stM.objects := by
      subst hStep
      unfold Architecture.tlbFillOnCore Architecture.drainInitiatorPerCoreView
      split
      · rfl
      · exact (Architecture.tlbInsertOnCore_frame _ _ _).1
    unfold Architecture.vspaceMapPageCheckedWithShootdownFromState at hS
    dsimp only at hS
    cases hF : Architecture.vspaceMapPageCheckedWithFlushFromState asid vaddr paddr perms st with
    | error e => rw [hF] at hS; cases hS
    | ok pr2 =>
      obtain ⟨u2, stF⟩ := pr2; cases u2
      rw [hF] at hS
      simp only at hS
      have hRound : stM.objects = stF.objects := by
        split at hS
        · rw [Architecture.withShootdownRound_total] at hS
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
          subst hS
          exact (Architecture.tlbShootdownBroadcastCoalescing_frame stF ec _ _).1
        · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
          subst hS; rfl
      unfold Architecture.vspaceMapPageCheckedWithFlushFromState at hF
      split at hF
      · cases hF
      · split at hF
        · cases hF
        · split at hF
          · cases hF
          · unfold Architecture.vspaceMapPageWithFlush at hF
            cases hB : Architecture.vspaceMapPage asid vaddr paddr perms st with
            | error e => rw [hB] at hF; cases hF
            | ok pr3 =>
              obtain ⟨u3, stB⟩ := pr3; cases u3
              rw [hB] at hF
              simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hF
              subst hF
              exact ⟨stB, rfl, hTail.trans hRound⟩

/-- **The verified map names a frame below the machine's width**: its check
refuses any other. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_bound
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions) (st st' : SystemState)
    (hStep : Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec asid vaddr
      paddr perms st = .ok ((), st')) :
    paddr.toNat < 2 ^ st.machine.physicalAddressWidth := by
  unfold Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore at hStep
  cases hS : Architecture.vspaceMapPageCheckedWithShootdownFromState ec asid vaddr paddr
      perms st with
  | error e => rw [hS] at hStep; cases hStep
  | ok pr =>
    unfold Architecture.vspaceMapPageCheckedWithShootdownFromState at hS
    dsimp only at hS
    cases hF : Architecture.vspaceMapPageCheckedWithFlushFromState asid vaddr paddr perms st with
    | error e => rw [hF] at hS; cases hS
    | ok pr2 =>
      unfold Architecture.vspaceMapPageCheckedWithFlushFromState at hF
      split at hF
      · cases hF
      · split at hF
        · cases hF
        · next hB => simpa using hB

/-- **A capability whose record is not live witnesses no live mapping**: on a
well-formed state, a record naming an address space's mapping under its epoch,
to the base of the frame the capability targets, is live
(`capabilityMappingLive`). -/
theorem slotWitnessesNoMapping_of_notLive {st : SystemState} {s : SlotRef} {cap : Capability}
    (hW : teardownWellFormed st) (hC : st.slotCapAt s = some cap)
    (hLive : capabilityMappingLive st cap = false) : st.slotWitnessesNoMapping s := by
  intro c fid f rid root v perms e hc ht hf hr hB hm he hmap
  rw [hC] at hc; cases hc
  have hG : st.getFrame? fid = some f := (SystemState.getFrame?_eq_some_iff st fid f).2 hf
  have hRes := resolveAsidRoot_of_root hW hr hB
  unfold capabilityMappingLive capabilityMappedPage mappedPageLive at hLive
  simp only [hmap, ht, hG, Option.map_some, hRes, Architecture.leafMapsTo_of_translation hm,
    he] at hLive
  simp at hLive

-- ============================================================================
-- §2  The `.vspaceMap` arm
-- ============================================================================

/-- **The `.vspaceMap` arm keeps every live mapping recorded.**  It adds one
mapping — the frame's base at the address, in the address space the ASID
resolves to, under the frame's current epoch — and records exactly that on the
capability it resolved, in that capability's own slot.  The record it
overwrites witnessed nothing: the arm refuses a capability whose record is live
(`capabilityMappingLive`), and on a well-formed state a record naming a mapping
an address space still makes is live (`slotWitnessesNoMapping_of_notLive`).  It
writes one root, one frame's epoch counter and one CNode slot, so every other
record keeps its slot and its frame's base. -/
theorem vspaceMapFromFrameCap_preserves_liveMappingsRecorded (tid : SeLe4n.ThreadId)
    (ec : Concurrency.CoreId) (args : Architecture.SyscallArgDecode.VSpaceMapArgs) (st st' : SystemState)
    (hW : teardownWellFormed st) (hPA : st.machine.physicalAddressWidth ≤ 48)
    (hL : st.liveMappingsRecorded)
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) :
    st'.liveMappingsRecorded := by
  obtain ⟨frameSlot, frameCap, frame, st1, hR, hAdm, hLive, hReady, -, hMap, epoch, st2, hT, hRec⟩ :=
    vspaceMapFromFrameCap_ok tid ec args st st' h
  have hBnd : frame.base.toNat < 2 ^ 48 := Nat.lt_of_lt_of_le
    (vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_bound _ _ _ _ _ st st1 hMap)
    (Nat.pow_le_pow_right (by decide) hPA)
  obtain ⟨_, fid, _, _, hTgt, hGF, -, hSlotCap⟩ :=
    resolveVSpaceMapFrame_ok_authorised tid args st frameSlot frameCap frame hR
  have hMode := frameMappingAdmissible_mode _ _ _ hAdm
  have hFid : frameCapObjId frameCap = fid := by simp [frameCapObjId, hTgt]
  rw [hFid] at hT
  have hFr : st.objects[fid]? = some (.frame frame) := (SystemState.getFrame?_eq_some_iff _ _ _).1 hGF
  have hCap : st.slotCapAt frameSlot = some frameCap := SystemState.slotCapAt_of_lookupSlotCap hSlotCap
  -- The map: one root takes the translation.
  obtain ⟨stB, hB, hO1⟩ :=
    vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_objects _ _ _ _ _ st st1 hMap
  obtain ⟨rootId, root, root', hRes, hMp, hIB, hAtB, hNeB, hTabB⟩ := vspaceMapPage_ok_objects hW.1 hB
  have hWx : args.perms.wxCompliant = true := by
    unfold VSpaceRoot.mapPage at hMp
    cases hc : args.perms.wxCompliant
    · rw [hc] at hMp; simp at hMp
    · rfl
  obtain ⟨rid0, root0, root0', hRes0, -, hAlV, hAlP, hDB, hKeepB⟩ :=
    Architecture.vspaceMapPage_ok_leaf hW.1 hL.2.2.1 hReady hB
  rw [hRes] at hRes0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hRes0)
  obtain rfl := VSpaceRoot.mapPage_eq_some hMp
  obtain ⟨-, hRoot, hAsid⟩ := Architecture.resolveAsidRoot_some_implies_obj st _ _ _ hRes
  have hI1 : st1.objects.invExt := hO1 ▸ hIB
  have hAt1 : st1.objects[rootId]? = some (.vspaceRoot
      ((root.withMappings (·.insert args.vaddr (frame.base, args.perms))).withEpochs
        (·.erase args.vaddr))) :=
    hO1 ▸ hAtB
  have hNe1 : ∀ k, k ≠ rootId → (∀ t, st.objects[k]? ≠ some (KernelObject.pageTable t)) →
      st1.objects[k]? = st.objects[k]? := fun k hk hX => hO1 ▸ hNeB k hk hX
  have hTab1 : ∀ (k : SeLe4n.ObjId) (t : PageTableObject),
      st.objects[k]? = some (KernelObject.pageTable t) →
      ∃ t', st1.objects[k]? = some (KernelObject.pageTable t') := fun k t hT => hO1 ▸ hTabB k t hT
  have hFR : fid ≠ rootId := fun e => by subst e; rw [hFr] at hRoot; cases hRoot
  -- The tag: the same root takes the epoch, the frame its next counter.
  obtain ⟨f, rootId2, root2, stT, stW, hF1, hRes1, hE, hS1, hWr, hS2⟩ :=
    tagFrameMapping_ok _ _ _ st1 st2 epoch hT
  subst hE
  have hfEq : frame = f := by
    rw [SystemState.getFrame?_eq_some_iff, hNe1 fid hFR (fun t h => by rw [hFr] at h; cases h),
      hFr] at hF1; cases hF1; rfl
  subst hfEq
  obtain ⟨hL2, hRoot2, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st1 _ _ _ hRes1
  -- WS-SX SX53.2 part 8: the map rewrites one root, so every pool object is kept.
  have hP1 : ∀ k, st1.asidPoolAt? k = st.asidPoolAt? k := fun k => by
    unfold SystemState.asidPoolAt?
    by_cases hk : k = rootId
    · subst hk; rw [hAt1, hRoot]
    · by_cases hX : ∃ t, st.objects[k]? = some (KernelObject.pageTable t)
      · obtain ⟨t, hT⟩ := hX
        obtain ⟨t1, hT1⟩ := hTab1 k t hT
        rw [hT1, hT]
      · rw [hNe1 k hk (fun t h => hX ⟨t, h⟩)]
  have hId2 : rootId = rootId2 := by
    rw [SystemState.asidLookup_congr (SystemState.asidPoolView_congr
      (vspaceMapPageCheckedWithShootdownFromStatePerCore_asidPools _ _ _ _ _ hMap) hP1),
      (Architecture.resolveAsidRoot_some_implies_obj st _ _ _ hRes).1] at hL2
    exact Option.some.inj hL2
  subst hId2
  rw [hAt1] at hRoot2; cases hRoot2
  have hIT := storeObject_preserves_objects_invExt _ _ _ _ hI1 hS1
  have hIW := Architecture.writeSlotEntry_preserves_objects_invExt hIT hWr
  have hI2 := storeObject_preserves_objects_invExt _ _ _ _ hIW hS2
  -- WS-SX SX53.3 part 3.5.4: the tag's leaf entry write changes one table alone.
  have hNTT : ∀ k, (∀ t, st.objects[k]? ≠ some (KernelObject.pageTable t)) →
      ∀ t, stT.objects[k]? ≠ some (KernelObject.pageTable t) := fun k hX t ht => by
    by_cases hk : k = rootId
    · subst hk; rw [storeObject_objects_eq _ _ _ _ hI1 hS1] at ht; cases ht
    · rw [storeObject_objects_ne _ _ _ _ _ hk hI1 hS1, hNe1 k hk hX] at ht; exact hX t ht
  have hWk : ∀ k, (∀ t, st.objects[k]? ≠ some (KernelObject.pageTable t)) →
      stW.objects[k]? = stT.objects[k]? := fun k hX =>
    Architecture.writeSlotEntry_deep_eq_of_not_table (by decide) hIT hWr (hNTT k hX)
  -- WS-SX words row: every table stays named by its one slot, and every leaf
  -- entry live after a step that writes no leaf of its own was live before.
  have hTR0 : Architecture.tableRefsRecorded st := hL.2.2.1
  have hTRB := vspaceMapPage_preserves_tableRefsRecorded hW.1 hTR0 hB
  have hTR1 : Architecture.tableRefsRecorded st1 := by
    unfold Architecture.tableRefsRecorded; rw [hO1]; exact hTRB
  have hTRT : Architecture.tableRefsRecorded stT :=
    tableRefsRecorded_storeKeepingSlots hTR1 hI1 (fun pt e => by rw [hAt1] at e; cases e)
      (fun R' hR' => ⟨_, hAt1, by cases hR'; exact fun s hs => hs⟩) hS1
  have hTRW := Architecture.tableRefsRecorded_writeSlotEntry hIT hTRT hWr
  have hF1T : Architecture.objectsFall st1 stT := Architecture.objectsFall_storeObject hI1 hAt1 hS1
    (fun r' hr' => by cases hr'; exact ⟨_, rfl, Architecture.tablesFall_of_eq rfl⟩)
    (fun _ h' => by cases h')
  have hFB1 : Architecture.objectsFall stB st1 :=
    Architecture.objectsFall_of_objects fun id o ho => by rwa [hO1] at ho
  have hFrW : stW.objects[fid]? = some (.frame frame) := by
    rw [hWk fid (fun t h => by rw [hFr] at h; cases h), storeObject_objects_ne _ _ _ _ _ hFR hI1 hS1,
      hNe1 fid hFR (fun t h => by rw [hFr] at h; cases h)]
    exact hFr
  -- The record: the resolved slot's capability takes the mapping.
  obtain ⟨cn, cap, hCn, hLk, hS3⟩ := cspaceRecordFrameMapping_ok_decompose _ _ st2 st' hRec
  have hCn2 := (SystemState.getCNode?_eq_some_iff _ _ _).1 hCn
  have hCnSt2 := hCn2
  have hCF : frameSlot.cnode ≠ fid := fun e => by
    rw [e, storeObject_objects_eq _ _ _ _ hIW hS2] at hCn2; cases hCn2
  rw [storeObject_objects_ne _ _ _ _ _ hCF hIW hS2] at hCn2
  have hCnT : stT.objects[frameSlot.cnode]? = some (.cnode cn) := by
    rcases Architecture.writeSlotEntry_deep_objects (by decide) hIT hWr frameSlot.cnode with e | ⟨t, -, ht⟩
    · rw [← e]; exact hCn2
    · rw [hCn2] at ht; cases ht
  have hCR : frameSlot.cnode ≠ rootId := fun e => by
    rw [e, storeObject_objects_eq _ _ _ _ hI1 hS1] at hCnT; cases hCnT
  have hCnPre : st.objects[frameSlot.cnode]? = some (.cnode cn) := by
    have hCn2 := hCnT
    rw [storeObject_objects_ne _ _ _ _ _ hCR hI1 hS1] at hCn2
    rw [hNe1 _ hCR (fun t h => by
      obtain ⟨t1, h1⟩ := hTab1 _ t h
      rw [h1] at hCn2; cases hCn2)] at hCn2
    exact hCn2
  have hCapEq : cap = frameCap := by
    rw [SystemState.slotCapAt_of_object hCnPre] at hCap
    exact Option.some.inj (hLk.symm.trans hCap)
  subst hCapEq
  -- The post-state, key by key.
  have hObj : ∀ k, (∀ t, st.objects[k]? ≠ some (KernelObject.pageTable t)) → st'.objects[k]? =
      if k = frameSlot.cnode then
        some (.cnode (cn.insert frameSlot.slot (cap.withMapping
          (some { asid := args.asid, vaddr := args.vaddr, epoch := frame.mapEpoch + 1 }))))
      else if k = fid then some (.frame
        { frame with mapEpoch := frame.mapEpoch + 1, writeMode := frame.writeMode || args.perms.write, executeMode := frame.executeMode || args.perms.execute })
      else if k = rootId then some (.vspaceRoot
        (((root.withMappings (·.insert args.vaddr (frame.base, args.perms))).withEpochs
          (·.erase args.vaddr)).withEpochs (·.insert args.vaddr (frame.mapEpoch + 1))))
      else st.objects[k]? := by
    intro k hX
    by_cases h1 : k = frameSlot.cnode
    · subst h1; rw [if_pos rfl]; exact storeObject_objects_eq _ _ _ _ hI2 hS3
    rw [if_neg h1, storeObject_objects_ne _ _ _ _ _ h1 hI2 hS3]
    by_cases h2 : k = fid
    · subst h2; rw [if_pos rfl]; exact storeObject_objects_eq _ _ _ _ hIW hS2
    rw [if_neg h2, storeObject_objects_ne _ _ _ _ _ h2 hIW hS2, hWk k hX]
    by_cases h3 : k = rootId
    · subst h3; rw [if_pos rfl]; exact storeObject_objects_eq _ _ _ _ hI1 hS1
    rw [if_neg h3, storeObject_objects_ne _ _ _ _ _ h3 hI1 hS1, hNe1 _ h3 hX]
  have hTab' : ∀ (k : SeLe4n.ObjId) (t : PageTableObject),
      st.objects[k]? = some (KernelObject.pageTable t) →
      ∃ t', st'.objects[k]? = some (KernelObject.pageTable t') := by
    intro k t hT
    obtain ⟨t1, hT1⟩ := hTab1 k t hT
    have h1 : k ≠ frameSlot.cnode := fun e => by rw [e, hCnPre] at hT; cases hT
    have h2 : k ≠ fid := fun e => by rw [e, hFr] at hT; cases hT
    have h3 : k ≠ rootId := fun e => by rw [e, hRoot] at hT; cases hT
    have hTT : stT.objects[k]? = some (KernelObject.pageTable t1) := by
      rw [storeObject_objects_ne _ _ _ _ _ h3 hI1 hS1]; exact hT1
    rw [storeObject_objects_ne _ _ _ _ _ h1 hI2 hS3, storeObject_objects_ne _ _ _ _ _ h2 hIW hS2]
    rcases Architecture.writeSlotEntry_deep_objects (by decide) hIT hWr k with e | ⟨u, -, hu⟩
    · exact ⟨t1, by rw [e]; exact hTT⟩
    · exact ⟨_, hu⟩
  have hNT : ∀ (k : SeLe4n.ObjId) (o : KernelObject), st'.objects[k]? = some o →
      (∀ t, o ≠ KernelObject.pageTable t) →
      ∀ t, st.objects[k]? ≠ some (KernelObject.pageTable t) := fun k o h ho t ht => by
    obtain ⟨t', h'⟩ := hTab' k t ht
    rw [h] at h'; cases h'; exact ho t' rfl
  have hFW2 : Architecture.objectsFall stW st2 := Architecture.objectsFall_storeObject hIW hFrW hS2
    (fun _ h' => by cases h') (fun _ h' => by cases h')
  have hF2' : Architecture.objectsFall st2 st' := Architecture.objectsFall_storeObject hI2 hCnSt2 hS3
    (fun _ h' => by cases h') (fun _ h' => by cases h')
  have hTab : st'.asidPools = st.asidPools := by
    rw [storeObject_asidPools hS3, storeObject_asidPools hS2,
      show stW.asidPools = stT.asidPools by rw [Architecture.writeSlotEntry_ok_with hWr],
      storeObject_asidPools hS1,
      vspaceMapPageCheckedWithShootdownFromStatePerCore_asidPools _ _ _ _ _ hMap]
  -- WS-SX SX53.2 part 8: the step rewrites a CNode, a frame and a root, no pool.
  have hP' : ∀ k, st'.asidPoolAt? k = st.asidPoolAt? k := fun k => by
    unfold SystemState.asidPoolAt?
    by_cases hX : ∃ t, st.objects[k]? = some (KernelObject.pageTable t)
    · obtain ⟨t, hT⟩ := hX
      obtain ⟨t', hT'⟩ := hTab' k t hT
      rw [hT', hT]
    rw [hObj k (fun t h => hX ⟨t, h⟩)]
    by_cases h1 : k = frameSlot.cnode
    · subst h1; rw [if_pos rfl, hCnPre]
    rw [if_neg h1]
    by_cases h2 : k = fid
    · subst h2; rw [if_pos rfl, hFr]
    rw [if_neg h2]
    by_cases h3 : k = rootId
    · subst h3; rw [if_pos rfl, hRoot]
    rw [if_neg h3]
  refine SystemState.liveMappingsRecorded.of_step frameSlot args.asid args.vaddr frame.base
    args.perms (frame.mapEpoch + 1) ?_ ?_ ?_ ?_ (slotWitnessesNoMapping_of_notLive hW hCap hLive) ?_
    (.of_pools_eq hTab (SystemState.asidPoolView_congr hTab hP')) ?_ ?_ hL
  · intro rid r' v p perms e hR' _ hM hE'
    have hFall := Architecture.leafWordsFall_of_objectsFall (hFW2.trans hF2') rid
    have hEW : Architecture.leafEntryLive stW rid v e = true :=
      Architecture.leafEntryLive_of_fall hFall hE'
    have hMW := Architecture.leafTranslationAt?_of_fall hFall hM
    rw [hObj rid (hNT rid _ hR' (fun t h => by cases h))] at hR'
    by_cases h1 : rid = frameSlot.cnode
    · rw [if_pos h1] at hR'; cases hR'
    rw [if_neg h1] at hR'
    by_cases h2 : rid = fid
    · rw [if_pos h2] at hR'; cases hR'
    rw [if_neg h2] at hR'
    -- The root's store keeps its slots, so the map's leaf reads on through it.
    have hDT : ∀ r v, Architecture.leafDescriptorAt stT r v = Architecture.leafDescriptorAt stB r v :=
      fun r v => (Architecture.leafDescriptorAt_storeRoot_tables hI1 hAt1 (by rfl) rfl hS1 r v).trans
        (Architecture.leafDescriptorAt_of_objects_eq hO1 r v)
    rcases Architecture.writeSlotEntry_leafEntryLive hIT hTRT hWr hEW with
      ⟨hr, hj, he⟩ | ⟨hne, hET⟩
    · rw [if_pos hr] at hR'; cases hR'
      subst hr
      have hOffV : v.toNat % SeLe4n.pageBytes = 0 := by
        unfold Architecture.leafTranslationAt? at hMW
        by_cases hv : v.pageOffset = 0
        · exact hv
        · simp [hv] at hMW
      obtain rfl := Architecture.eq_of_leafEntryIndex_eq hAlV hOffV hj
      have hD1 : Architecture.leafDescriptorAt st1 rid args.vaddr =
          Architecture.userPageDescriptorValue frame.base args.perms :=
        (Architecture.leafDescriptorAt_of_objects_eq hO1 _ _).trans hDB
      have hLeafSet : Architecture.leafDescriptorAt stT rid args.vaddr ≠ 0 := by
        rw [hDT, hDB]; exact Architecture.userPageDescriptorValue_ne_zero _ _
      obtain ⟨hP, hTb⟩ := Architecture.leafWalkReady_of_descriptor hLeafSet
      have hDW := Architecture.leafDescriptorAt_writeSlotEntry_self hIT hP hTb hWr
      rw [hD1] at hDW
      have hX := Architecture.leafTranslationAt?_of_descriptor hAlV hDW
        (by simpa [SeLe4n.pageBytes] using hAlP) hBnd
      rw [hMW] at hX; cases hX
      exact .inl ⟨hAsid, rfl, rfl, rfl, he⟩
    · have hE1 := Architecture.leafEntryLive_of_fall
        (Architecture.leafWordsFall_of_objectsFall hF1T rid) hET
      have hEB := Architecture.leafEntryLive_of_fall
        (Architecture.leafWordsFall_of_objectsFall hFB1 rid) hE1
      have hE0 := vspaceMapPage_ok_leafEntryLive hW.1 hTR0 hB hEB
      have hM0 : Architecture.leafTranslationAt? st rid v = some (p, perms) := by
        rw [← hMW]
        refine Architecture.leafTranslationAt?_of_descriptor_eq ?_ |>.symm
        rw [Architecture.leafDescriptorAt_writeSlotEntry_ne hIT hTRT hWr hne, hDT,
          hKeepB rid v (fun ⟨a, b⟩ => hne ⟨a, b⟩)]
      by_cases h3 : rid = rootId
      · rw [if_pos h3] at hR'; cases hR'
        rw [h3] at hE0 hM0 ⊢
        exact .inr ⟨root, hRoot, rfl, hM0, hE0⟩
      · rw [if_neg h3] at hR'
        exact .inr ⟨r', hR', rfl, hM0, hE0⟩
  · have hAddr := CNode.slotAddressable_of_lookup cn _ _ hLk
    refine ⟨frameSlot, cap.withMapping
      (some { asid := args.asid, vaddr := args.vaddr, epoch := frame.mapEpoch + 1 }), fid,
      { frame with mapEpoch := frame.mapEpoch + 1, writeMode := frame.writeMode || args.perms.write, executeMode := frame.executeMode || args.perms.execute },
      ?_, ?_, ?_, rfl, FrameObject.modeAdmits_withMappingMode hMode hWx, ?_⟩
    · rw [SystemState.slotCapAt_eq_bind, hObj _ (fun t h => by rw [hCnPre] at h; cases h), if_pos rfl]
      exact CNode.lookup_insert_eq cn _ _ (CNode.slotsUnique_holds cn) hAddr
    · rw [← hTgt]; rfl
    · rw [hObj _ (fun t h => by rw [hFr] at h; cases h), if_neg (Ne.symm hCF), if_pos rfl]
    · simp [Capability.mapping, Capability.withMapping]
  · intro r c hr hc
    rw [SystemState.slotCapAt_eq_bind] at hc ⊢
    rw [hObj r.cnode (fun t h => by rw [h] at hc; simp [KernelObject.slotCap] at hc)]
    by_cases h1 : r.cnode = frameSlot.cnode
    · rw [if_pos h1]
      rw [h1, hCnPre] at hc
      have hs : frameSlot.slot ≠ r.slot := fun e => hr (by
        cases r; cases frameSlot; simp_all)
      show (cn.insert frameSlot.slot _).lookup r.slot = some c
      rw [CNode.lookup_insert_ne cn _ _ _ hs (CNode.slotsUnique_holds cn)]
      exact hc
    rw [if_neg h1]
    by_cases h2 : r.cnode = fid
    · rw [h2, hFr] at hc; cases hc
    rw [if_neg h2]
    by_cases h3 : r.cnode = rootId
    · rw [h3, hRoot] at hc; cases hc
    rw [if_neg h3]
    exact hc
  · intro k g hg
    rw [hObj k (fun t h => by rw [hg] at h; cases h)]
    by_cases h1 : k = frameSlot.cnode
    · rw [h1, hCnPre] at hg; cases hg
    rw [if_neg h1]
    by_cases h2 : k = fid
    · rw [if_pos h2]; rw [h2, hFr] at hg; cases hg; exact ⟨_, rfl, rfl, FrameObject.modeLe_withMappingMode hMode hWx⟩
    rw [if_neg h2]
    by_cases h3 : k = rootId
    · rw [h3, hRoot] at hg; cases hg
    rw [if_neg h3]
    exact ⟨g, hg, rfl, FrameObject.modeLe_refl _⟩
  · intro k t' sl c hT hc
    rw [hObj k (hNT k _ hT (fun t h => by cases h))] at hT
    by_cases h1 : k = frameSlot.cnode
    · rw [if_pos h1] at hT; cases hT
    rw [if_neg h1] at hT
    by_cases h2 : k = fid
    · rw [if_pos h2] at hT; cases hT
    rw [if_neg h2] at hT
    by_cases h3 : k = rootId
    · rw [if_pos h3] at hT; cases hT
    rw [if_neg h3] at hT
    exact .inr ⟨t', hT, hc⟩
  · intro _
    have hTR2 := tableRefsRecorded_storeKeepingSlots hTRW hIW
      (fun pt e => by rw [hFrW] at e; cases e) (fun R' h => by cases h) hS2
    exact tableRefsRecorded_storeKeepingSlots hTR2 hI2
      (fun pt e => by rw [hCnSt2] at e; cases e) (fun R' h => by cases h) hS3
  · intro hC
    have hCB := vspaceMapPage_preserves_clearTablesInvalid hW.1 hTR0 hC hB
    have hC1 : Architecture.clearTablesInvalid st1 :=
      Architecture.clearTablesInvalid_of_objects_eq hO1 hCB
    have hCW := Architecture.clearTablesInvalid_writeSlotEntry hIT hTRT
      (Architecture.clearTablesInvalid_storeRoot hI1 hS1 hC1) hWr
    have hC2 := Architecture.clearTablesInvalid_of_tablesKept hCW fun id t' ht' => by
      have hne : id ≠ fid := fun hx => by
        rw [hx, storeObject_objects_eq _ _ _ _ hIW hS2] at ht'; cases ht'
      rwa [storeObject_objects_ne _ _ _ _ _ hne hIW hS2] at ht'
    exact Architecture.clearTablesInvalid_of_tablesKept hC2 fun id t' ht' => by
      have hne : id ≠ frameSlot.cnode := fun hx => by
        rw [hx, storeObject_objects_eq _ _ _ _ hI2 hS3] at ht'; cases ht'
      rwa [storeObject_objects_ne _ _ _ _ _ hne hI2 hS3] at ht'

-- ============================================================================
-- §3  The address-space arms that remove a mapping or touch none
-- ============================================================================

/-- **An entry write whose leaf words only fall keeps the mappings recorded**:
it writes a root's top level or one table's entry, so every slot, frame, binding
and slot table is kept. -/
theorem liveMappingsRecorded_of_writeSlotEntry {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hInv : st.objects.invExt)
    (hF : ∀ rid, Architecture.leafWordsFall st st' rid)
    (hC : Architecture.clearTablesInvalid st → Architecture.clearTablesInvalid st')
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st'))
    (hL : st.liveMappingsRecorded) : st'.liveMappingsRecorded := by
  have hV := writeSlotEntry_vspaceObjectOnlyWrite hInv h
  refine SystemState.liveMappingsRecorded.of_shrink (fun rid r' hr => ?_)
    (SystemState.mappingRecordsKept.of_fwd
      (fun r cap hc _ => ⟨r, cap, (hV.slotCapAt r).trans hc, rfl, rfl⟩)
      (fun _ f hf => ⟨f, hV.keeps_frame hf, rfl, FrameObject.modeLe_refl _⟩))
    hV.threadSlotsDrawnFrom
    (fun a rid hl => ⟨by rw [writeSlotEntry_asidLookup hInv h] at hl; exact hl,
      by rw [(Architecture.writeSlotEntry_ghostsKept h).asidPools]⟩)
    (fun hT => Architecture.tableRefsRecorded_writeSlotEntry hInv hT h) hC hL
  obtain ⟨r, hr0, hEq⟩ := Architecture.writeSlotEntry_root_back hInv h hr
  exact ⟨r, hr0, by rw [← hEq], hF rid⟩

/-- **A store of one root that only loses translations and table slots keeps
the mappings recorded**: the root keeps its ASID, no slot or frame moves, and a
leaf read through a slot it keeps reads what it read before. -/
theorem liveMappingsRecorded_of_rootShrinkStore {st st' : SystemState} {rootId : SeLe4n.ObjId}
    {root root' : VSpaceRoot} (hRoot : st.objects[rootId]? = some (.vspaceRoot root))
    (hAt : st'.objects[rootId]? = some (.vspaceRoot root'))
    (hNe : ∀ k, k ≠ rootId → st'.objects[k]? = st.objects[k]?)
    (hAsid : root'.asid = root.asid)
    (hTF : Architecture.tablesFall root root') (hTS : ∀ s ∈ root'.tables, s ∈ root.tables)
    (hL : st.liveMappingsRecorded)
    (hA : SystemState.asidBindingsSub st st' := by asid_bindings_kept) :
    st'.liveMappingsRecorded := by
  have hFall : Architecture.objectsFall st st' := by
    refine ⟨fun id r' h => ?_, fun id t' h => ?_⟩
    · by_cases hk : id = rootId
      · subst hk; rw [hAt] at h; cases h; exact ⟨root, hRoot, hTF⟩
      · rw [hNe id hk] at h; exact ⟨r', h, Architecture.tablesFall.refl r'⟩
    · by_cases hk : id = rootId
      · rw [hk, hAt] at h; cases h
      · rw [hNe id hk] at h; exact ⟨t', h, Architecture.entriesFall.refl _⟩
  have hPT : ∀ (id : SeLe4n.ObjId) (t : PageTableObject),
      st.objects[id]? = some (.pageTable t) → st'.objects[id]? = some (.pageTable t) := by
    intro id t h
    have hk : id ≠ rootId := fun hx => by rw [hx, hRoot] at h; cases h
    rw [hNe id hk]; exact h
  refine SystemState.liveMappingsRecorded.of_shrink (fun rid r' hR => ?_)
    (SystemState.mappingRecordsKept.of_fwd (fun r cap hc _ => ?_) (fun fid f hf => ?_))
    (SystemState.threadSlotsDrawnFrom.of_key rootId hNe fun t' hT => by rw [hAt] at hT; cases hT)
    hA
    (fun hT => Architecture.tableRefsRecorded_of_views hT (fun id r' hr => ?_)
      (fun id pt hp => ⟨pt, hPT id pt hp, rfl⟩))
    (fun hC => Architecture.clearTablesInvalid_of_tablesKept hC fun id t' ht' => by
      have hk : id ≠ rootId := fun hx => by rw [hx, hAt] at ht'; cases ht'
      rwa [hNe id hk] at ht') hL
  · by_cases hk : rid = rootId
    · subst hk; rw [hAt] at hR; cases hR
      exact ⟨root, hRoot, hAsid, Architecture.leafWordsFall_of_objectsFall hFall _⟩
    · rw [hNe rid hk] at hR
      exact ⟨r', hR, rfl, Architecture.leafWordsFall_of_objectsFall hFall _⟩
  · refine ⟨r, cap, ?_, rfl, rfl⟩
    rw [SystemState.slotCapAt_eq_bind] at hc ⊢
    by_cases hk : r.cnode = rootId
    · rw [hk, hRoot] at hc; cases hc
    · rw [hNe _ hk]; exact hc
  · have hk : fid ≠ rootId := fun e => by subst e; rw [hRoot] at hf; cases hf
    exact ⟨f, (hNe fid hk).trans hf, rfl, FrameObject.modeLe_refl _⟩
  · by_cases hk : id = rootId
    · subst hk; rw [hAt] at hr; cases hr; exact ⟨root, hRoot, hTS⟩
    · rw [hNe id hk] at hr; exact ⟨r', hr, fun _ hs => hs⟩

/-- **One page-table unmap keeps the mappings recorded**: its root loses the
address's translation and epoch, and nothing else moves. -/
theorem vspaceUnmapPage_preserves_liveMappingsRecorded {asid : SeLe4n.ASID}
    {vaddr : SeLe4n.VAddr} {st st' : SystemState} (hW : teardownWellFormed st)
    (hL : st.liveMappingsRecorded)
    (h : Architecture.vspaceUnmapPage asid vaddr st = .ok ((), st')) :
    st'.liveMappingsRecorded := by
  unfold Architecture.vspaceUnmapPage at h
  cases hRes : Architecture.resolveAsidRoot st asid with
  | none => rw [hRes] at h; cases h
  | some pr =>
    obtain ⟨rootId, root⟩ := pr
    rw [hRes] at h
    simp only at h
    split at h
    · cases h
    generalize hUn : root.unmapPage vaddr = root' at h
    -- WS-SX SX53.3 part 3.5.2: the root's store, then the leaf entry's write,
    -- which keeps every object's kind.
    obtain ⟨s1, hS, hWE⟩ := Architecture.storeThenWriteEntry_ok h
    obtain ⟨-, hObj, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hRes
    have hT : root'.tables = root.tables := by rw [← hUn]; rfl
    have hTab : s1.asidPools = st.asidPools := (storeObject_asidPools hS).trans rfl
    have hPK := SystemState.poolsKeptFrom.storeObject_of_kind hS
      (show (Architecture.recordPhysicalWrites st _).objects[rootId]? = _ from hObj) rfl
    have hL1 := liveMappingsRecorded_of_rootShrinkStore hObj
      (storeObject_objects_eq (Architecture.recordPhysicalWrites st _) _ _ _ hW.1 hS)
      (fun k hk => storeObject_objects_ne (Architecture.recordPhysicalWrites st _) _ _ k _ hk
        hW.1 hS)
      (by rw [← hUn]; rfl)
      (Architecture.tablesFall_of_eq hT) (fun s hs => hT ▸ hs) hL
      (.of_pools_eq hTab (SystemState.asidPoolView_congr hTab (hPK hW.1).2))
    have hI1 := storeObject_preserves_objects_invExt (Architecture.recordPhysicalWrites st _) _ _ _
      hW.1 hS
    exact liveMappingsRecorded_of_writeSlotEntry hI1
      (Architecture.leafWordsFall_of_objectsFall (Architecture.objectsFall_writeSlotEntry_zero hI1 hWE))
      (fun hC => Architecture.clearTablesInvalid_writeSlotEntry_zero hI1 hC hWE) hWE hL1

/-- **The verified unmap the `.vspaceUnmap` arm runs writes the objects its
page-table erase does**: the flush, the shootdown round, the drain and the
instruction-cache broadcast write only TLB, shootdown and cache state. -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_objects
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (st st' : SystemState)
    (hStep : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) :
    ∃ stU, Architecture.vspaceUnmapPage asid vaddr st = .ok ((), stU) ∧
      st'.objects = stU.objects := by
  unfold Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast at hStep
  cases hK : Architecture.vspaceUnmapPageWithShootdownPerCore ec asid vaddr st with
  | error e =>
    rw [(Architecture.withIcacheBroadcast_error_iff _ _ st e).mpr hK] at hStep
    cases hStep
  | ok pr =>
    obtain ⟨u, stK⟩ := pr; cases u
    obtain ⟨hObjsK, -⟩ := Architecture.withIcacheBroadcast_frame hK hStep
    unfold Architecture.vspaceUnmapPageWithShootdownPerCore at hK
    cases hS : Architecture.vspaceUnmapPageWithShootdown ec asid vaddr st with
    | error e => rw [hS] at hK; cases hK
    | ok pr2 =>
      obtain ⟨u2, stS⟩ := pr2; cases u2
      rw [hS] at hK
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hK
      subst hK
      unfold Architecture.vspaceUnmapPageWithShootdown at hS
      cases hF : Architecture.vspaceUnmapPageWithFlush asid vaddr st with
      | error e => rw [hF] at hS; cases hS
      | ok pr3 =>
        obtain ⟨u3, stF⟩ := pr3; cases u3
        rw [hF] at hS
        simp only [Architecture.withShootdownRound_total, Except.ok.injEq, Prod.mk.injEq,
          true_and] at hS
        subst hS
        unfold Architecture.vspaceUnmapPageWithFlush at hF
        cases hU : Architecture.vspaceUnmapPage asid vaddr st with
        | error e => rw [hU] at hF; cases hF
        | ok pr4 =>
          obtain ⟨u4, stU⟩ := pr4; cases u4
          rw [hU] at hF
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hF
          subst hF
          exact ⟨stU, rfl, hObjsK⟩

/-- **The `.vspaceUnmap` arm keeps the mappings recorded**: it removes one
translation and its epoch, and records nothing a slot reads. -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_liveMappingsRecorded
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (st st' : SystemState) (hW : teardownWellFormed st) (hL : st.liveMappingsRecorded)
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : st'.liveMappingsRecorded := by
  obtain ⟨stU, hU, hO⟩ := vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_objects ec asid vaddr
    st st' h
  exact SystemState.liveMappingsRecorded.of_objects_eq hO
    (.of_objects_eq ((vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_asidPools ec asid vaddr h).trans
      (vspaceUnmapPage_asidPools asid vaddr hU).symm) hO)
    (vspaceUnmapPage_preserves_liveMappingsRecorded hW hL hU)

/-- **The `.vspaceUnifyInstruction` arm keeps the mappings recorded**: a cache
operation, it writes no object. -/
theorem vspaceUnifyInstructionPage_preserves_liveMappingsRecorded {asid : SeLe4n.ASID}
    {vaddr : SeLe4n.VAddr} {st st' : SystemState} (hL : st.liveMappingsRecorded)
    (h : Architecture.vspaceUnifyInstructionPage asid vaddr st = .ok ((), st')) :
    st'.liveMappingsRecorded :=
  SystemState.liveMappingsRecorded.of_objects_eq (Architecture.vspaceUnifyInstructionPage_frame h).1
    (.of_objects_eq (Architecture.vspaceUnifyInstructionPage_frame h).2.1
      (Architecture.vspaceUnifyInstructionPage_frame h).1) hL

/-- **The `.pageTableMap` arm keeps the mappings recorded.**  The table's store
writes its install record and keeps its entries; the root's adds one slot
naming that table, whose every entry is invalid while it was installed nowhere
(`clearTablesInvalid`), so a leaf read through the new slot reads no valid
entry; the parent entry's write is above the leaves.  No slot, frame or binding
moves. -/
theorem pageTableMap_preserves_liveMappingsRecorded {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hL : st.liveMappingsRecorded)
    (h : Architecture.pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    st'.liveMappingsRecorded := by
  obtain ⟨table, root, level, st1, st2, hT, hR, hNI, -, -, hLvl, hS1, hS2, hW⟩ :=
    Architecture.pageTableMap_ok tableId rootId vaddr st st' h
  have hTo := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT
  have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
  have hNone : table.installedIn = none := by simp [PageTableObject.installedIn, hNI]
  have hSome : ∀ r l i, (table.installedAt r l i).installedIn = some (PageTableInstall.ofNat r l i) := by
    intro r l i
    simp [PageTableObject.installedIn, PageTableObject.installedAt, PageTableInstall.ofNat]
  have hNe : rootId ≠ tableId := fun e => by subst e; rw [hTo] at hRo; cases hRo
  have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hS1
  have hAt1 := storeObject_objects_eq _ _ _ _ hObjInv hS1
  have hNe1 : ∀ k, k ≠ tableId → st1.objects[k]? = st.objects[k]? := fun k hk =>
    storeObject_objects_ne _ _ _ _ _ hk hObjInv hS1
  have hR1 : st1.objects[rootId]? = some (.vspaceRoot root) := (hNe1 _ hNe).trans hRo
  -- The table's store: its entries kept, its record written.
  have hFall1 : Architecture.objectsFall st st1 :=
    Architecture.objectsFall_storeObject hObjInv hTo hS1 (fun _ h' => by cases h')
      (fun t' h' => by cases h'; exact ⟨table, rfl, Architecture.entriesFall.refl _⟩)
  have hL1 : st1.liveMappingsRecorded := by
    refine SystemState.liveMappingsRecorded.of_shrink (fun rid r' hr => ?_)
      (SystemState.mappingRecordsKept.of_fwd (fun r cap hc _ => ⟨r, cap, ?_, rfl, rfl⟩)
        (fun fid f hf => ?_))
      (SystemState.threadSlotsDrawnFrom.of_key tableId hNe1 fun t' hT' => by
        rw [hAt1] at hT'; cases hT')
      (.of_pools_eq (storeObject_asidPools hS1)
        ((SystemState.poolsKeptFrom.storeObject_of_kind (old := .pageTable table) hS1 hTo
          rfl).asidPoolView (storeObject_asidPools hS1) hObjInv))
      (fun hTR rid R s hr hs => ?_)
      (fun hC => Architecture.clearTablesInvalid_of_detachedKept hC fun id t' ht' hn => ?_) hL
    · have hk : rid ≠ tableId := fun e => by rw [e, hAt1] at hr; cases hr
      rw [hNe1 rid hk] at hr
      exact ⟨r', hr, rfl, Architecture.leafWordsFall_of_objectsFall hFall1 _⟩
    · rw [SystemState.slotCapAt_eq_bind] at hc ⊢
      by_cases hk : r.cnode = tableId
      · rw [hk, hTo] at hc; simp [KernelObject.slotCap] at hc
      · rw [hNe1 _ hk]; exact hc
    · have hk : fid ≠ tableId := fun e => by rw [e, hTo] at hf; cases hf
      exact ⟨f, (hNe1 fid hk).trans hf, rfl, FrameObject.modeLe_refl _⟩
    · have hk : rid ≠ tableId := fun e => by rw [e, hAt1] at hr; cases hr
      rw [hNe1 rid hk] at hr
      obtain ⟨pt, hpt, hi⟩ := hTR rid R s hr hs
      have hs' : s.table ≠ tableId := fun e => by
        rw [e, hTo] at hpt; cases hpt; rw [hNone] at hi; cases hi
      exact ⟨pt, (hNe1 _ hs').trans hpt, hi⟩
    · have hk : id ≠ tableId := fun e => by
        rw [e, hAt1] at ht'; cases ht'; rw [hSome] at hn; cases hn
      exact ⟨t', (hNe1 id hk).symm.trans ht', hn, rfl⟩
  -- The root's store: one slot added, naming the table.
  have hI1' : (Architecture.recordPhysicalWrites st1 (Architecture.slotStore? st1
      (root.withTableSlot level (PageTableSlot.indexOf level vaddr) tableId) level
      (PageTableSlot.indexOf level vaddr)).toList).objects.invExt := by
    rw [Architecture.recordPhysicalWrites_objects]; exact hI1
  have hI2 := storeObject_preserves_objects_invExt _ _ _ _ hI1' hS2
  have hAt2 := storeObject_objects_eq _ _ _ _ hI1' hS2
  have hNe2 : ∀ k, k ≠ rootId → st2.objects[k]? = st1.objects[k]? := fun k hk =>
    (storeObject_objects_ne _ _ _ _ _ hk hI1' hS2).trans (by rw [Architecture.recordPhysicalWrites_objects])
  have hT2 : st2.objects[tableId]? = some (.pageTable (table.installedAt rootId level
      (PageTableSlot.indexOf level vaddr))) := (hNe2 _ hNe.symm).trans hAt1
  have hF2 : ∀ rid, Architecture.leafWordsFall st1 st2 rid := fun rid =>
    (Architecture.leafWordsFall_of_objectsFall (Architecture.objectsFall_of_objects
      fun id o h => by rwa [Architecture.recordPhysicalWrites_objects] at h) rid).trans
      (Architecture.leafWordsFall_of_slotAdded hI1'
        (by rw [Architecture.recordPhysicalWrites_objects]; exact hR1)
        (fun t ht => by
          rw [Architecture.recordPhysicalWrites_objects, hAt1] at ht; cases ht
          exact hL.2.2.2 tableId table hTo hNone) hS2 rid)
  have hL2 : st2.liveMappingsRecorded := by
    refine SystemState.liveMappingsRecorded.of_shrink (fun rid r' hr => ?_)
      (SystemState.mappingRecordsKept.of_fwd (fun r cap hc _ => ⟨r, cap, ?_, rfl, rfl⟩)
        (fun fid f hf => ?_))
      (SystemState.threadSlotsDrawnFrom.of_key rootId hNe2 fun t' hT' => by
        rw [hAt2] at hT'; cases hT')
      (.of_pools_eq ((storeObject_asidPools hS2).trans rfl)
        ((SystemState.poolsKeptFrom.storeObject_of_kind (old := .vspaceRoot root) hS2
          (by rw [Architecture.recordPhysicalWrites_objects]; exact hR1) rfl).asidPoolView
          ((storeObject_asidPools hS2).trans rfl) hI1'))
      (fun hTR rid R s hr hs => ?_)
      (fun hC => Architecture.clearTablesInvalid_of_tablesKept hC fun id t' ht' => by
        have hk : id ≠ rootId := fun e => by rw [e, hAt2] at ht'; cases ht'
        rwa [hNe2 id hk] at ht') hL1
    · by_cases hk : rid = rootId
      · subst hk; rw [hAt2] at hr; cases hr
        exact ⟨root, hR1, rfl, hF2 _⟩
      · rw [hNe2 rid hk] at hr; exact ⟨r', hr, rfl, hF2 _⟩
    · rw [SystemState.slotCapAt_eq_bind] at hc ⊢
      by_cases hk : r.cnode = rootId
      · rw [hk, hR1] at hc; simp [KernelObject.slotCap] at hc
      · rw [hNe2 _ hk]; exact hc
    · have hk : fid ≠ rootId := fun e => by rw [e, hR1] at hf; cases hf
      exact ⟨f, (hNe2 fid hk).trans hf, rfl, FrameObject.modeLe_refl _⟩
    · by_cases hk : rid = rootId
      · subst hk; rw [hAt2] at hr; cases hr
        simp only [VSpaceRoot.withTableSlot, List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | rfl
        · obtain ⟨pt, hpt, hi⟩ := hTR _ root s hR1 hs
          have hs' : s.table ≠ rid := fun e => by rw [e, hR1] at hpt; cases hpt
          exact ⟨pt, (hNe2 _ hs').trans hpt, hi⟩
        · exact ⟨_, hT2, hSome _ _ _⟩
      · rw [hNe2 rid hk] at hr
        obtain ⟨pt, hpt, hi⟩ := hTR rid R s hr hs
        have hs' : s.table ≠ rootId := fun e => by rw [e, hR1] at hpt; cases hpt
        exact ⟨pt, (hNe2 _ hs').trans hpt, hi⟩
  -- The parent entry's write: above the leaves.
  have hl : level ≠ 4 := by
    obtain ⟨h3, -, -⟩ := Architecture.missingLevel?_some hLvl; omega
  exact liveMappingsRecorded_of_writeSlotEntry hI2
    (fun rid => Architecture.writeSlotEntry_leafWordsFall_of_ne_leaf hI2 hL2.2.2.1 hl hW rid)
    (fun hC => Architecture.clearTablesInvalid_writeSlotEntry hI2 hL2.2.2.1 hC hW) hW hL2

/-- **WS-SX SX53.2 part 3: a root stored over a root keeps the mappings
recorded when it holds no mapping epoch**: every other key keeps its object or
(WS-SX SX53.2 part 8) holds a pool object over a pool object, the key held a
root (so no capability's slot and no frame), and the new root adds no live
mapping, and every binding after the step to another root was one before it.
What the ASID assign is: it binds one ASID in its pool object, to a root no
ASID names, which holds no epoch (`asidBindingsConsistent`), and stores that
root with the ASID. -/
theorem liveMappingsRecorded_of_epochlessRootStore {st st' : SystemState} {k : SeLe4n.ObjId}
    {root root' : VSpaceRoot} (hPre : st.objects[k]? = some (.vspaceRoot root))
    (hK : st'.objects[k]? = some (.vspaceRoot root'))
    (hNe : ∀ j, j ≠ k → st'.objects[j]? = st.objects[j]? ∨
      ((∃ p, st.objects[j]? = some (.asidPool p)) ∧ ∃ p', st'.objects[j]? = some (.asidPool p')))
    (hNoTables : root'.tables = [])
    (hA : ∀ (a : SeLe4n.ASID) (rid : SeLe4n.ObjId), st'.asidLookup a = some rid → rid ≠ k →
      st.asidLookup a = some rid)
    (h : st.liveMappingsRecorded) : st'.liveMappingsRecorded := by
  have hPost : ∀ j o, j ≠ k → st'.objects[j]? = some o → o.objectType ≠ .asidPool →
      st.objects[j]? = some o := by
    intro j o hj hO hT
    rcases hNe j hj with e | ⟨-, p', hp'⟩
    · rw [← e]; exact hO
    · rw [hp'] at hO; cases hO; exact (hT rfl).elim
  have hPre' : ∀ j o, j ≠ k → st.objects[j]? = some o → o.objectType ≠ .asidPool →
      st'.objects[j]? = st.objects[j]? := by
    intro j o hj hO hT
    rcases hNe j hj with e | ⟨⟨p, hp⟩, -⟩
    · exact e
    · rw [hp] at hO; cases hO; exact (hT rfl).elim
  have hFall : Architecture.objectsFall st st' := by
    refine ⟨fun id r' hr => ?_, fun id t' ht => ?_⟩
    · by_cases hk : id = k
      · subst hk; rw [hK] at hr; cases hr
        exact ⟨root, hPre, fun l i hp => by rw [hNoTables] at hp; cases hp⟩
      · exact ⟨r', hPost id _ hk hr (by simp [KernelObject.objectType]),
          Architecture.tablesFall.refl _⟩
    · have hk : id ≠ k := fun e => by rw [e, hK] at ht; cases ht
      exact ⟨t', hPost id _ hk ht (by simp [KernelObject.objectType]),
        Architecture.entriesFall.refl _⟩
  have hPT : ∀ (id : SeLe4n.ObjId) (t : PageTableObject),
      st.objects[id]? = some (.pageTable t) → st'.objects[id]? = some (.pageTable t) := by
    intro id t ht
    have hk : id ≠ k := fun e => by rw [e, hPre] at ht; cases ht
    rw [hPre' id _ hk ht (by simp [KernelObject.objectType])]; exact ht
  refine ⟨fun rid root0 v p perms e hR hB hM hE => ?_, fun tid t s cap hT hc => ?_,
    Architecture.tableRefsRecorded_of_views h.2.2.1 (fun id r' hr => ?_)
      (fun id pt hp => ⟨pt, hPT id pt hp, rfl⟩),
    Architecture.clearTablesInvalid_of_tablesKept h.2.2.2 fun id t' ht' => by
      have hk : id ≠ k := fun e => by rw [e, hK] at ht'; cases ht'
      exact hPost id _ hk ht' (by simp [KernelObject.objectType])⟩
  rotate_left
  · by_cases hr : tid = k
    · subst hr; rw [hK] at hT; cases hT
    · exact h.2.1 tid t s cap (hPost tid _ hr hT (by simp [KernelObject.objectType])) hc
  · by_cases hk : id = k
    · subst hk; rw [hK] at hr; cases hr
      exact ⟨root, hPre, fun s hs => by rw [hNoTables] at hs; cases hs⟩
    · exact ⟨r', hPost id _ hk hr (by simp [KernelObject.objectType]), fun _ hs => hs⟩
  by_cases hr : rid = k
  · subst hr
    rw [Architecture.leafEntryLive_of_no_tables hK hNoTables] at hE; cases hE
  · have hR0 := hPost rid _ hr hR (by simp [KernelObject.objectType])
    obtain ⟨r, cap, fid, f, hc, ht, hf, hb, hq, hm⟩ := h.1 rid root0 v p perms e hR0
      (hA _ _ hB hr)
      (Architecture.leafTranslationAt?_of_fall (Architecture.leafWordsFall_of_objectsFall hFall rid) hM)
      (Architecture.leafEntryLive_of_fall
        (Architecture.leafWordsFall_of_objectsFall hFall rid) hE)
    have hcK : r.cnode ≠ k := by
      intro hx
      rw [SystemState.slotCapAt_eq_bind, hx, hPre] at hc
      simp [KernelObject.slotCap] at hc
    have hfK : fid ≠ k := by intro hx; rw [hx, hPre] at hf; cases hf
    refine ⟨r, cap, fid, f, ?_, ht,
      (hPre' fid _ hfK hf (by simp [KernelObject.objectType])).trans hf, hb, hq, hm⟩
    have hcE : st'.objects[r.cnode]? = st.objects[r.cnode]? := by
      rcases hNe r.cnode hcK with e | ⟨⟨p0, hp⟩, -⟩
      · exact e
      · rw [SystemState.slotCapAt_eq_bind, hp] at hc
        simp [KernelObject.slotCap] at hc
    rw [SystemState.slotCapAt_eq_bind, hcE, ← SystemState.slotCapAt_eq_bind]
    exact hc

/-! ## The reset

The reset writes only the free index of the invoked capability, which keeps
its target and its record. -/

end SeLe4n.Kernel
