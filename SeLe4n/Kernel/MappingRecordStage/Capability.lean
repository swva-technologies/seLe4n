-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.MappingRecordStage.Basic
import SeLe4n.Kernel.Capability.Invariant.Preservation.SetSpaceMappingRecords
import SeLe4n.Kernel.Capability.Invariant.Preservation.Bookkeeping
import SeLe4n.Kernel.KernelRecords.Frame
import SeLe4n.Kernel.MappingCoverageLifecycle

/-! # The capability and VSpace arms keep the mappings recorded

The copy, mint, move and reply-cap mint, the reset, the VSpace map, unmap and
instruction-page unify, the page-table install and removal, the finalising
revocation, the zombie delete and the thread-space set are proven to keep the
mappings recorded at the operation (`Kernel/MappingRecordPreservation.lean`,
`Capability/Invariant/Preservation/{MappingRecords,SetSpaceMappingRecords}.lean`).
Here each is a `MappingStage`.

The map, the unmap, the deletes and the space set read two facts besides the
store's table invariant: the capability invariants and the teardown's
well-formedness (`MappingArmPremises`).  An entry reads them off the state it
starts from and carries them across the register writes it makes before the
arm (`MappingArmPremises.updateTcb`, `MappingArmPremises.of_tables_eq`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Model.SystemState (MappingStage)

/-- **What the delete-chain, set-space, VSpace and retype arms read besides**:
the capability invariants, the teardown's well-formedness, and the bookkeeping's
agreement with the objects (the retype arm's carves read their ids' freshness
off it, `SystemState.retypeReady`). -/
structure MappingArmPremises (st : SystemState) : Prop where
  caps : capabilityInvariantBundle st
  teardown : teardownWellFormed st
  bookkeeping : st.bookkeepingAgrees
  /-- The machine's physical-address width fits a page descriptor's output
  address, so a map's descriptor reads back the frame it names. -/
  width : st.physicalAddressWidthWithinBound

namespace MappingArmPremises

variable {st st' : SystemState}

theorem objInv (P : MappingArmPremises st) : st.objects.invExt :=
  objects_invExt_of_capabilityInvariantBundle st P.caps

/-- **The retype arm's premise**: the store's table invariant, the
bookkeeping's agreement and the derivation tree's shape, all read off the
arms' premises. -/
theorem retypeReady (P : MappingArmPremises st) : st.retypeReady :=
  ⟨P.objInv, P.bookkeeping, P.caps.2.2.2.2.2.2.2⟩

/-- A state with the same objects, derivation tree, ASID table and bookkeeping
ghosts. -/
theorem of_tables_eq (P : MappingArmPremises st) (hO : st'.objects = st.objects)
    (hC : st'.cdt = st.cdt) (hA : st'.asidPools = st.asidPools)
    (hW : st'.machine.physicalAddressWidth = st.machine.physicalAddressWidth)
    (hG : SystemState.ghostsKept st' st := by ghosts_kept) : MappingArmPremises st' :=
  ⟨capabilityInvariantBundle_of_objects_and_cdt_eq P.caps hO hC,
    teardownWellFormed_of_tables_eq hO hA P.teardown,
    ((SystemState.MappingStage.of_objects_eq hO hG) P.objInv).2.2 P.bookkeeping,
    P.width.of_eq hW⟩

/-- One thread's record rewritten, its space slots kept: a register write. -/
theorem updateTcb (P : MappingArmPremises st) (tid : SeLe4n.ThreadId) (f : TCB → TCB)
    (hf : ∀ t, (f t).spaceCells = t.spaceCells ∧ (f t).spaceLinks = t.spaceLinks ∧
      (f t).boundNotificationCode = t.boundNotificationCode := by
      intro _; exact ⟨rfl, rfl, rfl⟩)
    (hW : ∀ t, (f t).taintWords = t.taintWords := by taint_words_kept) :
    MappingArmPremises (st.updateTcb tid f) := by
  have hI := P.objInv
  have hI' := SystemState.updateTcb_preserves_objects_invExt st tid f hI
  refine ⟨capabilityInvariantBundle_of_kindPreserving P.caps (SystemState.updateTcb_cdt _ _ _) hI'
    (SystemState.updateTcb_kindPreservingWrite st tid f hI hf hW), ?_,
    P.bookkeeping.of_kept (.of_kindPreserving
      (SystemState.updateTcb_kindPreservingWrite st tid f hI hf hW)),
    P.width.of_eq (by unfold SystemState.updateTcb; split <;> rfl)⟩
  refine teardownWellFormed_of_roots_eq hI'
    ((SystemState.updateTcb_kindPreservingWrite st tid f hI hf hW).ghosts.asidLookup hI)
    (fun oid r => ?_) P.teardown
  by_cases hk : tid.toObjId = oid
  · subst hk
    cases hT : st.getTcb? tid with
    | none => rw [SystemState.updateTcb_eq_self_of_none hT]
    | some t =>
      rw [SystemState.updateTcb_eq_of_some hT, (SystemState.getTcb?_eq_some_iff st tid t).mp hT]
      rw [ObjectStore.getElem?_insert_self st.objects tid.toObjId _ hI]
      constructor <;> intro e <;> cases e
  · rw [SystemState.updateTcb_objects_ne _ _ _ _ hk hI]

/-- **The premises from the kernel's invariants**: the capability invariants are
a `proofLayerInvariantBundle` conjunct, and the teardown's well-formedness is the
first of the records every kernel entry carries (`kernelRecordsSound`, which the
started boot installs and every entry keeps), and the bookkeeping's agreement is
the bundle's `bookkeepingAgrees` conjunct. -/
theorem of_kernelRecordsSound (hB : Architecture.proofLayerInvariantBundle st)
    (hR : st.kernelRecordsSound) : MappingArmPremises st :=
  ⟨hB.2.1, hR.1, hB.bookkeepingAgrees, hR.2.2.2⟩

end MappingArmPremises

/-! ### The slot-writing arms -/

theorem cspaceCopy_mappingStage {src dst : CSpaceAddr} {mask : AccessRightSet} {st st' : SystemState}
    (hC : capabilityInvariantBundle st) (h : cspaceCopy src dst mask st = .ok ((), st')) :
    MappingStage st st' :=
  MappingStage.of_preserves (fun _ => objects_invExt_of_capabilityInvariantBundle _
      (cspaceCopy_preserves_capabilityInvariantBundle st st' src dst mask hC h))
    (fun hI hL => cspaceCopy_preserves_liveMappingsRecorded hI hL h)
    fun hI hB => cspaceCopy_preserves_bookkeepingAgrees hI hB h

theorem cspaceMintWithCdt_mappingStage {src dst : CSpaceAddr} {rights : AccessRightSet}
    {badge : Option SeLe4n.Badge} {st st' : SystemState} (hC : capabilityInvariantBundle st)
    (h : cspaceMintWithCdt src dst rights badge st = .ok ((), st')) : MappingStage st st' :=
  MappingStage.of_preserves (fun _ => objects_invExt_of_capabilityInvariantBundle _
      (cspaceMintWithCdt_preserves_capabilityInvariantBundle st st' src dst rights badge hC h))
    (fun hI hL => cspaceMintWithCdt_preserves_liveMappingsRecorded hI hL h)
    fun hI hB => cspaceMintWithCdt_preserves_bookkeepingAgrees hI hB h

theorem cspaceMove_mappingStage {src dst : CSpaceAddr} {st st' : SystemState}
    (hC : capabilityInvariantBundle st) (h : cspaceMove src dst st = .ok ((), st')) :
    MappingStage st st' :=
  MappingStage.of_preserves (fun _ => objects_invExt_of_capabilityInvariantBundle _
      (cspaceMove_preserves_capabilityInvariantBundle st st' src dst hC h))
    (fun hI hL => cspaceMove_preserves_liveMappingsRecorded hI hL h)
    fun hI hB => cspaceMove_preserves_bookkeepingAgrees hI hB h

theorem mintReplyCapWithCdt_mappingStage {src dst : CSpaceAddr} {st st' : SystemState}
    (hC : capabilityInvariantBundle st) (h : mintReplyCapWithCdt src dst st = .ok ((), st')) :
    MappingStage st st' :=
  MappingStage.of_preserves (fun _ => objects_invExt_of_capabilityInvariantBundle _
      (mintReplyCapWithCdt_preserves_capabilityInvariantBundle st st' src dst hC h))
    (fun hI hL => mintReplyCapWithCdt_preserves_liveMappingsRecorded hI hL h)
    fun hI hB => mintReplyCapWithCdt_preserves_bookkeepingAgrees hI hB h

/-! ### The VSpace and page-table arms -/

/-- The map writes the root, tags the frame and the root's epoch, and records
the mapping on the capability that made it: each a store. -/
theorem vspaceMapFromFrameCap_objects_invExt {tid : SeLe4n.ThreadId} {ec : Concurrency.CoreId}
    {args : Architecture.SyscallArgDecode.VSpaceMapArgs} {st st' : SystemState}
    (hI : st.objects.invExt) (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) :
    st'.objects.invExt := by
  obtain ⟨_, _, _, st1, _, _, _, _, _, hMap, epoch, st2, hT, hRec⟩ :=
    vspaceMapFromFrameCap_ok tid ec args st st' h
  have hI1 := (vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_frame _ _ _ _ _ st st1 hI
    hMap).1
  have hI2 := (tagFrameMapping_ok_frame _ _ _ st1 st2 epoch hI1 hT).1
  obtain ⟨_, _, -, -, hS⟩ := cspaceRecordFrameMapping_ok_decompose _ _ st2 st' hRec
  exact storeObject_preserves_objects_invExt _ _ _ _ hI2 hS

/-- The map writes the root through a store, then TLB, shootdown and fill state
alone: no ghost moves after the store. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_ghosts
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions) (st st' : SystemState)
    (hStep : Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec asid vaddr
      paddr perms st = .ok ((), st')) :
    ∃ stB, Architecture.vspaceMapPage asid vaddr paddr perms st = .ok ((), stB) ∧
      SystemState.ghostsKept st' stB := by
  unfold Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore at hStep
  cases hS : Architecture.vspaceMapPageCheckedWithShootdownFromState ec asid vaddr paddr
      perms st with
  | error e => rw [hS] at hStep; cases hStep
  | ok pr =>
    obtain ⟨u, stM⟩ := pr; cases u
    rw [hS] at hStep
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
    have hTail : SystemState.ghostsKept st' stM := by
      subst hStep
      unfold Architecture.tlbFillOnCore Architecture.drainInitiatorPerCoreView
      split
      · exact ⟨rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun h => ⟨h, fun _ => rfl⟩⟩
      · unfold Architecture.tlbInsertOnCore
        split <;> exact ⟨rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun h => ⟨h, fun _ => rfl⟩⟩
    unfold Architecture.vspaceMapPageCheckedWithShootdownFromState at hS
    dsimp only at hS
    cases hF : Architecture.vspaceMapPageCheckedWithFlushFromState asid vaddr paddr perms st with
    | error e => rw [hF] at hS; cases hS
    | ok pr2 =>
      obtain ⟨u2, stF⟩ := pr2; cases u2
      rw [hF] at hS
      simp only at hS
      have hRound : SystemState.ghostsKept stM stF := by
        split at hS
        · rw [Architecture.withShootdownRound_total] at hS
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
          subst hS
          exact ⟨rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun h => ⟨h, fun _ => rfl⟩⟩
        · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
          subst hS; exact .refl _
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
              exact ⟨stB, rfl, hTail.trans (hRound.trans ⟨rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun h => ⟨h, fun _ => rfl⟩⟩)⟩

/-- The entry write is a store over an object of its kind, or nothing. -/
theorem writeSlotEntry_preserves_bookkeepingAgrees {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hB : st.bookkeepingAgrees)
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st')) :
    st'.bookkeepingAgrees := by
  rcases Architecture.writeSlotEntry_cases h with rfl | ⟨_, -, hR, hS⟩ | ⟨_, -, -, hT, hS⟩
  · exact hB
  · exact storeObject_preserves_bookkeepingAgrees_of_some hB hObjInv hS hR
  · exact storeObject_preserves_bookkeepingAgrees_of_some hB hObjInv hS hT

/-- The page-table write the map makes is a store, then (WS-SX SX53.3 part
3.5.2) the write of the page's leaf entry. -/
theorem vspaceMapPage_preserves_bookkeepingAgrees {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hB : st.bookkeepingAgrees)
    (h : Architecture.vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    st'.bookkeepingAgrees := by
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
      · cases hMp : root.mapPageFresh (Architecture.leafDescriptorAt st rootId vaddr) vaddr paddr
            perms with
        | none => rw [hMp] at h; cases h
        | some root' =>
          rw [hMp] at h
          simp only at h
          obtain ⟨s1, hS, hWE⟩ := Architecture.storeThenWriteEntry_ok h
          have hB1 := storeObject_preserves_bookkeepingAgrees_of_some
            (st := Architecture.recordPhysicalWrites st _) (hB.of_objects_ghosts rfl ⟨rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun h => ⟨h, fun _ => rfl⟩⟩) hObjInv hS
            (Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hRes).2.1
          exact writeSlotEntry_preserves_bookkeepingAgrees
            (storeObject_preserves_objects_invExt (Architecture.recordPhysicalWrites st _) _ _ _
              hObjInv hS) hB1 hWE

/-- **The map keeps the agreement**: the root's store, the frame's and the
root's epoch stores, and the record on the capability are each a store, and
the leaf entry's writes a store over a table. -/
theorem vspaceMapFromFrameCap_preserves_bookkeepingAgrees {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {args : Architecture.SyscallArgDecode.VSpaceMapArgs}
    {st st' : SystemState} (hI : st.objects.invExt) (hB : st.bookkeepingAgrees)
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) : st'.bookkeepingAgrees := by
  obtain ⟨_, _, _, st1, _, _, _, _, _, hMap, epoch, st2, hT, hRec⟩ :=
    vspaceMapFromFrameCap_ok tid ec args st st' h
  have hI1 := (vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_frame _ _ _ _ _ st st1 hI
    hMap).1
  obtain ⟨stB, hMB, hG⟩ := vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_ghosts _ _ _ _ _
    st st1 hMap
  obtain ⟨stB', hMB', hO⟩ := vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_objects _ _ _ _ _
    st st1 hMap
  rw [hMB] at hMB'
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hMB'
  subst hMB'
  have hB1 := (vspaceMapPage_preserves_bookkeepingAgrees hI hB hMB).of_objects_ghosts hO hG
  obtain ⟨f, rootId, root, st3, stW, -, hRo, -, -, -, h1, hW, h2, hI3, hIW, hFW⟩ :=
    tagFrameMapping_ok_objects _ _ _ hI1 hT
  have hB2 := storeObject_preserves_bookkeepingAgrees _ _ _ _
    (writeSlotEntry_preserves_bookkeepingAgrees hI3
      (storeObject_preserves_bookkeepingAgrees_of_some hB1 hI1 h1 hRo) hW) hIW h2
      (by rw [hFW]; rfl)
  obtain ⟨cn, _, hCn, -, hS⟩ := cspaceRecordFrameMapping_ok_decompose _ _ st2 st' hRec
  exact storeObject_preserves_bookkeepingAgrees_of_some hB2
    (storeObject_preserves_objects_invExt _ _ _ _ hIW h2) hS
    ((SystemState.getCNode?_eq_some_iff st2 _ cn).mp hCn)

/-- **The unmap keeps the agreement**: it writes the root as a root
(`unmapPageState`), and no ghost. -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_bookkeepingAgrees
    {ec : Concurrency.CoreId} {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (hI : st.objects.invExt) (hB : st.bookkeepingAgrees)
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : st'.bookkeepingAgrees := by
  obtain ⟨-, hW, -⟩ := vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_frame ec asid vaddr st st'
    hI h
  obtain ⟨-, -, -, -, e⟩ := vspaceUnmap_ok_unmapPageState h
  exact hB.of_vspaceObjectOnlyWrite hW
    (e ▸ unmapPageState_ghostsKept ec asid vaddr st)

theorem vspaceMapFromFrameCap_mappingStage {tid : SeLe4n.ThreadId} {ec : Concurrency.CoreId}
    {args : Architecture.SyscallArgDecode.VSpaceMapArgs} {st st' : SystemState}
    (hW : teardownWellFormed st) (hPA : st.physicalAddressWidthWithinBound)
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) :
    MappingStage st st' :=
  MappingStage.of_preserves (fun hI => vspaceMapFromFrameCap_objects_invExt hI h)
    (fun _ hL => vspaceMapFromFrameCap_preserves_liveMappingsRecorded tid ec args st st' hW hPA hL h)
    fun hI hB => vspaceMapFromFrameCap_preserves_bookkeepingAgrees hI hB h

theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_mappingStage {ec : Concurrency.CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (hW : teardownWellFormed st)
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : MappingStage st st' :=
  MappingStage.of_preserves
    (fun hI => (vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_frame ec asid vaddr st st' hI h).1)
    (fun _ hL => vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_liveMappingsRecorded
      ec asid vaddr st st' hW hL h)
    fun hI hB => vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_bookkeepingAgrees hI hB h

/-- **`Page_Unmap` keeps the agreement**: the teardown writes roots as roots and
no ghost, and the record clear stores a CNode where a CNode stood. -/
theorem vspaceUnmapFrameCap_preserves_bookkeepingAgrees {ec : Concurrency.CoreId}
    {addr : CSpaceAddr} {st st' : SystemState} (hI : st.objects.invExt)
    (hB : st.bookkeepingAgrees) (h : vspaceUnmapFrameCap ec addr st = .ok ((), st')) :
    st'.bookkeepingAgrees := by
  obtain ⟨st1, hU, hC⟩ := vspaceUnmapFrameCap_cases h
  obtain ⟨hI1, hV, -⟩ := unmapLivePages_ok_frame ec _ st st1 hI hU
  have hG : SystemState.ghostsKept st1 st := by
    rw [unmapLivePages_eq_ok_state] at hU; cases hU; exact unmapLivePagesState_ghostsKept ec _ _
  obtain ⟨cn, _, hCn, -, hS⟩ := cspaceClearFrameMapping_ok_decompose _ st1 st' hC
  exact storeObject_preserves_bookkeepingAgrees_of_some
    (hB.of_vspaceObjectOnlyWrite hV hG) hI1 hS
    ((SystemState.getCNode?_eq_some_iff st1 _ cn).mp hCn)

/-- **The live `.vspaceUnmap` arm (`Page_Unmap`) keeps the mappings recorded.** -/
theorem vspaceUnmapFrameCap_mappingStage {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st st' : SystemState} (hW : teardownWellFormed st)
    (h : vspaceUnmapFrameCap ec addr st = .ok ((), st')) : MappingStage st st' :=
  MappingStage.of_preserves (fun hI => vspaceUnmapFrameCap_objects_invExt hI h)
    (fun _ hL => vspaceUnmapFrameCap_preserves_liveMappingsRecorded ec addr st st' hW hL h)
    fun hI hB => vspaceUnmapFrameCap_preserves_bookkeepingAgrees hI hB h

/-- **The live `.vspaceMap` arm, map or remap, keeps the mappings recorded**: a
remap is the unmap of the address the frame capability records, which keeps the
state well formed, followed by a fresh mapping from the state it leaves. -/
theorem vspaceMapOrRemapFromFrameCap_mappingStage {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {args : Architecture.SyscallArgDecode.VSpaceMapArgs}
    {st st' : SystemState} (hW : teardownWellFormed st) (hPA : st.physicalAddressWidthWithinBound)
    (h : vspaceMapOrRemapFromFrameCap tid ec args st = .ok ((), st')) :
    MappingStage st st' := by
  rcases vspaceMapOrRemapFromFrameCap_cases h with hM | ⟨st0, hU, hM⟩
  · exact vspaceMapFromFrameCap_mappingStage hW hPA hM
  · obtain ⟨-, -, -, -, e⟩ := vspaceUnmap_ok_unmapPageState hU
    exact (vspaceUnmapPageWithShootdownAndIcacheBroadcast_mappingStage hW hU).trans
      (vspaceMapFromFrameCap_mappingStage (vspaceUnmap_preserves_teardownWellFormed hW hU)
        (hPA.of_eq (by rw [e, unmapPageState_machine])) hM)

theorem vspaceUnifyInstructionPage_mappingStage {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (h : Architecture.vspaceUnifyInstructionPage asid vaddr st = .ok ((), st')) :
    MappingStage st st' :=
  MappingStage.of_objects_eq (Architecture.vspaceUnifyInstructionPage_frame h).1
    (Architecture.vspaceUnifyInstructionPage_ghostsKept h)

/-- The page-table install stores the table, then the root. -/
theorem pageTableMap_objects_invExt {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hI : st.objects.invExt)
    (h : Architecture.pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    st'.objects.invExt := by
  obtain ⟨_, _, _, st1, st2, -, -, -, -, -, -, hS1, hS2, hW⟩ :=
    Architecture.pageTableMap_ok tableId rootId vaddr st st' h
  have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hI hS1
  exact Architecture.writeSlotEntry_preserves_objects_invExt
    (storeObject_preserves_objects_invExt _ _ _ _
      (by rw [Architecture.recordPhysicalWrites_objects]; exact hI1) hS2) hW

/-- The page-table removal stores the table and, when its root still holds it,
the root. -/
theorem pageTableUnmap_objects_invExt {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hI : st.objects.invExt) (h : Architecture.pageTableUnmap tableId st = .ok ((), st')) :
    st'.objects.invExt := by
  unfold Architecture.pageTableUnmap at h
  cases hT : st.getPageTable? tableId with
  | none => rw [hT] at h; cases h
  | some table =>
    rw [hT] at h
    simp only at h
    split at h
    · cases h; exact hI
    · split at h
      · exact storeObject_preserves_objects_invExt _ _ _ _
          (by rw [Architecture.recordPhysicalWrites_objects]; exact hI) h
      · split at h
        · cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
          | error e => rw [hS1] at h; cases h
          | ok p =>
            obtain ⟨⟨⟩, st1⟩ := p
            rw [hS1] at h
            have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hI hS1
            dsimp only at h
            split at h
            · cases h
            next st2 hS2 =>
            exact Architecture.writeSlotEntry_preserves_objects_invExt
              (storeObject_preserves_objects_invExt _ _ _ _
                (by rw [Architecture.performDetachWrites_objects]; exact hI1) hS2) h
        · exact storeObject_preserves_objects_invExt _ _ _ _
            (by rw [Architecture.recordPhysicalWrites_objects]; exact hI) h

theorem pageTableMap_mappingStage {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (h : Architecture.pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    MappingStage st st' :=
  fun hI => by
    refine ⟨pageTableMap_objects_invExt hI h,
      fun hL => pageTableMap_preserves_liveMappingsRecorded hI hL h, fun hB => ?_⟩
    obtain ⟨table, root, level, st1, st2, hT, hR, -, -, -, -, hS1, hS2, hW⟩ :=
      Architecture.pageTableMap_ok tableId rootId vaddr st st' h
    have hTo := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT
    have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
    have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hI hS1
    have hNe : rootId ≠ tableId := fun e => by subst e; rw [hTo] at hRo; cases hRo
    have hR1 : st1.objects[rootId]? = some (.vspaceRoot root) := by
      rw [storeObject_objects_ne _ _ _ _ _ hNe hI hS1]; exact hRo
    have hB1 := storeObject_preserves_bookkeepingAgrees_of_some hB hI hS1 hTo
    have hB2 := (MappingStage.of_objects_eq (st := st1)
      (st' := Architecture.recordPhysicalWrites st1 (Architecture.slotStore? st1
        (root.withTableSlot level (PageTableSlot.indexOf level vaddr) tableId) level
        (PageTableSlot.indexOf level vaddr)).toList)
      (Architecture.recordPhysicalWrites_objects _ _)).bookkeeping hI1 hB1
    have hI2 := storeObject_preserves_objects_invExt _ _ _ _
      (by rw [Architecture.recordPhysicalWrites_objects]; exact hI1) hS2
    exact writeSlotEntry_preserves_bookkeepingAgrees hI2
      (storeObject_preserves_bookkeepingAgrees_of_some hB2
        (by rw [Architecture.recordPhysicalWrites_objects]; exact hI1) hS2
        (by rw [Architecture.recordPhysicalWrites_objects]; exact hR1)) hW

/-- **WS-SX SX53.2 part 3: the ASID assign keeps the mappings recorded**: it
stores, over an address space no ASID names, the same address space with an
ASID; an unnamed root holds no mapping epoch (`asidBindingsConsistent`, read off
the teardown premises), so the store adds no live mapping. -/
theorem asidPoolAssign_mappingStage {pool : SeLe4n.ObjId} {rootId : SeLe4n.ObjId}
    {st st' : SystemState} (hW : teardownWellFormed st)
    (h : Architecture.asidPoolAssign pool rootId st = .ok ((), st')) : MappingStage st st' := by
  obtain ⟨root, a, hC, hS⟩ := Architecture.asidPoolAssign_ok h
  obtain ⟨hR, hV, -, -⟩ := Architecture.asidPoolAssignChecks_ok hC
  have hEp := (hW.2.2.2.1.2.2 rootId root hR hV).2
  intro hI
  obtain ⟨hSelf, hOther⟩ := Architecture.asidPoolAssign_asidLookup hI hC hS
  have hA : ∀ (b : SeLe4n.ASID) (rid : SeLe4n.ObjId), st'.asidLookup b = some rid →
      rid ≠ rootId → st.asidLookup b = some rid := by
    intro b rid hb hne
    by_cases hba : b = a
    · subst hba; rw [hSelf] at hb; cases hb; exact absurd rfl hne
    · rw [← hOther b hba]; exact hb
  have hI0 : (Architecture.withAsidBound st a rootId).objects.invExt :=
    SystemState.withAsidEntry_objects_invExt _ _ hI
  have hR0 := Architecture.withAsidBound_objects_of_kind a rootId hR
  exact ⟨storeObject_preserves_objects_invExt _ _ _ _ hI0 hS,
    fun hL => liveMappingsRecorded_of_epochlessRootStore hR
      (storeObject_objects_eq (Architecture.withAsidBound st a rootId) st' _ _ hI0 hS)
      (fun k hk => by
        rw [storeObject_objects_ne (Architecture.withAsidBound st a rootId) st' _ k _ hk hI0 hS]
        exact SystemState.withAsidEntry_objects st a _ k)
      hEp hA hL,
    fun hB => storeObject_preserves_bookkeepingAgrees_of_some
      (st := Architecture.withAsidBound st a rootId)
      (hB.of_kept (withAsidEntry_bookkeepingKept st a _)) hI0 hS hR0⟩

/-- **A step that rewrites roots and tables alone**: every key holds what it
held, a root over a root, or a table over a table. -/
def vspaceKindsOnly (st st' : SystemState) : Prop :=
  ∀ k : SeLe4n.ObjId, st'.objects[k]? = st.objects[k]? ∨
    ((∃ r, st.objects[k]? = some (.vspaceRoot r)) ∧ ∃ r', st'.objects[k]? = some (.vspaceRoot r')) ∨
    ((∃ t, st.objects[k]? = some (.pageTable t)) ∧ ∃ t', st'.objects[k]? = some (.pageTable t'))

theorem vspaceKindsOnly.trans {s1 s2 s3 : SystemState} (h₁ : vspaceKindsOnly s1 s2)
    (h₂ : vspaceKindsOnly s2 s3) : vspaceKindsOnly s1 s3 := fun k => by
  rcases h₂ k with e₂ | ⟨⟨r, hr⟩, hr'⟩ | ⟨⟨t, ht⟩, ht'⟩
  · rcases h₁ k with e₁ | h | h
    · exact .inl (e₂.trans e₁)
    · exact .inr (.inl ⟨h.1, e₂ ▸ h.2⟩)
    · exact .inr (.inr ⟨h.1, e₂ ▸ h.2⟩)
  · rcases h₁ k with e₁ | ⟨h, -⟩ | ⟨-, ⟨t', h'⟩⟩
    · exact .inr (.inl ⟨⟨r, e₁ ▸ hr⟩, hr'⟩)
    · exact .inr (.inl ⟨h, hr'⟩)
    · rw [h'] at hr; cases hr
  · rcases h₁ k with e₁ | ⟨-, ⟨r', h'⟩⟩ | ⟨h, -⟩
    · exact .inr (.inr ⟨⟨t, e₁ ▸ ht⟩, ht'⟩)
    · rw [h'] at ht; cases ht
    · exact .inr (.inr ⟨h, ht'⟩)

theorem vspaceKindsOnly.of_objects_eq {st st' : SystemState} (h : st'.objects = st.objects) :
    vspaceKindsOnly st st' := fun k => .inl (by rw [h])

theorem vspaceKindsOnly.storeRoot {st st' : SystemState} {k : SeLe4n.ObjId} {r r' : VSpaceRoot}
    (hI : st.objects.invExt) (hR : st.objects[k]? = some (.vspaceRoot r))
    (hS : storeObject k (.vspaceRoot r') st = .ok ((), st')) : vspaceKindsOnly st st' := fun j => by
  by_cases hj : j = k
  · subst hj; exact .inr (.inl ⟨⟨r, hR⟩, r', storeObject_objects_eq _ _ _ _ hI hS⟩)
  · exact .inl (storeObject_objects_ne _ _ _ _ _ hj hI hS)

theorem vspaceKindsOnly.storeTable {st st' : SystemState} {k : SeLe4n.ObjId}
    {t t' : PageTableObject} (hI : st.objects.invExt) (hT : st.objects[k]? = some (.pageTable t))
    (hS : storeObject k (.pageTable t') st = .ok ((), st')) : vspaceKindsOnly st st' := fun j => by
  by_cases hj : j = k
  · subst hj; exact .inr (.inr ⟨⟨t, hT⟩, t', storeObject_objects_eq _ _ _ _ hI hS⟩)
  · exact .inl (storeObject_objects_ne _ _ _ _ _ hj hI hS)

theorem vspaceKindsOnly.writeSlotEntry {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    {st st' : SystemState} (hI : st.objects.invExt)
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st')) :
    vspaceKindsOnly st st' := fun k => by
  rcases Architecture.writeSlotEntry_objects_shape hI h k with e | ⟨r, h1, h2⟩ | ⟨t, h1, h2⟩
  · exact .inl e
  · exact .inr (.inl ⟨⟨r, h1⟩, _, h2⟩)
  · exact .inr (.inr ⟨⟨t, h1⟩, _, h2⟩)

/-- **A step of roots and tables whose roots only shrink**: it keeps every
binding, and every table installed nowhere cleared. -/
structure VSpaceFall (st st' : SystemState) : Prop where
  kinds : vspaceKindsOnly st st'
  roots : SystemState.mappingRootsShrink st st'
  asid : SystemState.asidBindingsSub st st'
  clear : Architecture.clearTablesInvalid st → Architecture.clearTablesInvalid st'

theorem VSpaceFall.trans {s1 s2 s3 : SystemState} (h₁ : VSpaceFall s1 s2) (h₂ : VSpaceFall s2 s3) :
    VSpaceFall s1 s3 :=
  ⟨h₁.kinds.trans h₂.kinds, h₁.roots.trans h₂.roots, h₁.asid.trans h₂.asid,
    fun h => h₂.clear (h₁.clear h)⟩

/-- **A step of roots and tables that keeps every slot's table recorded keeps
the mappings recorded.** -/
theorem VSpaceFall.live {st st' : SystemState} (h : VSpaceFall st st')
    (hTR : Architecture.tableRefsRecorded st → Architecture.tableRefsRecorded st')
    (hL : st.liveMappingsRecorded) : st'.liveMappingsRecorded :=
  SystemState.liveMappingsRecorded.of_shrink h.roots
    (SystemState.mappingRecordsKept.of_fwd
      (fun r cap hc _ => ⟨r, cap, by
        rw [SystemState.slotCapAt_eq_bind] at hc ⊢
        rcases h.kinds r.cnode with e | ⟨⟨R, hR⟩, -⟩ | ⟨⟨T, hT⟩, -⟩
        · rw [e]; exact hc
        · rw [hR] at hc; simp [KernelObject.slotCap] at hc
        · rw [hT] at hc; simp [KernelObject.slotCap] at hc, rfl, rfl⟩)
      (fun fid f hf => by
        rcases h.kinds fid with e | ⟨⟨R, hR⟩, -⟩ | ⟨⟨T, hT⟩, -⟩
        · exact ⟨f, e.trans hf, rfl, FrameObject.modeLe_refl _⟩
        · rw [hR] at hf; cases hf
        · rw [hT] at hf; cases hf))
    (fun tid t' s cap hT hC => by
      rcases h.kinds tid with e | ⟨-, ⟨r', hr'⟩⟩ | ⟨-, ⟨t'', ht'⟩⟩
      · exact .inr ⟨t', e ▸ hT, hC⟩
      · rw [hT] at hr'; cases hr'
      · rw [hT] at ht'; cases ht')
    h.asid hTR h.clear hL

/-- A step that keeps the objects and the pool table only falls. -/
theorem VSpaceFall.of_objects_eq {st st' : SystemState} (hO : st'.objects = st.objects)
    (hA : st'.asidPools = st.asidPools) : VSpaceFall st st' :=
  ⟨.of_objects_eq hO,
    fun rid r' hr => ⟨r', hO ▸ hr, rfl,
      Architecture.leafWordsFall_of_objectsFall
        (Architecture.objectsFall_of_objects fun _ _ h => hO ▸ h) rid⟩,
    .of_objects_eq hA hO, Architecture.clearTablesInvalid_of_objects_eq hO⟩

/-- **The invalid entry's write only falls.** -/
theorem VSpaceFall.writeSlotEntry_zero {rootId : SeLe4n.ObjId} {level index : Nat}
    {st st' : SystemState} (hI : st.objects.invExt)
    (h : Architecture.writeSlotEntry rootId level index 0 0 st = .ok ((), st')) :
    VSpaceFall st st' :=
  ⟨.writeSlotEntry hI h, fun rid r' hr => by
      obtain ⟨r, hr0, hEq⟩ := Architecture.writeSlotEntry_root_back hI h hr
      exact ⟨r, hr0, by rw [← hEq],
        Architecture.leafWordsFall_of_objectsFall (Architecture.objectsFall_writeSlotEntry_zero hI h) rid⟩,
    fun a rid hl => ⟨by rw [writeSlotEntry_asidLookup hI h] at hl; exact hl,
      by rw [(Architecture.writeSlotEntry_ghostsKept h).asidPools]⟩,
    fun hC => Architecture.clearTablesInvalid_writeSlotEntry_zero hI hC h⟩

/-- **A root stored over a root, keeping its ASID and losing translations and
slots, only falls.** -/
theorem VSpaceFall.storeShrunkRoot {st st' : SystemState} {k : SeLe4n.ObjId} {r r' : VSpaceRoot}
    (hI : st.objects.invExt) (hR : st.objects[k]? = some (.vspaceRoot r))
    (hS : storeObject k (.vspaceRoot r') st = .ok ((), st')) (hAsid : r'.asid = r.asid)
    (hTF : Architecture.tablesFall r r') : VSpaceFall st st' := by
  have hF : Architecture.objectsFall st st' := Architecture.objectsFall_storeObject hI hR hS
    (fun _ h => by cases h; exact ⟨r, rfl, hTF⟩) (fun _ h => by cases h)
  refine ⟨.storeRoot hI hR hS, fun rid R' hr => ?_,
    .of_pools_eq (storeObject_asidPools hS)
      ((SystemState.poolsKeptFrom.storeObject_of_kind (old := .vspaceRoot r) hS hR rfl).asidPoolView
        (storeObject_asidPools hS) hI),
    Architecture.clearTablesInvalid_storeRoot hI hS⟩
  by_cases hk : rid = k
  · subst hk; rw [storeObject_objects_eq _ _ _ _ hI hS] at hr; cases hr
    exact ⟨r, hR, hAsid, Architecture.leafWordsFall_of_objectsFall hF _⟩
  · rw [storeObject_objects_ne _ _ _ _ _ hk hI hS] at hr
    exact ⟨R', hr, rfl, Architecture.leafWordsFall_of_objectsFall hF _⟩

/-- **A table stored uninstalled, its entries cleared, only falls.** -/
theorem VSpaceFall.storeUninstalled {st st' : SystemState} {k : SeLe4n.ObjId}
    {t : PageTableObject} (hI : st.objects.invExt) (hT : st.objects[k]? = some (.pageTable t))
    (hS : storeObject k (.pageTable t.uninstalled) st = .ok ((), st')) : VSpaceFall st st' := by
  have hF : Architecture.objectsFall st st' := Architecture.objectsFall_storeObject hI hT hS
    (fun _ h => by cases h) (fun _ h => by
      cases h
      refine ⟨t, rfl, fun j hD => absurd ?_ hD⟩
      exact (TableEntries.clearAll_entryIs t.entries j).1)
  refine ⟨.storeTable hI hT hS, fun rid R' hr => ?_,
    .of_pools_eq (storeObject_asidPools hS)
      ((SystemState.poolsKeptFrom.storeObject_of_kind (old := .pageTable t) hS hT rfl).asidPoolView
        (storeObject_asidPools hS) hI),
    fun hC id t' ht' hn j => ?_⟩
  · have hk : rid ≠ k := fun e => by rw [e, storeObject_objects_eq _ _ _ _ hI hS] at hr; cases hr
    rw [storeObject_objects_ne _ _ _ _ _ hk hI hS] at hr
    exact ⟨R', hr, rfl, Architecture.leafWordsFall_of_objectsFall hF _⟩
  · by_cases hk : id = k
    · rw [hk, storeObject_objects_eq _ _ _ _ hI hS] at ht'; cases ht'
      exact TableEntries.clearAll_entryIs t.entries j
    · exact hC id t' (by rwa [storeObject_objects_ne _ _ _ _ _ hk hI hS] at ht') hn j

/-- **A stage of roots and tables**: the object table stays well formed, the
step only falls, and the bookkeeping is kept. -/
def VSpaceStage (st st' : SystemState) : Prop :=
  st.objects.invExt → st'.objects.invExt ∧ VSpaceFall st st' ∧
    (st.bookkeepingAgrees → st'.bookkeepingAgrees)

theorem VSpaceStage.trans {s1 s2 s3 : SystemState} (h₁ : VSpaceStage s1 s2)
    (h₂ : VSpaceStage s2 s3) : VSpaceStage s1 s3 := fun hI =>
  let ⟨hI', hF', hB'⟩ := h₁ hI
  let ⟨hI'', hF'', hB''⟩ := h₂ hI'
  ⟨hI'', hF'.trans hF'', hB'' ∘ hB'⟩

theorem VSpaceStage.of_objects_eq {st st' : SystemState} (hO : st'.objects = st.objects)
    (hG : SystemState.ghostsKept st' st) : VSpaceStage st st' := fun hI =>
  let m := MappingStage.of_objects_eq hO hG hI
  ⟨m.1, .of_objects_eq hO hG.asidPools, m.2.2⟩

/-- WS-SX SX42.1: **the page-table unmap only falls**: it stores the table
uninstalled, its entries cleared (seL4's `unmapPageTable` zeroes the table),
stores the root without the table's subtree (`VSpaceRoot.withoutSubtree`) and
writes the parent entry invalid; a stale record's unmap stores the table alone. -/
theorem pageTableUnmap_vspaceStage {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hW : teardownWellFormed st)
    (h : Architecture.pageTableUnmap tableId st = .ok ((), st')) : VSpaceStage st st' := by
  have hObjInv := hW.1
  unfold Architecture.pageTableUnmap at h
  cases hT : st.getPageTable? tableId with
  | none => rw [hT] at h; cases h
  | some table =>
    rw [hT] at h
    have hTo := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT
    have hTab : ∀ {s0 s'}, s0.objects = st.objects →
        storeObject tableId (.pageTable table.uninstalled) s0 = .ok ((), s') →
        VSpaceStage s0 s' := fun hO hS hI =>
      ⟨storeObject_preserves_objects_invExt _ _ _ _ hI hS,
        .storeUninstalled hI (hO ▸ hTo) hS,
        fun hB => storeObject_preserves_bookkeepingAgrees_of_some hB hI hS (hO ▸ hTo)⟩
    -- WS-SX SX53.3 part 1: a stale record's unmap records the table's
    -- zeroing first, which writes the ledger only.
    have hTabZ : ∀ {s'}, storeObject tableId (.pageTable table.uninstalled)
        (Architecture.recordPhysicalWrites st [.zeroPage table.base]) = .ok ((), s') →
        VSpaceStage st s' := fun hS =>
      (VSpaceStage.of_objects_eq (Architecture.recordPhysicalWrites_objects _ _)
        (by ghosts_kept)).trans
        (hTab (Architecture.recordPhysicalWrites_objects _ _) hS)
    simp only at h
    split at h
    · cases h; exact fun hI => ⟨hI, .of_objects_eq rfl rfl, id⟩
    · next inst _ =>
      split at h
      · exact hTabZ h
      · next root hR =>
        have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
        split at h
        · cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
          | error e => rw [hS1] at h; cases h
          | ok p =>
            obtain ⟨⟨⟩, st1⟩ := p
            rw [hS1] at h
            have hNe : inst.root ≠ tableId := fun e => by rw [e, hTo] at hRo; cases hRo
            have hR1 : st1.objects[inst.root]? = some (.vspaceRoot root) := by
              rw [storeObject_objects_ne _ _ _ _ _ hNe hObjInv hS1]; exact hRo
            dsimp only at h
            cases hS2 : storeObject inst.root (.vspaceRoot (root.withoutSubtree inst tableId))
                (Architecture.performDetachWrites st1 root inst tableId) with
            | error e => rw [hS2] at h; cases h
            | ok p2 => ?_
            obtain ⟨⟨⟩, st2⟩ := p2
            rw [hS2] at h
            refine VSpaceStage.trans ?_ (fun hI =>
              ⟨Architecture.writeSlotEntry_preserves_objects_invExt hI h,
                .writeSlotEntry_zero hI h, fun hB => writeSlotEntry_preserves_bookkeepingAgrees hI hB h⟩)
            refine (hTab rfl hS1).trans ((VSpaceStage.of_objects_eq (st := st1)
              (st' := Architecture.performDetachWrites st1 root inst tableId)
              (by rw [Architecture.performDetachWrites_objects])
              (by
                unfold Architecture.performDetachWrites
                refine (Architecture.detachIcacheBroadcast_ghostsKept _).trans ?_
                split
                · exact (Architecture.tlbInvalidateAsidBroadcast_ghostsKept _ _).trans
                    (by ghosts_kept)
                · ghosts_kept)).trans ?_)
            intro hI1
            have hR1' : (Architecture.performDetachWrites st1 root inst tableId).objects[inst.root]? =
                some (.vspaceRoot root) := by
              rw [Architecture.performDetachWrites_objects]; exact hR1
            exact ⟨storeObject_preserves_objects_invExt _ _ _ _ hI1 hS2,
              .storeShrunkRoot hI1 hR1' hS2 rfl
                (Architecture.tablesFall_congr rfl
                  (Architecture.tablesFall_withoutTablesBeneath root inst tableId)),
              fun hB => storeObject_preserves_bookkeepingAgrees_of_some hB hI1 hS2 hR1'⟩
        · exact hTabZ h

/-- WS-SX SX42.1: **the page-table unmap keeps the mappings recorded**: it only
falls (`pageTableUnmap_vspaceStage`) and keeps every slot's table recorded
(`pageTableUnmap_preserves_tableRefsRecorded`). -/
theorem pageTableUnmap_mappingStage {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hW : teardownWellFormed st)
    (h : Architecture.pageTableUnmap tableId st = .ok ((), st')) : MappingStage st st' := fun hI =>
  let ⟨hI', hF, hB⟩ := pageTableUnmap_vspaceStage hW h hI
  ⟨hI', fun hL => hF.live
    (fun hT => Architecture.pageTableUnmap_preserves_tableRefsRecorded hI hT h) hL, hB⟩

/-! ### The delete chains and the thread-space set -/

theorem cspaceRevokeCdtFinalising_mappingStage {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st st' : SystemState} (P : MappingArmPremises st)
    (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) : MappingStage st st' :=
  MappingStage.of_preserves (fun _ => objects_invExt_of_capabilityInvariantBundle _
      (cspaceRevokeCdtFinalising_preserves_capabilityInvariantBundle ec addr st st' P.caps h))
    (fun _ hL => cspaceRevokeCdtFinalising_preserves_liveMappingsRecorded ec addr st st' P.caps
      P.teardown hL (deleteKeepsTableRefs ec) h)
    fun hI hB => cspaceRevokeCdtFinalising_preserves_bookkeepingAgrees ec hI hB h

theorem cspaceDeleteSlotZombie_mappingStage {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st st' : SystemState} (P : MappingArmPremises st)
    (h : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) : MappingStage st st' :=
  MappingStage.of_preserves (fun _ => objects_invExt_of_capabilityInvariantBundle _
      (cspaceDeleteSlotZombie_preserves_capabilityInvariantBundle ec addr st st' P.caps h))
    (fun _ hL => cspaceDeleteSlotZombie_preserves_liveMappingsRecorded ec addr st st' P.caps
      P.teardown hL (deleteKeepsTableRefs ec) h)
    fun hI hB => cspaceDeleteSlotZombie_preserves_bookkeepingAgrees ec hI hB h

theorem copyThreadSpacesZombie_mappingStage {ec : Concurrency.CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr} (P : MappingArmPremises st)
    (h : copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') : MappingStage st st' :=
  MappingStage.of_preserves (fun _ => objects_invExt_of_capabilityInvariantBundle _
      (copyThreadSpacesZombie_preserves_capabilityInvariantBundle ec P.caps h))
    (fun _ hL => copyThreadSpacesZombie_preserves_liveMappingsRecorded ec (deleteKeepsTableRefs ec) P.caps P.teardown hL h)
    fun hI hB => copyThreadSpacesZombie_preserves_bookkeepingAgrees ec hI hB h

/-- A buffer-address write is a mapping stage: a thread rewritten in a field
the records do not read, its space slots kept. -/
theorem updateTcb_ipcBuffer_mappingStage (st : SystemState) (tid : SeLe4n.ThreadId)
    (addr : SeLe4n.VAddr) :
    MappingStage st (st.updateTcb tid (fun t => { t with ipcBuffer := addr })) := by
  cases hT : st.getTcb? tid with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact MappingStage.refl _
  | some t =>
    rw [← SystemState.rewriteObject_tcb_eq_updateTcb hT _ (SystemState.rewriteAdmissible_tcb hT _)]
    exact MappingStage.rewriteObject_tcb hT _

/-- WS-SX SX6.6: **a buffer change is a mapping stage**: the buffer slot's set
keeps the capability bundle, the mappings recorded and the bookkeeping, and the
address write is a thread rewrite keeping its slots. -/
theorem setIPCBufferOp_mappingStage {ec : Concurrency.CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {callerTid : SeLe4n.ThreadId} {bufferCap? : Option SeLe4n.CPtr}
    {addr : SeLe4n.VAddr} (P : MappingArmPremises st)
    (h : Architecture.IpcBufferValidation.setIPCBufferOp ec st vtid callerTid bufferCap? addr
      = .ok st') : MappingStage st st' := by
  obtain ⟨c, s, t, hT, hA, rfl⟩ := Architecture.IpcBufferValidation.setIPCBufferOp_ok_perform h
  unfold Architecture.IpcBufferValidation.setIPCBufferPerform
  refine MappingStage.trans ?_ (updateTcb_ipcBuffer_mappingStage _ _ _)
  exact MappingStage.of_preserves
    (fun _ => objects_invExt_of_capabilityInvariantBundle _
      (threadSlotSet_preserves_capabilityInvariantBundle ec P.caps hT (by decide) _ _ _ _
        (Architecture.IpcBufferValidation.setIPCBufferSource_notUntyped hT hA)
        (fun _ _ _ _ _ _ h0 => absurd rfl h0)))
    (fun _ hL => threadSlotSet_preserves_liveMappingsRecorded ec P.caps hT (by decide) _ _ _ _ hL)
    (fun hI hB => (threadSlotSet_preserves_bookkeepingAgrees ec hI hT _ _ _ _ _ hB).2)

end SeLe4n.Kernel
