-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.RetypeWrites

/-! # The physical writes a mapping appends

A page's map and its unmap each record the one leaf descriptor store their
address's level-3 table admits (`descriptorStore?`), or nothing; the leaf entry
written in place, the flushes, the shootdown round, the fill and the
instruction-cache broadcast record nothing.  So a map, an unmap and a remap
append at most one, one and two descriptor stores.  The ASID pool's label gate
writes nothing of its own.
-/

namespace SeLe4n.Kernel.LedgerKept

open SeLe4n.Model

@[simp] theorem storeVSpaceRootWith_physicalWrites (st : SystemState) (id f) :
    (st.storeVSpaceRootWith id f).physicalWrites = st.physicalWrites := by
  unfold SystemState.storeVSpaceRootWith; split <;> ledger_close

@[simp] theorem storeVSpaceRootWith_physicalWritesDrained (st : SystemState) (id f) :
    (st.storeVSpaceRootWith id f).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SystemState.storeVSpaceRootWith; split <;> ledger_close

@[simp] theorem storePageTableWith_physicalWrites (st : SystemState) (id f) :
    (st.storePageTableWith id f).physicalWrites = st.physicalWrites := by
  unfold SystemState.storePageTableWith; split <;> ledger_close

@[simp] theorem storePageTableWith_physicalWritesDrained (st : SystemState) (id f) :
    (st.storePageTableWith id f).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SystemState.storePageTableWith; split <;> ledger_close

end SeLe4n.Kernel.LedgerKept

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

/-- An entry written in place records nothing. -/
theorem writeSlotEntryState_pending (rootId : SeLe4n.ObjId) (level index : Nat) (d e : UInt64)
    (st : SystemState) :
    (writeSlotEntryState rootId level index d e st).pendingPhysicalWrites =
      st.pendingPhysicalWrites := by
  unfold writeSlotEntryState
  split
  · exact LedgerKept.pending_of_fields (by ledger_close) (by ledger_close)
  · split
    · exact LedgerKept.pending_of_fields (by ledger_close) (by ledger_close)
    · rfl

/-- The store then the leaf entry write record nothing. -/
theorem storeThenWriteLeaf_pending {id : SeLe4n.ObjId} {obj : KernelObject}
    {rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr} {d e : UInt64} {st st' : SystemState}
    (h : storeThenWriteLeaf id obj rootId vaddr d e st = .ok ((), st')) :
    st'.pendingPhysicalWrites = st.pendingPhysicalWrites := by
  unfold storeThenWriteLeaf at h
  obtain ⟨st1, h1, h2⟩ := storeThenWriteEntry_ok h
  rw [writeSlotEntry_eq_state] at h2
  cases h2
  refine (writeSlotEntryState_pending _ _ _ _ _ _).trans ?_
  exact LedgerKept.pending_of_fields (by ledger_close) (by ledger_close)

/-- A descriptor store's write is a descriptor store. -/
theorem mem_descriptorStore? {st : SystemState} {rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {d : UInt64} {w : PhysicalWrite} (hw : w ∈ (descriptorStore? st rootId vaddr d).toList) :
    ∃ a, w = .storeDescriptor a d := by
  unfold descriptorStore? at hw
  cases hT : tablePageAt? st rootId 3 (PageTableSlot.indexOf 3 vaddr) <;> simp [hT] at hw
  exact ⟨_, hw⟩

theorem descriptorStore?_length_le (st : SystemState) (rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) (d : UInt64) : (descriptorStore? st rootId vaddr d).toList.length ≤ 1 := by
  cases descriptorStore? st rootId vaddr d <;> simp

namespace WritesStage

variable {P : PhysicalWrite → Prop}

/-- **Recording a descriptor store then writing the leaf appends that store.** -/
theorem descriptorStoreThenLeaf {id : SeLe4n.ObjId} {obj : KernelObject} {rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {d e : UInt64} {st st' : SystemState} {r : SeLe4n.ObjId} {v : SeLe4n.VAddr}
    {dd : UInt64}
    (h : storeThenWriteLeaf id obj rootId vaddr d e
      (Architecture.recordPhysicalWrites st (descriptorStore? st r v dd).toList) = .ok ((), st'))
    (hP : ∀ a d, P (.storeDescriptor a d)) : WritesStage P 1 st st' := by
  refine ⟨_, by rw [storeThenWriteLeaf_pending h, Architecture.recordPhysicalWrites_pending],
    descriptorStore?_length_le _ _ _ _, fun w hw => ?_⟩
  obtain ⟨a, rfl⟩ := mem_descriptorStore? hw
  exact hP _ _

/-- **A page's map appends at most its leaf descriptor store.** -/
theorem vspaceMapPage {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {paddr : SeLe4n.PAddr}
    {perms : PagePermissions} {st st' : SystemState}
    (h : Architecture.vspaceMapPage asid vaddr paddr perms st = .ok ((), st'))
    (hP : ∀ a d, P (.storeDescriptor a d)) : WritesStage P 1 st st' := by
  unfold Architecture.vspaceMapPage at h
  repeat' split at h
  all_goals first | cases h | exact descriptorStoreThenLeaf h hP

/-- **A page's unmap appends at most its leaf descriptor store.** -/
theorem vspaceUnmapPage {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (h : Architecture.vspaceUnmapPage asid vaddr st = .ok ((), st'))
    (hP : ∀ a d, P (.storeDescriptor a d)) : WritesStage P 1 st st' := by
  unfold Architecture.vspaceUnmapPage at h
  repeat' split at h
  all_goals first | cases h | exact descriptorStoreThenLeaf h hP

/-- **The unmap seam appends at most its leaf descriptor store**: the flush,
the shootdown round, the drain and the instruction-cache broadcast record
nothing. -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast {ec : Concurrency.CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st =
      .ok ((), st'))
    (hP : ∀ a d, P (.storeDescriptor a d)) : WritesStage P 1 st st' := by
  unfold Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast
    Architecture.withIcacheBroadcast Architecture.vspaceUnmapPageWithShootdownPerCore
    Architecture.vspaceUnmapPageWithShootdown Architecture.vspaceUnmapPageWithFlush at h
  cases hU : Architecture.vspaceUnmapPage asid vaddr st with
  | error e => simp [hU] at h
  | ok p =>
    obtain ⟨⟨⟩, sU⟩ := p
    simp only [hU, Architecture.withShootdownRound_total] at h
    have hS := vspaceUnmapPage hU hP
    split at h <;> cases h <;>
      exact ((hS.trans (of_ledger_eq (k := 0) (by ledger_close) (by ledger_close))).mono
        (by omega))

/-- **The checked map with its shootdown appends at most its leaf descriptor
store**: the flush, the round and the fill record nothing. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore {ec : Concurrency.CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {paddr : SeLe4n.PAddr} {perms : PagePermissions}
    {st st' : SystemState}
    (h : Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec asid vaddr paddr perms
      st = .ok ((), st'))
    (hP : ∀ a d, P (.storeDescriptor a d)) : WritesStage P 1 st st' := by
  unfold Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore at h
  cases hS : Architecture.vspaceMapPageCheckedWithShootdownFromState ec asid vaddr paddr
      perms st with
  | error e => rw [hS] at h; cases h
  | ok pr =>
    obtain ⟨u, stM⟩ := pr; cases u
    rw [hS] at h
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    have hTail : st'.pendingPhysicalWrites = stM.pendingPhysicalWrites := by
      subst h
      unfold Architecture.tlbFillOnCore Architecture.drainInitiatorPerCoreView
      split
      · rfl
      · unfold Architecture.tlbInsertOnCore
        split <;> rfl
    unfold Architecture.vspaceMapPageCheckedWithShootdownFromState at hS
    dsimp only at hS
    cases hF : Architecture.vspaceMapPageCheckedWithFlushFromState asid vaddr paddr perms st with
    | error e => rw [hF] at hS; cases hS
    | ok pr2 =>
      obtain ⟨u2, stF⟩ := pr2; cases u2
      rw [hF] at hS
      simp only at hS
      have hRound : stM.pendingPhysicalWrites = stF.pendingPhysicalWrites := by
        split at hS
        · rw [Architecture.withShootdownRound_total] at hS
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
          subst hS
          rfl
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
              exact ((vspaceMapPage hB hP).trans (of_pending_eq (k := 0) (hTail.trans hRound))).mono
                (by omega)

theorem tagFrameMapping_pending {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {fid : SeLe4n.ObjId}
    {perms : PagePermissions} {st st' : SystemState} {ep : UInt64}
    (h : Kernel.tagFrameMapping asid vaddr fid perms st = .ok (ep, st')) :
    st'.pendingPhysicalWrites = st.pendingPhysicalWrites := by
  unfold Kernel.tagFrameMapping at h
  repeat' split at h
  all_goals try cases h
  rename_i h1 _ h2
  exact (LedgerKept.pending_of_fields (LedgerKept.storeObject_physicalWrites h2)
    (LedgerKept.storeObject_physicalWritesDrained h2)).trans (storeThenWriteLeaf_pending h1)

theorem cspaceRecordFrameMapping_pending {slot : CSpaceAddr} {m : FrameMapping}
    {st st' : SystemState}
    (h : Kernel.cspaceRecordFrameMapping slot m st = .ok ((), st')) :
    st'.pendingPhysicalWrites = st.pendingPhysicalWrites :=
  LedgerKept.pending_of_fields (by unfold Kernel.cspaceRecordFrameMapping at h; ledger_ok h)
    (by unfold Kernel.cspaceRecordFrameMapping at h; ledger_ok h)

/-- **A frame capability's map appends at most its leaf descriptor store.** -/
theorem vspaceMapFromFrameCap {tid : SeLe4n.ThreadId} {ec : Concurrency.CoreId}
    {args : SyscallArgDecode.VSpaceMapArgs} {st st' : SystemState}
    (h : Kernel.vspaceMapFromFrameCap tid ec args st = .ok ((), st'))
    (hP : ∀ a d, P (.storeDescriptor a d)) : WritesStage P 1 st st' := by
  unfold Kernel.vspaceMapFromFrameCap at h
  repeat' split at h
  all_goals first
    | cases h
    | (rename_i hM _ _ _ hT
       exact ((vspaceMapPageCheckedWithShootdownFromStatePerCore hM hP).trans
         (of_pending_eq (k := 0)
           ((cspaceRecordFrameMapping_pending h).trans (tagFrameMapping_pending hT)))).mono
         (by omega))

/-- An address-space walk refusal refuses. -/
theorem asidWalkRefused_ne_ok {st st' : SystemState} {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    (h : (Architecture.asidWalkRefused st asid vaddr : Except KernelError (Unit × SystemState)) =
      .ok ((), st')) : False := by
  simp at h

/-- **A map, or a remap of a live mapping, appends at most two leaf descriptor
stores**: the take-down's and the map's. -/
theorem vspaceMapOrRemapFromFrameCap {tid : SeLe4n.ThreadId} {ec : Concurrency.CoreId}
    {args : SyscallArgDecode.VSpaceMapArgs} {st st' : SystemState}
    (h : Kernel.vspaceMapOrRemapFromFrameCap tid ec args st = .ok ((), st'))
    (hP : ∀ a d, P (.storeDescriptor a d)) : WritesStage P 2 st st' := by
  unfold Kernel.vspaceMapOrRemapFromFrameCap at h
  repeat' split at h
  all_goals first
    | cases h
    | exact (asidWalkRefused_ne_ok h).elim
    | exact (vspaceMapFromFrameCap h hP).mono (by omega)
    | (rename_i hU
       exact (vspaceUnmapPageWithShootdownAndIcacheBroadcast hU hP).trans
         (vspaceMapFromFrameCap h hP))

/-- **The live pages' teardown appends at most one leaf descriptor store a
page.** -/
theorem unmapLivePages (ec : Concurrency.CoreId) (hP : ∀ a d, P (.storeDescriptor a d)) :
    ∀ (ps : List MappedPage) {st st' : SystemState},
      Kernel.unmapLivePages ec ps st = .ok ((), st') → WritesStage P ps.length st st'
  | [], st, st', h => by cases h; exact refl P _ st
  | p :: rest, st, st', h => by
    unfold Kernel.unmapLivePages at h
    split at h
    · split at h
      · cases h
      · rename_i hU
        exact ((vspaceUnmapPageWithShootdownAndIcacheBroadcast hU hP).trans
          (unmapLivePages ec hP rest h)).mono (by simp; omega)
    · exact (unmapLivePages ec hP rest h).mono (by simp)

theorem cspaceClearFrameMapping_pending {addr : CSpaceAddr} {st st' : SystemState}
    (h : Kernel.cspaceClearFrameMapping addr st = .ok ((), st')) :
    st'.pendingPhysicalWrites = st.pendingPhysicalWrites :=
  LedgerKept.pending_of_fields (by unfold Kernel.cspaceClearFrameMapping at h; ledger_ok h)
    (by unfold Kernel.cspaceClearFrameMapping at h; ledger_ok h)

/-- **`Page_Unmap` appends at most its page's leaf descriptor store.** -/
theorem vspaceUnmapFrameCap {ec : Concurrency.CoreId} {addr : CSpaceAddr} {st st' : SystemState}
    (h : Kernel.vspaceUnmapFrameCap ec addr st = .ok ((), st'))
    (hP : ∀ a d, P (.storeDescriptor a d)) : WritesStage P 1 st st' := by
  obtain ⟨st1, hU, hC⟩ := vspaceUnmapFrameCap_cases h
  refine ((unmapLivePages ec hP _ hU).trans (of_pending_eq (k := 0)
    (cspaceClearFrameMapping_pending hC))).mono ?_
  unfold slotMappedPages
  cases (st.slotCapAt addr).bind (capabilityMappedPage st) <;> simp

/-- **One page's unmap, as a step that cannot fail, appends at most its leaf
descriptor store.** -/
theorem unmapPageState (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (hP : ∀ a d, P (.storeDescriptor a d)) (st : SystemState) :
    WritesStage P 1 st (Kernel.unmapPageState ec asid vaddr st) := by
  cases hR : Architecture.resolveAsidRoot st asid with
  | none => unfold Kernel.unmapPageState; rw [hR]; exact refl P 1 st
  | some p =>
    obtain ⟨rootId, root⟩ := p
    cases hT : (vaddr.pageOffset != 0 || Architecture.leafDescriptorAt st rootId vaddr == 0) with
    | false =>
      exact vspaceUnmapPageWithShootdownAndIcacheBroadcast
        (vspaceUnmap_eq_unmapPageState ec asid vaddr st rootId root hR hT) hP
    | true =>
      unfold Kernel.unmapPageState; rw [hR]; simp only [hT, ↓reduceIte]; exact refl P 1 st

/-- **The live pages' teardown, as a step that cannot fail**, appends at most
one leaf descriptor store a page. -/
theorem unmapLivePagesState (ec : Concurrency.CoreId) (hP : ∀ a d, P (.storeDescriptor a d))
    (ps : List MappedPage) (st : SystemState) :
    WritesStage P ps.length st (Kernel.unmapLivePagesState ec ps st) :=
  unmapLivePages ec hP ps (unmapLivePages_eq_ok_state ec ps st)

/-- **The ASID pool assign's label gate appends what its arm appends**: it
writes nothing of its own, and every success is the arm's. -/
theorem asidPoolAssignLabelGate {ctx : LabelingContext} {xc : Nat} {tid : SeLe4n.ThreadId}
    {pool : SeLe4n.ObjId} {k : Kernel Unit} {n : Nat} {st st' : SystemState} {v : Unit}
    (hK : ∀ v' s', k st = .ok (v', s') → WritesStage P n st s')
    (h : Kernel.asidPoolAssignLabelGate ctx xc tid pool k st = .ok (v, st')) :
    WritesStage P n st st' :=
  hK v st' (asidPoolAssignLabelGate_ok h)

/-- **A table's map appends at most its parent's table descriptor store**: the
table's install record and the parent entry written in place record nothing. -/
theorem pageTableMap {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (h : Architecture.pageTableMap tableId rootId vaddr st = .ok ((), st'))
    (hP : ∀ a d, P (.storeTableDescriptor a d)) : WritesStage P 1 st st' := by
  unfold Architecture.pageTableMap at h
  dsimp only at h
  repeat' split at h
  all_goals first | cases h | skip
  rename_i st1 hS
  rw [writeSlotEntry_eq_state] at h
  cases h
  refine ⟨_, by rw [writeSlotEntryState_pending, Architecture.recordPhysicalWrites_pending,
    storeObject_pendingPhysicalWrites_eq _ _ _ _ hS], ?_, fun w hw => ?_⟩
  · cases slotStore? _ _ _ _ _ <;> simp
  · unfold slotStore? at hw
    simp only [Option.mem_toList, Option.map_eq_some_iff] at hw
    obtain ⟨_, -, rfl⟩ := hw
    exact hP _ _

/-- **Unifying an instruction page appends its one `unifyPage` write**: the
instruction-cache broadcast records nothing. -/
theorem vspaceUnifyInstructionPage {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState}
    (h : Architecture.vspaceUnifyInstructionPage asid vaddr st = .ok ((), st'))
    (hP : ∀ p, P (.unifyPage p)) : WritesStage P 1 st st' := by
  unfold Architecture.vspaceUnifyInstructionPage at h
  repeat' split at h
  all_goals first | cases h | skip
  rename_i paddr _ _
  have e : (icInvalidateBroadcast st icBroadcastReach (.unifyPage paddr)).pendingPhysicalWrites =
      st.pendingPhysicalWrites := LedgerKept.pending_of_fields (by ledger_close) (by ledger_close)
  exact ⟨[.unifyPage paddr], by rw [Architecture.recordPhysicalWrites_pending, e], by simp,
    by simpa using hP paddr⟩

end WritesStage

end SeLe4n.Kernel
