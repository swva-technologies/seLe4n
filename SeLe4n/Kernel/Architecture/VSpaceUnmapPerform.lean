-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.PerCoreCacheModel

/-!
# The frame unmap, split into its checks and its writes

WS-ZA ZA5.4.  The unmap as seL4 splits an invocation, below the teardown that
runs it for every live page a deleted capability records: the checks are read
first (`vspaceUnmapAdmittedAt`), and an admitted unmap is its writes
(`vspaceUnmapPerformAt`), the root changed in its slot through
`storeVSpaceRootWith`.  `vspaceUnmapPageWithShootdownAndIcacheBroadcast_of_admitted`
is the equality the dispatcher's arm and the teardown's in-place unmap
(`unmapPageStateInPlace`) rest on.  The frame map, unify and page-table
operations are in `SeLe4n.Kernel.VSpacePerform`, over the same lemmas.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- WS-ZA ZA5.4: the invalid descriptor's store an unmap records
(`descriptorStore?`), at the entry the walk to the address finds. -/
@[inline] def mappedRootLedger (st : SystemState) (rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) : List Architecture.PhysicalWrite :=
  (Architecture.descriptorStore? st rootId vaddr 0).toList

open SeLe4n.Kernel.RobinHood in
/-- The ASID bindings naming `rootId` for `asid`, and the root there carrying
`asid`, resolve `asid` to that root. -/
theorem resolveAsidRoot_of_holds {st : SystemState} {asid : SeLe4n.ASID}
    {rootId : SeLe4n.ObjId} {root : VSpaceRoot} (hV : asid ≠ SeLe4n.ASID.invalid)
    (hH : st.asidHolds asid rootId = true)
    (hR : st.objects[rootId]? = some (.vspaceRoot root)) (hA : root.asid = asid) :
    Architecture.resolveAsidRoot st asid = some (rootId, root) := by
  unfold Architecture.resolveAsidRoot
  rw [ite_eq_right hV, SystemState.asidLookup_of_asidHolds hH]
  simp only [SystemState.getVSpaceRoot?, hR, hA, ↓reduceIte]

open SeLe4n.Kernel.RobinHood in
/-- A root written in its slot leaves every page table where it was. -/
theorem storeVSpaceRootWith_getPageTable? {st : SystemState} {rootId : SeLe4n.ObjId}
    {root : VSpaceRoot} (hR : st.objects[rootId]? = some (.vspaceRoot root))
    (f : VSpaceRoot → VSpaceRoot) (id : SeLe4n.ObjId) :
    (st.storeVSpaceRootWith rootId f).getPageTable? id = st.getPageTable? id := by
  have hIn := ObjectStore.findsKey_of_getElem? hR
  unfold SystemState.getPageTable?
  rw [SystemState.storeVSpaceRootWith_objects hR f]
  by_cases hEq : rootId = id
  · subst hEq
    rw [ObjectStore.getElem?_insert_self_of_findsKey _ hIn, hR]
  · rw [ObjectStore.getElem?_insert_ne_of_findsKey _ _ hIn hEq]

/-- A root written in its slot with its table page and top level kept leaves
every descriptor store where it was: the walk reads the same entries. -/
theorem descriptorStore?_storeVSpaceRootWith {st : SystemState} {rootId : SeLe4n.ObjId}
    {root : VSpaceRoot} (hR : st.objects[rootId]? = some (.vspaceRoot root))
    {f : VSpaceRoot → VSpaceRoot} (hB : (f root).tableBase = root.tableBase)
    (hT : (f root).tableBased = root.tableBased) (hE : (f root).topEntries = root.topEntries)
    (v : SeLe4n.VAddr) (d : UInt64) :
    Architecture.descriptorStore? (st.storeVSpaceRootWith rootId f) rootId v d =
      Architecture.descriptorStore? st rootId v d := by
  have hO : (st.storeVSpaceRootWith rootId f).getVSpaceRoot? rootId = some (f root) := by
    rw [SystemState.getVSpaceRoot?_eq_some_iff, SystemState.storeVSpaceRootWith_objects hR f,
      ObjectStore.getElem?_insert_self_of_findsKey _ (ObjectStore.findsKey_of_getElem? hR)]
  have hG := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hR
  have hP := storeVSpaceRootWith_getPageTable? hR f
  have hW : ∀ l i, Architecture.walkTable (st.storeVSpaceRootWith rootId f) rootId l i =
      Architecture.walkTable st rootId l i :=
    Architecture.walkTable_congr (by rw [hO, hG]; exact congrArg some (Prod.ext hT hE))
      (fun id => by rw [hP])
  unfold Architecture.descriptorStore? Architecture.tablePageAt?
  simp only [hW, hP, hO, hG, Option.bind_some, hB]

/-- Recording physical writes touches only the ledger, so it commutes with a
root written in its slot. -/
theorem storeVSpaceRootWith_recordPhysicalWrites (st : SystemState) (ws : List Architecture.PhysicalWrite)
    (id : SeLe4n.ObjId) (f : VSpaceRoot → VSpaceRoot) :
    (Architecture.recordPhysicalWrites st ws).storeVSpaceRootWith id f =
      Architecture.recordPhysicalWrites (st.storeVSpaceRootWith id f) ws := by
  have hO : (Architecture.recordPhysicalWrites st ws).objects = st.objects := rfl
  unfold SystemState.storeVSpaceRootWith
  rw [hO]
  split
  · rfl
  · rfl

-- ============================================================================
-- The frame unmap
-- ============================================================================

/-- WS-ZA ZA5.4: the root an unmap leaves (`VSpaceRoot.unmapPage`).  Its
translation and epoch views are proof-only, so the erase compiles to nothing:
the leaf entry the unmap writes invalid is the only record (WS-SX words row). -/
@[inline] def rootWithoutMapping (vaddr : SeLe4n.VAddr) (r : VSpaceRoot) : VSpaceRoot :=
  r.unmapPage vaddr

/-- WS-ZA ZA5.4: **an admitted unmap's writes**: the mapping erased in the
root's slot, its invalid descriptor on the ledger, the page's leaf entry written
invalid in its table's slot (WS-SX SX53.3 part 3.5.2), the executing core's flush,
the shootdown round (its descriptor written over the last drained one,
`tlbShootdownBroadcastPage`), the initiator's drain, and — for an executable mapping —
the instruction-cache broadcast, whose operand is read before the write
(`vspaceUnmapPageWithShootdownAndIcacheBroadcast`). -/
noncomputable def vspaceUnmapPerformAt (ec : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (rootId : SeLe4n.ObjId) (st : SystemState) : SystemState :=
  let op? := Architecture.unmapIcacheOperand st asid vaddr
  let st1 := st.storeVSpaceRootWith rootId (rootWithoutMapping vaddr)
  let st1 := Architecture.recordPhysicalWrites st1 (mappedRootLedger st1 rootId vaddr)
  let st1 := Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr) 0 0 st1
  let st2 := { st1 with tlb := adapterFlushTlbByVAddr st1.tlb asid vaddr }
  let st3 := Architecture.tlbShootdownBroadcastPage st2 ec
    (Architecture.shootdownTargets ec) asid vaddr
  let st4 := Architecture.drainInitiatorPageOnCore st3 ec asid vaddr
  match op? with
  | none => st4
  | some op =>
    Architecture.recordIcacheMaintenance
      (Architecture.icInvalidateBroadcast st4 Architecture.icBroadcastReach op) op

/-- WS-ZA ZA5.4: **the unmap's checks**, read before any write: the root the
invoked capability names carries `asid` and its leaf entry for `vaddr` is
valid (`.translationFault` otherwise), and the ASID bindings name that root for `asid`.  The root's
store rewrites a present key, so it is written in its slot at any load
(`ObjectStore.getElem?_insert_self_of_findsKey`). -/
def vspaceUnmapAdmittedAt (st : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (rootId : SeLe4n.ObjId) : Bool :=
  (match st.getVSpaceRoot? rootId with
   | some root =>
     root.asid == asid && decide (asid ≠ SeLe4n.ASID.invalid) && vaddr.pageOffset == 0 &&
       Architecture.leafDescriptorAt st rootId vaddr != 0
   | none => false) &&
  st.asidHolds asid rootId

open SeLe4n.Kernel.RobinHood in
/-- **WS-ZA ZA5.4: an admitted unmap is its writes.** -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_of_admitted (ec : Concurrency.CoreId)
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (rootId : SeLe4n.ObjId) (st : SystemState)
    (hA : vspaceUnmapAdmittedAt st asid vaddr rootId = true) :
    Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st =
      .ok ((), vspaceUnmapPerformAt ec asid vaddr rootId st) := by
  unfold vspaceUnmapAdmittedAt at hA
  cases hGR : st.getVSpaceRoot? rootId with
  | none => simp [hGR] at hA
  | some root =>
  have hR : st.objects[rootId]? = some (.vspaceRoot root) :=
    (SystemState.getVSpaceRoot?_eq_some_iff st rootId root).1 hGR
  simp only [hGR, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hA
  simp only [bne_iff_ne, ne_eq] at hA
  obtain ⟨⟨⟨⟨hAs, hVa⟩, hOff⟩, hD⟩, hH⟩ := hA
  have hIn : st.objects.findsKey rootId = true :=
    ObjectStore.findsKey_of_getElem? hR
  have hRes := resolveAsidRoot_of_holds hVa hH hR hAs
  let f := rootWithoutMapping vaddr
  have hf : (f root).asid = root.asid := rfl
  let st1 := st.storeVSpaceRootWith rootId f
  have hObj1 : st1.objects[rootId]? = some (.vspaceRoot (f root)) := by
    show (st.storeVSpaceRootWith rootId f).objects[rootId]? = _
    rw [SystemState.storeVSpaceRootWith_objects hR f, ObjectStore.getElem?_insert_self_of_findsKey _ hIn]
  have hLedger : mappedRootLedger st1 rootId vaddr =
      (Architecture.descriptorStore? st rootId vaddr 0).toList := by
    unfold mappedRootLedger
    rw [show Architecture.descriptorStore? st1 rootId vaddr 0 = _ from
      descriptorStore?_storeVSpaceRootWith (f := f) hR rfl rfl rfl vaddr 0]
  have hStore : storeObject rootId (.vspaceRoot (f root))
      (Architecture.recordPhysicalWrites st (Architecture.descriptorStore? st rootId vaddr 0).toList)
      = .ok ((), Architecture.recordPhysicalWrites st1 (mappedRootLedger st1 rootId vaddr)) := by
    rw [hLedger, ← storeVSpaceRootWith_recordPhysicalWrites]
    exact SystemState.storeObject_vspaceRoot_eq_storeVSpaceRootWith
      (st := Architecture.recordPhysicalWrites st _) hR f
  unfold Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast Architecture.withIcacheBroadcast
    Architecture.vspaceUnmapPageWithShootdownPerCore Architecture.vspaceUnmapPageWithShootdown
    Architecture.vspaceUnmapPageWithFlush Architecture.vspaceUnmapPage
  rw [hRes]
  dsimp only
  rw [ite_eq_right (by simp [hOff, hD])]
  have hStore' : storeObject rootId (.vspaceRoot (root.unmapPage vaddr))
      (Architecture.recordPhysicalWrites st
        (Architecture.descriptorStore? st rootId vaddr 0).toList) =
      .ok ((), Architecture.recordPhysicalWrites st1 (mappedRootLedger st1 rootId vaddr)) := hStore
  rw [Architecture.storeThenWriteLeaf, Architecture.storeThenWriteEntry_of_store hStore']
  unfold vspaceUnmapPerformAt
  dsimp only [Architecture.withShootdownRound]
  simp only [Architecture.tlbShootdownBroadcastPage_eq]
  cases Architecture.unmapIcacheOperand st asid vaddr <;> rfl

/-- The unmap's writes before its instruction-cache operand: the mapping erased
in the root's slot, its descriptor on the ledger, the leaf entry written
invalid, the flush, the shootdown round and the initiator's drain
(`vspaceUnmapPerformAt`'s first six steps). -/
@[noinline] def vspaceUnmapWritesAt (ec : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (rootId : SeLe4n.ObjId) (st : SystemState) : SystemState :=
  let st1 := st.storeVSpaceRootWith rootId (rootWithoutMapping vaddr)
  let st1 := Architecture.recordPhysicalWrites st1 (mappedRootLedger st1 rootId vaddr)
  let st1 := Architecture.writeLeafEntryState rootId vaddr 0 0 st1
  let st2 := { st1 with tlb := adapterFlushTlbByVAddr st1.tlb asid vaddr }
  let st3 := Architecture.tlbShootdownBroadcastPage st2 ec
    (Architecture.shootdownTargets ec) asid vaddr
  Architecture.drainInitiatorPageOnCore st3 ec asid vaddr

/-- An executable unmap's instruction-cache broadcast and its record, as
`vspaceUnifyPerformAtCells` writes a unify's: over an empty ledger the operand
is written over the drained ledger's cells first (`recordIcacheIvauCells`) and
the broadcast reads it back, so neither an operand nor a list cell is built; a
ledger that is not empty takes the specification's writes
(`recordUnmapIvauAt_eq`). -/
@[noinline] def recordUnmapIvauAt (paddr : SeLe4n.PAddr) (st : SystemState) : SystemState :=
  match st.pendingIcacheMaintenance with
  | [] =>
    let st1 := Architecture.recordIcacheIvauCells st paddr
    match st1.pendingIcacheMaintenance with
    | op :: _ => Architecture.icInvalidateBroadcast st1 Architecture.icBroadcastReach op
    | [] => Architecture.icInvalidateBroadcast st1 Architecture.icBroadcastReach (.ivauPage paddr)
  | _ :: _ =>
    Architecture.recordIcacheMaintenance
      (Architecture.icInvalidateBroadcast st Architecture.icBroadcastReach (.ivauPage paddr))
      (.ivauPage paddr)

theorem recordUnmapIvauAt_eq (paddr : SeLe4n.PAddr) (st : SystemState) :
    recordUnmapIvauAt paddr st =
      Architecture.recordIcacheMaintenance
        (Architecture.icInvalidateBroadcast st Architecture.icBroadcastReach (.ivauPage paddr))
        (.ivauPage paddr) := by
  unfold recordUnmapIvauAt
  cases hP : st.pendingIcacheMaintenance with
  | nil =>
    dsimp only
    rw [Architecture.recordIcacheIvauCells_eq st paddr hP,
      Architecture.recordIcacheMaintenance_of_nil hP]
    rfl
  | cons _ _ => rfl

/-- **`vspaceUnmapPerformAt` as compiled**: whether the mapping is executable,
and its frame's address, are read from the root before the first write, as
words, so no operand or `Option` is built and the root is not held across its
store; the writes follow (`vspaceUnmapWritesAt`), then, for an executable
mapping, the instruction-cache broadcast over the ledger's spare cells
(`recordUnmapIvauAt`).  Equal to the specification
(`vspaceUnmapPerformAt_eq_cells`). -/
def vspaceUnmapPerformAtCells (ec : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (rootId : SeLe4n.ObjId) (st : SystemState) : SystemState :=
  match Architecture.resolveAsidRoot st asid with
  | some (rid, _) =>
    match Architecture.leafTranslationAt? st rid vaddr with
    | some (paddr, perms) =>
      if perms.execute then recordUnmapIvauAt paddr (vspaceUnmapWritesAt ec asid vaddr rootId st)
      else vspaceUnmapWritesAt ec asid vaddr rootId st
    | none => vspaceUnmapWritesAt ec asid vaddr rootId st
  | none => vspaceUnmapWritesAt ec asid vaddr rootId st

@[csimp] theorem vspaceUnmapPerformAt_eq_cells :
    @vspaceUnmapPerformAt = @vspaceUnmapPerformAtCells := by
  funext ec asid vaddr rootId st
  unfold vspaceUnmapPerformAt vspaceUnmapPerformAtCells Architecture.unmapIcacheOperand
    Architecture.unmapExecutablePaddrSpec
  rw [show vspaceUnmapWritesAt ec asid vaddr rootId st =
      Architecture.drainInitiatorPageOnCore
        (Architecture.tlbShootdownBroadcastPage
          { Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr) 0 0
              (Architecture.recordPhysicalWrites (st.storeVSpaceRootWith rootId (rootWithoutMapping vaddr))
                (mappedRootLedger (st.storeVSpaceRootWith rootId (rootWithoutMapping vaddr)) rootId vaddr)) with
            tlb := adapterFlushTlbByVAddr
              (Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr) 0 0
                (Architecture.recordPhysicalWrites (st.storeVSpaceRootWith rootId (rootWithoutMapping vaddr))
                  (mappedRootLedger (st.storeVSpaceRootWith rootId (rootWithoutMapping vaddr)) rootId vaddr))).tlb
              asid vaddr }
          ec (Architecture.shootdownTargets ec) asid vaddr) ec asid vaddr from rfl]
  cases Architecture.resolveAsidRoot st asid with
  | none => rfl
  | some rr =>
    obtain ⟨rid, _⟩ := rr
    dsimp only [Option.bind]
    cases Architecture.leafTranslationAt? st rid vaddr with
    | none => rfl
    | some lk =>
      obtain ⟨paddr, perms⟩ := lk
      dsimp only
      cases perms.execute
      · rfl
      · simp only [↓reduceIte, Option.map, recordUnmapIvauAt_eq]

end SeLe4n.Kernel
