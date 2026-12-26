-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.State
import SeLe4n.Kernel.Architecture.HardwareTables
import SeLe4n.Kernel.Architecture.PerCoreTlbModel
import SeLe4n.Kernel.Architecture.PerCoreCacheModel

/-!
# Intermediate page tables — seL4's `seL4_ARM_PageTable_Map` / `_Unmap`

**WS-BP BP7.1 (`v0.36.12`).**  A carved address space (`VSpaceRoot.tableBase =
some _`) owns its top-level table page and nothing below it.  A 48-bit,
4 KiB-granule walk passes through three more levels, and each is a page of RAM
someone must provide — in seL4, a `seL4_ARM_PageTable` object the address
space's owner carves from an untyped and installs with
`seL4_ARM_PageTable_Map`.  This module is those two operations.

* `pageTableMap tableId rootId vaddr` installs the table at the **shallowest
  level the walk to `vaddr` is missing** (`walkMissingLevel?`), so a table
  is never installed beneath an absent one and the three levels come in order.
  It writes both sides of the install together: the parent's entry names
  the table (`writeSlotEntry`) and the table records where it sits
  (`PageTableObject.installedIn`).  A table with a record, live or stale,
  is not installed again (`.invalidCapability`, seL4's `capPTIsMapped`) until
  its own unmap clears the record and zeroes its page; a root the boot configured
  owns no page for a table to hang from (`.invalidArgument`); an address outside
  the 48-bit space has no walk (`.addressOutOfBounds`); and a walk already
  complete has nowhere to put another table (`.targetSlotOccupied`, seL4's
  `seL4_DeleteFirst`).
* `pageTableUnmap tableId` is seL4's `performPageTableInvocationUnmap`
  (WS-SX SX42.1): it clears the parent's entry and the record **even while
  something still translates through the table**.  The table's own
  page is zeroed (seL4's `clearMemory` of the table), so the table and every
  table installed beneath it leave the root's walk, the translations and epochs whose walk passed through it are erased from the
  root (`VSpaceRoot.withoutSubtree`), and the address space's ASID is
  invalidated, as `unmapPageTable` invalidates it.  WS-SX SX53.3 part 1: as in
  seL4, nothing beneath the table is written: the deeper tables keep their
  pages and their records, now stale, as the final delete's detach leaves them,
  so an unmap records at most three writes (`detachWrites_length_le`).  A stale
  table is reached by no walk (`walkTable_beneath_zero`) and is not
  installed again until its own unmap, which zeroes its page
  (`pageTableUnmap_of_stale`, `pageTableMap_of_recorded`).  As in seL4, the frame capabilities whose mappings passed through the
  table keep their records, which leaves the records stale (seL4's
  `capFMappedASID`), and a stale record is dead: its epoch is gone from the
  root and a frame never reuses an epoch, so no reader takes it for live
  (`pageTableUnmap_ok_recordsDead`, D71).  Until `v0.37.72` the unmap refused
  (`.revocationRequired`) while anything translated through the table.

**The entries are the truth.**  A table is installed exactly when the walk to
the slot its record names finds it (`pageTableInstallLive`, `walkTable`).  The
finalisation clears the parent's entry only, so the tables it takes out keep a stale record;
every reader asks the live question, so a stale record reads as installed
nowhere.

A frame is mapped into a carved address space only where the walk is complete
(`Architecture.asidTranslationReady`, read by the live `.vspaceMap` arm).
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- Addresses a thread's translation tables may cover: the user window
(`VAddr.inUserWindow`, WS-BP BP7.2) — canonical, and past level-0 entry 0,
which every user root gives to the kernel's own window.  A table installed for a
lower address would take that slot. -/
def pageTableAddressable (vaddr : SeLe4n.VAddr) : Bool :=
  vaddr.inUserWindow

/-- An address a table may cover is canonical: past the user top is refused
first (`pageTableMap`), so the user window's check never meets it. -/
theorem pageTableAddressable_isCanonical {vaddr : SeLe4n.VAddr}
    (h : pageTableAddressable vaddr = true) : vaddr.isCanonical = true := by
  simp only [pageTableAddressable, SeLe4n.VAddr.inUserWindow, Bool.and_eq_true,
    decide_eq_true_eq] at h
  simp only [SeLe4n.VAddr.isCanonical, decide_eq_true_eq]
  exact h.2

/-- **An address the table installed at `(level, index)` translates**: its
level-`level` index is `index`. -/
@[inline] def addressBeneath (level index : Nat) (vaddr : SeLe4n.VAddr) : Bool :=
  PageTableSlot.indexOf level vaddr == index

/-- **Does the walk an install record names find the table `tableId`?**  Read
from the entries, at most three of them (`walkTable`). -/
noncomputable def tableHeldAt (st : SystemState) (inst : PageTableInstall) (tableId : SeLe4n.ObjId) :
    Bool :=
  walkTable st inst.root inst.level inst.index != 0 &&
    walkTable st inst.root inst.level inst.index == tableId.word

/-- `tableHeldAt` on the record's words, one walk (`tableHeldAt_eq_words`). -/
@[inline] def tableHeldAtW (st : SystemState) (inst : PageTableInstall) (tableId : SeLe4n.ObjId) :
    Bool :=
  let table := walkTableW st inst.root inst.levelWord inst.indexWord
  table != 0 && table == tableId.word

@[csimp] theorem tableHeldAt_eq_words : @tableHeldAt = @tableHeldAtW := by
  funext st inst tableId
  unfold tableHeldAt tableHeldAtW
  rw [walkTableW_eq]; rfl

/-- **Is the table installed?**  The address space is the truth and the table's
record a pointer to where to look: the table is installed exactly when its
record names a root and the walk from that root to the slot the record names
finds this table (`tableHeldAt`), as seL4's `unmapPageTable` walks to the entry
and compares it.  A record whose walk no longer finds the table is **stale** —
what a finalisation, or an unmap of a table above it, leaves behind when it
takes a table out of an address space without writing the table
(`finalisePageTables`) — and reads as installed nowhere: its final delete owes
no detach, `.pageTableUnmap` zeroes its page and clears its record, and until
then `.pageTableMap` refuses it (WS-SX SX53.3 part 1, seL4's `capPTIsMapped`),
since its page may still hold the entries it had. -/
def pageTableInstallLive (st : SystemState) (tableId : SeLe4n.ObjId) : Bool :=
  match st.getPageTable? tableId with
  | some table =>
    match table.installedIn with
    | some inst => tableHeldAt st inst tableId
    | none => false
  | none => false

/-- **Does a capability name an installed page table?** -/
noncomputable def capabilityNamesInstalledPageTable (st : SystemState) (cap : Capability) : Bool :=
  match cap.target with
  | .object id => pageTableInstallLive st id
  | _ => false

/-- **Does any slot of `cn` hold a capability naming an installed page table?**
Destroying the last such capability owes taking the table out of its address
space (`finaliseDestroyedCapabilities`), which a CNode's destruction by retype
does not perform — so the retype refuses a CNode for which this holds, as it
refuses one holding a frame capability's mapping record.  Delete those
capabilities first. -/
noncomputable def cnodeHoldsInstalledPageTableCap (st : SystemState) (cn : CNode) : Bool :=
  !(cn.allSlots fun _ cap => !capabilityNamesInstalledPageTable st cap)

/-- WS-SX SX53.2 part 7: **whether the root at `rootId` is the address space its
ASID names**, seL4's `findVSpaceForASID` check, which every path that acts
through a root's ASID makes first (`unmapPageTable`, `deleteASID`, `setVMRoot`).
An unassigned root (`ASID.invalid`) is not, and neither is a root whose pool
was deleted: its entry is gone, or names another root once the slot is made
again and the ASID assigned again.  Nothing is invalidated through such a
root's ASID, which is no longer its own. -/
@[inline] def rootAsidLive (st : SystemState) (rootId : SeLe4n.ObjId) (root : VSpaceRoot) : Bool :=
  st.asidHolds root.asid rootId

/-- A live root's ASID binds it. -/
theorem asidLookup_of_rootAsidLive {st : SystemState} {rootId : SeLe4n.ObjId} {root : VSpaceRoot}
    (h : rootAsidLive st rootId root = true) : st.asidLookup root.asid = some rootId :=
  SystemState.asidLookup_of_asidHolds h

/-- Two states that bind alike agree on which roots are live. -/
theorem rootAsidLive_congr {st st' : SystemState} (h : st'.asidLookup = st.asidLookup)
    (rootId : SeLe4n.ObjId) (root : VSpaceRoot) :
    rootAsidLive st' rootId root = rootAsidLive st rootId root := by
  unfold rootAsidLive
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hL
    exact SystemState.asidHolds_of_asidLookup (h ▸ SystemState.asidLookup_of_asidHolds hL)
  · intro hL
    exact SystemState.asidHolds_of_asidLookup (h.symm ▸ SystemState.asidLookup_of_asidHolds hL)

/-- **The zeroing of the page table `table`'s own page** (seL4's
`clearMemory` of the table), none when `table` is no page table. -/
@[inline] def tablePageZero? (st : SystemState) (table : SeLe4n.ObjId) : Option PhysicalWrite :=
  (st.getPageTable? table).map fun t => .zeroPage t.base

/-- **WS-BP BP7.2, WS-SX SX53.3 part 1: the physical writes taking `table` out
of `root` owes**, in the order seL4's `unmapPageTable` and then `clearMemory`
make them: the parent entry cleared; the address space's ASID invalidated,
since the walk caches intermediate levels, while the ASID is still the root's
own (`rootAsidLive`); then the table's own page zeroed.  The zeroing's
maintenance (`PhysicalWrite.icacheMaintenance`, ending in `IC IALLUIS`) so runs
once no core can translate through the subtree, and no instruction fetch can
refill a line between the two (`detachIcacheBroadcast`).  Three writes at most, however many
tables lie beneath: a table beneath keeps its page and its record, which is
stale once the table above leaves the walk, and `pageTableMap` refuses a
table with a record (`pageTableMap_of_recorded`), so it is installed again
only after its own unmap zeroes its page, as seL4's `capPTIsMapped` refuses
it. -/
noncomputable def detachWrites (st : SystemState) (root : VSpaceRoot) (inst : PageTableInstall)
    (table : SeLe4n.ObjId) : List PhysicalWrite :=
  (slotStore? st inst.root inst.level inst.index 0).toList ++
    (if rootAsidLive st inst.root root then [.invalidateAsid root.asid] else []) ++
    (tablePageZero? st table).toList

/-- **The detach zeroes the table's own page** (seL4's `clearMemory`). -/
theorem detachWrites_zeroPage_mem {st : SystemState} {root : VSpaceRoot} {inst : PageTableInstall}
    {table : SeLe4n.ObjId} {t : PageTableObject} (hT : st.getPageTable? table = some t) :
    PhysicalWrite.zeroPage t.base ∈ detachWrites st root inst table := by
  unfold detachWrites tablePageZero?
  simp [hT]

/-- **A detach records at most three writes**, whatever lies beneath the
table. -/
theorem detachWrites_length_le (st : SystemState) (root : VSpaceRoot) (inst : PageTableInstall)
    (table : SeLe4n.ObjId) : (detachWrites st root inst table).length ≤ 3 := by
  unfold detachWrites
  simp only [List.length_append]
  cases slotStore? st inst.root inst.level inst.index 0 <;>
    cases tablePageZero? st table <;> split <;> simp

/-- **WS-SX SX42.1: the root once the table at `inst` has been unmapped**: the
proof-only translation and epoch views drop the addresses beneath it, which
costs nothing at run time.  The table leaves the walk with its parent's entry
(`writeSlotEntry`), and with it every table and leaf entry beneath, which sit in
tables no walk reaches any more, as seL4's `unmapPageTable` leaves them. -/
noncomputable def _root_.SeLe4n.Model.VSpaceRoot.withoutSubtree (root : VSpaceRoot)
    (inst : PageTableInstall) : VSpaceRoot :=
  (root.withMappings (·.filter fun v _ => !addressBeneath inst.level inst.index v)).withEpochs
    (·.filter fun v _ => !addressBeneath inst.level inst.index v)

theorem withoutSubtree_mappings (root : VSpaceRoot) (inst : PageTableInstall) (v : SeLe4n.VAddr) :
    (root.withoutSubtree inst).mappings[v]? =
      (root.mappings[v]?).filter (fun _ => !addressBeneath inst.level inst.index v) := by
  simp only [VSpaceRoot.withoutSubtree, VSpaceRoot.mappings_withEpochs,
    VSpaceRoot.mappings_withMappings, SeLe4n.GhostMap.getElem?_eq_get?,
    SeLe4n.GhostMap.get?_filter]

theorem withoutSubtree_mappingEpochs (root : VSpaceRoot) (inst : PageTableInstall) (v : SeLe4n.VAddr) :
    (root.withoutSubtree inst).mappingEpochs[v]? =
      (root.mappingEpochs[v]?).filter (fun _ => !addressBeneath inst.level inst.index v) := by
  simp only [VSpaceRoot.withoutSubtree, VSpaceRoot.mappingEpochs_withEpochs,
    VSpaceRoot.mappingEpochs_withMappings, SeLe4n.GhostMap.getElem?_eq_get?,
    SeLe4n.GhostMap.get?_filter]

theorem withoutSubtree_asid (root : VSpaceRoot) (inst : PageTableInstall) :
    (root.withoutSubtree inst).asid = root.asid := rfl

/-- The unmap only removes translations. -/
theorem withoutSubtree_mappings_sub {root : VSpaceRoot} {inst : PageTableInstall}
    {v : SeLe4n.VAddr} {e : SeLe4n.PAddr × PagePermissions}
    (h : (root.withoutSubtree inst).mappings[v]? = some e) : root.mappings[v]? = some e := by
  rw [withoutSubtree_mappings] at h
  cases hE : root.mappings[v]? with
  | none => rw [hE] at h; cases h
  | some m => rw [hE] at h; exact (Option.filter_eq_some_iff.mp h).1 ▸ rfl

/-- The unmap only removes epochs. -/
theorem withoutSubtree_mappingEpochs_sub {root : VSpaceRoot} {inst : PageTableInstall}
    {v : SeLe4n.VAddr} {n : UInt64}
    (h : (root.withoutSubtree inst).mappingEpochs[v]? = some n) :
    root.mappingEpochs[v]? = some n := by
  rw [withoutSubtree_mappingEpochs] at h
  cases hE : root.mappingEpochs[v]? with
  | none => rw [hE] at h; cases h
  | some m => rw [hE] at h; exact (Option.filter_eq_some_iff.mp h).1 ▸ rfl

@[simp] theorem withoutSubtree_topEntries (root : VSpaceRoot) (inst : PageTableInstall) :
    (root.withoutSubtree inst).topEntries = root.topEntries := rfl

@[simp] theorem withoutSubtree_tableBased (root : VSpaceRoot) (inst : PageTableInstall) :
    (root.withoutSubtree inst).tableBased = root.tableBased := rfl

@[simp] theorem withoutSubtree_tableBase (root : VSpaceRoot) (inst : PageTableInstall) :
    (root.withoutSubtree inst).tableBase = root.tableBase := rfl

/-- **No translation beneath the unmapped table survives.** -/
theorem withoutSubtree_mappings_beneath {root : VSpaceRoot} {inst : PageTableInstall}
    {v : SeLe4n.VAddr}
    (hv : addressBeneath inst.level inst.index v = true) :
    (root.withoutSubtree inst).mappings[v]? = none := by
  rw [withoutSubtree_mappings]
  cases root.mappings[v]? <;> simp [hv]

/-- **No epoch beneath the unmapped table survives.** -/
theorem withoutSubtree_mappingEpochs_beneath {root : VSpaceRoot} {inst : PageTableInstall}
    {v : SeLe4n.VAddr}
    (hv : addressBeneath inst.level inst.index v = true) :
    (root.withoutSubtree inst).mappingEpochs[v]? = none := by
  rw [withoutSubtree_mappingEpochs]
  cases root.mappingEpochs[v]? <;> simp [hv]

/-- Every translation outside the unmapped table stays. -/
theorem withoutSubtree_mappings_of_not {root : VSpaceRoot} {inst : PageTableInstall}
    {v : SeLe4n.VAddr}
    (hv : addressBeneath inst.level inst.index v = false) :
    (root.withoutSubtree inst).mappings[v]? = root.mappings[v]? := by
  rw [withoutSubtree_mappings]
  cases root.mappings[v]? <;> simp [hv]

/-- Every epoch outside the unmapped table stays. -/
theorem withoutSubtree_mappingEpochs_of_not {root : VSpaceRoot} {inst : PageTableInstall}
    {v : SeLe4n.VAddr}
    (hv : addressBeneath inst.level inst.index v = false) :
    (root.withoutSubtree inst).mappingEpochs[v]? = root.mappingEpochs[v]? := by
  rw [withoutSubtree_mappingEpochs]
  cases root.mappingEpochs[v]? <;> simp [hv]

/-- The table's record once installed at `(root, level, index)`. -/
def _root_.SeLe4n.Model.PageTableObject.installedAt (table : PageTableObject) (root : SeLe4n.ObjId)
    (level index : Nat) : PageTableObject :=
  { table with
    installed := true, installRoot := root, installLevel := UInt64.ofNat level
    installIndex := UInt64.ofNat index }

/-- `installedAt` with the level and index as words. -/
@[inline] def _root_.SeLe4n.Model.PageTableObject.installedAtW (table : PageTableObject)
    (root : SeLe4n.ObjId) (level index : UInt64) : PageTableObject :=
  { table with installed := true, installRoot := root, installLevel := level, installIndex := index }

theorem _root_.SeLe4n.Model.PageTableObject.installedAtW_eq (table : PageTableObject)
    (root : SeLe4n.ObjId) (level index : UInt64) :
    table.installedAtW root level index = table.installedAt root level.toNat index.toNat := by
  simp only [PageTableObject.installedAtW, PageTableObject.installedAt, UInt64.ofNat_toNat]

/-- The address space a `.pageTableMap` names at MR0: its argument capability
`0` (seL4's `decodeARMPageTableInvocation` answers a VSpace capability that names
no address space `invalidCapNumber = 1`). -/
def pageTableMapRootCapNumber : UInt64 := 1

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **`seL4_ARM_PageTable_Map`**: install the page table `tableId` in the address
space `rootId` at the shallowest level the walk to `vaddr` is missing. -/
noncomputable def pageTableMap (tableId rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr) : Kernel Unit :=
  fun st =>
    match st.getPageTable? tableId, st.getVSpaceRoot? rootId with
    | none, _ => .error (.invalidCapability 0)
    | _, none => .error (.invalidCapability pageTableMapRootCapNumber)
    | some table, some root =>
      -- WS-SX SX53.3 part 1: seL4's `capPTIsMapped`: a table with a record,
      -- live or stale, is `InvalidCapability 0` until its own unmap clears
      -- the record and zeroes its page.
      if table.installed then .error (.invalidCapability 0)
      -- WS-SX SX53.2 part 3: seL4's `isValidNativeRoot` — an address space no
      -- ASID names (`capVSIsMapped` clear) is `InvalidCapability 1`.
      else if root.asid = SeLe4n.ASID.invalid then
        .error (.invalidCapability pageTableMapRootCapNumber)
      else if root.tableBase.isNone then .error (.invalidArgument 0)
      -- seL4's `decodeARMPageTableInvocation`: an address past the user top
      -- (`vaddr > USER_TOP`) is `seL4_InvalidArgument` naming argument 0.
      else if !vaddr.isCanonical then .error (.invalidArgument 0)
      -- WS-SX SX53.2 part 7: seL4's `findVSpaceForASID` check: an ASID whose
      -- pool or entry is gone is `seL4_FailedLookup` (`.asidNotBound`, as the
      -- frame map answers it), and one naming another root, its pool made
      -- again and the ASID assigned again, is `InvalidCapability 1`.
      else if (resolveAsidRoot st root.asid).isNone then .error .asidNotBound
      else if !rootAsidLive st rootId root then .error (.invalidCapability pageTableMapRootCapNumber)
      else if !pageTableAddressable vaddr then .error .addressOutOfBounds
      else
        match walkMissingLevel? st rootId vaddr with
        | none => .error .targetSlotOccupied
        | some level =>
          let index := PageTableSlot.indexOf level vaddr
          match storeObject tableId (.pageTable (table.installedAt rootId level index)) st with
          | .error e => .error e
          | .ok ((), st1) =>
            -- WS-BP BP7.2: the parent entry now names the table's page, on
            -- the hardware's entry and (WS-SX SX53.3 part 3.3) in the parent's
            -- entry array, as seL4's `performPageTableInvocationMap` stores it.
            writeSlotEntry rootId level index (tableDescriptorValue table.base)
              (tableEntryObjectWord tableId)
              (recordPhysicalWrites st1
                (slotStore? st1 rootId level index (tableDescriptorValue table.base)).toList)

/-- **A table detach's instruction-cache maintenance**: `IC IALLUIS` on every
core.  The HAL performs it as the maintenance of the detach's page zeroings
(`PhysicalWrite.icacheMaintenance` of `.zeroPage` is `cleanRangeIallu`, which
invalidates every line in the domain), so it is applied here and not recorded on
the instruction-cache ledger: the subtree's executable pages are not
enumerated, and their lines would otherwise outlive their translations
(`pageTableUnmap_preserves_icacheCoherent_perCore`). -/
def detachIcacheBroadcast (st : SystemState) : SystemState :=
  icInvalidateBroadcast st icBroadcastReach .iallu

theorem detachIcacheBroadcast_eq_with (st : SystemState) :
    detachIcacheBroadcast st =
      { st with perCoreICache := (detachIcacheBroadcast st).perCoreICache } :=
  rfl

/-- The broadcast moves no ghost. -/
theorem detachIcacheBroadcast_ghostsKept (st : SystemState) :
    SystemState.ghostsKept (detachIcacheBroadcast st) st := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [detachIcacheBroadcast_eq_with] <;>
    first | rfl | exact ⟨rfl, rfl⟩ | exact Nat.le_refl _ | (intro h; exact ⟨h, fun _ => rfl⟩)

@[simp] theorem detachIcacheBroadcast_objects (st : SystemState) :
    (detachIcacheBroadcast st).objects = st.objects := rfl
@[simp] theorem detachIcacheBroadcast_asidPools (st : SystemState) :
    (detachIcacheBroadcast st).asidPools = st.asidPools := rfl
@[simp] theorem detachIcacheBroadcast_machine (st : SystemState) :
    (detachIcacheBroadcast st).machine = st.machine := rfl
@[simp] theorem detachIcacheBroadcast_scheduler (st : SystemState) :
    (detachIcacheBroadcast st).scheduler = st.scheduler := rfl
@[simp] theorem detachIcacheBroadcast_perCoreTlb (st : SystemState) :
    (detachIcacheBroadcast st).perCoreTlb = st.perCoreTlb := rfl
@[simp] theorem detachIcacheBroadcast_tlb (st : SystemState) :
    (detachIcacheBroadcast st).tlb = st.tlb := rfl
@[simp] theorem detachIcacheBroadcast_tlbShootdown (st : SystemState) :
    (detachIcacheBroadcast st).tlbShootdown = st.tlbShootdown := rfl

/-- WS-SX SX42.1: **the detach's writes performed** on the state the table's
store left: recorded on the ledger (`detachWrites`), and the address space's
entries retired on the scalar TLB view and on every core's
(`tlbInvalidateAsidBroadcast`), as the `TLBI ASIDE1IS` its last write names
retires them on the hardware; and every core's instruction cache invalidated
(`detachIcacheBroadcast`, the `IC IALLUIS` the HAL performs with the zeroings).  Out of line,
so the root the unmap stores next is not live while the state is written. -/
@[noinline, reducible] noncomputable def performDetachWrites (st : SystemState) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) : SystemState :=
  detachIcacheBroadcast
    (if rootAsidLive st inst.root root then
      tlbInvalidateAsidBroadcast (recordPhysicalWrites st (detachWrites st root inst table))
        root.asid
    else recordPhysicalWrites st (detachWrites st root inst table))

theorem performDetachWrites_of_live {st : SystemState} {root : VSpaceRoot} {inst : PageTableInstall}
    {table : SeLe4n.ObjId} (h : rootAsidLive st inst.root root = true) :
    performDetachWrites st root inst table =
      detachIcacheBroadcast
        (tlbInvalidateAsidBroadcast (recordPhysicalWrites st (detachWrites st root inst table))
          root.asid) := by
  unfold performDetachWrites; rw [ite_eq_left h]

theorem performDetachWrites_of_not_live {st : SystemState} {root : VSpaceRoot}
    {inst : PageTableInstall} {table : SeLe4n.ObjId} (h : rootAsidLive st inst.root root = false) :
    performDetachWrites st root inst table =
      detachIcacheBroadcast (recordPhysicalWrites st (detachWrites st root inst table)) := by
  unfold performDetachWrites; rw [ite_eq_right (by simp [h])]

@[simp] theorem performDetachWrites_objects (st : SystemState) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    (performDetachWrites st root inst table).objects = st.objects := by
  unfold performDetachWrites; split <;> simp

@[simp] theorem performDetachWrites_asidPools (st : SystemState) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    (performDetachWrites st root inst table).asidPools = st.asidPools := by
  unfold performDetachWrites; split <;> simp

@[simp] theorem performDetachWrites_machine (st : SystemState) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    (performDetachWrites st root inst table).machine = st.machine := by
  unfold performDetachWrites; split <;> simp

@[simp] theorem performDetachWrites_scheduler (st : SystemState) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    (performDetachWrites st root inst table).scheduler = st.scheduler := by
  unfold performDetachWrites; split <;> simp [tlbInvalidateAsidBroadcast_scheduler]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **`seL4_ARM_PageTable_Unmap`** (seL4's `performPageTableInvocationUnmap`):
take the table `tableId` out of the address space it is installed in, with
everything that translated through it (`VSpaceRoot.withoutSubtree`), its page
and every detached table's page zeroed and the ASID invalidated
(`detachWrites`), on the hardware and on every core's modelled view
(`performDetachWrites`).  A table installed nowhere is left as it is — seL4 answers
that call with success too.

WS-SX SX53.3 part 3.3: seL4's `performPageTableInvocationUnmap` runs
`unmapPageTable`, which stores the invalid entry in the parent, then
`clearMemory` over the table's page, and clears `capPTIsMapped`.  So here the
parent's entry array is cleared at the slot (`writeSlotEntry`), and on every arm
with a record the table's own entries are cleared in place with the record
(`PageTableObject.uninstalled`, `TableEntries.clearAll`): this unmap is the one
step that clears a table's record, so a table with no record has every entry
invalid. -/
noncomputable def pageTableUnmap (tableId : SeLe4n.ObjId) : Kernel Unit :=
  fun st =>
    match st.getPageTable? tableId with
    | none => .error (.invalidCapability 0)
    | some table =>
      match table.installedIn with
      | none => .ok ((), st)
      | some inst =>
        match st.getVSpaceRoot? inst.root with
        | none =>
          -- The root is gone (retired with the table's own subtree): the
          -- record is cleared and the table's page zeroed (seL4's
          -- `clearMemory`, made whenever the capability is mapped).
          storeObject tableId (.pageTable table.uninstalled)
            (recordPhysicalWrites st [.zeroPage table.base])
        | some root =>
          if tableHeldAt st inst tableId then
            match storeObject tableId (.pageTable table.uninstalled) st with
            | .error e => .error e
            | .ok ((), st1) =>
              -- WS-BP BP7.2: the parent entry is cleared; WS-SX SX42.1: every
              -- detached table's page is zeroed and the translations beneath
              -- it erased, and the walk caches the address space's
              -- intermediate levels, so its ASID is invalidated, on every core
              -- (`TLBI ASIDE1IS`), which the modelled views follow.
              match storeObject inst.root (.vspaceRoot (root.withoutSubtree inst))
                (performDetachWrites st1 root inst tableId) with
              | .error e => .error e
              | .ok ((), st2) =>
                -- WS-SX SX53.3 part 3.3: the parent's entry cleared in its
                -- array too, as `unmapPageTable` stores the invalid entry.
                writeSlotEntry inst.root inst.level inst.index 0 0 st2
          else
            -- A stale record (`pageTableInstallLive`): the root no longer holds
            -- the table, so the record is cleared and the table's page zeroed,
            -- as seL4's `unmapPageTable` finds no entry and `clearMemory`
            -- still clears the table.
            storeObject tableId (.pageTable table.uninstalled)
              (recordPhysicalWrites st [.zeroPage table.base])

/-- **WS-SX SX53.3 part 1: a stale record's unmap**: the table's page zeroed
(seL4's `clearMemory`, made whenever the capability is mapped), then its
record cleared; the root, which no longer holds the table, is not written. -/
theorem pageTableUnmap_of_stale {tableId : SeLe4n.ObjId} {st : SystemState}
    {table : PageTableObject} {inst : PageTableInstall} (hT : st.getPageTable? tableId = some table)
    (hI : table.installedIn = some inst) (hLive : pageTableInstallLive st tableId = false) :
    pageTableUnmap tableId st = storeObject tableId (.pageTable table.uninstalled)
      (recordPhysicalWrites st [.zeroPage table.base]) := by
  unfold pageTableInstallLive at hLive
  rw [hT] at hLive
  dsimp only at hLive
  rw [hI] at hLive
  dsimp only at hLive
  unfold pageTableUnmap
  rw [hT]
  dsimp only
  rw [hI]
  dsimp only
  cases hR : st.getVSpaceRoot? inst.root with
  | none => rfl
  | some root =>
    simp only [hLive, Bool.false_eq_true, ↓reduceIte]

/-- A successful install is two stores: the table, recording where it now sits,
then the parent's entry naming the table (`writeSlotEntry`). -/
theorem pageTableMap_ok (tableId rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr)
    (st st' : SystemState) (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    ∃ table root level st1,
      st.getPageTable? tableId = some table ∧ st.getVSpaceRoot? rootId = some root ∧
      table.installed = false ∧ root.tableBase.isSome ∧ pageTableAddressable vaddr = true ∧
      walkMissingLevel? st rootId vaddr = some level ∧
      storeObject tableId (.pageTable (table.installedAt rootId level
        (PageTableSlot.indexOf level vaddr))) st = .ok ((), st1) ∧
      writeSlotEntry rootId level (PageTableSlot.indexOf level vaddr)
        (tableDescriptorValue table.base) (tableEntryObjectWord tableId)
        (recordPhysicalWrites st1 (slotStore? st1 rootId level
          (PageTableSlot.indexOf level vaddr) (tableDescriptorValue table.base)).toList) =
        .ok ((), st') := by
  unfold pageTableMap at h
  cases hT : st.getPageTable? tableId with
  | none => rw [hT] at h; cases h
  | some table =>
    cases hR : st.getVSpaceRoot? rootId with
    | none => rw [hT, hR] at h; cases h
    | some root =>
      rw [hT, hR] at h
      simp only at h
      cases hI : table.installed with
      | true => rw [hI] at h; simp at h
      | false =>
        rw [hI] at h
        by_cases hV : root.asid = SeLe4n.ASID.invalid
        · simp [hV] at h
        simp only [hV, ↓reduceIte] at h
        cases hB : root.tableBase with
        | none => rw [hB] at h; simp at h
        | some _ =>
          rw [hB] at h
          cases hC : vaddr.isCanonical with
          | false => rw [hC] at h; simp at h
          | true =>
          rw [hC] at h
          cases hRs : (resolveAsidRoot st root.asid).isNone with
          | true => rw [hRs] at h; simp at h
          | false =>
          rw [hRs] at h
          cases hRL : rootAsidLive st rootId root with
          | false => rw [hRL] at h; simp at h
          | true =>
          rw [hRL] at h
          cases hA : pageTableAddressable vaddr with
          | false => rw [hA] at h; simp at h
          | true =>
            rw [hA] at h
            simp only [Option.isNone_some, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte] at h
            cases hL : walkMissingLevel? st rootId vaddr with
            | none => rw [hL] at h; cases h
            | some level =>
              rw [hL] at h
              simp only at h
              cases hS : storeObject tableId _ st with
              | error e => rw [hS] at h; cases h
              | ok p =>
                obtain ⟨⟨⟩, st1⟩ := p
                rw [hS] at h
                exact ⟨table, root, level, st1, rfl, rfl, hI, by simp [hB], rfl, rfl, hS, h⟩

/-- WS-SX SX53.2 part 3: **a table is installed only in an address space an
ASID names.** -/
theorem pageTableMap_root_named {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} {root : VSpaceRoot}
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st'))
    (hR : st.getVSpaceRoot? rootId = some root) : root.asid ≠ SeLe4n.ASID.invalid := by
  intro hV
  unfold pageTableMap at h
  cases hT : st.getPageTable? tableId with
  | none => rw [hT] at h; cases h
  | some table =>
    rw [hT, hR] at h
    simp only at h
    cases hI : table.installed with
    | true => rw [hI] at h; simp at h
    | false => rw [hI] at h; simp [hV] at h

/-- **WS-SX SX53.3 part 1: a table with a record is not installed**, live or
stale (seL4's `capPTIsMapped`): `InvalidCapability 0`.  A table beneath an
unmapped or deleted table keeps its record and its page, so this is what keeps
its page out of every walk until its own unmap zeroes it
(`pageTableUnmap_records_zero`). -/
theorem pageTableMap_of_recorded {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st : SystemState} {table : PageTableObject} {root : VSpaceRoot}
    (hT : st.getPageTable? tableId = some table) (hR : st.getVSpaceRoot? rootId = some root)
    (hI : table.installed = true) :
    pageTableMap tableId rootId vaddr st = .error (.invalidCapability 0) := by
  unfold pageTableMap
  rw [hT, hR]
  simp [hI]

/-- **The install lands where the walk was missing**: after a successful
`pageTableMap` the table records the level the walk to `vaddr` lacked, and the
root is as it was, each up to its entry array, which the parent's entry write
may change (`writeSlotEntry`). -/
theorem pageTableMap_ok_installed (tableId rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr)
    (st st' : SystemState) (hObjInv : st.objects.invExt)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    ∃ table root level,
      st.getPageTable? tableId = some table ∧ st.getVSpaceRoot? rootId = some root ∧
      walkMissingLevel? st rootId vaddr = some level ∧
      (∃ r', st'.objects[rootId]? = some (.vspaceRoot r') ∧
        { r' with topEntries := root.topEntries } = root) ∧
      (∃ t', st'.objects[tableId]? = some (.pageTable t') ∧
        { t' with entries := table.entries } = table.installedAt rootId level
          (PageTableSlot.indexOf level vaddr)) := by
  obtain ⟨table, root, level, st1, hT, hR, -, -, -, hL, hS1, hW⟩ :=
    pageTableMap_ok tableId rootId vaddr st st' h
  have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hS1
  have hInv2 : (recordPhysicalWrites st1 (slotStore? st1 rootId level
      (PageTableSlot.indexOf level vaddr) (tableDescriptorValue table.base)).toList).objects.invExt := by
    rw [recordPhysicalWrites_objects]; exact hInv1
  have hNe : rootId ≠ tableId := by
    intro hEq; subst hEq
    rw [SystemState.getPageTable?_eq_some_iff] at hT; rw [SystemState.getVSpaceRoot?_eq_some_iff] at hR
    rw [hT] at hR; cases hR
  have hR2 : (recordPhysicalWrites st1 (slotStore? st1 rootId level
      (PageTableSlot.indexOf level vaddr) (tableDescriptorValue table.base)).toList).objects[rootId]? =
      some (.vspaceRoot root) := by
    rw [recordPhysicalWrites_objects, storeObject_objects_ne _ _ _ _ _ hNe hObjInv hS1]
    exact (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
  have hT2 : (recordPhysicalWrites st1 (slotStore? st1 rootId level
      (PageTableSlot.indexOf level vaddr) (tableDescriptorValue table.base)).toList).objects[tableId]? =
      some (.pageTable (table.installedAt rootId level (PageTableSlot.indexOf level vaddr))) := by
    rw [recordPhysicalWrites_objects]; exact storeObject_objects_eq _ _ _ _ hObjInv hS1
  refine ⟨table, root, level, hT, hR, hL, ?_, ?_⟩
  · rcases writeSlotEntry_objects_shape hInv2 hW rootId with hE | ⟨r, hr, hr'⟩ | ⟨t, ht, -⟩
    · exact ⟨_, hE.trans hR2, by cases root; rfl⟩
    · rw [hR2] at hr; cases hr
      exact ⟨_, hr', by cases root; rfl⟩
    · rw [hR2] at ht; cases ht
  · rcases writeSlotEntry_objects_shape hInv2 hW tableId with hE | ⟨r, hr, -⟩ | ⟨t, ht, ht'⟩
    · exact ⟨_, hE.trans hT2, rfl⟩
    · rw [hT2] at hr; cases hr
    · rw [hT2] at ht; cases ht
      exact ⟨_, ht', rfl⟩

/-- **WS-SX SX42.1: what an unmap of an installed table writes**: the root
the table was installed in, without the table, the tables beneath it and the
translations that passed through it; the table, its record cleared; nothing
else.  WS-SX SX53.3 part 3.3: each up to its entry array, and the parent's
entry cleared (`writeSlotEntry`), so a third object, a table, may have one
entry rewritten. -/
theorem pageTableUnmap_ok_live {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hObjInv : st.objects.invExt) {table : PageTableObject} {inst : PageTableInstall}
    {root : VSpaceRoot} (hT : st.getPageTable? tableId = some table)
    (hI : table.installedIn = some inst) (hR : st.getVSpaceRoot? inst.root = some root)
    (hLive : tableHeldAt st inst tableId = true)
    (h : pageTableUnmap tableId st = .ok ((), st')) :
    (∃ r', st'.objects[inst.root]? = some (.vspaceRoot r') ∧
      { r' with topEntries := root.topEntries } = root.withoutSubtree inst) ∧
    (∃ t', st'.objects[tableId]? = some (.pageTable t') ∧
      { t' with entries := table.entries.clearAll } = table.uninstalled) ∧
    ∀ k, k ≠ inst.root → k ≠ tableId → st'.objects[k]? = st.objects[k]? ∨
      ∃ t, st.objects[k]? = some (.pageTable t) ∧
        st'.objects[k]? = some (.pageTable (t.withEntry inst.index 0 0)) := by
  simp only [pageTableUnmap, hT, hI, hR, hLive, ↓reduceIte] at h
  cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
  | error e => rw [hS1] at h; cases h
  | ok p =>
    obtain ⟨⟨⟩, st1⟩ := p
    rw [hS1] at h
    have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hS1
    have hInv1' : (performDetachWrites st1 root inst tableId).objects.invExt := by
      rw [performDetachWrites_objects]; exact hInv1
    have hNe : tableId ≠ inst.root := by
      intro hEq
      rw [SystemState.getPageTable?_eq_some_iff] at hT
      rw [SystemState.getVSpaceRoot?_eq_some_iff] at hR
      rw [hEq, hR] at hT; cases hT
    dsimp only at h
    cases h2 : storeObject inst.root (.vspaceRoot (root.withoutSubtree inst))
        (performDetachWrites st1 root inst tableId) with
    | error e => rw [h2] at h; cases h
    | ok p2 =>
    obtain ⟨⟨⟩, st2⟩ := p2
    rw [h2] at h
    have hInv2 := storeObject_preserves_objects_invExt _ _ _ _ hInv1' h2
    have hR2 := storeObject_objects_eq _ _ _ _ hInv1' h2
    have hT2 : st2.objects[tableId]? = some (.pageTable table.uninstalled) := by
      rw [storeObject_objects_ne _ _ _ _ _ hNe hInv1' h2, performDetachWrites_objects]
      exact storeObject_objects_eq _ _ _ _ hObjInv hS1
    refine ⟨?_, ?_, fun k hk1 hk2 => ?_⟩
    · rcases writeSlotEntry_objects_shape hInv2 h inst.root with hE | ⟨r, hr, hr'⟩ | ⟨t, ht, -⟩
      · exact ⟨_, hE.trans hR2, rfl⟩
      · rw [hR2] at hr; cases hr; exact ⟨_, hr', rfl⟩
      · rw [hR2] at ht; cases ht
    · rcases writeSlotEntry_objects_shape hInv2 h tableId with hE | ⟨r, hr, -⟩ | ⟨t, ht, ht'⟩
      · exact ⟨_, hE.trans hT2, rfl⟩
      · rw [hT2] at hr; cases hr
      · rw [hT2] at ht; cases ht; exact ⟨_, ht', rfl⟩
    · have hK : st2.objects[k]? = st.objects[k]? := by
        rw [storeObject_objects_ne _ _ _ _ _ hk1 hInv1' h2, performDetachWrites_objects]
        exact storeObject_objects_ne _ _ _ _ _ hk2 hObjInv hS1
      rcases writeSlotEntry_objects_shape hInv2 h k with hE | ⟨r, hr, hr'⟩ | ⟨t, ht, ht'⟩
      · exact .inl (hE.trans hK)
      · -- a root's top level is written only at the unmapped root
        rcases writeSlotEntry_cases h with hEq | ⟨r0, -, -, hS⟩ | ⟨t0, hL, -, -, hS⟩
        · subst hEq; exact .inl hK
        · exact .inl (by rw [storeObject_objects_ne _ _ _ _ _ hk1 hInv2 hS, hK])
        · by_cases hk : k = parentSlotTable st2 inst.root inst.level inst.index
          · subst hk; rw [storeObject_objects_eq _ _ _ _ hInv2 hS] at hr'; cases hr'
          · exact .inl (by rw [storeObject_objects_ne _ _ _ _ _ hk hInv2 hS, hK])
      · exact .inr ⟨t, hK ▸ ht, ht'⟩

/-- A store over a page table, of a page table, leaves every ASID's resolution,
the TLB views and the shootdown state as they are. -/
theorem storeObject_pageTable_tlbFrame {st st1 : SystemState} {tableId : SeLe4n.ObjId}
    {table t : PageTableObject} (hObjInv : st.objects.invExt)
    (hTo : st.objects[tableId]? = some (.pageTable table))
    (hS : storeObject tableId (.pageTable t) st = .ok ((), st1)) :
    (∀ a, resolveAsidRoot st1 a = resolveAsidRoot st a) ∧ st1.perCoreTlb = st.perCoreTlb ∧
      st1.tlbShootdown = st.tlbShootdown ∧ st1.tlb = st.tlb := by
  have hA : st1.asidLookup = st.asidLookup :=
    storeObject_asidLookup hS hObjInv (SystemState.asidPoolAt?_of_kind hTo)
  refine ⟨fun a => ?_, storeObject_perCoreTlb_eq _ _ _ _ hS,
    storeObject_tlbShootdown_eq _ _ _ _ hS, by unfold storeObject at hS; cases hS; rfl⟩
  unfold resolveAsidRoot SystemState.getVSpaceRoot?
  rw [hA]
  cases st.asidLookup a with
  | none => rfl
  | some oid =>
    dsimp only
    by_cases hk : oid = tableId
    · subst hk; rw [storeObject_objects_eq _ _ _ _ hObjInv hS, hTo]
    · rw [storeObject_objects_ne _ _ _ _ _ hk hObjInv hS]

/-- **The unmap writes no ASID pool slot.** -/
theorem pageTableUnmap_ok_asidPools {tableId : SeLe4n.ObjId} {st st' : SystemState}
    {table : PageTableObject} {inst : PageTableInstall} {root : VSpaceRoot}
    (hT : st.getPageTable? tableId = some table)
    (hI : table.installedIn = some inst) (hR : st.getVSpaceRoot? inst.root = some root)
    (hLive : tableHeldAt st inst tableId = true)
    (h : pageTableUnmap tableId st = .ok ((), st')) : st'.asidPools = st.asidPools := by
  simp only [pageTableUnmap, hT, hI, hR, hLive, ↓reduceIte] at h
  cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
  | error e => rw [hS1] at h; cases h
  | ok p =>
    obtain ⟨⟨⟩, st1⟩ := p
    rw [hS1] at h
    dsimp only at h
    cases h2 : storeObject inst.root _ _ with
    | error e => rw [h2] at h; cases h
    | ok p2 =>
    obtain ⟨⟨⟩, st2⟩ := p2
    rw [h2] at h
    rw [writeSlotEntry_ok_with h]
    show st2.asidPools = _
    rw [storeObject_asidPools h2, performDetachWrites_asidPools, storeObject_asidPools hS1]

/-- WS-SX SX53.2 part 8: an unmap writes a table and a root, no pool, so it binds
every ASID as before. -/
theorem pageTableUnmap_ok_asidLookup {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hObjInv : st.objects.invExt) {table : PageTableObject} {inst : PageTableInstall}
    {root : VSpaceRoot} (hT : st.getPageTable? tableId = some table)
    (hI : table.installedIn = some inst) (hR : st.getVSpaceRoot? inst.root = some root)
    (hLive : tableHeldAt st inst tableId = true)
    (h : pageTableUnmap tableId st = .ok ((), st')) : st'.asidLookup = st.asidLookup := by
  obtain ⟨⟨r', hRoot', -⟩, ⟨t', hTab', -⟩, hOther⟩ := pageTableUnmap_ok_live hObjInv hT hI hR hLive h
  have hTo := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT
  have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
  refine SystemState.asidLookup_congr (SystemState.asidPoolView_congr
    (pageTableUnmap_ok_asidPools hT hI hR hLive h) fun k => ?_)
  by_cases h1 : k = inst.root
  · subst h1
    rw [SystemState.asidPoolAt?_of_kind hRoot', SystemState.asidPoolAt?_of_kind hRo]
  · by_cases h2 : k = tableId
    · subst h2
      rw [SystemState.asidPoolAt?_of_kind hTab', SystemState.asidPoolAt?_of_kind hTo]
    · rcases hOther k h1 h2 with hE | ⟨t, ht, ht'⟩
      · unfold SystemState.asidPoolAt?; rw [hE]
      · rw [SystemState.asidPoolAt?_of_kind ht', SystemState.asidPoolAt?_of_kind ht]

/-- **WS-SX SX42.1: an unmap leaves every other ASID's resolution as it was.**
The root the table was installed in keeps its ASID and its slot in the ASID
table, the table stays a table, and nothing else is written. -/
theorem pageTableUnmap_ok_resolveAsidRoot_ne {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hObjInv : st.objects.invExt) {table : PageTableObject}
    {inst : PageTableInstall} {root : VSpaceRoot} (hT : st.getPageTable? tableId = some table)
    (hI : table.installedIn = some inst) (hR : st.getVSpaceRoot? inst.root = some root)
    (hLive : tableHeldAt st inst tableId = true)
    (h : pageTableUnmap tableId st = .ok ((), st')) {a : SeLe4n.ASID}
    (ha : rootAsidLive st inst.root root = true → a ≠ root.asid) :
    resolveAsidRoot st' a = resolveAsidRoot st a := by
  obtain ⟨⟨r', hRoot', hr'⟩, ⟨t', hTab', -⟩, hOther⟩ := pageTableUnmap_ok_live hObjInv hT hI hR hLive h
  have hTo := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT
  have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
  have hNe : tableId ≠ inst.root := by intro hEq; rw [hEq, hRo] at hTo; cases hTo
  have hAs : r'.asid = root.asid := by
    have := congrArg VSpaceRoot.asid hr'; rw [withoutSubtree_asid] at this; exact this
  have hA : st'.asidLookup a = st.asidLookup a := by
    rw [pageTableUnmap_ok_asidLookup hObjInv hT hI hR hLive h]
  unfold resolveAsidRoot SystemState.getVSpaceRoot?
  rw [hA]
  cases hL : st.asidLookup a with
  | none => rfl
  | some oid =>
    dsimp only
    by_cases h1 : oid = inst.root
    · subst h1
      rw [hRoot', hRo]
      dsimp only
      have hne : root.asid ≠ a := fun hEq =>
        ha (SystemState.asidHolds_of_asidLookup (hEq ▸ hL)) hEq.symm
      rw [hAs, ite_eq_right hne, ite_eq_right hne]
    · by_cases h2 : oid = tableId
      · subst h2; rw [hTab', hTo]
      · rcases hOther oid h1 h2 with hE | ⟨t, ht, ht'⟩
        · rw [hE]
        · rw [ht, ht']

/-- **WS-SX SX42.1: an unmap keeps every core's cached translations
admissible** (`tlbInvalidationConsistent_perCore`).  The unmap erases every
translation beneath the table, and the ASID invalidation it performs retires
the address space's entries on every core (`tlbInvalidateAsidBroadcast`), so
an entry still cached is of another ASID, which resolves as it did
(`pageTableUnmap_ok_resolveAsidRoot_ne`); the shootdown state is untouched. -/
theorem pageTableUnmap_preserves_tlbInvalidationConsistent_perCore {tableId : SeLe4n.ObjId}
    {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hC : tlbInvalidationConsistent_perCore st)
    (h : pageTableUnmap tableId st = .ok ((), st')) :
    tlbInvalidationConsistent_perCore st' := by
  have hTableOnly : ∀ {table : PageTableObject} {ws : List PhysicalWrite},
      st.getPageTable? tableId = some table →
      storeObject tableId (.pageTable table.uninstalled) (recordPhysicalWrites st ws) =
        .ok ((), st') →
      tlbInvalidationConsistent_perCore st' := by
    intro table ws hT hS
    obtain ⟨hRes, hV, hSh, -⟩ := storeObject_pageTable_tlbFrame
      (by rw [recordPhysicalWrites_objects]; exact hObjInv)
      (by rw [recordPhysicalWrites_objects]; exact (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT) hS
    intro c e he
    have he' : e ∈ (tlbOnCore st c).entries := by
      unfold tlbOnCore at he ⊢; rw [hV, recordPhysicalWrites_perCoreTlb] at he; exact he
    rcases hC c e he' with ⟨rid, r, hr, hl⟩ | ⟨d, hd, hm⟩
    · exact Or.inl ⟨rid, r, (hRes _).trans hr, hl⟩
    · exact Or.inr ⟨d, by rw [hSh, recordPhysicalWrites_tlbShootdown]; exact hd, hm⟩
  cases hT : st.getPageTable? tableId with
  | none => simp [pageTableUnmap, hT] at h
  | some table =>
  cases hI : table.installedIn with
  | none => simp only [pageTableUnmap, hT, hI] at h; cases h; exact hC
  | some inst =>
  cases hR : st.getVSpaceRoot? inst.root with
  | none => simp only [pageTableUnmap, hT, hI, hR] at h; exact hTableOnly hT h
  | some root =>
  by_cases hLive : tableHeldAt st inst tableId = true
  · have hRes := fun {a : SeLe4n.ASID}
        (ha : rootAsidLive st inst.root root = true → a ≠ root.asid) =>
      pageTableUnmap_ok_resolveAsidRoot_ne hObjInv hT hI hR hLive h ha
    simp only [pageTableUnmap, hT, hI, hR, hLive, ↓reduceIte] at h
    cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
    | error e => rw [hS1] at h; cases h
    | ok p =>
      obtain ⟨⟨⟩, st1⟩ := p
      rw [hS1] at h
      dsimp only at h
      cases h2 : storeObject inst.root (.vspaceRoot (root.withoutSubtree inst))
          (performDetachWrites st1 root inst tableId) with
      | error e => rw [h2] at h; cases h
      | ok p2 =>
      obtain ⟨⟨⟩, st2⟩ := p2
      rw [h2] at h
      have hWith := writeSlotEntry_ok_with h
      clear h
      have h := h2
      clear h2
      have hRL : rootAsidLive st1 inst.root root = rootAsidLive st inst.root root :=
        rootAsidLive_congr (storeObject_asidLookup hS1 hObjInv (SystemState.asidPoolAt?_of_kind
          ((SystemState.getPageTable?_eq_some_iff _ _ _).1 hT))) _ _
      have hV1 := storeObject_perCoreTlb_eq _ _ _ _ hS1
      have hSh1 := storeObject_tlbShootdown_eq _ _ _ _ hS1
      intro c e he
      cases hLv : rootAsidLive st inst.root root with
      | true =>
        rw [performDetachWrites_of_live (hRL.trans hLv)] at h
        have hV := (congrArg SystemState.perCoreTlb hWith).trans (storeObject_perCoreTlb_eq _ _ _ _ h)
        have hSh := (congrArg SystemState.tlbShootdown hWith).trans
          (storeObject_tlbShootdown_eq _ _ _ _ h)
        have he1 : e ∈ (tlbOnCore (tlbInvalidateAsidBroadcast (recordPhysicalWrites st1
            (detachWrites st1 root inst tableId)) root.asid) c).entries := by
          unfold tlbOnCore at he ⊢; rw [← detachIcacheBroadcast_perCoreTlb, ← hV]; exact he
        obtain ⟨he2, hne⟩ := mem_tlbInvalidateAsidBroadcast he1
        have he3 : e ∈ (tlbOnCore st c).entries := by
          unfold tlbOnCore at he2 ⊢; rw [recordPhysicalWrites_perCoreTlb, hV1] at he2; exact he2
        rcases hC c e he3 with ⟨rid, r, hr, hl⟩ | ⟨d, hd, hm⟩
        · exact Or.inl ⟨rid, r, (hRes (fun _ => hne)).trans hr, hl⟩
        · refine Or.inr ⟨d, ?_, hm⟩
          rw [hSh, detachIcacheBroadcast_tlbShootdown, tlbInvalidateAsidBroadcast_tlbShootdown, recordPhysicalWrites_tlbShootdown, hSh1]
          exact hd
      | false =>
        rw [performDetachWrites_of_not_live (hRL.trans hLv)] at h
        have hV := (congrArg SystemState.perCoreTlb hWith).trans (storeObject_perCoreTlb_eq _ _ _ _ h)
        have hSh := (congrArg SystemState.tlbShootdown hWith).trans
          (storeObject_tlbShootdown_eq _ _ _ _ h)
        have he3 : e ∈ (tlbOnCore st c).entries := by
          unfold tlbOnCore at he ⊢; rw [hV, detachIcacheBroadcast_perCoreTlb, recordPhysicalWrites_perCoreTlb, hV1] at he; exact he
        rcases hC c e he3 with ⟨rid, r, hr, hl⟩ | ⟨d, hd, hm⟩
        · exact Or.inl ⟨rid, r, (hRes (fun hT' => by rw [hLv] at hT'; cases hT')).trans hr, hl⟩
        · refine Or.inr ⟨d, ?_, hm⟩
          rw [hSh, detachIcacheBroadcast_tlbShootdown, recordPhysicalWrites_tlbShootdown, hSh1]
          exact hd
  · simp only [pageTableUnmap, hT, hI, hR, hLive, Bool.false_eq_true, ↓reduceIte] at h
    exact hTableOnly hT h

/-- **A table detach's broadcast leaves no instruction-cache line on any core**:
`IC IALLUIS` reaches every core (`icBroadcastReach_cover`). -/
theorem detachIcacheBroadcast_lines (st : SystemState) (c : Concurrency.CoreId) :
    (icacheOnCore (detachIcacheBroadcast st) c).lines = [] := by
  show (icacheOnCore (icInvalidateBroadcast st icBroadcastReach .iallu) c).lines = []
  rw [icInvalidateBroadcast_icacheOnCore, ite_eq_left (icBroadcastReach_cover c),
    applyICacheInvalidation_iallu]

/-- **`seL4_ARM_PageTable_Unmap` keeps every core's instruction cache coherent**
(`icacheCoherent_perCore`): a detach invalidates every core's instruction cache
(`detachIcacheBroadcast`), so no line outlives the executable pages the
detached subtree mapped; an unmap that detaches nothing changes no translation,
so every cached line keeps its own. -/
theorem pageTableUnmap_preserves_icacheCoherent_perCore {tableId : SeLe4n.ObjId}
    {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hC : icacheCoherent_perCore st)
    (h : pageTableUnmap tableId st = .ok ((), st')) :
    icacheCoherent_perCore st' := by
  have hLine : ∀ {l : ICacheLine}, (∀ a, resolveAsidRoot st' a = resolveAsidRoot st a) →
      icacheLineConsistent st l → icacheLineConsistent st' l := by
    intro l hRes hl
    obtain ⟨⟨rid, r, hr, hlk⟩, hx⟩ := hl
    exact ⟨⟨rid, r, (hRes _).trans hr, hlk⟩, hx⟩
  have hTableOnly : ∀ {table : PageTableObject} {ws : List PhysicalWrite},
      st.getPageTable? tableId = some table →
      storeObject tableId (.pageTable table.uninstalled) (recordPhysicalWrites st ws) =
        .ok ((), st') →
      icacheCoherent_perCore st' := by
    intro table ws hT hS
    obtain ⟨hRes, -, -, -⟩ := storeObject_pageTable_tlbFrame
      (by rw [recordPhysicalWrites_objects]; exact hObjInv)
      (by rw [recordPhysicalWrites_objects]; exact (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT) hS
    have hI := storeObject_perCoreICache_eq _ _ _ _ hS
    intro c l hl
    have hl' : l ∈ (icacheOnCore st c).lines := by
      unfold icacheOnCore at hl ⊢; rw [hI, recordPhysicalWrites_perCoreICache] at hl; exact hl
    exact hLine hRes (hC c l hl')
  cases hT : st.getPageTable? tableId with
  | none => simp [pageTableUnmap, hT] at h
  | some table =>
  cases hI : table.installedIn with
  | none => simp only [pageTableUnmap, hT, hI] at h; cases h; exact hC
  | some inst =>
  cases hR : st.getVSpaceRoot? inst.root with
  | none => simp only [pageTableUnmap, hT, hI, hR] at h; exact hTableOnly hT h
  | some root =>
  by_cases hLive : tableHeldAt st inst tableId = true
  · simp only [pageTableUnmap, hT, hI, hR, hLive, ↓reduceIte] at h
    cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
    | error e => rw [hS1] at h; cases h
    | ok p =>
      obtain ⟨⟨⟩, st1⟩ := p
      rw [hS1] at h
      dsimp only at h
      cases h2 : storeObject inst.root (.vspaceRoot (root.withoutSubtree inst))
          (performDetachWrites st1 root inst tableId) with
      | error e => rw [h2] at h; cases h
      | ok p2 =>
      obtain ⟨⟨⟩, st2⟩ := p2
      rw [h2] at h
      have hWith := writeSlotEntry_ok_with h
      intro c l hl
      have hI2 := (congrArg SystemState.perCoreICache hWith).trans
        (storeObject_perCoreICache_eq _ _ _ _ h2)
      unfold performDetachWrites at hI2
      have hE := detachIcacheBroadcast_lines (if rootAsidLive st1 inst.root root then
        tlbInvalidateAsidBroadcast (recordPhysicalWrites st1 (detachWrites st1 root inst tableId))
          root.asid
      else recordPhysicalWrites st1 (detachWrites st1 root inst tableId)) c
      unfold icacheOnCore at hl hE; rw [hI2, hE] at hl; cases hl
  · simp only [pageTableUnmap, hT, hI, hR, hLive, Bool.false_eq_true, ↓reduceIte] at h
    exact hTableOnly hT h

/-- **WS-SX SX42.1: an unmap keeps the scalar TLB view consistent**
(`tlbConsistent`): the ASID invalidation flushes the address space's entries
from it, and every other ASID resolves as it did. -/
theorem pageTableUnmap_preserves_tlbConsistent {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hObjInv : st.objects.invExt)
    (hC : tlbConsistent st st.tlb) (h : pageTableUnmap tableId st = .ok ((), st')) :
    tlbConsistent st' st'.tlb := by
  have hTableOnly : ∀ {table : PageTableObject} {ws : List PhysicalWrite},
      st.getPageTable? tableId = some table →
      storeObject tableId (.pageTable table.uninstalled) (recordPhysicalWrites st ws) =
        .ok ((), st') →
      tlbConsistent st' st'.tlb := by
    intro table ws hT hS
    obtain ⟨hRes, -, -, hTl⟩ := storeObject_pageTable_tlbFrame
      (by rw [recordPhysicalWrites_objects]; exact hObjInv)
      (by rw [recordPhysicalWrites_objects]; exact (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT) hS
    intro e he rid r hr
    rw [hTl, recordPhysicalWrites_tlb] at he
    exact hC e he rid r ((hRes _).symm.trans hr)
  cases hT : st.getPageTable? tableId with
  | none => simp [pageTableUnmap, hT] at h
  | some table =>
  cases hI : table.installedIn with
  | none => simp only [pageTableUnmap, hT, hI] at h; cases h; exact hC
  | some inst =>
  cases hR : st.getVSpaceRoot? inst.root with
  | none => simp only [pageTableUnmap, hT, hI, hR] at h; exact hTableOnly hT h
  | some root =>
  by_cases hLive : tableHeldAt st inst tableId = true
  · have hRes := fun {a : SeLe4n.ASID}
        (ha : rootAsidLive st inst.root root = true → a ≠ root.asid) =>
      pageTableUnmap_ok_resolveAsidRoot_ne hObjInv hT hI hR hLive h ha
    simp only [pageTableUnmap, hT, hI, hR, hLive, ↓reduceIte] at h
    cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
    | error e => rw [hS1] at h; cases h
    | ok p =>
      obtain ⟨⟨⟩, st1⟩ := p
      rw [hS1] at h
      dsimp only at h
      cases h2 : storeObject inst.root (.vspaceRoot (root.withoutSubtree inst))
          (performDetachWrites st1 root inst tableId) with
      | error e => rw [h2] at h; cases h
      | ok p2 =>
      obtain ⟨⟨⟩, st2⟩ := p2
      rw [h2] at h
      have hWith := writeSlotEntry_ok_with h
      clear h
      have h := h2
      clear h2
      have hRL : rootAsidLive st1 inst.root root = rootAsidLive st inst.root root :=
        rootAsidLive_congr (storeObject_asidLookup hS1 hObjInv (SystemState.asidPoolAt?_of_kind
          ((SystemState.getPageTable?_eq_some_iff _ _ _).1 hT))) _ _
      have h1 : st1.tlb = st.tlb := by unfold storeObject at hS1; cases hS1; rfl
      cases hLv : rootAsidLive st inst.root root with
      | true =>
        rw [performDetachWrites_of_live (hRL.trans hLv)] at h
        have hTl : st'.tlb = adapterFlushTlbByAsid st.tlb root.asid := by
          rw [show st'.tlb = st2.tlb by rw [hWith]]
          unfold storeObject at h; cases h
          rw [detachIcacheBroadcast_tlb, tlbInvalidateAsidBroadcast_tlb, recordPhysicalWrites_tlb, h1]
        intro e he rid r hr
        rw [hTl] at he
        have hne := adapterFlushTlbByAsid_removes_matching _ _ _ he
        have he' : e ∈ st.tlb.entries := by
          unfold adapterFlushTlbByAsid at he; rw [TlbState.entries_ofEntries] at he
          exact (List.mem_filter.1 he).1
        exact hC e he' rid r ((hRes (fun _ => hne)).symm.trans hr)
      | false =>
        rw [performDetachWrites_of_not_live (hRL.trans hLv)] at h
        have hTl : st'.tlb = st.tlb := by
          rw [show st'.tlb = st2.tlb by rw [hWith]]
          unfold storeObject at h; cases h
          rw [detachIcacheBroadcast_tlb, recordPhysicalWrites_tlb, h1]
        intro e he rid r hr
        rw [hTl] at he
        exact hC e he rid r ((hRes (fun hT' => by rw [hLv] at hT'; cases hT')).symm.trans hr)
  · simp only [pageTableUnmap, hT, hI, hR, hLive, Bool.false_eq_true, ↓reduceIte] at h
    exact hTableOnly hT h

end SeLe4n.Kernel.Architecture
