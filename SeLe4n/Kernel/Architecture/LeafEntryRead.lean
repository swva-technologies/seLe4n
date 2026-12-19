-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Architecture.TableEntryAgreement
import SeLe4n.Kernel.Architecture.MappingCoverage
import SeLe4n.Kernel.Architecture.TableReferences

/-!
# Reading a translation from its leaf entry

The words a page's leaf entry holds — its descriptor and, in the second word,
its mapping epoch (WS-SX SX53.3 part 3.5.4) — are what the address space's
translation table holds for the page (`VSpaceRoot.leavesAgree`).  The kernel
reads them there, as seL4's `lookupPTSlot` does, rather than in a table beside
the address space: `leafDescriptorAt` and `leafEpochAt` read entry
`leafEntryIndex vaddr` of the leaf table the root's level-3 slot names, and read
`0` where the root holds no such table.  On a state whose translations have
their tables and whose leaves agree with them, the two are the translation's
words (`leafWordsAt_eq`).
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- **The descriptor word of `vaddr`'s leaf entry** in the address space at
`rootId`: entry `leafEntryIndex vaddr` of the table the root's level-3 slot
names, `0` where the root holds no such table. -/
@[inline] def leafDescriptorAt (st : SystemState) (rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) : UInt64 :=
  if parentSlotPresent st rootId 4 (leafEntryIndex vaddr) then
    match st.getPageTable? (parentSlotTable st rootId 4 (leafEntryIndex vaddr)) with
    | some t => le64At t.entries.bytes (TableEntries.entryOffset (leafEntryIndex vaddr))
    | none => 0
  else 0

/-- **The epoch word of `vaddr`'s leaf entry**, the entry's second word, `0`
where the root holds no leaf table for it. -/
@[inline] def leafEpochAt (st : SystemState) (rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) : UInt64 :=
  if parentSlotPresent st rootId 4 (leafEntryIndex vaddr) then
    match st.getPageTable? (parentSlotTable st rootId 4 (leafEntryIndex vaddr)) with
    | some t => le64At t.entries.bytes (TableEntries.entryOffset (leafEntryIndex vaddr) + 8)
    | none => 0
  else 0

/-- The level-3 index of a page-aligned address is its page number's upper bits. -/
theorem indexOf_three_eq {v : SeLe4n.VAddr} (hv : v.toNat % SeLe4n.pageBytes = 0) :
    PageTableSlot.indexOf 3 v = leafEntryIndex v >>> 9 := by
  have h := indexOf_three_leafPageVAddr (leafEntryIndex v)
  rwa [leafPageVAddr_leafEntryIndex hv] at h

/-- **The leaf words are the translation's words**: on a root at `rootId` with a
table page, whose translations have their tables, whose slots name recorded
page tables and whose leaves agree with its translations, a page-aligned
address's leaf entry holds its descriptor and its epoch. -/
theorem leafWordsAt_eq {st : SystemState} {rootId : SeLe4n.ObjId} {root : VSpaceRoot}
    {vaddr : SeLe4n.VAddr} (hR : st.objects[rootId]? = some (.vspaceRoot root))
    (hRefs : tableRefsRecorded st) (hC : root.mappingsCovered) (hA : root.leavesAgree st)
    (hB : root.tableBase.isSome = true) (hv : vaddr.toNat % SeLe4n.pageBytes = 0) :
    leafDescriptorAt st rootId vaddr = mappingDescriptorWord root vaddr ∧
      leafEpochAt st rootId vaddr = mappingEpochWord root vaddr := by
  obtain ⟨_, hE, hL⟩ := hA hB
  have hG := (SystemState.getVSpaceRoot?_eq_some_iff st rootId root).2 hR
  unfold leafDescriptorAt leafEpochAt
  by_cases hP : parentSlotPresent st rootId 4 (leafEntryIndex vaddr) = true
  · obtain ⟨root', s, hR', hs, hl, hi, ht⟩ := parentSlotTable_spec hP
    rw [hR] at hR'
    cases hR'
    obtain ⟨pt, hpt, _⟩ := hRefs rootId root s hR hs
    rw [← ht, (SystemState.getPageTable?_eq_some_iff st s.table pt).2 hpt]
    simp only [hP, if_true]
    have hj : leafEntryIndex vaddr % 512 < 512 := Nat.mod_lt _ (by decide)
    have hW := hL s hs hl pt hpt _ hj
    rw [hi, shiftRight9_mul_add, leafPageVAddr_leafEntryIndex hv] at hW
    obtain ⟨hD, hEp⟩ := hW
    simp only [TableEntries.entryOffset, Nat.mod_mod] at hD hEp ⊢
    exact ⟨hD, hEp⟩
  · simp only [hP, Bool.false_eq_true, if_false]
    have hNone : root.mappings[vaddr]? = none := by
      cases hM : root.mappings[vaddr]? with
      | none => rfl
      | some e =>
        exfalso
        have hW := hC hB vaddr e hM
        unfold VSpaceRoot.walkComplete VSpaceRoot.translationLevels at hW
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hW
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hW.2.2
        rw [indexOf_three_eq hv] at hs
        apply hP
        exact (parentSlot_of_slotAt? hR (l := 4) hs).1
    exact (leafWords_of_unmapped hE hNone).imp Eq.symm Eq.symm

end SeLe4n.Kernel.Architecture
