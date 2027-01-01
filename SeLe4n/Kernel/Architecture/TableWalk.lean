-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Model.State

/-!
# The walk of an address space's tables

The page table at `(level, index)` of an address space, found as seL4's
`lookupPTSlot` finds it: by reading one entry per level from the root down
(`walkTable`).  A table entry's second word is the object of the table it names
(`tableEntryObjectWord`), so a lookup reads at most three entries, however many
tables the address space holds.

The answer is one word, the table's object id, or `0` where the walk stops
short: no object has the id `0`.  The entries are the only record of an address
space's tables; `tableRefsRecorded` (`Architecture/TableReferences.lean`) says
every table a walk finds carries the install record of the position it is found
at, so no table is found twice.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- **The table entry `index` of the top level of `root` names**, `0` where the
root owns no table page or `index` is past its 512 entries. -/
noncomputable def topTableWord (root : VSpaceRoot) (index : Nat) : UInt32 :=
  if root.tableBased && decide (index < 512) then
    (root.topEntries.secondWord index).toUInt32 else 0

/-- **The table entry `index` of the page table `table` names**, `0` where
`table` is `0` or no page table. -/
noncomputable def nextTableWord (st : SystemState) (table : UInt32) (index : Nat) : UInt32 :=
  if table = 0 then 0
  else match st.getPageTable? ⟨table⟩ with
    | some t => (t.entries.secondWord index).toUInt32
    | none => 0

/-- The walk below a top level, over the entry read `next`: one read per level.
The recursion takes the read, not the state, so a walk reads a state only
through its objects, and one over two states with the same objects is the same
walk by definition. -/
noncomputable def walkEntries (top : Nat → UInt32) (next : UInt32 → Nat → UInt32) : Nat → Nat → UInt32
  | 0, _ => 0
  | 1, index => top index
  | level + 2, index => next (walkEntries top next (level + 1) (index >>> 9)) index

/-- **The page table at `(level, index)` below the top level of `root`**, one
entry read per level. -/
noncomputable def walkTableFrom (st : SystemState) (root : VSpaceRoot) (level index : Nat) : UInt32 :=
  walkEntries (topTableWord root) (nextTableWord st) level index

theorem walkTableFrom_zero (st : SystemState) (root : VSpaceRoot) (index : Nat) :
    walkTableFrom st root 0 index = 0 := rfl

theorem walkTableFrom_one (st : SystemState) (root : VSpaceRoot) (index : Nat) :
    walkTableFrom st root 1 index = topTableWord root index := rfl

theorem walkTableFrom_succ (st : SystemState) (root : VSpaceRoot) (level index : Nat) :
    walkTableFrom st root (level + 2) index =
      nextTableWord st (walkTableFrom st root (level + 1) (index >>> 9)) index := rfl

/-- **The page table at `(level, index)` of the address space at `rootId`**, by
its object id: `0` where the walk stops short of it, there is no such address
space or `level` is no level a table sits at (1, 2 or 3).  seL4's
`lookupPTSlot`. -/
noncomputable def walkTable (st : SystemState) (rootId : SeLe4n.ObjId) (level index : Nat) : UInt32 :=
  match st.getVSpaceRoot? rootId with
  | some root => if level ≤ 3 then walkTableFrom st root level index else 0
  | none => 0

/-! ### The walk on machine words -/

/-- `topTableWord` with the index a word. -/
@[inline] def topTableWordW (root : VSpaceRoot) (index : UInt64) : UInt32 :=
  if root.tableBased && index < 512 then
    (root.topEntries.secondWordW index).toUInt32 else 0

/-- `nextTableWord` with the index a word.  Out of line: every level of every
walk shares one copy of the entry read. -/
@[noinline] def nextTableWordW (st : SystemState) (table : UInt32) (index : UInt64) : UInt32 :=
  if table == 0 then 0
  else match st.getPageTable? ⟨table⟩ with
    | some t => (t.entries.secondWordW index).toUInt32
    | none => 0

/-- The table entry `index` of the top level of the address space at `rootId`
names. -/
@[noinline] def rootTableWordW (st : SystemState) (rootId : SeLe4n.ObjId) (index : UInt64) :
    UInt32 :=
  match st.getVSpaceRoot? rootId with
  | some root => topTableWordW root index
  | none => 0

/-- `walkTable` as compiled: at most three entry reads (`walkTableW_eq`). -/
@[noinline] def walkTableW (st : SystemState) (rootId : SeLe4n.ObjId) (level index : UInt64) :
    UInt32 :=
  if level == 3 then
    nextTableWordW st (nextTableWordW st (rootTableWordW st rootId (index >>> 18)) (index >>> 9))
      index
  else if level == 2 then nextTableWordW st (rootTableWordW st rootId (index >>> 9)) index
  else if level == 1 then rootTableWordW st rootId index
  else 0

theorem topTableWordW_eq (root : VSpaceRoot) (index : UInt64) :
    topTableWordW root index = topTableWord root index.toNat := by
  unfold topTableWordW topTableWord
  rw [TableEntries.secondWordW_eq]
  have h : decide (index < 512) = decide (index.toNat < 512) := by
    rw [decide_eq_decide, UInt64.lt_iff_toNat_lt]; rfl
  rw [h]

theorem nextTableWordW_eq (st : SystemState) (table : UInt32) (index : UInt64) :
    nextTableWordW st table index = nextTableWord st table index.toNat := by
  unfold nextTableWordW nextTableWord
  simp only [TableEntries.secondWordW_eq, beq_iff_eq]

@[simp] theorem nextTableWord_zero (st : SystemState) (index : Nat) :
    nextTableWord st 0 index = 0 := by simp [nextTableWord]

theorem walkTableW_eq (st : SystemState) (rootId : SeLe4n.ObjId) (level index : UInt64) :
    walkTableW st rootId level index = walkTable st rootId level.toNat index.toNat := by
  have hN : ∀ (l : UInt64) (n : Nat) (hn : n < 2 ^ 64), l.toNat = n → l = UInt64.ofNat n :=
    fun l n hn h => by rw [← h, UInt64.ofNat_toNat]
  have h9 : (index >>> 9).toNat = index.toNat >>> 9 := by
    simp only [UInt64.toNat_shiftRight]; rfl
  have hEighteen : (index >>> 18).toNat = index.toNat >>> 9 >>> 9 := by
    simp only [UInt64.toNat_shiftRight, ← Nat.shiftRight_add]; rfl
  unfold walkTableW walkTable rootTableWordW
  by_cases h3 : level = 3
  · subst h3
    cases st.getVSpaceRoot? rootId with
    | none => simp [nextTableWordW_eq]
    | some root =>
      simp [nextTableWordW_eq, topTableWordW_eq, h9, hEighteen, walkTableFrom_one, walkTableFrom_succ,
        show (3 : UInt64).toNat = 1 + 2 from rfl]
  by_cases h2 : level = 2
  · subst h2
    cases st.getVSpaceRoot? rootId with
    | none => simp [nextTableWordW_eq]
    | some root =>
      simp [nextTableWordW_eq, topTableWordW_eq, h9, walkTableFrom_one, walkTableFrom_succ,
        show (2 : UInt64).toNat = 0 + 2 from rfl]
  by_cases h1 : level = 1
  · subst h1
    cases st.getVSpaceRoot? rootId with
    | none => simp
    | some root => simp [topTableWordW_eq, walkTableFrom_one]
  · have e3 : level.toNat ≠ 3 := fun h => h3 (hN _ 3 (by decide) h)
    have e2 : level.toNat ≠ 2 := fun h => h2 (hN _ 2 (by decide) h)
    have e1 : level.toNat ≠ 1 := fun h => h1 (hN _ 1 (by decide) h)
    simp only [beq_iff_eq, h3, h2, h1, ↓reduceIte]
    cases st.getVSpaceRoot? rootId with
    | none => rfl
    | some root =>
      by_cases hl : level.toNat ≤ 3
      · have : level.toNat = 0 := by omega
        simp [this, walkTableFrom_zero]
      · simp [hl]

/-! ### What a walk reads -/

/-- With no address space at `rootId` every walk stops short. -/
theorem walkTable_of_root_none {st : SystemState} {rootId : SeLe4n.ObjId}
    (hR : st.getVSpaceRoot? rootId = none) (level index : Nat) :
    walkTable st rootId level index = 0 := by
  unfold walkTable; rw [hR]

/-- A table a walk names below the top level is reached through the table one
level up. -/
theorem walkTable_succ {st : SystemState} {rootId : SeLe4n.ObjId} {level : Nat} (h1 : 1 ≤ level)
    (h3 : level < 3) (index : Nat) :
    walkTable st rootId (level + 1) index =
      nextTableWord st (walkTable st rootId level (index >>> 9)) index := by
  unfold walkTable
  cases st.getVSpaceRoot? rootId with
  | none => simp
  | some root =>
    obtain ⟨l, rfl⟩ : ∃ l, level = l + 1 := ⟨level - 1, by omega⟩
    simp only [show l + 1 + 1 ≤ 3 by omega, show l + 1 ≤ 3 by omega, ↓reduceIte]
    rfl

/-- **A walk reads the root's top level and the entries of the tables it passes
through**: two states whose root has the same page and top level and whose page
tables have the same entries answer alike. -/
theorem walkTable_congr {st st' : SystemState} {rootId : SeLe4n.ObjId}
    (hR : (st'.getVSpaceRoot? rootId).map (fun r => (r.tableBased, r.topEntries)) =
      (st.getVSpaceRoot? rootId).map (fun r => (r.tableBased, r.topEntries)))
    (hT : ∀ id, (st'.getPageTable? id).map (·.entries) = (st.getPageTable? id).map (·.entries))
    (level index : Nat) : walkTable st' rootId level index = walkTable st rootId level index := by
  have hNext : ∀ w i, nextTableWord st' w i = nextTableWord st w i := by
    intro w i
    unfold nextTableWord
    split
    · rfl
    · have h := hT ⟨w⟩
      cases h1 : st'.getPageTable? ⟨w⟩ <;> cases h2 : st.getPageTable? ⟨w⟩ <;>
        simp_all
  unfold walkTable
  cases h1 : st'.getVSpaceRoot? rootId <;> cases h2 : st.getVSpaceRoot? rootId <;>
    simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq] at hR ⊢
  rename_i r r'
  have hF : ∀ l i, walkTableFrom st' r l i = walkTableFrom st r' l i := by
    intro l
    induction l with
    | zero => intro i; rfl
    | succ l ih =>
      intro i
      cases l with
      | zero => simp only [Nat.zero_add, walkTableFrom_one, topTableWord, hR.1, hR.2]
      | succ l => simp only [walkTableFrom_succ, ih, hNext]
  rw [hF]

/-- A walk reads the object table alone. -/
theorem walkTable_of_objects_eq {st st' : SystemState} (hO : st'.objects = st.objects)
    (rootId : SeLe4n.ObjId) (level index : Nat) :
    walkTable st' rootId level index = walkTable st rootId level index :=
  walkTable_congr (by unfold SystemState.getVSpaceRoot?; rw [hO])
    (fun id => by unfold SystemState.getPageTable?; rw [hO]) level index

/-- A root with no table page names no table: its walk has nowhere to start. -/
theorem walkTable_of_not_based {st : SystemState} {rootId : SeLe4n.ObjId} {root : VSpaceRoot}
    (hR : st.getVSpaceRoot? rootId = some root) (hB : root.tableBased = false) (level index : Nat) :
    walkTable st rootId level index = 0 := by
  have hF : ∀ l i, walkTableFrom st root l i = 0 := by
    intro l
    induction l with
    | zero => intro i; rfl
    | succ l ih =>
      intro i
      cases l with
      | zero => simp [walkTableFrom_one, topTableWord, hB]
      | succ l => simp [walkTableFrom_succ, ih]
  unfold walkTable; rw [hR]; simp [hF]

/-! ### Where the walk to an address stops -/

/-- **The shallowest level the walk to `vaddr` is missing** in the address space
at `rootId`, `none` where the walk reaches a leaf table: where `.pageTableMap`
installs the next table, so a table is never installed below a level that is
absent.  A root with no table page is missing level 1. -/
noncomputable def walkMissingLevel? (st : SystemState) (rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) : Option Nat :=
  VSpaceRoot.translationLevels.find? fun l =>
    walkTable st rootId l (PageTableSlot.indexOf l vaddr) == 0

-- Else the module initializer holds its constant answers, though the image never runs it.
set_option compiler.extract_closed false in
/-- `walkMissingLevel?` as compiled: one entry read per level, each level's table
the one the level above named; each `some` is a constant
(`walkMissingLevel?_eq_words`). -/
@[inline] def walkMissingLevelW (st : SystemState) (rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) : Option Nat :=
  let t1 := rootTableWordW st rootId (PageTableSlot.indexOfW 1 vaddr)
  if t1 == 0 then some 1
  else
    let t2 := nextTableWordW st t1 (PageTableSlot.indexOfW 2 vaddr)
    if t2 == 0 then some 2
    else if nextTableWordW st t2 (PageTableSlot.indexOfW 3 vaddr) == 0 then some 3
    else none

/-- An address's index at one level, less nine bits, is its index one level up. -/
theorem indexOf_shift_nine {l : Nat} (h1 : 1 ≤ l) (h3 : l < 4) (vaddr : SeLe4n.VAddr) :
    PageTableSlot.indexOf l vaddr >>> 9 = PageTableSlot.indexOf (l - 1) vaddr := by
  unfold PageTableSlot.indexOf PageTableSlot.shift
  rw [← Nat.shiftRight_add]
  congr 1; omega

/-- The walk to `vaddr`, level by level. -/
theorem walkTable_indexOf_two (st : SystemState) (rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr) :
    walkTable st rootId 2 (PageTableSlot.indexOf 2 vaddr) =
      nextTableWord st (walkTable st rootId 1 (PageTableSlot.indexOf 1 vaddr))
        (PageTableSlot.indexOf 2 vaddr) := by
  rw [show (2 : Nat) = 1 + 1 from rfl, walkTable_succ (by decide) (by decide),
    indexOf_shift_nine (by decide) (by decide)]

theorem walkTable_indexOf_three (st : SystemState) (rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr) :
    walkTable st rootId 3 (PageTableSlot.indexOf 3 vaddr) =
      nextTableWord st (walkTable st rootId 2 (PageTableSlot.indexOf 2 vaddr))
        (PageTableSlot.indexOf 3 vaddr) := by
  rw [show (3 : Nat) = 2 + 1 from rfl, walkTable_succ (by decide) (by decide),
    indexOf_shift_nine (by decide) (by decide)]

theorem rootTableWordW_eq (st : SystemState) (rootId : SeLe4n.ObjId) (index : UInt64) :
    rootTableWordW st rootId index = walkTable st rootId 1 index.toNat := by
  unfold rootTableWordW walkTable
  cases st.getVSpaceRoot? rootId <;> simp [topTableWordW_eq, walkTableFrom_one]

@[csimp] theorem walkMissingLevel?_eq_words : @walkMissingLevel? = @walkMissingLevelW := by
  funext st rootId vaddr
  unfold walkMissingLevelW walkMissingLevel? VSpaceRoot.translationLevels
  simp only [rootTableWordW_eq, nextTableWordW_eq, PageTableSlot.toNat_indexOfW,
    ← walkTable_indexOf_two, ← walkTable_indexOf_three, List.find?_cons, List.find?_nil]
  cases walkTable st rootId 1 (PageTableSlot.indexOf 1 vaddr) == 0 <;>
    cases walkTable st rootId 2 (PageTableSlot.indexOf 2 vaddr) == 0 <;>
    cases walkTable st rootId 3 (PageTableSlot.indexOf 3 vaddr) == 0 <;> rfl

/-- The walk misses no level exactly where it finds a leaf table: a table below a
missing one is found by no walk. -/
theorem walkMissingLevel?_none_iff (st : SystemState) (rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr) :
    walkMissingLevel? st rootId vaddr = none ↔
      walkTable st rootId 3 (PageTableSlot.indexOf 3 vaddr) ≠ 0 := by
  have hThirtyTwo : walkTable st rootId 2 (PageTableSlot.indexOf 2 vaddr) = 0 →
      walkTable st rootId 3 (PageTableSlot.indexOf 3 vaddr) = 0 := by
    intro h; rw [walkTable_indexOf_three, h, nextTableWord_zero]
  have hTwentyOne : walkTable st rootId 1 (PageTableSlot.indexOf 1 vaddr) = 0 →
      walkTable st rootId 2 (PageTableSlot.indexOf 2 vaddr) = 0 := by
    intro h; rw [walkTable_indexOf_two, h, nextTableWord_zero]
  unfold walkMissingLevel? VSpaceRoot.translationLevels
  by_cases h1 : walkTable st rootId 1 (PageTableSlot.indexOf 1 vaddr) = 0
  · simp [h1, hThirtyTwo (hTwentyOne h1)]
  by_cases h2 : walkTable st rootId 2 (PageTableSlot.indexOf 2 vaddr) = 0
  · simp [h1, h2, hThirtyTwo h2]
  by_cases h3 : walkTable st rootId 3 (PageTableSlot.indexOf 3 vaddr) = 0 <;> simp [h1, h2, h3]

/-- **The level a table install takes**: 1, 2 or 3, missing from the walk, with
every level above it found. -/
theorem walkMissingLevel?_some {st : SystemState} {rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {l : Nat} (h : walkMissingLevel? st rootId vaddr = some l) :
    (l = 1 ∨ l = 2 ∨ l = 3) ∧ walkTable st rootId l (PageTableSlot.indexOf l vaddr) = 0 ∧
      ∀ l', 1 ≤ l' → l' < l → walkTable st rootId l' (PageTableSlot.indexOf l' vaddr) ≠ 0 := by
  unfold walkMissingLevel? VSpaceRoot.translationLevels at h
  by_cases h1 : walkTable st rootId 1 (PageTableSlot.indexOf 1 vaddr) = 0
  · simp [h1] at h; subst h
    exact ⟨.inl rfl, h1, fun l' _ _ => by omega⟩
  by_cases h2 : walkTable st rootId 2 (PageTableSlot.indexOf 2 vaddr) = 0
  · simp [h1, h2] at h; subst h
    refine ⟨.inr (.inl rfl), h2, fun l' _ _ => ?_⟩
    obtain rfl : l' = 1 := by omega
    exact h1
  by_cases h3 : walkTable st rootId 3 (PageTableSlot.indexOf 3 vaddr) = 0
  · simp [h1, h2, h3] at h; subst h
    refine ⟨.inr (.inr rfl), h3, fun l' _ _ => ?_⟩
    rcases (show l' = 1 ∨ l' = 2 by omega) with rfl | rfl
    · exact h1
    · exact h2
  · simp [h1, h2, h3] at h

/-- WS-SX SX53.3 part 3.6: **the bits the walk to `vaddr` leaves undecoded**,
seL4's `lookupPTSlot`'s `ptBitsLeft` on AArch64 (4 KiB granule, four levels):
the walk starts at the root's entry with `9 * 3 + 12 = 39` bits left and each
table it passes through takes 9, so it stops with 39 where the level-1 table is
missing, 30 where the level-2 table is, 21 where the leaf (level-3) table is,
and 12 (`seL4_PageBits`) at the leaf entry, where a 4 KiB frame is mapped.  The
specification of the refusal's bits; the kernel answers the refusal itself with
a constant per branch (`mapWalkRefused_eq`), so this is not compiled. -/
noncomputable def walkBitsLeft (st : SystemState) (rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr) :
    UInt8 :=
  match walkMissingLevel? st rootId vaddr with
  | some 1 => 39
  | some 2 => 30
  | some _ => 21
  | none => 12

/-- **The walk leaves a page's bits exactly where a frame may be mapped**:
`walkBitsLeft` is 12 (`seL4_PageBits`, `pageBitsForSize` of a 4 KiB frame)
exactly when the walk reaches a leaf table, so seL4's `ptBitsLeft !=
pageBitsForSize(frameSize)` refusal is this kernel's. -/
theorem walkBitsLeft_eq_pageBits_iff (st : SystemState) (rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) :
    walkBitsLeft st rootId vaddr = 12 ↔ walkMissingLevel? st rootId vaddr = none := by
  unfold walkBitsLeft
  split <;> simp_all

/-- **A walk that stops short leaves 39, 30 or 21 bits**: the level-1, level-2
or leaf table missing, as seL4's `lookupPTSlot` stops. -/
theorem walkBitsLeft_of_missing {st : SystemState} {rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    (h : walkMissingLevel? st rootId vaddr ≠ none) :
    walkBitsLeft st rootId vaddr = 39 ∨ walkBitsLeft st rootId vaddr = 30 ∨
      walkBitsLeft st rootId vaddr = 21 := by
  unfold walkBitsLeft
  split <;> simp_all

end SeLe4n.Kernel.Architecture
