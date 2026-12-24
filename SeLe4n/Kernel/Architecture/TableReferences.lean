-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Architecture.PageTableInstall

/-!
# Every installed table is found at one place

WS-SX SX53.3 part 3.1 (D101): seL4's `unique_table_refs` and `valid_vs_lookup`
(l4v): a mapped page-table capability is unique, so a table object sits at one
`(asid, vaddr)` in one address space.  In seLe4n the table's own install record
plays the capability's part: every table a walk finds records the position it is
found at (`tableRefsRecorded`).  The record is one value per table, so two walks
finding one table are the same walk (`tableRefsRecorded.unique`): a write to a
table's entries changes what the walks through one position read and no other
(`entryWords_step`, `writeSlotEntry_words`).

The install (`pageTableMap`) writes the record and the parent's entry together,
and refuses a table already recorded; the unmap (`pageTableUnmap`) clears the
record and, when the walk finds the table where it records, the parent's entry.
Both keep the fact (`pageTableMap_preserves_tableRefsRecorded`,
`pageTableUnmap_preserves_tableRefsRecorded`).
-/

namespace SeLe4n.Kernel.Architecture
open SeLe4n.Model

/-- **The position `(level, index)` is `(l₀, i₀)` or lies beneath it**: a walk
reaches it only through the table at `(l₀, i₀)`. -/
def atOrBeneath (l₀ i₀ level index : Nat) : Prop :=
  l₀ ≤ level ∧ index >>> (9 * (level - l₀)) = i₀

theorem atOrBeneath_self (l i : Nat) : atOrBeneath l i l i := ⟨Nat.le_refl _, by simp⟩

/-- A position strictly beneath has its parent at or beneath. -/
theorem atOrBeneath_succ_iff {l₀ i₀ l i : Nat} (h : l₀ ≤ l) :
    atOrBeneath l₀ i₀ (l + 1) i ↔ atOrBeneath l₀ i₀ l (i >>> 9) := by
  unfold atOrBeneath
  rw [← Nat.shiftRight_add, show 9 * (l + 1 - l₀) = 9 + 9 * (l - l₀) by omega]
  constructor <;> rintro ⟨-, h2⟩ <;> exact ⟨by omega, h2⟩

theorem not_atOrBeneath_parent {l₀ i₀ l i : Nat} (h : ¬ atOrBeneath l₀ i₀ (l + 1) i) :
    ¬ atOrBeneath l₀ i₀ l (i >>> 9) := fun hP => h ((atOrBeneath_succ_iff hP.1).2 hP)

/-- A walk names no table outside levels 1 to 3. -/
theorem walkTable_level {st : SystemState} {rootId : SeLe4n.ObjId} {level index : Nat}
    (h : walkTable st rootId level index ≠ 0) : 1 ≤ level ∧ level ≤ 3 := by
  unfold walkTable at h
  split at h
  · split at h
    · refine ⟨?_, by assumption⟩
      cases level with
      | zero => exact absurd rfl h
      | succ l => omega
    · exact absurd rfl h
  · exact absurd rfl h

/-- A table a walk names is reached through one: the table one level up. -/
theorem walkTable_parent_ne_zero {st : SystemState} {rootId : SeLe4n.ObjId} {level index : Nat}
    (hL : 1 < level) (h : walkTable st rootId level index ≠ 0) :
    walkTable st rootId (level - 1) (index >>> 9) ≠ 0 := by
  obtain ⟨-, h3⟩ := walkTable_level h
  obtain ⟨l, rfl⟩ : ∃ l, level = l + 1 := ⟨level - 1, by omega⟩
  intro h0
  rw [walkTable_succ (by omega) (by omega), Nat.add_sub_cancel] at *
  rw [h0, nextTableWord_zero] at h
  exact h rfl

/-- **The two words of entry `index` of the page table `table`**, both zero where
`table` is `0` or no page table. -/
noncomputable def tableWords (st : SystemState) (table : UInt64) (index : Nat) : UInt64 × UInt64 :=
  if table = 0 then (0, 0)
  else match st.getPageTable? ⟨table⟩ with
    | some t => (t.entries.descriptorWord index, t.entries.secondWord index)
    | none => (0, 0)

/-- The two words of entry `index` of a root's top level, both zero where the
root owns no table page or `index` is past its 512 entries. -/
noncomputable def topWords (root : VSpaceRoot) (index : Nat) : UInt64 × UInt64 :=
  if root.tableBased && decide (index < 512) then
    (root.topEntries.descriptorWord index, root.topEntries.secondWord index)
  else (0, 0)

/-- **The two words of the entry naming the position `(level, index)`** of the
address space at `rootId`, as the hardware's walk and the kernel's read them:
an entry of the root's top level for level 1, else of the table the walk finds
one level up; level 4 is the leaves.  Both zero where no walk reads such an
entry. -/
noncomputable def entryWords (st : SystemState) (rootId : SeLe4n.ObjId) (level index : Nat) :
    UInt64 × UInt64 :=
  if level = 1 then
    match st.getVSpaceRoot? rootId with
    | some root => topWords root index
    | none => (0, 0)
  else tableWords st (walkTable st rootId (level - 1) (index >>> 9)) index

theorem entryWords_one (st : SystemState) (rootId : SeLe4n.ObjId) (index : Nat) :
    entryWords st rootId 1 index =
      match st.getVSpaceRoot? rootId with
      | some root => topWords root index
      | none => (0, 0) := by unfold entryWords; rw [if_pos rfl]

theorem entryWords_succ (st : SystemState) (rootId : SeLe4n.ObjId) {level : Nat} (h : 1 ≤ level)
    (index : Nat) : entryWords st rootId (level + 1) index =
      tableWords st (walkTable st rootId level (index >>> 9)) index := by
  unfold entryWords; rw [if_neg (by omega), Nat.add_sub_cancel]

@[simp] theorem tableWords_zero (st : SystemState) (index : Nat) :
    tableWords st 0 index = (0, 0) := by simp [tableWords]

theorem tableWords_snd (st : SystemState) (table : UInt64) (index : Nat) :
    (tableWords st table index).2 = nextTableWord st table index := by
  unfold tableWords nextTableWord
  split
  · rfl
  · cases st.getPageTable? ⟨table⟩ <;> rfl

/-- **A walk names the object its last entry's second word holds.** -/
theorem walkTable_eq_words {st : SystemState} {rootId : SeLe4n.ObjId} {level : Nat} (h1 : 1 ≤ level)
    (h3 : level ≤ 3) (index : Nat) :
    walkTable st rootId level index = (entryWords st rootId level index).2 := by
  obtain ⟨l, rfl⟩ : ∃ l, level = l + 1 := ⟨level - 1, by omega⟩
  by_cases hl : l = 0
  · subst hl
    rw [entryWords_one]
    unfold walkTable
    cases st.getVSpaceRoot? rootId with
    | none => rfl
    | some root =>
      show topTableWord root index = _
      unfold topTableWord topWords
      dsimp only
      split <;> rfl
  · rw [entryWords_succ _ _ (by omega), tableWords_snd, walkTable_succ (by omega) (by omega)]

/-- **A step that changes what one position's walk reads leaves every entry not
at or beneath it as it was.** -/
theorem entryWords_step {st st' : SystemState} {r₀ : SeLe4n.ObjId} {l₀ i₀ : Nat}
    (hRoot : ∀ r j, ¬ (r = r₀ ∧ atOrBeneath l₀ i₀ 1 j) →
      entryWords st' r 1 j = entryWords st r 1 j)
    (hTab : ∀ r l i, 1 ≤ l → walkTable st r l (i >>> 9) ≠ 0 →
      ¬ (r = r₀ ∧ atOrBeneath l₀ i₀ (l + 1) i) →
      tableWords st' (walkTable st r l (i >>> 9)) i = tableWords st (walkTable st r l (i >>> 9)) i)
    (r : SeLe4n.ObjId) (l i : Nat) (h1 : 1 ≤ l) (hN : ¬ (r = r₀ ∧ atOrBeneath l₀ i₀ l i)) :
    entryWords st' r l i = entryWords st r l i := by
  induction l generalizing i with
  | zero => omega
  | succ l ih =>
    by_cases hl : l = 0
    · subst hl; exact hRoot r i hN
    have hP : ¬ (r = r₀ ∧ atOrBeneath l₀ i₀ l (i >>> 9)) :=
      fun h => hN ⟨h.1, (atOrBeneath_succ_iff h.2.1).2 h.2⟩
    rw [entryWords_succ _ _ (by omega), entryWords_succ _ _ (by omega)]
    have hW : walkTable st' r l (i >>> 9) = walkTable st r l (i >>> 9) := by
      by_cases h3 : l ≤ 3
      · rw [walkTable_eq_words (by omega) h3, walkTable_eq_words (by omega) h3,
          ih _ (by omega) hP]
      · have hOut : ∀ s : SystemState, walkTable s r l (i >>> 9) = 0 := fun s =>
          Classical.byContradiction fun h0 => h3 (walkTable_level h0).2
        rw [hOut, hOut]
    rw [hW]
    by_cases h0 : walkTable st r l (i >>> 9) = 0
    · rw [h0, tableWords_zero, tableWords_zero]
    · exact hTab r l i (by omega) h0 hN

/-- A root's top level is all its level-1 entries read. -/
theorem entryWords_one_congr {st st' : SystemState} {r : SeLe4n.ObjId}
    (hR : (st'.getVSpaceRoot? r).map (fun R => (R.tableBased, R.topEntries)) =
      (st.getVSpaceRoot? r).map (fun R => (R.tableBased, R.topEntries)))
    (j : Nat) : entryWords st' r 1 j = entryWords st r 1 j := by
  rw [entryWords_one, entryWords_one]
  have := hR
  cases ha : st'.getVSpaceRoot? r <;> cases hb : st.getVSpaceRoot? r <;>
    simp only [ha, hb, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq] at this ⊢
  simp only [topWords, this.1, this.2]

/-- **A step that keeps one root's top level, and the entries of every table a
walk from it finds, keeps every entry those walks read.** -/
theorem entryWords_congr_at {st st' : SystemState} {r : SeLe4n.ObjId}
    (hR : (st'.getVSpaceRoot? r).map (fun R => (R.tableBased, R.topEntries)) =
      (st.getVSpaceRoot? r).map (fun R => (R.tableBased, R.topEntries)))
    (hT : ∀ l i, walkTable st r l i ≠ 0 → ∀ j,
      tableWords st' (walkTable st r l i) j = tableWords st (walkTable st r l i) j)
    (l i : Nat) (h1 : 1 ≤ l) : entryWords st' r l i = entryWords st r l i := by
  induction l generalizing i with
  | zero => omega
  | succ l ih =>
    by_cases hl : l = 0
    · subst hl; exact entryWords_one_congr hR i
    rw [entryWords_succ _ _ (by omega), entryWords_succ _ _ (by omega)]
    have hW : walkTable st' r l (i >>> 9) = walkTable st r l (i >>> 9) := by
      by_cases h3 : l ≤ 3
      · rw [walkTable_eq_words (by omega) h3, walkTable_eq_words (by omega) h3, ih _ (by omega)]
      · have hOut : ∀ s : SystemState, walkTable s r l (i >>> 9) = 0 := fun s =>
          Classical.byContradiction fun h0 => h3 (walkTable_level h0).2
        rw [hOut, hOut]
    rw [hW]
    by_cases h0 : walkTable st r l (i >>> 9) = 0
    · rw [h0, tableWords_zero, tableWords_zero]
    · exact hT _ _ h0 i

/-- **A step that keeps every root's top level and every table's entries keeps
every entry the walks read.** -/
theorem entryWords_congr {st st' : SystemState}
    (hR : ∀ r, (st'.getVSpaceRoot? r).map (fun R => (R.tableBased, R.topEntries)) =
      (st.getVSpaceRoot? r).map (fun R => (R.tableBased, R.topEntries)))
    (hT : ∀ w i, tableWords st' w i = tableWords st w i)
    (r : SeLe4n.ObjId) (l i : Nat) (h1 : 1 ≤ l) :
    entryWords st' r l i = entryWords st r l i :=
  entryWords_congr_at (hR r) (fun _ _ _ _ => hT _ _) l i h1

/-- Where the entries agree the walks do. -/
theorem walkTable_of_words {st st' : SystemState} {r : SeLe4n.ObjId} {l i : Nat}
    (h : 1 ≤ l → entryWords st' r l i = entryWords st r l i) :
    walkTable st' r l i = walkTable st r l i := by
  by_cases hl : 1 ≤ l ∧ l ≤ 3
  · rw [walkTable_eq_words hl.1 hl.2, walkTable_eq_words hl.1 hl.2, h hl.1]
  · have hOut : ∀ s : SystemState, walkTable s r l i = 0 := fun s =>
      Classical.byContradiction fun h0 => hl (walkTable_level h0)
    rw [hOut, hOut]

/-- **A step that changes what one position's walk reads leaves every walk not
through it as it was.** -/
theorem walkTable_step {st st' : SystemState} {r₀ : SeLe4n.ObjId} {l₀ i₀ : Nat}
    (hRoot : ∀ r j, ¬ (r = r₀ ∧ atOrBeneath l₀ i₀ 1 j) →
      entryWords st' r 1 j = entryWords st r 1 j)
    (hTab : ∀ r l i, 1 ≤ l → walkTable st r l (i >>> 9) ≠ 0 →
      ¬ (r = r₀ ∧ atOrBeneath l₀ i₀ (l + 1) i) →
      tableWords st' (walkTable st r l (i >>> 9)) i = tableWords st (walkTable st r l (i >>> 9)) i)
    (r : SeLe4n.ObjId) (l i : Nat) (hN : ¬ (r = r₀ ∧ atOrBeneath l₀ i₀ l i)) :
    walkTable st' r l i = walkTable st r l i :=
  walkTable_of_words fun h1 => entryWords_step hRoot hTab r l i h1 hN

/-- **Beneath a position whose walk names no table, or one with every entry
invalid, every entry is invalid.** -/
theorem entryWords_beneath_zero {st : SystemState} {r : SeLe4n.ObjId} {l₀ i₀ : Nat} (h1 : 1 ≤ l₀)
    (hZ : ∀ i, tableWords st (walkTable st r l₀ i₀) i = (0, 0)) {l i : Nat} (hlt : l₀ < l)
    (hB : atOrBeneath l₀ i₀ l i) : entryWords st r l i = (0, 0) := by
  induction l generalizing i with
  | zero => omega
  | succ l ih =>
    rw [entryWords_succ _ _ (by omega)]
    have hB' := (atOrBeneath_succ_iff (by omega)).1 hB
    by_cases hE : l₀ = l
    · subst hE
      have : i >>> 9 = i₀ := by simpa [atOrBeneath] using hB'
      rw [this]; exact hZ i
    · by_cases h3 : l ≤ 3
      · rw [walkTable_eq_words (by omega) h3, ih (by omega) hB', tableWords_zero]
      · rw [show walkTable st r l (i >>> 9) = 0 from
          Classical.byContradiction fun h0 => h3 (walkTable_level h0).2, tableWords_zero]

/-- A walk whose entry is invalid finds no table. -/
theorem walkTable_of_words_zero {st : SystemState} {r : SeLe4n.ObjId} {l i : Nat}
    (h : 1 ≤ l → entryWords st r l i = (0, 0)) : walkTable st r l i = 0 := by
  by_cases hl : 1 ≤ l ∧ l ≤ 3
  · rw [walkTable_eq_words hl.1 hl.2, h hl.1]
  · exact Classical.byContradiction fun h0 => hl (walkTable_level h0)

/-- **The page table `w` records the position `(level, index)` of the address
space at `rootId`.** -/
def recordedAt (st : SystemState) (w : UInt64) (rootId : SeLe4n.ObjId) (level index : Nat) : Prop :=
  ∃ p inst, st.objects[(⟨w⟩ : SeLe4n.ObjId)]? = some (.pageTable p) ∧ p.installedIn = some inst ∧
    inst.root = rootId ∧ inst.level = level ∧ inst.index = index

theorem recordedAt.unique {st : SystemState} {w : UInt64} {r₁ r₂ : SeLe4n.ObjId} {l₁ l₂ i₁ i₂ : Nat}
    (h₁ : recordedAt st w r₁ l₁ i₁) (h₂ : recordedAt st w r₂ l₂ i₂) :
    r₁ = r₂ ∧ l₁ = l₂ ∧ i₁ = i₂ := by
  obtain ⟨p, a, hp, ha, rfl, rfl, rfl⟩ := h₁
  obtain ⟨q, b, hq, hb, rfl, rfl, rfl⟩ := h₂
  rw [hp] at hq; cases hq
  rw [ha] at hb; cases hb
  exact ⟨rfl, rfl, rfl⟩

/-- **Every table a walk finds records the position it is found at**: seL4's
`unique_table_refs` with `valid_vs_lookup`, stated over the table's install
record. -/
def tableRefsRecorded (st : SystemState) : Prop :=
  ∀ (rootId : SeLe4n.ObjId) (level index : Nat), walkTable st rootId level index ≠ 0 →
    recordedAt st (walkTable st rootId level index) rootId level index

/-- **Two walks finding one table are one walk.** -/
theorem tableRefsRecorded.unique {st : SystemState} (h : tableRefsRecorded st)
    {r₁ r₂ : SeLe4n.ObjId} {l₁ l₂ i₁ i₂ : Nat} (h0 : walkTable st r₁ l₁ i₁ ≠ 0)
    (hE : walkTable st r₂ l₂ i₂ = walkTable st r₁ l₁ i₁) : r₂ = r₁ ∧ l₂ = l₁ ∧ i₂ = i₁ :=
  (hE ▸ h r₂ l₂ i₂ (hE ▸ h0) : recordedAt st _ r₂ l₂ i₂).unique (h r₁ l₁ i₁ h0)

/-- **A step after which every walk finds what it found or nothing, and every
table a walk still finds keeps its record, keeps the fact.** -/
theorem tableRefsRecorded_of_fall {st st' : SystemState} (h : tableRefsRecorded st)
    (hW : ∀ r l i, walkTable st' r l i ≠ 0 → walkTable st' r l i = walkTable st r l i)
    (hP : ∀ r l i, walkTable st' r l i ≠ 0 → ∀ pt,
      st.objects[(⟨walkTable st r l i⟩ : SeLe4n.ObjId)]? = some (.pageTable pt) →
      ∃ pt', st'.objects[(⟨walkTable st r l i⟩ : SeLe4n.ObjId)]? = some (.pageTable pt') ∧
        pt'.installedIn = pt.installedIn) : tableRefsRecorded st' := by
  intro r l i h0
  have hE := hW r l i h0
  obtain ⟨p, inst, hp, hi, hr, hl, hx⟩ := h r l i (hE ▸ h0)
  obtain ⟨p', hp', hi'⟩ := hP r l i h0 p hp
  rw [hE]
  exact ⟨p', inst, hp', hi'.trans hi, hr, hl, hx⟩

/-! ### What an entry write changes in the walks -/

theorem _root_.SeLe4n.Model.TableEntries.entryIs_words (t : TableEntries) (j : Nat) :
    t.entryIs j (t.descriptorWord j) (t.secondWord j) := ⟨rfl, rfl⟩

theorem _root_.SeLe4n.Model.TableEntries.entryIs_iff (t : TableEntries) (j : Nat) (d e : UInt64) :
    t.entryIs j d e ↔ t.descriptorWord j = d ∧ t.secondWord j = e := Iff.rfl

theorem _root_.SeLe4n.Model.TableEntries.words_writeEntry_self (t : TableEntries) (j : Nat)
    (d e : UInt64) : (t.writeEntry j d e).descriptorWord j = d ∧
      (t.writeEntry j d e).secondWord j = e := TableEntries.writeEntry_entryIs_self t j d e

theorem _root_.SeLe4n.Model.TableEntries.words_writeEntry_ne (t : TableEntries) {j j' : Nat}
    (d e : UInt64) (h : j % 512 ≠ j' % 512) :
    (t.writeEntry j d e).descriptorWord j' = t.descriptorWord j' ∧
      (t.writeEntry j d e).secondWord j' = t.secondWord j' :=
  (TableEntries.entryIs_writeEntry_ne t d e _ _ h).2 ⟨rfl, rfl⟩

-- The proofs below read entries through the two lemmas above, never the bytes.
attribute [local irreducible] SeLe4n.Model.TableEntries.writeEntry
  SeLe4n.Model.TableEntries.secondWord SeLe4n.Model.TableEntries.descriptorWord

/-- A top-level entry another write leaves is as it was. -/
theorem topWords_withTopEntry_ne (root : VSpaceRoot) {i j : Nat} (d w : UInt64) (hi : i < 512)
    (hj : j ≠ i) : topWords (root.withTopEntry i d w) j = topWords root j := by
  have hB : (root.withTopEntry i d w).tableBased = root.tableBased := rfl
  have hE : (root.withTopEntry i d w).topEntries = root.topEntries.writeEntry i d w := rfl
  unfold topWords
  rw [hB, hE]
  by_cases hj5 : j < 512
  · have := TableEntries.words_writeEntry_ne root.topEntries d w (show i % 512 ≠ j % 512 by omega)
    rw [this.1, this.2]
  · rw [decide_eq_false hj5, Bool.and_false]; rfl

/-- The top-level entry a write stores. -/
theorem topWords_withTopEntry_self (root : VSpaceRoot) {i : Nat} (d w : UInt64) (hi : i < 512)
    (hB : root.tableBased = true) : topWords (root.withTopEntry i d w) i = (d, w) := by
  have hB' : (root.withTopEntry i d w).tableBased = true := hB
  have hE : (root.withTopEntry i d w).topEntries = root.topEntries.writeEntry i d w := rfl
  have := TableEntries.words_writeEntry_self root.topEntries i d w
  unfold topWords
  rw [hB', hE, decide_eq_true hi, this.1, this.2]; rfl

/-- A root with no table page has every top-level entry invalid. -/
theorem topWords_of_not_based {root : VSpaceRoot} (hB : root.tableBased = false) (i : Nat) :
    topWords root i = (0, 0) := by
  unfold topWords; rw [hB]; rfl

/-- An index is its parent's index and its low nine bits. -/
theorem index_eq_of_parts {i i' : Nat} (h : i >>> 9 = i' >>> 9) (hm : i % 512 = i' % 512) :
    i = i' := by
  simp only [Nat.shiftRight_eq_div_pow] at h; omega

/-- **The entry naming the position is one a walk reads**: an entry of a based
root's top level, or of the page table the walk finds one level up. -/
def entryReached (st : SystemState) (rootId : SeLe4n.ObjId) (level index : Nat) : Prop :=
  if level = 1 then ∃ root, st.getVSpaceRoot? rootId = some root ∧ root.tableBased = true
  else walkTable st rootId (level - 1) (index >>> 9) ≠ 0 ∧
    (st.getPageTable? ⟨walkTable st rootId (level - 1) (index >>> 9)⟩).isSome = true

/-- An entry no walk reads is invalid. -/
theorem entryWords_of_not_reached {st : SystemState} {rootId : SeLe4n.ObjId} {level index : Nat}
    (h : ¬ entryReached st rootId level index) : entryWords st rootId level index = (0, 0) := by
  unfold entryReached at h
  by_cases h1 : level = 1
  · subst h1
    rw [if_pos rfl] at h
    rw [entryWords_one]
    cases hR : st.getVSpaceRoot? rootId with
    | none => rfl
    | some root =>
      refine topWords_of_not_based ?_ _
      cases hb : root.tableBased with
      | false => rfl
      | true => exact absurd ⟨root, hR, hb⟩ h
  · rw [if_neg h1] at h
    unfold entryWords tableWords
    rw [if_neg h1]
    split
    · rfl
    · rename_i h0
      cases hT : st.getPageTable? ⟨walkTable st rootId (level - 1) (index >>> 9)⟩ with
      | none => rfl
      | some t => exact absurd ⟨h0, by rw [hT]; rfl⟩ h

/-- **What a write of the entry naming one position changes in the entries the
walks read**: every entry not at or beneath the position is as it was, and the
position's own entry holds the words written, where a walk reads it
(`entryReached`), and is invalid where none does.  The parent table is found by
one walk (`hUniq`). -/
theorem writeSlotEntry_words {r₀ : SeLe4n.ObjId} {l₀ i₀ : Nat} {d w : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt) (h1 : 1 ≤ l₀)
    (hTop : l₀ = 1 → i₀ < 512)
    (hUniq : walkTable st r₀ (l₀ - 1) (i₀ >>> 9) ≠ 0 → ∀ r l i,
      walkTable st r l i = walkTable st r₀ (l₀ - 1) (i₀ >>> 9) →
      r = r₀ ∧ l = l₀ - 1 ∧ i = i₀ >>> 9)
    (h : writeSlotEntry r₀ l₀ i₀ d w st = .ok ((), st')) :
    (∀ r l i, 1 ≤ l → ¬ (r = r₀ ∧ atOrBeneath l₀ i₀ l i) →
      entryWords st' r l i = entryWords st r l i) ∧
    (entryReached st r₀ l₀ i₀ → entryWords st' r₀ l₀ i₀ = (d, w)) ∧
    (¬ entryReached st r₀ l₀ i₀ → entryWords st' r₀ l₀ i₀ = (0, 0)) := by
  have hOut := entryWords_of_not_reached (st := st) (rootId := r₀) (level := l₀) (index := i₀)
  by_cases hl1 : l₀ = 1
  · -- the root's top level
    subst hl1
    have hi := hTop rfl
    simp only [writeSlotEntry, Nat.le_refl, ↓reduceIte] at h
    cases hR : st.getVSpaceRoot? r₀ with
    | none =>
      rw [hR] at h; cases h
      exact ⟨fun _ _ _ _ _ => rfl, fun hReach => by simp [entryReached, hR] at hReach, hOut⟩
    | some root =>
      rw [hR] at h
      have hRo := (SystemState.getVSpaceRoot?_eq_some_iff st _ _).1 hR
      have hS := storeObject_objects_eq _ _ _ _ hInv h
      have hNe := fun k (hk : k ≠ r₀) => storeObject_objects_ne _ _ _ k _ hk hInv h
      have hR' : st'.getVSpaceRoot? r₀ = some (root.withTopEntry i₀ d w) :=
        (SystemState.getVSpaceRoot?_eq_some_iff st' _ _).2 hS
      have hT' : ∀ id, st'.getPageTable? id = st.getPageTable? id := by
        intro id
        unfold SystemState.getPageTable?
        by_cases hk : id = r₀
        · subst hk; rw [hS, hRo]
        · rw [hNe id hk]
      refine ⟨entryWords_step (fun r j hN => ?_)
        (fun _ _ _ _ _ _ => by unfold tableWords; rw [hT']), fun hReach => ?_, fun hN => ?_⟩
      · rw [entryWords_one, entryWords_one]
        by_cases hr : r = r₀
        · subst hr
          rw [hR', hR]
          exact topWords_withTopEntry_ne root d w hi (fun e => hN ⟨rfl, e ▸ atOrBeneath_self _ _⟩)
        · unfold SystemState.getVSpaceRoot?; rw [hNe r hr]
      · simp only [entryReached, ↓reduceIte, hR, Option.some.injEq] at hReach
        obtain ⟨_, rfl, hB⟩ := hReach
        rw [entryWords_one, hR']
        exact topWords_withTopEntry_self root d w hi hB
      · have hB : root.tableBased = false := by
          cases hb : root.tableBased with
          | false => rfl
          | true => exact absurd (by simp [entryReached, hR, hb]) hN
        rw [entryWords_one, hR']
        exact topWords_of_not_based (root := root.withTopEntry i₀ d w) hB _
  · -- the entry of the table one level up
    have hl : 1 < l₀ := by omega
    simp only [writeSlotEntry, show ¬ l₀ ≤ 1 by omega, ↓reduceIte] at h
    have hReachDef : entryReached st r₀ l₀ i₀ ↔ walkTable st r₀ (l₀ - 1) (i₀ >>> 9) ≠ 0 ∧
        (st.getPageTable? ⟨walkTable st r₀ (l₀ - 1) (i₀ >>> 9)⟩).isSome = true := by
      simp only [entryReached, hl1, ↓reduceIte]
    by_cases hP : walkTable st r₀ (l₀ - 1) (i₀ >>> 9) = 0
    · rw [if_neg (by simp [parentSlotPresent, hP])] at h; cases h
      exact ⟨fun _ _ _ _ _ => rfl, fun hR => absurd hP (hReachDef.1 hR).1, hOut⟩
    rw [if_pos (by simp [parentSlotPresent, hP])] at h
    unfold parentSlotTable at h
    cases hT : st.getPageTable? ⟨walkTable st r₀ (l₀ - 1) (i₀ >>> 9)⟩ with
    | none =>
      rw [hT] at h; cases h
      exact ⟨fun _ _ _ _ _ => rfl, fun hR => by simp [hReachDef, hT] at hR, hOut⟩
    | some t =>
      rw [hT] at h
      have hTo := (SystemState.getPageTable?_eq_some_iff st _ _).1 hT
      have hS := storeObject_objects_eq _ _ _ _ hInv h
      have hNe := fun k (hk : k ≠ _) => storeObject_objects_ne _ _ _ k _ hk hInv h
      have hG := (SystemState.getPageTable?_eq_some_iff st' _ _).2 hS
      have hR' : ∀ r, st'.getVSpaceRoot? r = st.getVSpaceRoot? r := by
        intro r
        unfold SystemState.getVSpaceRoot?
        by_cases hk : r = ⟨walkTable st r₀ (l₀ - 1) (i₀ >>> 9)⟩
        · rw [hk, hS, hTo]
        · rw [hNe r hk]
      have hA := entryWords_step (st := st) (st' := st') (r₀ := r₀) (l₀ := l₀) (i₀ := i₀)
        (fun r j _ => by rw [entryWords_one, entryWords_one, hR']) (fun r l i hl' h0 hN => by
          unfold tableWords
          rw [if_neg h0, if_neg h0]
          by_cases hk : walkTable st r l (i >>> 9) = walkTable st r₀ (l₀ - 1) (i₀ >>> 9)
          · obtain ⟨hr, hle, hi⟩ := hUniq hP _ _ _ hk
            have hne : i₀ % 512 ≠ i % 512 := fun e => hN ⟨hr, by
              rw [show l + 1 = l₀ by omega, index_eq_of_parts hi.symm e]
              exact atOrBeneath_self _ _⟩
            rw [hk, hT, hG]
            have := TableEntries.words_writeEntry_ne t.entries d w hne
            exact Prod.ext this.1 this.2
          · have hk' : (⟨walkTable st r l (i >>> 9)⟩ : SeLe4n.ObjId) ≠
                ⟨walkTable st r₀ (l₀ - 1) (i₀ >>> 9)⟩ := fun e => hk (congrArg SeLe4n.ObjId.word e)
            have : st'.getPageTable? ⟨walkTable st r l (i >>> 9)⟩ =
                st.getPageTable? ⟨walkTable st r l (i >>> 9)⟩ := by
              unfold SystemState.getPageTable?
              rw [hNe _ hk']
            rw [this])
      refine ⟨hA, fun _ => ?_, fun hN => absurd (hReachDef.2 ⟨hP, by simp [hT]⟩) hN⟩
      have hWalk : walkTable st' r₀ (l₀ - 1) (i₀ >>> 9) = walkTable st r₀ (l₀ - 1) (i₀ >>> 9) :=
        walkTable_of_words fun h1' => hA _ _ _ h1' (fun hB => by have := hB.2.1; omega)
      unfold entryWords tableWords
      rw [if_neg hl1, hWalk, if_neg hP, hG]
      have := TableEntries.words_writeEntry_self t.entries i₀ d w
      exact Prod.ext this.1 this.2

/-- **What the write leaves at each object**: what it held, or the root's top
level with the entry written, or the parent table's entries with it written. -/
theorem writeSlotEntry_objects_at {r₀ : SeLe4n.ObjId} {l₀ i₀ : Nat} {d w : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : writeSlotEntry r₀ l₀ i₀ d w st = .ok ((), st')) (k : SeLe4n.ObjId) :
    st'.objects[k]? = st.objects[k]? ∨
    (l₀ ≤ 1 ∧ k = r₀ ∧ ∃ R, st.objects[k]? = some (.vspaceRoot R) ∧
      st'.objects[k]? = some (.vspaceRoot (R.withTopEntry i₀ d w))) ∨
    (1 < l₀ ∧ walkTable st r₀ (l₀ - 1) (i₀ >>> 9) ≠ 0 ∧
      k = ⟨walkTable st r₀ (l₀ - 1) (i₀ >>> 9)⟩ ∧ ∃ p, st.objects[k]? = some (.pageTable p) ∧
      st'.objects[k]? = some (.pageTable (p.withEntry i₀ d w))) := by
  rcases writeSlotEntry_cases h with hE | ⟨R, hl, hR, hS⟩ | ⟨p, hl, hP, hT, hS⟩
  · exact .inl (by rw [hE])
  · by_cases hk : k = r₀
    · subst hk; exact .inr (.inl ⟨hl, rfl, R, hR, storeObject_objects_eq _ _ _ _ hInv hS⟩)
    · exact .inl (storeObject_objects_ne _ _ _ _ _ hk hInv hS)
  · by_cases hk : k = parentSlotTable st r₀ l₀ i₀
    · subst hk
      exact .inr (.inr ⟨hl, by simpa [parentSlotPresent] using hP, rfl, p, hT,
        storeObject_objects_eq _ _ _ _ hInv hS⟩)
    · exact .inl (storeObject_objects_ne _ _ _ _ _ hk hInv hS)

/-- **The write changes the root for a top-level entry, else the table one level
up, and no other object.** -/
theorem writeSlotEntry_objects_ne {r₀ : SeLe4n.ObjId} {l₀ i₀ : Nat} {d w : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : writeSlotEntry r₀ l₀ i₀ d w st = .ok ((), st')) {k : SeLe4n.ObjId}
    (h1 : l₀ ≤ 1 → k ≠ r₀)
    (h2 : 1 < l₀ → walkTable st r₀ (l₀ - 1) (i₀ >>> 9) ≠ 0 →
      k ≠ ⟨walkTable st r₀ (l₀ - 1) (i₀ >>> 9)⟩) : st'.objects[k]? = st.objects[k]? := by
  rcases writeSlotEntry_cases h with hE | ⟨root, hl, -, hS⟩ | ⟨t, hl, hP, -, hS⟩
  · rw [hE]
  · exact storeObject_objects_ne _ _ _ _ _ (h1 hl) hInv hS
  · exact storeObject_objects_ne _ _ _ _ _ (h2 hl (by simpa [parentSlotPresent] using hP)) hInv hS

/-! ### The install and the unmap -/

/-- A step that changes no object keeps the fact. -/
theorem tableRefsRecorded_of_objects {st st' : SystemState} (hO : st'.objects = st.objects)
    (h : tableRefsRecorded st) : tableRefsRecorded st' :=
  tableRefsRecorded_of_fall h (fun r l i _ => walkTable_of_objects_eq hO r l i)
    (fun _ _ _ _ pt hpt => ⟨pt, hO ▸ hpt, rfl⟩)

/-- A table whose record is clear is found by no walk. -/
theorem tableRefsRecorded.not_found {st : SystemState} (h : tableRefsRecorded st)
    {tableId : SeLe4n.ObjId} {table : PageTableObject}
    (hT : st.objects[tableId]? = some (.pageTable table)) (hI : table.installedIn = none)
    (r : SeLe4n.ObjId) (l i : Nat) (h0 : walkTable st r l i ≠ 0) :
    (⟨walkTable st r l i⟩ : SeLe4n.ObjId) ≠ tableId := by
  intro hE
  obtain ⟨p, inst, hp, hi, -⟩ := h r l i h0
  rw [hE, hT] at hp; cases hp
  rw [hI] at hi; cases hi

/-- A walk finding a recorded table is the walk its record names. -/
theorem tableRefsRecorded.found_is_record {st : SystemState} (h : tableRefsRecorded st)
    {tableId : SeLe4n.ObjId} {table : PageTableObject} {inst : PageTableInstall}
    (hT : st.objects[tableId]? = some (.pageTable table)) (hI : table.installedIn = some inst)
    {r : SeLe4n.ObjId} {l i : Nat} (h0 : walkTable st r l i ≠ 0)
    (hE : (⟨walkTable st r l i⟩ : SeLe4n.ObjId) = tableId) :
    r = inst.root ∧ l = inst.level ∧ i = inst.index := by
  obtain ⟨p, inst', hp, hi, hr, hl, hx⟩ := h r l i h0
  rw [hE, hT] at hp; cases hp
  rw [hI] at hi; cases hi
  exact ⟨hr.symm, hl.symm, hx.symm⟩

/-- The table a walk finds is a page table, so an entry one level down is
reached. -/
theorem tableRefsRecorded.isTable {st : SystemState} (h : tableRefsRecorded st)
    {r : SeLe4n.ObjId} {l i : Nat} (h0 : walkTable st r l i ≠ 0) :
    ∃ p, st.objects[(⟨walkTable st r l i⟩ : SeLe4n.ObjId)]? = some (.pageTable p) := by
  obtain ⟨p, _, hp, -⟩ := h r l i h0
  exact ⟨p, hp⟩

/-- An index a table entry names below the top level: an address's index at a
level of the walk keeps to a word, and a canonical one's top index to the 512
entries of the top level. -/
theorem indexOf_one_lt {v : SeLe4n.VAddr} (h : v.isCanonical = true) :
    PageTableSlot.indexOf 1 v < 512 := by
  simp only [SeLe4n.VAddr.isCanonical, decide_eq_true_eq] at h
  simp only [PageTableSlot.indexOf, PageTableSlot.shift, Nat.shiftRight_eq_div_pow]
  have : v.toNat < 2 ^ 48 := by
    refine Nat.lt_of_lt_of_le h ?_
    decide
  omega

/-- The record `installedAt` leaves. -/
theorem installedIn_installedAt (table : PageTableObject) (root : SeLe4n.ObjId) (level index : Nat) :
    (table.installedAt root level index).installedIn =
      some ⟨root, UInt64.ofNat level, UInt64.ofNat index⟩ := by
  simp [PageTableObject.installedAt, PageTableObject.installedIn]

/-- **A table installed nowhere has every entry invalid.** -/
def clearTablesInvalid (st : SystemState) : Prop :=
  ∀ (id : SeLe4n.ObjId) (t : PageTableObject), st.objects[id]? = some (.pageTable t) →
    t.installedIn = none → ∀ j, t.entries.entryIs j 0 0

/-- **What the table install leaves**: the table it names is found at the
position the walk to the address was missing, nothing is found beneath it, the
table's entries being invalid, and every other walk is as it was.  The objects
written are the table, which records the position, and the table one level up or
the root, whose entry names it. -/
structure TableInstalled (st st' : SystemState) (tableId rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) (level : Nat) (table : PageTableObject) : Prop where
  /-- The level is where the walk to the address stopped. -/
  missing : walkMissingLevel? st rootId vaddr = some level
  /-- Every entry not at or beneath the position is as it was. -/
  words : ∀ r l i, 1 ≤ l →
    ¬ (r = rootId ∧ atOrBeneath level (PageTableSlot.indexOf level vaddr) l i) →
    entryWords st' r l i = entryWords st r l i
  /-- The position's entry points at the table's page and names the table. -/
  entry : entryWords st' rootId level (PageTableSlot.indexOf level vaddr) =
    (tableDescriptorValue table.base, tableEntryObjectWord tableId)
  /-- Every entry beneath the position is invalid. -/
  beneath : ∀ l i, level < l → atOrBeneath level (PageTableSlot.indexOf level vaddr) l i →
    entryWords st' rootId l i = (0, 0)
  /-- The position's walk finds the table. -/
  found : walkTable st' rootId level (PageTableSlot.indexOf level vaddr) = tableId.word
  /-- The table was installed nowhere. -/
  before : st.objects[tableId]? = some (.pageTable table)
  clear : table.installedIn = none
  /-- The table records the position. -/
  after : st'.objects[tableId]? = some (.pageTable (table.installedAt rootId level
    (PageTableSlot.indexOf level vaddr)))
  /-- Every other object is as it was, but for the one entry naming the table. -/
  others : ∀ k, k ≠ tableId → st'.objects[k]? = st.objects[k]? ∨
    (level = 1 ∧ k = rootId ∧ ∃ R, st.objects[k]? = some (.vspaceRoot R) ∧
      st'.objects[k]? = some (.vspaceRoot (R.withTopEntry (PageTableSlot.indexOf level vaddr)
        (tableDescriptorValue table.base) (tableEntryObjectWord tableId)))) ∨
    (1 < level ∧ walkTable st rootId (level - 1) (PageTableSlot.indexOf (level - 1) vaddr) ≠ 0 ∧
      k = ⟨walkTable st rootId (level - 1) (PageTableSlot.indexOf (level - 1) vaddr)⟩ ∧
      ∃ p, st.objects[k]? = some (.pageTable p) ∧
      st'.objects[k]? = some (.pageTable (p.withEntry (PageTableSlot.indexOf level vaddr)
        (tableDescriptorValue table.base) (tableEntryObjectWord tableId))))

/-- **A successful install is a table installed** (`TableInstalled`). -/
theorem pageTableMap_installed {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hClear : clearTablesInvalid st)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    ∃ level table, TableInstalled st st' tableId rootId vaddr level table := by
  obtain ⟨table, root, level, st1, hT, hR, hNI, hBase, hAddr, hL, hS1, hW⟩ :=
    pageTableMap_ok tableId rootId vaddr st st' h
  have hTo := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT
  have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
  have hNone : table.installedIn = none := by simp [PageTableObject.installedIn, hNI]
  obtain ⟨hLv, hMiss, hAbove⟩ := walkMissingLevel?_some hL
  have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hS1
  have hAt1 := storeObject_objects_eq _ _ _ _ hObjInv hS1
  have hNe1 := fun k (hk : k ≠ tableId) => storeObject_objects_ne _ _ _ k _ hk hObjInv hS1
  have hO := recordPhysicalWrites_objects st1 (slotStore? st1 rootId level
    (PageTableSlot.indexOf level vaddr) (tableDescriptorValue table.base)).toList
  generalize recordPhysicalWrites st1 (slotStore? st1 rootId level
    (PageTableSlot.indexOf level vaddr) (tableDescriptorValue table.base)).toList = s1 at hW hO
  rw [← hO] at hInv1 hAt1
  replace hNe1 : ∀ k, k ≠ tableId → s1.objects[k]? = st.objects[k]? :=
    fun k hk => by rw [hO]; exact hNe1 k hk
  -- the record's store changes no walk
  have hR1 : ∀ r, s1.getVSpaceRoot? r = st.getVSpaceRoot? r := by
    intro r; unfold SystemState.getVSpaceRoot?
    by_cases hk : r = tableId
    · subst hk; rw [hAt1, hTo]
    · rw [hNe1 r hk]
  have hE1 : ∀ r l i, 1 ≤ l → entryWords s1 r l i = entryWords st r l i :=
    entryWords_congr (fun r => by rw [hR1]) fun w i => by
      unfold tableWords SystemState.getPageTable?
      by_cases hk : (⟨w⟩ : SeLe4n.ObjId) = tableId
      · rw [hk, hAt1, hTo]; rfl
      · rw [hNe1 _ hk]
  have hW1 : ∀ r l i, walkTable s1 r l i = walkTable st r l i :=
    fun r l i => walkTable_of_words (hE1 r l i)
  have hAt : (⟨tableId.word⟩ : SeLe4n.ObjId) = tableId := rfl
  have hParent : 1 < level → walkTable st rootId (level - 1)
      (PageTableSlot.indexOf level vaddr >>> 9) ≠ 0 := by
    intro hl
    rw [indexOf_shift_nine (by omega) (by omega)]
    exact hAbove _ (by omega) (by omega)
  obtain ⟨hA, hB, -⟩ := writeSlotEntry_words hInv1 (by omega)
    (fun e => by subst e; exact indexOf_one_lt (pageTableAddressable_isCanonical hAddr))
    (fun h0 r l i hE => by
      rw [hW1] at h0; rw [hW1, hW1] at hE
      exact hRefs.unique h0 hE) hW
  have hReach : entryReached s1 rootId level (PageTableSlot.indexOf level vaddr) := by
    unfold entryReached
    split
    · refine ⟨root, (hR1 _).trans hR, ?_⟩
      cases hb : root.tableBased with
      | true => rfl
      | false => simp [VSpaceRoot.tableBase, hb] at hBase
    · rename_i hl1
      have h0 := hParent (by omega)
      rw [hW1]
      refine ⟨h0, ?_⟩
      obtain ⟨p, hp⟩ := hRefs.isTable h0
      have hk := hRefs.not_found hTo hNone _ _ _ h0
      rw [(SystemState.getPageTable?_eq_some_iff _ _ p).2 ((hNe1 _ hk).trans hp)]; rfl
  have hEntry := hB hReach
  have hWalk : walkTable st' rootId level (PageTableSlot.indexOf level vaddr) =
      tableEntryObjectWord tableId := by rw [walkTable_eq_words (by omega) (by omega), hEntry]
  have hWords : ∀ r l i, 1 ≤ l →
      ¬ (r = rootId ∧ atOrBeneath level (PageTableSlot.indexOf level vaddr) l i) →
      entryWords st' r l i = entryWords st r l i :=
    fun r l i hl hN => (hA r l i hl hN).trans (hE1 r l i hl)
  have hK : st'.objects[tableId]? = s1.objects[tableId]? := by
    refine writeSlotEntry_objects_ne hInv1 hW (fun _ e => ?_) (fun hl _ => ?_)
    · rw [e, hRo] at hTo; cases hTo
    · rw [hW1]; exact (hRefs.not_found hTo hNone _ _ _ (hParent hl)).symm
  refine ⟨level, table, hL, hWords, hEntry, fun l i hlt hAB => ?_, hWalk,
    hTo, hNone, hK.trans hAt1, fun k hk => ?_⟩
  · refine entryWords_beneath_zero (by omega) (fun j => ?_) hlt hAB
    rw [hWalk]
    unfold tableWords
    split
    · rfl
    · have hG : st'.getPageTable? ⟨tableEntryObjectWord tableId⟩ = some (table.installedAt rootId
          level (PageTableSlot.indexOf level vaddr)) :=
        (SystemState.getPageTable?_eq_some_iff _ _ _).2 (hK.trans hAt1)
      rw [hG]
      have := (TableEntries.entryIs_iff _ _ _ _).1 (hClear _ table hTo hNone j)
      exact Prod.ext this.1 this.2
  · rw [← hNe1 k hk]
    rcases writeSlotEntry_objects_at hInv1 hW k with hE | ⟨hl, hkr, hx⟩ | ⟨hl, h0, hkp, hx⟩
    · exact .inl hE
    · exact .inr (.inl ⟨by omega, hkr, hx⟩)
    · rw [hW1, indexOf_shift_nine (by omega) (by omega)] at h0 hkp
      exact .inr (.inr ⟨hl, h0, hkp, hx⟩)

/-- Every walk not through the position is as it was. -/
theorem TableInstalled.kept {st st' : SystemState} {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {level : Nat} {table : PageTableObject}
    (h : TableInstalled st st' tableId rootId vaddr level table) {r : SeLe4n.ObjId} {l i : Nat}
    (hN : ¬ (r = rootId ∧ atOrBeneath level (PageTableSlot.indexOf level vaddr) l i)) :
    walkTable st' r l i = walkTable st r l i :=
  walkTable_of_words fun h1 => h.words r l i h1 hN

/-- No walk finds a table beneath the position. -/
theorem TableInstalled.walk_beneath {st st' : SystemState} {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {level : Nat} {table : PageTableObject}
    (h : TableInstalled st st' tableId rootId vaddr level table) {l i : Nat} (hlt : level < l)
    (hB : atOrBeneath level (PageTableSlot.indexOf level vaddr) l i) :
    walkTable st' rootId l i = 0 :=
  walkTable_of_words_zero fun _ => h.beneath l i hlt hB

/-- Every table but the installed one keeps its record and its page. -/
theorem TableInstalled.tables {st st' : SystemState} {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {level : Nat} {table : PageTableObject}
    (h : TableInstalled st st' tableId rootId vaddr level table) {k : SeLe4n.ObjId}
    (hk : k ≠ tableId) {p : PageTableObject} (hp : st.objects[k]? = some (.pageTable p)) :
    ∃ p', st'.objects[k]? = some (.pageTable p') ∧ p'.installedIn = p.installedIn ∧
      p'.base = p.base := by
  rcases h.others k hk with hE | ⟨-, -, R, hR, -⟩ | ⟨-, -, -, q, hq, hq'⟩
  · exact ⟨p, hE.trans hp, rfl, rfl⟩
  · rw [hp] at hR; cases hR
  · rw [hp] at hq; cases hq
    exact ⟨_, hq', rfl, rfl⟩

/-- **The install keeps the fact**: the table it installs records the position
it is found at, and the table it records was found by no walk, its record clear
(`pageTableMap` refuses a recorded one). -/
theorem pageTableMap_preserves_tableRefsRecorded {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hRefs : tableRefsRecorded st) (hClear : clearTablesInvalid st)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) : tableRefsRecorded st' := by
  obtain ⟨level, table, hT⟩ := pageTableMap_installed hObjInv hRefs hClear h
  have hLv := (walkMissingLevel?_some hT.missing).1
  intro r l i h0
  by_cases hP : r = rootId ∧ atOrBeneath level (PageTableSlot.indexOf level vaddr) l i
  · obtain ⟨rfl, hAB⟩ := hP
    by_cases hlt : level < l
    · exact absurd (hT.walk_beneath hlt hAB) h0
    · obtain rfl : l = level := by have := hAB.1; omega
      obtain rfl : i = PageTableSlot.indexOf l vaddr := by simpa [atOrBeneath] using hAB
      rw [hT.found]
      refine ⟨_, _, hT.after, installedIn_installedAt _ _ _ _, rfl, ?_, ?_⟩
      · exact UInt64.toNat_ofNat_of_lt' (show l < 2 ^ 64 by omega)
      · exact UInt64.toNat_ofNat_of_lt' (PageTableSlot.indexOf_lt _ _)
  · have hE := hT.kept hP
    rw [hE] at h0 ⊢
    obtain ⟨p, inst, hp, hi, hr⟩ := hRefs r l i h0
    obtain ⟨p', hp', hi', -⟩ := hT.tables (hRefs.not_found hT.before hT.clear _ _ _ h0) hp
    exact ⟨p', inst, hp', hi'.trans hi, hr⟩

/-! ### The table removal -/

/-- **A step that keeps or clears each entry the walks from one root read keeps
each position's entry or leaves it invalid.** -/
theorem entryWords_fall_at {st st' : SystemState} {r : SeLe4n.ObjId}
    (hR : ∀ j, entryWords st' r 1 j = entryWords st r 1 j ∨ entryWords st' r 1 j = (0, 0))
    (hT : ∀ l i, walkTable st r l i ≠ 0 → ∀ j,
      tableWords st' (walkTable st r l i) j = tableWords st (walkTable st r l i) j ∨
      tableWords st' (walkTable st r l i) j = (0, 0))
    (l i : Nat) (h1 : 1 ≤ l) :
    entryWords st' r l i = entryWords st r l i ∨ entryWords st' r l i = (0, 0) := by
  induction l generalizing i with
  | zero => omega
  | succ l ih =>
    by_cases hl : l = 0
    · subst hl; exact hR i
    rw [entryWords_succ _ _ (by omega), entryWords_succ _ _ (by omega)]
    by_cases h0 : walkTable st' r l (i >>> 9) = 0
    · exact .inr (by rw [h0, tableWords_zero])
    have hLv := walkTable_level h0
    have hW : walkTable st' r l (i >>> 9) = walkTable st r l (i >>> 9) := by
      rw [walkTable_eq_words (by omega) hLv.2] at h0 ⊢
      rw [walkTable_eq_words (by omega) hLv.2]
      rcases ih (i >>> 9) (by omega) with hE | hE
      · rw [hE]
      · rw [hE] at h0; exact absurd rfl h0
    rw [hW] at h0 ⊢; exact hT _ _ h0 _

/-- `entryWords_fall_at` for every root. -/
theorem entryWords_fall {st st' : SystemState}
    (hR : ∀ r j, entryWords st' r 1 j = entryWords st r 1 j ∨ entryWords st' r 1 j = (0, 0))
    (hT : ∀ w i, tableWords st' w i = tableWords st w i ∨ tableWords st' w i = (0, 0))
    (r : SeLe4n.ObjId) (l i : Nat) (h1 : 1 ≤ l) :
    entryWords st' r l i = entryWords st r l i ∨ entryWords st' r l i = (0, 0) :=
  entryWords_fall_at (hR r) (fun _ _ _ _ => hT _ _) l i h1

/-- Where each entry is kept or invalid, each walk is kept or finds nothing. -/
theorem walkTable_fall {st st' : SystemState}
    (h : ∀ r l i, 1 ≤ l →
      entryWords st' r l i = entryWords st r l i ∨ entryWords st' r l i = (0, 0))
    (r : SeLe4n.ObjId) (l i : Nat) :
    walkTable st' r l i = walkTable st r l i ∨ walkTable st' r l i = 0 := by
  by_cases h0 : walkTable st' r l i = 0
  · exact .inr h0
  refine .inl ?_
  obtain ⟨h1, h3⟩ := walkTable_level h0
  rw [walkTable_eq_words h1 h3] at h0 ⊢
  rw [walkTable_eq_words h1 h3]
  rcases h r l i h1 with hE | hE
  · rw [hE]
  · rw [hE] at h0; exact absurd rfl h0

/-- A level-1 position a walk finds a table at is one of the top level's 512
entries. -/
theorem walkTable_one_index_lt {st : SystemState} {r : SeLe4n.ObjId} {i : Nat}
    (h : walkTable st r 1 i ≠ 0) : i < 512 := by
  rw [walkTable_eq_words (by omega) (by omega), entryWords_one] at h
  split at h
  · unfold topWords at h
    split at h
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
    · exact absurd rfl h
  · exact absurd rfl h

/-- **Clearing the entry naming a position leaves every entry beneath it out of
the walks**, and every other entry as it was: the entry is written after a step
that kept every root's top level and every table's entries, but perhaps those
of the table at the position, cleared with it (`hAt`). -/
theorem clearEntry_words {st s1 st' : SystemState} {r₀ : SeLe4n.ObjId} {l₀ i₀ : Nat}
    (hRefs : tableRefsRecorded st) (hInv : s1.objects.invExt) (h0 : walkTable st r₀ l₀ i₀ ≠ 0)
    (hR : ∀ r, (s1.getVSpaceRoot? r).map (fun R => (R.tableBased, R.topEntries)) =
      (st.getVSpaceRoot? r).map (fun R => (R.tableBased, R.topEntries)))
    (hT : ∀ w i, w ≠ walkTable st r₀ l₀ i₀ → tableWords s1 w i = tableWords st w i)
    (hAt : ∀ i, tableWords s1 (walkTable st r₀ l₀ i₀) i =
      tableWords st (walkTable st r₀ l₀ i₀) i ∨
      tableWords s1 (walkTable st r₀ l₀ i₀) i = (0, 0))
    (hW : writeSlotEntry r₀ l₀ i₀ 0 0 s1 = .ok ((), st')) :
    (∀ r l i, 1 ≤ l → ¬ (r = r₀ ∧ atOrBeneath l₀ i₀ l i) →
      entryWords st' r l i = entryWords st r l i) ∧
    (∀ l i, atOrBeneath l₀ i₀ l i → entryWords st' r₀ l i = (0, 0)) := by
  obtain ⟨h1, h3⟩ := walkTable_level h0
  have hTop := fun r => entryWords_one_congr (hR r)
  have hKept := entryWords_step (st := st) (st' := s1) (r₀ := r₀) (l₀ := l₀) (i₀ := i₀)
    (fun r j _ => hTop r j) (fun r l i hl hw hN => hT _ _ fun hE => by
      obtain ⟨hr, hle, hi⟩ := hRefs.unique h0 hE
      exact hN ⟨hr, (atOrBeneath_succ_iff (by omega)).2 ⟨by omega, by simp [hle, hi]⟩⟩)
  have hFall := walkTable_fall (entryWords_fall (st := st) (st' := s1)
    (fun r j => .inl (hTop r j)) (fun w i => by
      by_cases hw : w = walkTable st r₀ l₀ i₀
      · subst hw; exact hAt i
      · exact .inl (hT w i hw)))
  obtain ⟨hA, hB, hC⟩ := writeSlotEntry_words hInv h1
    (fun e => by subst e; exact walkTable_one_index_lt h0)
    (fun hp r l i hE => by
      have hE1 := (hFall r₀ (l₀ - 1) (i₀ >>> 9)).resolve_right hp
      have hE2 := (hFall r l i).resolve_right (hE ▸ hp)
      rw [hE1, hE2] at hE
      exact hRefs.unique (hE1 ▸ hp) hE) hW
  have hZero : entryWords st' r₀ l₀ i₀ = (0, 0) := by
    by_cases hr : entryReached s1 r₀ l₀ i₀
    · exact hB hr
    · exact hC hr
  refine ⟨fun r l i hl hN => (hA r l i hl hN).trans (hKept r l i hl hN), fun l i hAB => ?_⟩
  by_cases hlt : l₀ < l
  · exact entryWords_beneath_zero h1
      (fun j => by rw [walkTable_eq_words h1 h3, hZero, tableWords_zero]) hlt hAB
  · obtain rfl : l = l₀ := by have := hAB.1; omega
    obtain rfl : i = i₀ := by simpa [atOrBeneath] using hAB
    exact hZero

/-- **What the unmap of an installed table leaves**: no walk finds the table or
any table beneath it, every other walk is as it was, the table's record and
entries are clear, and the objects written are the table, the root, which loses
the translations beneath the table, and the parent table's one entry. -/
structure TableRemoved (st st' : SystemState) (tableId : SeLe4n.ObjId) (inst : PageTableInstall)
    (table : PageTableObject) (root : VSpaceRoot) : Prop where
  before : st.objects[tableId]? = some (.pageTable table)
  record : table.installedIn = some inst
  rootBefore : st.objects[inst.root]? = some (.vspaceRoot root)
  /-- The walk its record names found the table. -/
  held : walkTable st inst.root inst.level inst.index = tableId.word ∧ tableId.word ≠ 0
  words : ∀ r l i, 1 ≤ l → ¬ (r = inst.root ∧ atOrBeneath inst.level inst.index l i) →
    entryWords st' r l i = entryWords st r l i
  /-- Every entry at or beneath its position is invalid. -/
  cleared : ∀ l i, atOrBeneath inst.level inst.index l i → entryWords st' inst.root l i = (0, 0)
  after : st'.objects[tableId]? = some (.pageTable table.uninstalled)
  rootAfter : st'.objects[inst.root]? = some (.vspaceRoot (root.withoutSubtree inst)) ∨
    (inst.level = 1 ∧ st'.objects[inst.root]? =
      some (.vspaceRoot ((root.withoutSubtree inst).withTopEntry inst.index 0 0)))
  others : ∀ k, k ≠ tableId → k ≠ inst.root → st'.objects[k]? = st.objects[k]? ∨
    (1 < inst.level ∧ walkTable st inst.root (inst.level - 1) (inst.index >>> 9) ≠ 0 ∧
      k = ⟨walkTable st inst.root (inst.level - 1) (inst.index >>> 9)⟩ ∧
      ∃ p, st.objects[k]? = some (.pageTable p) ∧
        st'.objects[k]? = some (.pageTable (p.withEntry inst.index 0 0)))

/-- What an unmap leaves: nothing changed, for a table with no record; the
record and entries cleared, for one no walk finds; else a table removed
(`TableRemoved`). -/
theorem pageTableUnmap_removed {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (h : pageTableUnmap tableId st = .ok ((), st')) :
    st' = st ∨
    (∃ table inst, st.objects[tableId]? = some (.pageTable table) ∧ table.installedIn = some inst ∧
      st'.objects[tableId]? = some (.pageTable table.uninstalled) ∧
      (∀ k, k ≠ tableId → st'.objects[k]? = st.objects[k]?) ∧
      ∀ r l i, walkTable st r l i ≠ 0 → walkTable st r l i ≠ tableId.word) ∨
    ∃ table inst root, TableRemoved st st' tableId inst table root := by
  unfold pageTableUnmap at h
  cases hT : st.getPageTable? tableId with
  | none => rw [hT] at h; cases h
  | some table =>
  have hTo := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT
  rw [hT] at h
  dsimp only at h
  cases hI : table.installedIn with
  | none => rw [hI] at h; cases h; exact .inl rfl
  | some inst =>
  rw [hI] at h
  dsimp only at h
  -- a record no walk finds: the table alone is written
  have hStale : ∀ {s0 : SystemState}, s0.objects = st.objects →
      storeObject tableId (.pageTable table.uninstalled) s0 = .ok ((), st') →
      (walkTable st inst.root inst.level inst.index ≠ 0 →
        walkTable st inst.root inst.level inst.index ≠ tableId.word) →
      ∃ table inst, st.objects[tableId]? = some (.pageTable table) ∧
        table.installedIn = some inst ∧
        st'.objects[tableId]? = some (.pageTable table.uninstalled) ∧
        (∀ k, k ≠ tableId → st'.objects[k]? = st.objects[k]?) ∧
        ∀ r l i, walkTable st r l i ≠ 0 → walkTable st r l i ≠ tableId.word := by
    intro s0 h0 hS hN
    have hInv0 : s0.objects.invExt := h0 ▸ hObjInv
    refine ⟨table, inst, hTo, hI, storeObject_objects_eq _ _ _ _ hInv0 hS, fun k hk => ?_,
      fun r l i hw hE => ?_⟩
    · rw [storeObject_objects_ne _ _ _ _ _ hk hInv0 hS, h0]
    · obtain ⟨rfl, rfl, rfl⟩ := hRefs.found_is_record hTo hI hw
        (show (⟨walkTable st r l i⟩ : SeLe4n.ObjId) = ⟨tableId.word⟩ by rw [hE])
      exact hN hw hE
  cases hR : st.getVSpaceRoot? inst.root with
  | none =>
    rw [hR] at h
    exact .inr (.inl (hStale (recordPhysicalWrites_objects _ _) h
      (fun hw => absurd (walkTable_of_root_none hR _ _) hw)))
  | some root =>
  have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
  rw [hR] at h
  dsimp only at h
  by_cases hHeld : tableHeldAt st inst tableId = true
  · refine .inr (.inr ⟨table, inst, root, ?_⟩)
    rw [if_pos hHeld] at h
    simp only [tableHeldAt, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hHeld
    obtain ⟨hw0, hwE⟩ := hHeld
    have hId : (⟨walkTable st inst.root inst.level inst.index⟩ : SeLe4n.ObjId) = tableId := by
      rw [hwE]
    have hNe : inst.root ≠ tableId := by intro e; rw [e, hTo] at hRo; cases hRo
    cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
    | error e => rw [hS1] at h; cases h
    | ok p1 =>
    obtain ⟨⟨⟩, st1⟩ := p1
    rw [hS1] at h
    dsimp only at h
    have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hS1
    have hInv1' : (performDetachWrites st1 root inst tableId).objects.invExt := by
      rw [performDetachWrites_objects]; exact hInv1
    cases hS2 : storeObject inst.root (.vspaceRoot (root.withoutSubtree inst))
        (performDetachWrites st1 root inst tableId) with
    | error e => rw [hS2] at h; cases h
    | ok p2 =>
    obtain ⟨⟨⟩, st2⟩ := p2
    rw [hS2] at h
    dsimp only at h
    have hInv2 := storeObject_preserves_objects_invExt _ _ _ _ hInv1' hS2
    have hR2 := storeObject_objects_eq _ _ _ _ hInv1' hS2
    have hT2 : st2.objects[tableId]? = some (.pageTable table.uninstalled) := by
      rw [storeObject_objects_ne _ _ _ _ _ hNe.symm hInv1' hS2, performDetachWrites_objects]
      exact storeObject_objects_eq _ _ _ _ hObjInv hS1
    have hK2 : ∀ k, k ≠ tableId → k ≠ inst.root → st2.objects[k]? = st.objects[k]? := by
      intro k h1 h2
      rw [storeObject_objects_ne _ _ _ _ _ h2 hInv1' hS2, performDetachWrites_objects]
      exact storeObject_objects_ne _ _ _ _ _ h1 hObjInv hS1
    have hTab : ∀ w i, w ≠ tableId.word → tableWords st2 w i = tableWords st w i := by
      intro w i hw
      have hw' : (⟨w⟩ : SeLe4n.ObjId) ≠ tableId := fun e => hw (congrArg SeLe4n.ObjId.word e)
      have : st2.getPageTable? ⟨w⟩ = st.getPageTable? ⟨w⟩ := by
        unfold SystemState.getPageTable?
        by_cases hk : (⟨w⟩ : SeLe4n.ObjId) = inst.root
        · rw [hk, hR2, hRo]
        · rw [hK2 _ hw' hk]
      unfold tableWords; rw [this]
    have hZero : ∀ i, tableWords st2 tableId.word i = (0, 0) := by
      intro i
      unfold tableWords
      split
      · rfl
      · rw [show st2.getPageTable? ⟨tableId.word⟩ = some table.uninstalled from
          (SystemState.getPageTable?_eq_some_iff _ _ _).2 hT2]
        have := (TableEntries.entryIs_iff _ _ _ _).1 (TableEntries.clearAll_entryIs table.entries i)
        exact Prod.ext this.1 this.2
    have hRoots : ∀ r, (st2.getVSpaceRoot? r).map (fun R => (R.tableBased, R.topEntries)) =
        (st.getVSpaceRoot? r).map (fun R => (R.tableBased, R.topEntries)) := by
      intro r
      unfold SystemState.getVSpaceRoot?
      by_cases hk : r = inst.root
      · subst hk; rw [hR2, hRo]; rfl
      · by_cases hk' : r = tableId
        · subst hk'; rw [hT2, hTo]
        · rw [hK2 _ hk' hk]
    obtain ⟨hKept, hGone⟩ := clearEntry_words hRefs hInv2 hw0 hRoots
      (fun w i hw => hTab w i (hwE ▸ hw)) (fun i => .inr (hwE ▸ hZero i)) h
    have hLv := walkTable_level hw0
    have hParentNe : 1 < inst.level → walkTable st2 inst.root (inst.level - 1) (inst.index >>> 9) =
        walkTable st inst.root (inst.level - 1) (inst.index >>> 9) := fun hl =>
      walkTable_step (st := st) (st' := st2) (r₀ := inst.root) (l₀ := inst.level) (i₀ := inst.index)
        (fun r j _ => entryWords_one_congr (hRoots r) j)
        (fun r l i hl hw hN => hTab _ _ fun hE => by
          obtain ⟨hr, hle, hi⟩ := hRefs.unique hw0 (hE.trans hwE.symm)
          exact hN ⟨hr, (atOrBeneath_succ_iff (by omega)).2 ⟨by omega, by simp [hle, hi]⟩⟩)
        _ _ _ (fun hB => by have := hB.2.1; omega)
    have hPar : 1 < inst.level → walkTable st inst.root (inst.level - 1) (inst.index >>> 9) ≠ 0 →
        (⟨walkTable st inst.root (inst.level - 1) (inst.index >>> 9)⟩ : SeLe4n.ObjId) ≠ tableId := by
      intro hl hp hE
      have := (hRefs.found_is_record hTo hI hp hE).2.1
      omega
    refine ⟨hTo, hI, hRo, ⟨hwE, hwE ▸ hw0⟩, hKept, hGone, ?_, ?_, fun k hk1 hk2 => ?_⟩
    · rw [writeSlotEntry_objects_ne hInv2 h (fun _ => hNe.symm) (fun hl hp => by
        rw [hParentNe hl] at hp ⊢; exact (hPar hl hp).symm)]
      exact hT2
    · rcases writeSlotEntry_objects_at hInv2 h inst.root with hE | ⟨hl, -, R, hRR, hRR'⟩ |
        ⟨-, -, -, p, hp, -⟩
      · exact .inl (hE.trans hR2)
      · rw [hR2] at hRR; cases hRR
        exact .inr ⟨by omega, hRR'⟩
      · rw [hR2] at hp; cases hp
    · rw [← hK2 k hk1 hk2]
      rcases writeSlotEntry_objects_at hInv2 h k with hE | ⟨-, hkr, -⟩ | ⟨hl, hp, hkp, hx⟩
      · exact .inl hE
      · exact absurd hkr hk2
      · rw [hParentNe hl] at hp hkp
        exact .inr ⟨hl, hp, hkp, hx⟩
  · rw [if_neg hHeld] at h
    refine .inr (.inl (hStale (recordPhysicalWrites_objects _ _) h fun hw hE => hHeld ?_))
    simp only [tableHeldAt, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    exact ⟨hw, hE⟩

/-- Every walk not through the removed table's position is as it was. -/
theorem TableRemoved.kept {st st' : SystemState} {tableId : SeLe4n.ObjId} {inst : PageTableInstall}
    {table : PageTableObject} {root : VSpaceRoot} (h : TableRemoved st st' tableId inst table root)
    {r : SeLe4n.ObjId} {l i : Nat}
    (hN : ¬ (r = inst.root ∧ atOrBeneath inst.level inst.index l i)) :
    walkTable st' r l i = walkTable st r l i :=
  walkTable_of_words fun h1 => h.words r l i h1 hN

/-- No walk finds a table at or beneath the removed table's position. -/
theorem TableRemoved.gone {st st' : SystemState} {tableId : SeLe4n.ObjId} {inst : PageTableInstall}
    {table : PageTableObject} {root : VSpaceRoot} (h : TableRemoved st st' tableId inst table root)
    {l i : Nat} (hB : atOrBeneath inst.level inst.index l i) : walkTable st' inst.root l i = 0 :=
  walkTable_of_words_zero fun _ => h.cleared l i hB

/-- Every table but the removed one keeps its record and its page. -/
theorem TableRemoved.tables {st st' : SystemState} {tableId : SeLe4n.ObjId} {inst : PageTableInstall}
    {table : PageTableObject} {root : VSpaceRoot} (h : TableRemoved st st' tableId inst table root)
    {k : SeLe4n.ObjId} (hk : k ≠ tableId) {p : PageTableObject}
    (hp : st.objects[k]? = some (.pageTable p)) :
    ∃ p', st'.objects[k]? = some (.pageTable p') ∧ p'.installedIn = p.installedIn ∧
      p'.base = p.base := by
  have hkr : k ≠ inst.root := by intro e; rw [e, h.rootBefore] at hp; cases hp
  rcases h.others k hk hkr with hE | ⟨-, -, -, q, hq, hq'⟩
  · exact ⟨p, hE.trans hp, rfl, rfl⟩
  · rw [hp] at hq; cases hq
    exact ⟨_, hq', rfl, rfl⟩

/-- **A write of one page table changes no entry of a walk that finds no such
table.** -/
theorem entryWords_of_table_unfound {st st' : SystemState} {tableId : SeLe4n.ObjId}
    {t t' : PageTableObject} (hT : st.objects[tableId]? = some (.pageTable t))
    (hT' : st'.objects[tableId]? = some (.pageTable t'))
    (hK : ∀ k, k ≠ tableId → st'.objects[k]? = st.objects[k]?)
    (hN : ∀ r l i, walkTable st r l i ≠ 0 → walkTable st r l i ≠ tableId.word)
    (r : SeLe4n.ObjId) (l i : Nat) (h1 : 1 ≤ l) :
    entryWords st' r l i = entryWords st r l i := by
  refine entryWords_step (r₀ := r) (l₀ := l + 1) (i₀ := i) (fun r j _ => ?_)
    (fun r l i _ hw _ => ?_) r l i h1 (fun hB => by have := hB.2.1; omega)
  · rw [entryWords_one, entryWords_one]
    have : st'.getVSpaceRoot? r = st.getVSpaceRoot? r := by
      unfold SystemState.getVSpaceRoot?
      by_cases hk : r = tableId
      · rw [hk, hT, hT']
      · rw [hK r hk]
    rw [this]
  · unfold tableWords SystemState.getPageTable?
    have hk : (⟨walkTable st r l (i >>> 9)⟩ : SeLe4n.ObjId) ≠ tableId :=
      fun e => hN r l _ hw (congrArg SeLe4n.ObjId.word e)
    rw [hK _ hk]

/-- **The unmap keeps the fact**: the record it clears is found by no walk
the unmap leaves, since the one walk finding the table is the one its record
names, which an unmap of an installed table stops short. -/
theorem pageTableUnmap_preserves_tableRefsRecorded {tableId : SeLe4n.ObjId}
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (h : pageTableUnmap tableId st = .ok ((), st')) : tableRefsRecorded st' := by
  rcases pageTableUnmap_removed hObjInv hRefs h with rfl | ⟨t, inst, hT, hI, hT', hK, hN⟩ |
    ⟨t, inst, root, hRem⟩
  · exact hRefs
  · have hE : ∀ r l i, walkTable st' r l i = walkTable st r l i := fun r l i =>
      walkTable_of_words (entryWords_of_table_unfound hT hT' hK hN r l i)
    refine tableRefsRecorded_of_fall hRefs (fun r l i _ => hE r l i) (fun r l i h0 p hp => ?_)
    rw [hE] at h0
    exact ⟨p, (hK _ fun e => hN r l i h0 (congrArg SeLe4n.ObjId.word e)).trans hp, rfl⟩
  · have hOut : ∀ r l i, walkTable st' r l i ≠ 0 →
        ¬ (r = inst.root ∧ atOrBeneath inst.level inst.index l i) :=
      fun r l i h0 hB => h0 (hB.1 ▸ hRem.gone hB.2)
    refine tableRefsRecorded_of_fall hRefs (fun r l i h0 => hRem.kept (hOut r l i h0))
      (fun r l i h0 p hp => ?_)
    have hN := hOut r l i h0
    rw [hRem.kept hN] at h0
    obtain ⟨p', hp', hi', -⟩ := hRem.tables (fun e => hN (by
      obtain ⟨rfl, rfl, rfl⟩ := hRefs.found_is_record hRem.before hRem.record h0 e
      exact ⟨rfl, atOrBeneath_self _ _⟩)) hp
    exact ⟨p', hp', hi'⟩

end SeLe4n.Kernel.Architecture
