-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

/-!
# List and array builders without an array accumulator

Lean compiles `List.finRange`, `Array.ofFn`, `Vector.ofFn`, `List.take`,
`List.zip`, `List.zipWith` and `List.flatMap` through helpers that grow an array accumulator or capture a
closure per element, and the state-hold analysis finds the storage they share.
These `@[csimp]` forms build the same values by conses onto a list the loop
owns, reversed once, or by pushes onto one array, and each is proved equal to
the function it replaces. -/

namespace SeLe4n.Builders

universe u v w

/-- `Array.ofFn f` as pushes onto one array it owns. -/
@[inline] def ofFnR {α : Type u} {n : Nat} (f : Fin n → α) : Array α :=
  go 0 (Array.emptyWithCapacity n)
where
  /-- From index `i` on, pushed onto `acc`. -/
  @[specialize] go (i : Nat) (acc : Array α) : Array α :=
    if h : i < n then go (i + 1) (acc.push (f ⟨i, h⟩)) else acc
  termination_by n - i

theorem ofFnR_go {α : Type u} {n : Nat} (f : Fin n → α) (i : Nat) (acc : Array α) :
    ofFnR.go f i acc = acc ++ (Array.ofFn f).extract i n := by
  induction i, acc using ofFnR.go.induct f with
  | case1 i acc h ih =>
    rw [ofFnR.go, dite_eq_left h, ih]
    apply Array.ext
    · simp; omega
    · intro j h1 h2
      simp only [Array.size_append, Array.size_push, Array.size_extract, Array.size_ofFn] at h1 h2
      by_cases hj : j < acc.size
      · rw [Array.getElem_append_left (by first | omega | (simp only [Array.size_push] at *; omega) | grind), Array.getElem_append_left (by first | omega | (simp only [Array.size_push] at *; omega) | grind)]
        simp [Array.getElem_push, hj]
      · by_cases hj2 : j = acc.size
        · subst hj2
          rw [Array.getElem_append_left (by first | omega | (simp only [Array.size_push] at *; omega) | grind), Array.getElem_append_right (by first | omega | (simp only [Array.size_push] at *; omega) | grind)]
          simp
        · rw [Array.getElem_append_right (by first | omega | (simp only [Array.size_push] at *; omega) | grind), Array.getElem_append_right (by first | omega | (simp only [Array.size_push] at *; omega) | grind)]
          simp; congr 1; simp only [Fin.mk.injEq]; omega
  | case2 i acc h =>
    rw [ofFnR.go, dite_eq_right h]
    simp; omega

@[csimp] theorem ofFn_eq_ofFnR : @Array.ofFn = @ofFnR := by
  funext α n f
  rw [ofFnR, ofFnR_go]
  apply Array.ext <;> simp
/-- `List.finRange n` built from its top index down by conses onto a list the
loop owns: no array, no closure. -/
def finRangeR (n : Nat) : List (Fin n) :=
  go n (Nat.le_refl n) []
where
  /-- The indices below `k`, before `acc`. -/
  go : (k : Nat) → k ≤ n → List (Fin n) → List (Fin n)
    | 0, _, acc => acc
    | k + 1, h, acc => go k (Nat.le_of_succ_le h) (⟨k, h⟩ :: acc)

theorem finRangeR_go (n k : Nat) (h : k ≤ n) (acc : List (Fin n)) :
    finRangeR.go n k h acc = (List.finRange n).take k ++ acc := by
  induction k generalizing acc with
  | zero => simp [finRangeR.go]
  | succ k ih =>
    rw [finRangeR.go, ih, List.take_add_one, List.append_assoc]
    congr 1
    have hk : k < (List.finRange n).length := by simp; omega
    rw [List.getElem?_eq_getElem hk]; simp

@[csimp] theorem finRange_eq_finRangeR : @List.finRange = @finRangeR := by
  funext n
  rw [finRangeR, finRangeR_go]; simp [List.take_of_length_le]


/-- `List.take` with a list accumulator, reversed once at the end: tail
recursive and building no array. -/
def takeR {α : Type u} (n : Nat) (l : List α) : List α := go n l []
where
  /-- The first `n` of `l`, after `acc` reversed. -/
  go : Nat → List α → List α → List α
    | 0, _, acc => acc.reverse
    | _, [], acc => acc.reverse
    | n + 1, a :: as, acc => go n as (a :: acc)

theorem takeR_go {α : Type u} (n : Nat) (l acc : List α) :
    takeR.go n l acc = acc.reverse ++ l.take n := by
  induction n generalizing l acc with
  | zero => simp [takeR.go]
  | succ n ih => cases l <;> simp [takeR.go, ih]

@[csimp] theorem take_eq_takeR : @List.take = @takeR := by
  funext α n l; simp [takeR, takeR_go]

/-- `List.zipWith` with a list accumulator, reversed once at the end. -/
@[inline] def zipWithR {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ) (as : List α)
    (bs : List β) : List γ := go as bs []
where
  /-- The pairs of `as` and `bs`, after `acc` reversed. -/
  @[specialize] go : List α → List β → List γ → List γ
    | a :: as, b :: bs, acc => go as bs (f a b :: acc)
    | _, _, acc => acc.reverse

theorem zipWithR_go {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ) (as : List α)
    (bs : List β) (acc : List γ) : zipWithR.go f as bs acc = acc.reverse ++ List.zipWith f as bs := by
  induction as generalizing bs acc with
  | nil => simp [zipWithR.go]
  | cons a as ih => cases bs <;> simp [zipWithR.go, ih]

@[csimp] theorem zipWith_eq_zipWithR : @List.zipWith = @zipWithR := by
  funext α β γ f as bs; simp [zipWithR, zipWithR_go]

/-- `List.flatMap` with a list accumulator, each part reversed onto it and the
whole reversed once at the end. -/
@[inline] def flatMapR {α : Type u} {β : Type v} (f : α → List β) (l : List α) : List β := go l []
where
  /-- The parts of `l`, after `acc` reversed. -/
  @[specialize] go : List α → List β → List β
    | [], acc => acc.reverse
    | a :: as, acc => go as ((f a).reverseAux acc)

theorem flatMapR_go {α : Type u} {β : Type v} (f : α → List β) (l : List α) (acc : List β) :
    flatMapR.go f l acc = acc.reverse ++ List.flatMap f l := by
  induction l generalizing acc with
  | nil => simp [flatMapR.go]
  | cons a as ih => simp [flatMapR.go, ih, List.reverseAux_eq]

@[csimp] theorem flatMap_eq_flatMapR : @List.flatMap = @flatMapR := by
  funext α β f l; simp [flatMapR, flatMapR_go]

/-- `List.zip` as `zipWithR` of the pair constructor. -/
@[inline] def zipR {α : Type u} {β : Type v} (as : List α) (bs : List β) : List (α × β) :=
  zipWithR Prod.mk as bs

@[csimp] theorem zip_eq_zipR : @List.zip = @zipR := by
  funext α β as bs; simp [zipR, zipWith_eq_zipWithR.symm, List.zip]

/-- `Vector.ofFn f` over `ofFnR`, so a vector built at a call site is pushed
onto one array the loop owns. -/
@[inline] def vectorOfFnR {n : Nat} {α : Type u} (f : Fin n → α) : Vector α n :=
  ⟨ofFnR f, by rw [← ofFn_eq_ofFnR]; simp⟩

@[csimp] theorem vectorOfFn_eq_vectorOfFnR : @Vector.ofFn = @vectorOfFnR := by
  funext n α f; apply Vector.ext; intro i hi; simp [vectorOfFnR, ← ofFn_eq_ofFnR]
end SeLe4n.Builders
