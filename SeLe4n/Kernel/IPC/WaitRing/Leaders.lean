-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.WaitRing.Ring

/-! # Priority order and run leaders

Waiters are kept in priority order, first come first within a priority, as
seL4 MCS's `tcbAppend` keeps them.  The first waiter of each run of equal
priority is a *leader*; the leaders are linked in a ring of their own, so an
insert walks the leaders rather than the waiters.  A sorted queue has at most
one run per priority (`leaders_strict`), so the walk is bounded by the number
of priorities (`leaders_length_le`), a kernel constant, where seL4's walk is as
long as the queue. -/
namespace SeLe4n.Kernel.WaitRing

section
variable (prio : Word → Nat)

/-- Non-increasing priority: FIFO among equals is the list order. -/
def Sorted (q : List Word) : Prop := q.Pairwise (fun a b => prio b ≤ prio a)

/-- The first member of each run of equal priority, after a member of priority `pp`. -/
noncomputable def leadersFrom (pp : Nat) : List Word → List Word
  | [] => []
  | b :: r => if prio b = pp then leadersFrom (prio b) r else b :: leadersFrom (prio b) r

/-- The first member of each priority run. -/
noncomputable def leaders : List Word → List Word
  | [] => []
  | a :: r => a :: leadersFrom prio (prio a) r

end

variable {prio : Word → Nat}

theorem leadersFrom_cons (pp : Nat) (b : Word) (r : List Word) :
    leadersFrom prio pp (b :: r) =
      if prio b = pp then leadersFrom prio (prio b) r else b :: leadersFrom prio (prio b) r := rfl

theorem leadersFrom_sublist : ∀ (pp : Nat) (l : List Word), (leadersFrom prio pp l).Sublist l
  | _, [] => List.Sublist.slnil
  | pp, b :: r => by
      rw [leadersFrom_cons]
      split
      · exact (leadersFrom_sublist _ r).cons b
      · exact (leadersFrom_sublist _ r).cons_cons b

theorem leaders_sublist : ∀ (l : List Word), (leaders prio l).Sublist l
  | [] => List.Sublist.slnil
  | a :: r => (leadersFrom_sublist _ r).cons_cons a

/-- The priority of the last member, or `pp` for an empty list. -/
noncomputable def lastPrio (prio : Word → Nat) (pp : Nat) : List Word → Nat
  | [] => pp
  | b :: r => lastPrio prio (prio b) r

theorem lastPrio_eq (pp : Nat) : ∀ (l : List Word) (h : l ≠ []), lastPrio prio pp l = prio (l.getLast h)
  | [], h => absurd rfl h
  | [b], _ => rfl
  | b :: c :: r, _ => by
      show lastPrio prio (prio b) (c :: r) = _
      rw [lastPrio_eq (prio b) (c :: r) (by simp), List.getLast_cons_cons]

theorem leadersFrom_append : ∀ (pp : Nat) (l m : List Word),
    leadersFrom prio pp (l ++ m) = leadersFrom prio pp l ++ leadersFrom prio (lastPrio prio pp l) m
  | _, [], _ => rfl
  | pp, b :: r, m => by
      have ih := leadersFrom_append (prio b) r m
      simp only [List.cons_append, leadersFrom_cons, lastPrio]
      split <;> simp [ih]

theorem leaders_append_of_ne_nil (l m : List Word) (h : l ≠ []) :
    leaders prio (l ++ m) = leaders prio l ++ leadersFrom prio (prio (l.getLast h)) m := by
  cases l with
  | nil => exact absurd rfl h
  | cons a r =>
      simp only [List.cons_append, leaders, leadersFrom_append, List.cons.injEq, true_and]
      rw [← lastPrio_eq (prio := prio) (prio a) (a :: r) h]
      rfl

/-- Walking the leaders finds the first member below a priority: a member of
the same priority as its predecessor is never the first one below. -/
theorem find_leadersFrom (p : Nat) : ∀ (pp : Nat) (r : List Word), ¬ pp < p →
    (leadersFrom prio pp r).find? (fun x => decide (prio x < p)) =
      r.find? (fun x => decide (prio x < p))
  | _, [], _ => rfl
  | pp, b :: r, hpp => by
      rw [leadersFrom_cons]
      split
      · rename_i hb
        have : ¬ prio b < p := hb ▸ hpp
        rw [find_leadersFrom p (prio b) r this]
        simp [this]
      · by_cases hb : prio b < p
        · simp [hb]
        · simp only [List.find?_cons, hb, decide_false]
          exact find_leadersFrom p (prio b) r hb

theorem find_leaders (p : Nat) (q : List Word) :
    (leaders prio q).find? (fun x => decide (prio x < p)) = q.find? (fun x => decide (prio x < p)) := by
  cases q with
  | nil => rfl
  | cons a r =>
      by_cases ha : prio a < p
      · simp [leaders, ha]
      · simp only [leaders, List.find?_cons, ha, decide_false]
        exact find_leadersFrom p (prio a) r ha

/-- Leaders after a member of priority `pp`, in a sorted list bounded by `pp`,
are strictly decreasing and strictly below `pp`. -/
theorem leadersFrom_strict : ∀ (pp : Nat) (r : List Word), (∀ x ∈ r, prio x ≤ pp) → Sorted prio r →
    (∀ x ∈ leadersFrom prio pp r, prio x < pp) ∧
      (leadersFrom prio pp r).Pairwise (fun a b => prio b < prio a)
  | _, [], _, _ => by simp [leadersFrom]
  | pp, b :: r, hle, hs => by
      have hs' : Sorted prio r := (List.pairwise_cons.mp hs).2
      have hr : ∀ x ∈ r, prio x ≤ prio b := (List.pairwise_cons.mp hs).1
      obtain ⟨ih1, ih2⟩ := leadersFrom_strict (prio b) r hr hs'
      have hb : prio b ≤ pp := hle b (by simp)
      rw [leadersFrom_cons]
      split
      · rename_i heq
        exact ⟨fun x hx => heq ▸ ih1 x hx, ih2⟩
      · rename_i hne
        have hlt : prio b < pp := Nat.lt_of_le_of_ne hb hne
        refine ⟨?_, List.pairwise_cons.mpr ⟨fun x hx => ih1 x hx, ih2⟩⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hlt
        · exact Nat.lt_trans (ih1 x hx) hlt

theorem leaders_strict (q : List Word) (hs : Sorted prio q) :
    (leaders prio q).Pairwise (fun a b => prio b < prio a) := by
  cases q with
  | nil => exact List.Pairwise.nil
  | cons a r =>
      have ⟨h1, h2⟩ := leadersFrom_strict (prio a) r (List.pairwise_cons.mp hs).1 (List.pairwise_cons.mp hs).2
      exact List.pairwise_cons.mpr ⟨h1, h2⟩

/-- A strictly decreasing list of priorities below `M` has at most `M` members. -/
theorem length_le_of_strict : ∀ (M : Nat) (L : List Word), L.Pairwise (fun a b => prio b < prio a) →
    (∀ x ∈ L, prio x < M) → L.length ≤ M
  | _, [], _, _ => Nat.zero_le _
  | M, a :: r, hp, hb => by
      have := length_le_of_strict (prio a) r (List.pairwise_cons.mp hp).2 (List.pairwise_cons.mp hp).1
      have := hb a (by simp)
      simp only [List.length_cons]; omega

/-- The leader walk's step count is bounded by the number of priorities. -/
theorem leaders_length_le (M : Nat) (q : List Word) (hs : Sorted prio q) (hb : ∀ x ∈ q, prio x < M) :
    (leaders prio q).length ≤ M :=
  length_le_of_strict M _ (leaders_strict q hs) (fun x hx => hb x ((leaders_sublist q).subset hx))

end SeLe4n.Kernel.WaitRing
