-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.WaitRing.Model

/-! # Bounded wait

A waiter at priority `pt` is served after at most the waiters ahead of it when
it joined plus the arrivals of strictly higher priority since.  Waiters of its
own priority or lower that join later queue behind it (`insert_spec`), so they
never delay it; a removal elsewhere in the queue never moves it back.

`Waits pt t q₀ q pops arrivals` is a history of the queue from `q₀` to `q` in
which `t` waited throughout at priority `pt`: `pops` other waiters were served
from the head and `arrivals` waiters of priority above `pt` joined.  The
number of higher arrivals is the hypothesis a caller discharges, from the
arriving threads' budgets, as the scheduler's response-time bound discharges
its `hBandProgress`. -/

namespace SeLe4n.Kernel.WaitRing

/-- How many waiters are ahead of `t`. -/
noncomputable def pos (t : Word) : List Word → Nat
  | [] => 0
  | a :: r => if a = t then 0 else pos t r + 1

theorem pos_cons_ne {t a : Word} {r : List Word} (h : a ≠ t) : pos t (a :: r) = pos t r + 1 := by
  simp [pos, h]

theorem pos_append_of_mem {t : Word} : ∀ {l : List Word} (m : List Word), t ∈ l → pos t (l ++ m) = pos t l
  | [], _, h => absurd h (List.not_mem_nil)
  | a :: l, m, h => by
      by_cases ha : a = t
      · simp [pos, ha]
      · have : t ∈ l := by
          rcases List.mem_cons.mp h with e | e
          · exact absurd e.symm ha
          · exact e
        simp [pos, ha, pos_append_of_mem m this]

theorem pos_append_of_not_mem {t : Word} : ∀ {l : List Word} (m : List Word), t ∉ l →
    pos t (l ++ m) = l.length + pos t m
  | [], _, _ => by simp
  | a :: l, m, h => by
      have ha : a ≠ t := fun e => h (e ▸ List.mem_cons_self)
      have hl : t ∉ l := fun e => h (List.mem_cons_of_mem _ e)
      rw [List.cons_append, pos_cons_ne ha, pos_append_of_not_mem m hl, List.length_cons]
      omega

/-- A history of the queue in which `t` waits throughout at priority `pt`. -/
inductive Waits (pt : Nat) (t : Word) (q₀ : List Word) : List Word → Nat → Nat → Prop
  | start : Waits pt t q₀ q₀ 0 0
  /-- Another waiter is served from the head. -/
  | pop {a r pops arrivals} : Waits pt t q₀ (a :: r) pops arrivals → a ≠ t →
      Waits pt t q₀ r (pops + 1) arrivals
  /-- Another waiter leaves from anywhere (a cancel, a timeout, a priority change). -/
  | remove {l₁ l₂ : List Word} {x : Word} {pops arrivals : Nat} : Waits pt t q₀ (l₁ ++ x :: l₂) pops arrivals → x ≠ t →
      Waits pt t q₀ (l₁ ++ l₂) pops arrivals
  /-- A waiter of priority `px` joins, behind every waiter of priority `px` or
  above (`insert_spec`): if it lands ahead of `t`, `t`'s priority is lower. -/
  | insert {l₁ l₂ : List Word} {x : Word} {px pops arrivals : Nat} : Waits pt t q₀ (l₁ ++ l₂) pops arrivals → x ≠ t →
      (t ∈ l₂ → pt < px) →
      Waits pt t q₀ (l₁ ++ x :: l₂) pops (if pt < px then arrivals + 1 else arrivals)

theorem waits_measure {pt : Nat} {t : Word} {q₀ q : List Word} {pops arrivals : Nat}
    (h : Waits pt t q₀ q pops arrivals) (ht : t ∈ q₀) :
    t ∈ q ∧ pos t q + pops ≤ pos t q₀ + arrivals := by
  induction h with
  | start => exact ⟨ht, by omega⟩
  | pop _ ha ih =>
      obtain ⟨hm, hle⟩ := ih
      rw [pos_cons_ne ha] at hle
      refine ⟨?_, by omega⟩
      rcases List.mem_cons.mp hm with e | e
      · exact absurd e.symm ha
      · exact e
  | @remove l₁ l₂ x _ _ _ hx ih =>
      obtain ⟨hm, hle⟩ := ih
      have hm' : t ∈ l₁ ++ l₂ := by
        rcases List.mem_append.mp hm with e | e
        · exact List.mem_append_left _ e
        · rcases List.mem_cons.mp e with e | e
          · exact absurd e.symm hx
          · exact List.mem_append_right _ e
      refine ⟨hm', ?_⟩
      by_cases h1 : t ∈ l₁
      · rw [pos_append_of_mem _ h1] at hle ⊢; omega
      · rw [pos_append_of_not_mem _ h1] at hle ⊢
        rw [pos_cons_ne hx] at hle; omega
  | @insert l₁ l₂ x px _ _ _ hx hlow ih =>
      obtain ⟨hm, hle⟩ := ih
      refine ⟨by
        rcases List.mem_append.mp hm with e | e
        · exact List.mem_append_left _ e
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ e), ?_⟩
      by_cases h1 : t ∈ l₁
      · rw [pos_append_of_mem _ h1] at hle ⊢
        split <;> omega
      · have h2 : t ∈ l₂ := by
          rcases List.mem_append.mp hm with e | e
          · exact absurd e h1
          · exact e
        rw [pos_append_of_not_mem _ h1] at hle ⊢
        rw [pos_cons_ne hx]
        rw [ite_eq_left (hlow h2)]
        omega

/-- **Bounded wait.**  While `t` waits, at most the waiters ahead of it when the
history began plus the higher-priority arrivals since are served before it. -/
theorem waits_served_within {pt : Nat} {t : Word} {q₀ q : List Word} {pops arrivals : Nat}
    (h : Waits pt t q₀ q pops arrivals) (ht : t ∈ q₀) : pops ≤ pos t q₀ + arrivals := by
  have := (waits_measure h ht).2
  omega

/-- The queue model's insert is a history step: its split is `insert_spec`'s. -/
theorem waits_insert_of_spec {pt : Nat} {t x : Word} {prio : Word → Nat} {q₀ l₁ l₂ : List Word}
    {pops arrivals : Nat} (h : Waits pt t q₀ (l₁ ++ l₂) pops arrivals) (hx : x ≠ t)
    (hpt : prio t = pt) (h2 : ∀ y ∈ l₂, prio y < prio x) :
    Waits pt t q₀ (l₁ ++ x :: l₂) pops (if pt < prio x then arrivals + 1 else arrivals) :=
  Waits.insert h hx (fun hm => hpt ▸ h2 t hm)

end SeLe4n.Kernel.WaitRing
