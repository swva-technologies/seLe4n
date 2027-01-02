-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Scheduler.EdfModel.Spec

/-! # The EDF guarantee on the one-core model

The proof, in four parts:

1. **The refills' shape** (`Srv.Inv`) is kept by every operation.
2. **The token potential** `Srv.pot y`: how many of a context's budget ticks
   could still run at a position below `y`.  No operation raises it, and a
   charge at position `φ` lowers it by one for every `y` in `(φ, φ + period]`,
   so in any window of one period a context is charged at most its budget at
   positions inside it (`window_count`).
3. **The demand lemma** (`demand_le_dbf`): from a time `t₁` after which every
   window with a deadline by `D` opens, a context's ticks with deadline by `D`
   before `D`, with what it still holds for `D`, are at most `dbf`.
4. **The busy interval** (`guarantee`): a context that holds `a` ticks with
   deadline `D` and stays ready until `D` receives them, when the domain's
   contexts are admitted to its share of the slots. -/

namespace SeLe4n.Kernel.EdfModel

-- ============================================================================
-- Part 1: the refills' shape
-- ============================================================================

/-- The sum of a list appended. -/
theorem sumAmounts_append (l₁ l₂ : List Refill) :
    sumAmounts (l₁ ++ l₂) = sumAmounts l₁ + sumAmounts l₂ := by
  induction l₁ with
  | nil => simp [sumAmounts]
  | cons r rs ih => simp [sumAmounts, ih]; omega

/-- A refill's amount is at most the sum. -/
theorem amount_le_sumAmounts {r : Refill} : ∀ {l : List Refill}, r ∈ l → r.amount ≤ sumAmounts l
  | _ :: _, List.Mem.head _ => by simp [sumAmounts]
  | _ :: _, List.Mem.tail _ h => by
    have := amount_le_sumAmounts h; simp only [sumAmounts]; omega

/-- `schedule_used` adds the used amount. -/
theorem sumAmounts_scheduleUsed (full : Bool) (u : Refill) :
    ∀ l : List Refill, sumAmounts (scheduleUsed full u l) = sumAmounts l + u.amount
  | [] => by simp [scheduleUsed, sumAmounts]
  | [l] => by
    unfold scheduleUsed
    split
    · simp [sumAmounts]
    · split <;> simp [sumAmounts] <;> omega
  | x :: y :: rest => by
    simp only [scheduleUsed, sumAmounts]
    have := sumAmounts_scheduleUsed full u (y :: rest)
    simp only [sumAmounts] at this
    omega

/-- `schedule_used` keeps every amount positive when the used one is. -/
theorem scheduleUsed_positive (full : Bool) (u : Refill) (hu : 0 < u.amount) :
    ∀ l : List Refill, (∀ r ∈ l, 0 < r.amount) → ∀ r ∈ scheduleUsed full u l, 0 < r.amount
  | [], _ => by simp [scheduleUsed]; omega
  | [l], h => by
    have hl := h l (by simp)
    unfold scheduleUsed
    split
    · simp; omega
    · split
      · simp; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl) <;> assumption
  | x :: y :: rest, h => by
    simp only [scheduleUsed, List.mem_cons]
    rintro r (rfl | hr)
    · exact h _ (by simp)
    · exact scheduleUsed_positive full u hu (y :: rest)
        (fun r hr => h r (List.mem_cons_of_mem _ hr)) r (by simpa using hr)

/-- Every time `schedule_used` leaves is a time of the refills it was given, or
later than one, or the used refill's: a property of times closed upward holds
of them all when it holds of those. -/
theorem scheduleUsed_time (full : Bool) (u : Refill) (p : Nat → Prop)
    (hp : ∀ a b, a ≤ b → p a → p b) :
    ∀ l : List Refill, (∀ r ∈ l, p r.time) → p u.time →
      ∀ r ∈ scheduleUsed full u l, p r.time
  | [], _, hu => by simp [scheduleUsed]; exact hu
  | [l], h, hu => by
    have hl := h l (by simp)
    unfold scheduleUsed
    split
    · simp only [List.mem_singleton]; rintro r rfl; exact hl
    · rename_i hlt
      split
      · simp only [List.mem_singleton]; rintro r rfl
        exact hp _ _ (by dsimp only; omega) hl
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl)
        · exact hl
        · exact hu
  | x :: y :: rest, h, hu => by
    simp only [scheduleUsed, List.mem_cons]
    rintro r (rfl | hr)
    · exact h _ (by simp)
    · exact scheduleUsed_time full u p hp (y :: rest)
        (fun r hr => h r (List.mem_cons_of_mem _ hr)) hu r (by simpa using hr)

/-- The same, for a nonempty list, needs nothing of the used refill: it is
merged into the last or added after its end. -/
theorem scheduleUsed_time_of_ne (full : Bool) (u : Refill) (p : Nat → Prop)
    (hp : ∀ a b, a ≤ b → p a → p b) :
    ∀ l : List Refill, l ≠ [] → (∀ r ∈ l, p r.time) →
      ∀ r ∈ scheduleUsed full u l, p (r.time) ∨ l.getLast? = none
  | [], h, _ => absurd rfl h
  | [l], _, h => by
    have hl := h l (by simp)
    unfold scheduleUsed
    split
    · simp only [List.mem_singleton]; rintro r rfl; exact Or.inl hl
    · rename_i hlt
      split
      · simp only [List.mem_singleton]; rintro r rfl
        exact Or.inl (hp _ _ (by dsimp only; omega) hl)
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl)
        · exact Or.inl hl
        · exact Or.inl (hp _ _ (by omega) hl)
  | x :: y :: rest, _, h => by
    simp only [scheduleUsed, List.mem_cons]
    rintro r (rfl | hr)
    · exact Or.inl (h _ (by simp))
    · rcases scheduleUsed_time_of_ne full u p hp (y :: rest) (by simp)
        (fun r hr => h r (List.mem_cons_of_mem _ hr)) r (by simpa using hr) with h' | h'
      · exact Or.inl h'
      · simp at h'

/-- `schedule_used` keeps the refills in order and apart. -/
theorem scheduleUsed_ordered (full : Bool) (u : Refill) :
    ∀ l : List Refill, l.Pairwise (fun r r' => r.time + r.amount ≤ r'.time) →
      (scheduleUsed full u l).Pairwise (fun r r' => r.time + r.amount ≤ r'.time)
  | [], _ => by simp [scheduleUsed]
  | [l], _ => by
    unfold scheduleUsed
    split
    · simp
    · split
      · simp
      · refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
        simp only [List.mem_singleton]
        rintro _ rfl
        omega
  | x :: y :: rest, h => by
    simp only [scheduleUsed]
    rw [List.pairwise_cons] at h ⊢
    refine ⟨?_, scheduleUsed_ordered full u (y :: rest) h.2⟩
    intro r hr
    rcases scheduleUsed_time_of_ne full u (fun t => x.time + x.amount ≤ t)
      (fun a b hab h => Nat.le_trans h hab) (y :: rest) (by simp) h.1 r hr with h' | h'
    · exact h'
    · simp at h'

-- ============================================================================
-- The merge of `refill_unblock_check`
-- ============================================================================

/-- The merge keeps the total. -/
theorem mergeHead_total (start : Nat) :
    ∀ h l, (mergeHead start h l).1 + sumAmounts (mergeHead start h l).2 = h + sumAmounts l
  | h, [] => by simp [mergeHead, sumAmounts]
  | h, r :: rest => by
    unfold mergeHead
    split
    · have := mergeHead_total start (h + r.amount) rest
      simp only [sumAmounts]; omega
    · rfl

/-- The merge leaves a suffix of the refills. -/
theorem mergeHead_suffix (start : Nat) :
    ∀ h l, ∃ pre, l = pre ++ (mergeHead start h l).2
  | h, [] => ⟨[], by simp [mergeHead]⟩
  | h, r :: rest => by
    unfold mergeHead
    split
    · obtain ⟨pre, hpre⟩ := mergeHead_suffix start (h + r.amount) rest
      exact ⟨r :: pre, by simp [← hpre]⟩
    · exact ⟨[], by simp⟩

/-- The merge only grows the head. -/
theorem mergeHead_grows (start : Nat) : ∀ h l, h ≤ (mergeHead start h l).1
  | h, [] => by simp [mergeHead]
  | h, r :: rest => by
    unfold mergeHead
    split
    · have := mergeHead_grows start (h + r.amount) rest; omega
    · exact Nat.le_refl _

/-- After the merge the first refill left starts after the head ends. -/
theorem mergeHead_after (start : Nat) :
    ∀ h l, ∀ r ∈ (mergeHead start h l).2.head?, start + (mergeHead start h l).1 < r.time
  | h, [] => by simp [mergeHead]
  | h, r :: rest => by
    unfold mergeHead
    split
    · exact mergeHead_after start (h + r.amount) rest
    · rename_i hn
      simp only [Option.mem_def, List.head?_cons, Option.some.injEq]
      rintro _ rfl; omega

/-- A suffix of an ordered list is ordered. -/
theorem pairwise_of_append_right {α : Type} {R : α → α → Prop} {pre l : List α}
    (h : (pre ++ l).Pairwise R) : l.Pairwise R :=
  (List.pairwise_append.mp h).2.1

/-- Every refill after the merge starts after the merged head ends. -/
theorem mergeHead_after_all (start h : Nat) (l : List Refill)
    (hord : l.Pairwise (fun r r' => r.time + r.amount ≤ r'.time)) :
    ∀ r ∈ (mergeHead start h l).2, start + (mergeHead start h l).1 < r.time := by
  obtain ⟨pre, hpre⟩ := mergeHead_suffix start h l
  have hord' := hpre ▸ hord
  have hsuf := pairwise_of_append_right hord'
  have hfirst := mergeHead_after start h l
  generalize hm : mergeHead start h l = m at hsuf hfirst
  obtain ⟨h', l'⟩ := m
  simp only at hsuf hfirst ⊢
  intro r hr
  cases l' with
  | nil => simp at hr
  | cons r₀ rest =>
    have h0 := hfirst r₀ (by simp)
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact h0
    · have := List.rel_of_pairwise_cons hsuf hr'
      omega

-- ============================================================================
-- The operations keep the refills' shape
-- ============================================================================

/-- The charge keeps the shape, one tick later. -/
theorem Srv.Inv.charge {c : Config} {now : Nat} {s : Srv} (hc : c.valid) (h : s.Inv c now) :
    (s.charge c).Inv c (now + 1) := by
  obtain ⟨hcons, hpos, haft, hord, hst, hwin⟩ := h
  unfold Srv.charge
  by_cases h0 : s.head = 0
  · simp only [h0, ↓reduceIte]
    exact ⟨by omega, hpos, by omega, hord, fun h => by omega, fun h => by omega⟩
  simp only [h0, ↓reduceIte]
  have hQ : s.head ≤ c.budget := by omega
  have hP := hc.2
  split
  · rename_i h1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only
      rw [sumAmounts_scheduleUsed]; dsimp only; omega
    · exact scheduleUsed_positive _ _ (by dsimp only; omega) _ hpos
    · simp only
      exact scheduleUsed_time _ _ (fun t => s.start + 0 ≤ t) (fun a b hab h => by omega) _
        (fun r hr => by have := haft r hr; omega) (by dsimp only; omega)
    · exact scheduleUsed_ordered _ _ _ hord
    · simp
    · simp
  · rename_i h1
    have hs := hst (by omega)
    obtain ⟨α, hd, hα, hαs⟩ := hwin (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only
      rw [sumAmounts_scheduleUsed]; dsimp only; omega
    · exact scheduleUsed_positive _ _ (by dsimp only; omega) _ hpos
    · simp only
      exact scheduleUsed_time _ _ (fun t => s.start + 1 + (s.head - 1) ≤ t)
        (fun a b hab h => by omega) _
        (fun r hr => by have := haft r hr; omega) (by dsimp only; omega)
    · exact scheduleUsed_ordered _ _ _ hord
    · intro _; simp only; omega
    · intro _
      exact ⟨α, hd, by simp only; omega, by simp only; omega⟩

/-- The shape at one time holds at any later time. -/
theorem Srv.Inv.mono {c : Config} {now now' : Nat} {s : Srv} (h : s.Inv c now)
    (hle : now ≤ now') : s.Inv c now' :=
  ⟨h.conserved, h.positive, h.afterHead, h.ordered, fun hp => by have := h.started hp; omega,
    h.window⟩

/-- The release keeps the shape. -/
theorem Srv.Inv.release {c : Config} {now : Nat} {s : Srv} (h : s.Inv c now) :
    (s.release c now).Inv c now := by
  obtain ⟨hcons, hpos, haft, hord, hst, hwin⟩ := h
  unfold Srv.release
  split
  · rename_i h0
    split
    · rename_i r rest hpend
      split
      · rename_i hle
        rw [hpend] at hcons hpos haft hord
        have hr := hpos r (by simp)
        have hrest := List.pairwise_cons.mp hord
        refine ⟨?_, ?_, ?_, hrest.2, ?_, ?_⟩
        · simp only [sumAmounts] at hcons ⊢; omega
        · exact fun r' hr' => hpos r' (List.mem_cons_of_mem _ hr')
        · exact fun r' hr' => hrest.1 r' hr'
        · intro _; exact hle
        · intro _
          refine ⟨r.time, rfl, Nat.le_refl _, ?_⟩
          simp only [sumAmounts] at hcons; dsimp only; omega
      · exact ⟨hcons, hpos, haft, hord, hst, hwin⟩
    · exact ⟨hcons, hpos, haft, hord, hst, hwin⟩
  · exact ⟨hcons, hpos, haft, hord, hst, hwin⟩

/-- The wake at `now` of a head that moves keeps the shape, the head's window
opening at `now`. -/
theorem Srv.Inv.wakeMove {c : Config} {now : Nat} {s : Srv} (h : s.Inv c now)
    (hm : s.moves now) :
    ({ s.unblock now with ready := true, deadline := now + c.period } : Srv).Inv c now := by
  obtain ⟨hcons, hpos, haft, hord, hst, hwin⟩ := h
  unfold Srv.unblock
  simp only [hm, ↓reduceIte]
  obtain ⟨pre, hpre⟩ := mergeHead_suffix now s.head s.pend
  have htot := mergeHead_total now s.head s.pend
  have hgrow := mergeHead_grows now s.head s.pend
  have hafter := mergeHead_after_all now s.head s.pend hord
  have hord' : (mergeHead now s.head s.pend).2.Pairwise
      (fun r r' => r.time + r.amount ≤ r'.time) := pairwise_of_append_right (hpre ▸ hord)
  have hsum : sumAmounts s.pend = sumAmounts pre + sumAmounts (mergeHead now s.head s.pend).2 := by
    conv => lhs; rw [hpre]
    exact sumAmounts_append _ _
  refine ⟨?_, ?_, ?_, hord', ?_, ?_⟩
  · simp only; omega
  · intro r hr; exact hpos r (by rw [hpre]; exact List.mem_append_right _ hr)
  · intro r hr; have := hafter r hr; simp only; omega
  · intro _; simp
  · intro _
    refine ⟨now, rfl, Nat.le_refl _, ?_⟩
    simp only; omega

/-- The ready choices keep the shape. -/
theorem Srv.Inv.setReady {c : Config} {now : Nat} {s : Srv} (want : Bool) (h : s.Inv c now) :
    (s.setReady c now want).Inv c now := by
  unfold Srv.setReady
  split
  · unfold Srv.wake
    split
    · exact h
    · split
      · rename_i _ hm
        exact h.wakeMove hm
      · exact ⟨h.conserved, h.positive, h.afterHead, h.ordered, h.started, h.window⟩
  · exact ⟨h.conserved, h.positive, h.afterHead, h.ordered, h.started, h.window⟩

/-- The tick keeps the shape, one time later. -/
theorem Srv.Inv.afterTick {c : Config} {now : Nat} {s : Srv} (hc : c.valid) (ran : Bool)
    (h : s.Inv c now) : (s.afterTick c now ran).Inv c (now + 1) := by
  unfold Srv.afterTick
  apply Srv.Inv.release
  split
  · exact h.charge hc
  · exact h.mono (Nat.le_succ _)

/-- Every state of a run keeps the shape, when the first does. -/
theorem Run.inv {n : Nat} {cfg : Fin n → Config} {slot : Nat → Nat} (R : Run n cfg slot)
    (hc : ∀ j, (cfg j).valid) (h0 : ∀ j, (R.state 0 j).Inv (cfg j) 0) :
    ∀ t j, (R.state t j).Inv (cfg j) t := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro j
    rw [R.step]
    exact ((ih j).setReady _).afterTick (hc j) _

/-- The contexts after the ready choices keep the shape. -/
theorem Run.inv_woken {n : Nat} {cfg : Fin n → Config} {slot : Nat → Nat} (R : Run n cfg slot)
    (hc : ∀ j, (cfg j).valid) (h0 : ∀ j, (R.state 0 j).Inv (cfg j) 0) (t : Nat) (j : Fin n) :
    (R.woken t j).Inv (cfg j) t :=
  (R.inv hc h0 t j).setReady _

-- ============================================================================
-- Part 2: the token potential
-- ============================================================================

/-- How many of the pending refills' ticks lie below `y`, each refill's ticks
taken at `time`, `time + 1`, …. -/
def potL (y : Nat) : List Refill → Nat
  | [] => 0
  | r :: rs => min r.amount (y - r.time) + potL y rs

/-- How many of a context's ticks lie below `y`: the head's from `start`, then
the pending refills'. -/
def Srv.pot (y : Nat) (s : Srv) : Nat := min s.head (y - s.start) + potL y s.pend

/-- The pending refills' ticks below `y` are at most their sum. -/
theorem potL_le (y : Nat) : ∀ l : List Refill, potL y l ≤ sumAmounts l
  | [] => by simp [potL, sumAmounts]
  | r :: rs => by
    have := potL_le y rs; simp only [potL, sumAmounts]; omega

/-- A context's ticks below any `y` are at most its budget. -/
theorem Srv.pot_le_budget {c : Config} {now : Nat} {s : Srv} (h : s.Inv c now) (y : Nat) :
    s.pot y ≤ c.budget := by
  have := potL_le y s.pend; have := h.conserved; unfold Srv.pot; omega

/-- `schedule_used` adds at most the used refill's ticks below `y`. -/
theorem potL_scheduleUsed (full : Bool) (u : Refill) (y : Nat) :
    ∀ l : List Refill, potL y (scheduleUsed full u l) ≤ potL y l + min u.amount (y - u.time)
  | [] => by simp [scheduleUsed, potL]
  | [l] => by
    unfold scheduleUsed
    split
    · simp only [potL]; omega
    · split
      · simp only [potL]; omega
      · simp only [potL]; omega
  | x :: y' :: rest => by
    simp only [scheduleUsed, potL]
    have := potL_scheduleUsed full u y (y' :: rest)
    simp only [potL] at this
    omega

/-- The merge adds no tick below `y`. -/
theorem pot_mergeHead (start y : Nat) :
    ∀ h l, min (mergeHead start h l).1 (y - start) + potL y (mergeHead start h l).2 ≤
      min h (y - start) + potL y l
  | h, [] => by simp [mergeHead]
  | h, r :: rest => by
    unfold mergeHead
    split
    · rename_i hle
      have := pot_mergeHead start y (h + r.amount) rest
      simp only [potL]; omega
    · exact Nat.le_refl _

/-- A charge at the head's start `φ` takes one tick below every `y` in
`(φ, φ + period]` and adds none below any other. -/
theorem Srv.pot_charge {c : Config} {now : Nat} {s : Srv} (h : s.Inv c now) (hc : c.valid)
    (hh : 0 < s.head) (y : Nat) :
    (s.charge c).pot y + (if s.start < y ∧ y ≤ s.start + c.period then 1 else 0) ≤ s.pot y := by
  have hQ : s.head ≤ c.budget := by have := h.conserved; omega
  have hP := hc.2
  unfold Srv.charge Srv.pot
  have h0 : ¬ s.head = 0 := by omega
  simp only [h0, ↓reduceIte]
  split
  · have := potL_scheduleUsed (decide (c.limit ≤ s.pend.length)) ⟨1, s.start + c.period⟩ y s.pend
    dsimp only at this ⊢
    split <;> omega
  · have := potL_scheduleUsed (decide (c.limit ≤ 1 + s.pend.length))
      ⟨1, s.start + c.period⟩ y s.pend
    dsimp only at this ⊢
    split <;> omega

/-- The release adds no tick below `y`. -/
theorem Srv.pot_release (c : Config) (now y : Nat) (s : Srv) : (s.release c now).pot y ≤ s.pot y := by
  unfold Srv.release
  split
  · rename_i h0
    split
    · rename_i r rest hpend
      split
      · unfold Srv.pot; rw [hpend]; simp only [potL, h0]; omega
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- The ready choices add no tick below `y`. -/
theorem Srv.pot_setReady (c : Config) (now y : Nat) (want : Bool) (s : Srv) :
    (s.setReady c now want).pot y ≤ s.pot y := by
  unfold Srv.setReady
  split
  · unfold Srv.wake
    split
    · exact Nat.le_refl _
    · split
      · rename_i _ hm
        unfold Srv.unblock
        simp only [hm, ↓reduceIte]
        unfold Srv.pot
        have := pot_mergeHead now y s.head s.pend
        have := hm.2
        dsimp only
        omega
      · exact Nat.le_refl _
  · exact Nat.le_refl _

-- ============================================================================
-- Part 3: the demand lemma
-- ============================================================================

/-- Every position a context can still be charged at is at least `M`: the
head's start, when it holds budget, and every pending refill's time. -/
def Srv.AtLeast (M : Nat) (s : Srv) : Prop :=
  (0 < s.head → M ≤ s.start) ∧ ∀ r ∈ s.pend, M ≤ r.time

/-- The ready choices keep the floor. -/
theorem Srv.AtLeast.setReady {c : Config} {now M : Nat} {s : Srv} (want : Bool)
    (_hi : s.Inv c now) (h : s.AtLeast M) : (s.setReady c now want).AtLeast M := by
  unfold Srv.setReady
  split
  · unfold Srv.wake
    split
    · exact h
    · split
      · rename_i _ hm
        unfold Srv.unblock
        simp only [hm, ↓reduceIte]
        obtain ⟨pre, hpre⟩ := mergeHead_suffix now s.head s.pend
        refine ⟨fun _ => ?_, fun r hr => h.2 r (by rw [hpre]; exact List.mem_append_right _ hr)⟩
        have := h.1 hm.1; have := hm.2; simp only; omega
      · exact h
  · exact h

/-- The charge keeps the floor. -/
theorem Srv.AtLeast.charge {c : Config} {now M : Nat} {s : Srv} (hc : c.valid)
    (_hi : s.Inv c now) (h : s.AtLeast M) : (s.charge c).AtLeast M := by
  unfold Srv.charge
  by_cases h0 : s.head = 0
  · simp only [h0, ↓reduceIte]; exact h
  have hM := h.1 (by omega)
  have hP := hc.2; have hQ := hc.1
  simp only [h0, ↓reduceIte]
  split
  · refine ⟨fun h' => by simp at h', ?_⟩
    exact scheduleUsed_time _ _ (fun t => M ≤ t) (fun a b hab h => by omega) _ h.2
      (by dsimp only; omega)
  · refine ⟨fun _ => by simp only; omega, ?_⟩
    exact scheduleUsed_time _ _ (fun t => M ≤ t) (fun a b hab h => by omega) _ h.2
      (by dsimp only; omega)

/-- The release keeps the floor. -/
theorem Srv.AtLeast.release {c : Config} {now M : Nat} {s : Srv} (h : s.AtLeast M) :
    (s.release c now).AtLeast M := by
  unfold Srv.release
  split
  · split
    · rename_i r rest hpend
      split
      · have h2 := h.2
        rw [hpend] at h2
        exact ⟨fun _ => h2 r (by simp), fun r' hr' => h2 r' (List.mem_cons_of_mem _ hr')⟩
      · exact h
    · exact h
  · exact h

/-- The tick keeps the floor. -/
theorem Srv.AtLeast.afterTick {c : Config} {now M : Nat} {s : Srv} (hc : c.valid) (ran : Bool)
    (hi : s.Inv c now) (h : s.AtLeast M) : (s.afterTick c now ran).AtLeast M := by
  unfold Srv.afterTick
  apply Srv.AtLeast.release
  split
  · exact h.charge hc hi
  · exact h

/-- After a charge at the head's start `φ`, every later position is past `φ`. -/
theorem Srv.atLeast_charge {c : Config} {now : Nat} {s : Srv} (hc : c.valid) (hi : s.Inv c now)
    (hh : 0 < s.head) : (s.charge c).AtLeast (s.start + 1) := by
  have hP := hc.2; have hQ := hc.1
  unfold Srv.charge
  have h0 : ¬ s.head = 0 := by omega
  simp only [h0, ↓reduceIte]
  split
  · refine ⟨fun h' => by simp at h', ?_⟩
    exact scheduleUsed_time _ _ (fun t => s.start + 1 ≤ t) (fun a b hab h => by omega) _
      (fun r hr => by have := hi.afterHead r hr; omega) (by dsimp only; omega)
  · refine ⟨fun _ => by simp only; omega, ?_⟩
    exact scheduleUsed_time _ _ (fun t => s.start + 1 ≤ t) (fun a b hab h => by omega) _
      (fun r hr => by have := hi.afterHead r hr; omega) (by dsimp only; omega)

/-- From `t₁` on, every window with a deadline by `D` opens at or after `t₁`:
a ready head with a deadline by `D` opened at or after `t₁`, and every pending
refill is released at or after `t₁`, or opens a window closing after `D`, or
waits behind a head that a wake will move. -/
structure Srv.Opens (c : Config) (D t₁ : Nat) (s : Srv) : Prop where
  /-- A ready head with a deadline by `D` opened at or after `t₁`. -/
  head : s.ready = true → 0 < s.head → s.deadline ≤ D → t₁ + c.period ≤ s.deadline
  /-- Every pending refill is released at or after `t₁`, or closes after `D`,
  or waits behind a blocked head. -/
  pend : ∀ r ∈ s.pend, t₁ ≤ r.time ∨ D < r.time + c.period ∨ (s.ready = false ∧ 0 < s.head)

/-- The ready choices at a time from `t₁` on keep the openings. -/
theorem Srv.Opens.setReady {c : Config} {D t₁ now : Nat} {s : Srv} (want : Bool)
    (hi : s.Inv c now) (hnow : t₁ ≤ now) (h : s.Opens c D t₁) :
    (s.setReady c now want).Opens c D t₁ := by
  unfold Srv.setReady
  split
  · unfold Srv.wake
    split
    · exact h
    · rename_i hr
      split
      · rename_i hm
        refine ⟨fun _ _ _ => by simp only; omega, ?_⟩
        intro r hr'
        have := mergeHead_after_all now s.head s.pend hi.ordered r
          (by unfold Srv.unblock at hr'; simpa [hm] using hr')
        exact Or.inl (by omega)
      · rename_i hm
        have h0 : s.head = 0 := by
          cases Nat.eq_zero_or_pos s.head with
          | inl h => exact h
          | inr hp => exact absurd ⟨hp, hi.started hp⟩ hm
        refine ⟨fun _ hh => by simp only at hh; omega, fun r hr' => ?_⟩
        rcases h.pend r hr' with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · omega
  · refine ⟨fun h' => by simp [Srv.block] at h', fun r hr => ?_⟩
    rcases h.pend r hr with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨rfl, h1.2⟩)

/-- The charge of a ready context keeps the openings. -/
theorem Srv.Opens.charge {c : Config} {D t₁ now : Nat} {s : Srv} (hc : c.valid)
    (hi : s.Inv c now) (hr : s.ready = true) (h : s.Opens c D t₁) : (s.charge c).Opens c D t₁ := by
  have hP := hc.2; have hQ := hc.1
  have hpend : ∀ r ∈ s.pend, t₁ ≤ r.time ∨ D < r.time + c.period := by
    intro r hr'
    rcases h.pend r hr' with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · rw [hr] at h1; exact absurd h1.1 (by simp)
  unfold Srv.charge
  by_cases h0 : s.head = 0
  · simp only [h0, ↓reduceIte]; exact h
  simp only [h0, ↓reduceIte]
  obtain ⟨α, hd, hα, hαs⟩ := hi.window (by omega)
  have hnew : t₁ ≤ s.start + c.period ∨ D < s.start + c.period + c.period := by
    by_cases hD : s.deadline ≤ D
    · have := h.head hr (by omega) hD; omega
    · omega
  split
  · refine ⟨fun _ h' => by simp at h', fun r hr' => Or.elim ?_ Or.inl (fun h => Or.inr (Or.inl h))⟩
    exact scheduleUsed_time _ _ (fun t => t₁ ≤ t ∨ D < t + c.period)
      (fun a b hab h => by omega) _ hpend hnew r hr'
  · refine ⟨fun _ _ hD => h.head hr (by omega) hD, fun r hr' => Or.elim ?_ Or.inl
      (fun h => Or.inr (Or.inl h))⟩
    exact scheduleUsed_time _ _ (fun t => t₁ ≤ t ∨ D < t + c.period)
      (fun a b hab h => by omega) _ hpend hnew r hr'

/-- The release keeps the openings. -/
theorem Srv.Opens.release {c : Config} {D t₁ now : Nat} {s : Srv} (h : s.Opens c D t₁) :
    (s.release c now).Opens c D t₁ := by
  unfold Srv.release
  split
  · rename_i h0
    split
    · rename_i r rest hpend
      split
      · have hp := h.pend
        rw [hpend] at hp
        refine ⟨fun _ _ hD => ?_, fun r' hr' => ?_⟩
        · rcases hp r (by simp) with h1 | h1 | h1
          · simp only; omega
          · simp only at hD; omega
          · omega
        · rcases hp r' (List.mem_cons_of_mem _ hr') with h1 | h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
          · omega
      · exact h
    · exact h
  · exact h

/-- The tick keeps the openings. -/
theorem Srv.Opens.afterTick {c : Config} {D t₁ now : Nat} {s : Srv} (hc : c.valid) (ran : Bool)
    (hi : s.Inv c now) (hran : ran = true → s.ready = true) (h : s.Opens c D t₁) :
    (s.afterTick c now ran).Opens c D t₁ := by
  unfold Srv.afterTick
  apply Srv.Opens.release
  split
  · rename_i hr; exact h.charge hc hi (hran hr)
  · exact h

/-- A run's pick is eligible. -/
theorem Run.pick_eligible {n : Nat} {cfg : Fin n → Config} {slot : Nat → Nat} (R : Run n cfg slot)
    {t : Nat} {i : Fin n} (h : R.pick t = some i) : (R.woken t i).eligible (cfg i) (slot t) := by
  have := R.pick_edf t
  rw [h] at this
  exact this.1

/-- The openings, once they hold at `t₁`, hold at every later time of the run. -/
theorem Run.opens {n : Nat} {cfg : Fin n → Config} {slot : Nat → Nat} (R : Run n cfg slot)
    (hc : ∀ j, (cfg j).valid) (h0 : ∀ j, (R.state 0 j).Inv (cfg j) 0) (j : Fin n) (D t₁ : Nat)
    (h : (R.state t₁ j).Opens (cfg j) D t₁) :
    ∀ k, (R.state (t₁ + k) j).Opens (cfg j) D t₁ := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [show t₁ + (k + 1) = (t₁ + k) + 1 by omega, R.step]
    have hi := R.inv hc h0 (t₁ + k) j
    refine ((ih.setReady _ hi (by omega))).afterTick (hc j) _ (hi.setReady _) ?_
    intro hp
    exact (R.pick_eligible (of_decide_eq_true hp)).1

-- ============================================================================
-- Part 4: counting and arithmetic
-- ============================================================================

/-- How many of `l` lie in `[a, b)`. -/
def countIn (l : List Nat) (a b : Nat) : Nat :=
  (l.filter (fun x => decide (a ≤ x ∧ x < b))).length

/-- A strictly increasing list inside `[lo, hi)` has at most `hi - lo` entries. -/
theorem length_le_of_sorted_in : ∀ (l : List Nat) (lo hi : Nat), l.Pairwise (· < ·) →
    (∀ x ∈ l, lo ≤ x ∧ x < hi) → l.length ≤ hi - lo
  | [], _, _, _, _ => Nat.zero_le _
  | x :: xs, lo, hi, hp, hin => by
    have hx := hin x (by simp)
    have hp' := List.pairwise_cons.mp hp
    have ih := length_le_of_sorted_in xs (x + 1) hi hp'.2
      (fun y hy => ⟨hp'.1 y hy, (hin y (List.mem_cons_of_mem _ hy)).2⟩)
    simp only [List.length_cons]; omega

/-- A filter and its complement split a list. -/
theorem length_filter_add_not {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: xs => by
    have := length_filter_add_not p xs
    cases h : p x <;> simp [h] <;> omega

/-- Division and remainder of `P * k + x` for `x < P`. -/
theorem div_mod_of_lt {P x : Nat} (k : Nat) (hx : x < P) :
    (P * k + x) / P = k ∧ (P * k + x) % P = x := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < P), Nat.div_eq_of_lt hx]
    simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

/-- A strictly increasing list inside `[lo, lo + ℓ)` with at most `Q` entries in
every window of length `P` has at most `Q * (ℓ / P) + min Q (ℓ % P)` entries. -/
theorem length_le_windows (Q P : Nat) (hP : 0 < P) (ℓ lo : Nat) (l : List Nat)
    (hs : l.Pairwise (· < ·)) (hin : ∀ x ∈ l, lo ≤ x ∧ x < lo + ℓ)
    (hw : ∀ a, countIn l a (a + P) ≤ Q) : l.length ≤ Q * (ℓ / P) + min Q (ℓ % P) := by
  by_cases hℓ : ℓ < P
  · rw [Nat.div_eq_of_lt hℓ, Nat.mod_eq_of_lt hℓ]
    have h1 := length_le_of_sorted_in l lo (lo + ℓ) hs hin
    have h2 := hw lo
    have : countIn l lo (lo + P) = l.length := by
      unfold countIn
      rw [List.filter_eq_self.mpr]
      intro x hx; have := hin x hx; simp only [decide_eq_true_eq]; omega
    omega
  · have hsplit := length_filter_add_not (fun x => decide (x < lo + P)) l
    have h1 : (l.filter (fun x => decide (x < lo + P))).length ≤ Q := by
      have h := hw lo
      have : countIn l lo (lo + P) = (l.filter (fun x => decide (x < lo + P))).length := by
        unfold countIn
        congr 1
        apply List.filter_congr
        intro x hx; have := hin x hx; simp only [decide_eq_decide]; omega
      omega
    have ih := length_le_windows Q P hP (ℓ - P) (lo + P)
      (l.filter (fun x => !decide (x < lo + P)))
      (hs.sublist (List.filter_sublist))
      (by
        intro x hx
        rw [List.mem_filter] at hx
        have := hin x hx.1
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hx
        omega)
      (by
        intro a
        have := hw a
        have : countIn (l.filter (fun x => !decide (x < lo + P))) a (a + P) ≤ countIn l a (a + P) :=
          ((List.filter_sublist).filter _).length_le
        omega)
    have hq := div_mod_of_lt (P := P) ((ℓ - P) / P + 1) (Nat.mod_lt (ℓ - P) hP)
    have hd := Nat.div_add_mod (ℓ - P) P
    have he : P * ((ℓ - P) / P + 1) + (ℓ - P) % P = ℓ := by
      rw [Nat.mul_succ]; omega
    rw [he] at hq
    rw [hq.1, hq.2, Nat.mul_succ]
    omega
  termination_by ℓ
  decreasing_by omega

/-- The demand bound from a list of charge positions: each in a window
`[α, α + Q)` that opens at or after `t₁` and closes by `D`, at most `Q` of them
in every window of length `P`. -/
theorem length_le_dbf (Q P t₁ D : Nat) (hP : 0 < P) (hQP : Q ≤ P) (l : List Nat)
    (hs : l.Pairwise (· < ·))
    (hin : ∀ x ∈ l, ∃ α, t₁ ≤ α ∧ α + P ≤ D ∧ α ≤ x ∧ x < α + Q)
    (hw : ∀ a, countIn l a (a + P) ≤ Q) : l.length ≤ dbf Q P (D - t₁) := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    obtain ⟨α, h1, h2, h3, h4⟩ := hin x (by simp)
    have hL : ¬ D - t₁ < P := by omega
    have hw' := length_le_windows Q P hP (D - t₁ - P + Q) t₁ (x :: xs) hs
      (by
        intro y hy
        obtain ⟨β, g1, g2, g3, g4⟩ := hin y hy
        omega) hw
    unfold dbf
    simp only [hL, ↓reduceIte]
    have hd := Nat.div_add_mod (D - t₁) P
    have hr := Nat.mod_lt (D - t₁) hP
    generalize (D - t₁) / P = k at hd hw' ⊢
    generalize (D - t₁) % P = r at hd hr hw' ⊢
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
      cases k with
      | zero => simp at hd; omega
      | succ k' => exact ⟨k', rfl⟩
    rw [Nat.mul_succ] at hd
    by_cases hrq : r + Q < P
    · have hq := div_mod_of_lt (P := P) k' hrq
      have : D - t₁ - P + Q = P * k' + (r + Q) := by omega
      rw [this, hq.1, hq.2] at hw'
      rw [Nat.mul_succ]
      omega
    · have hlt : r + Q - P < P := by omega
      have hq := div_mod_of_lt (P := P) (k' + 1) hlt
      have : D - t₁ - P + Q = P * (k' + 1) + (r + Q - P) := by rw [Nat.mul_succ]; omega
      rw [this, hq.1, hq.2] at hw'
      omega

/-- The part of `dbf_le_share` past the whole periods: the demand of the last,
partial period against the supply of the same length. -/
theorem share_tail (s m C a b Q : Nat) (hb : b < C) (ha : a < m) (hsC : s ≤ C)
    (hQ : Q ≤ s * m) : s * m * (C * a + b + Q - m * C) ≤ Q * (s * a) + Q * (b + s - C) := by
  obtain ⟨e, rfl⟩ : ∃ e, m = a + e + 1 := ⟨m - a - 1, by omega⟩
  obtain ⟨Y, hY, rfl⟩ : ∃ Y, 1 ≤ Y ∧ C = b + Y := ⟨C - b, by omega, by omega⟩
  have hE : (a + e + 1) * (b + Y) = (b + Y) * a + b + e * (b + Y) + Y := by
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm]; omega
  by_cases hz : (b + Y) * a + b + Q ≤ (a + e + 1) * (b + Y)
  · have : (b + Y) * a + b + Q - (a + e + 1) * (b + Y) = 0 := by omega
    rw [this, Nat.mul_zero]; exact Nat.zero_le _
  obtain ⟨z, rfl⟩ : ∃ z, Q = e * (b + Y) + Y + z := ⟨Q - e * (b + Y) - Y, by omega⟩
  have hsub : (b + Y) * a + b + (e * (b + Y) + Y + z) - (a + e + 1) * (b + Y) = z := by omega
  rw [hsub]
  by_cases hYs : Y ≤ s
  · obtain ⟨w, rfl⟩ : ∃ w, s = Y + w := ⟨s - Y, by omega⟩
    have h1 := Nat.mul_le_mul_right ((Y + w) * e + Y) hQ
    have h2 : (Y + w) * (a + e + 1) * ((Y + w) * e + Y) ≤
        (Y + w) * (a + e + 1) * ((b + Y) * e + Y) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right e hsC) _)
    have hw : b + (Y + w) - (b + Y) = w := by omega
    rw [hw]
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm, Nat.mul_left_comm] at h1 h2 ⊢
    omega
  · obtain ⟨w, rfl⟩ : ∃ w, Y = s + w + 1 := ⟨Y - s - 1, by omega⟩
    have h1 := Nat.mul_le_mul_right (s * e + s) hQ
    have h2 : s * (a + e + 1) * (s * e + s) ≤ s * (a + e + 1) * ((b + (s + w + 1)) * e + (s + w + 1)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right e hsC) (by omega))
    have hw : b + s - (b + (s + w + 1)) = 0 := by omega
    rw [hw]
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_zero, Nat.mul_comm, Nat.mul_left_comm] at h1 h2 ⊢
    omega

/-- A context of budget `Q` and period `m · C` asks no more than its share
`Q / (s · m)` of a domain's supply of `s` slots per cycle of `C`, in every
interval, when that share is at most one. -/
theorem dbf_le_share (Q m s C L : Nat) (hC : 0 < C) (hm : 0 < m) (hsC : s ≤ C)
    (hQ : Q ≤ s * m) : s * m * dbf Q (m * C) L ≤ Q * sbf s C L := by
  unfold dbf
  by_cases hL : L < m * C
  · simp [hL]
  simp only [hL, ↓reduceIte]
  have hmC : 0 < m * C := Nat.mul_pos hm hC
  have hd := Nat.div_add_mod L (m * C)
  have hr := Nat.mod_lt L hmC
  generalize L / (m * C) = k at hd ⊢
  generalize L % (m * C) = r at hd hr ⊢
  have hd2 := Nat.div_add_mod r C
  have hb := Nat.mod_lt r hC
  have ha : r / C < m := (Nat.div_lt_iff_lt_mul hC).mpr hr
  generalize r / C = a at hd2 ha ⊢
  generalize r % C = b at hd2 hb ⊢
  subst hd hd2
  have hLC : m * C * k + (C * a + b) = C * (m * k + a) + b := by
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]
  have hq2 := div_mod_of_lt (P := C) (m * k + a) hb
  unfold sbf
  rw [hLC, hq2.1, hq2.2]
  have ht := share_tail s m C a b Q hb ha hsC hQ
  have e1 : s * m * (Q * k) = Q * (s * (m * k)) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, e1]
  omega

/-- The sum of `f` over the list `J`. -/
def sumOver {n : Nat} (J : List (Fin n)) (f : Fin n → Nat) : Nat :=
  J.foldr (fun j acc => f j + acc) 0

/-- A sum of smaller terms is smaller. -/
theorem sumOver_le {n : Nat} {f g : Fin n → Nat} :
    ∀ J : List (Fin n), (∀ j ∈ J, f j ≤ g j) → sumOver J f ≤ sumOver J g
  | [], _ => Nat.le_refl _
  | j :: J, h => by
    have := sumOver_le J (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have := h j (by simp)
    simp only [sumOver, List.foldr_cons] at *; omega

/-- A sum of smaller terms, one of them strictly, is strictly smaller. -/
theorem sumOver_lt {n : Nat} {f g : Fin n → Nat} {v : Fin n} (hv' : f v + 1 ≤ g v) :
    ∀ J : List (Fin n), v ∈ J → (∀ j ∈ J, f j ≤ g j) → sumOver J f + 1 ≤ sumOver J g
  | [], hv, _ => by simp at hv
  | j :: J, hv, h => by
    have hle := sumOver_le J (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have hj := h j (by simp)
    by_cases hjv : j = v
    · subst hjv
      simp only [sumOver, List.foldr_cons] at *; omega
    · have hvJ : v ∈ J := by
        rcases List.mem_cons.mp hv with h' | h'
        · exact absurd h'.symm hjv
        · exact h'
      have := sumOver_lt hv' J hvJ (fun i hi => h i (List.mem_cons_of_mem _ hi))
      simp only [sumOver, List.foldr_cons] at *; omega

/-- A term is at most the sum. -/
theorem le_sumOver {n : Nat} {f : Fin n → Nat} {v : Fin n} :
    ∀ J : List (Fin n), v ∈ J → f v ≤ sumOver J f
  | [], hv => by simp at hv
  | j :: J, hv => by
    rcases List.mem_cons.mp hv with h' | h'
    · subst h'; simp only [sumOver, List.foldr_cons]; omega
    · have := le_sumOver (f := f) J h'; simp only [sumOver, List.foldr_cons] at *; omega

/-- A constant factor comes out of the sum. -/
theorem sumOver_mul {n : Nat} (c : Nat) (f : Fin n → Nat) :
    ∀ J : List (Fin n), sumOver J (fun j => c * f j) = c * sumOver J f
  | [] => by simp [sumOver]
  | j :: J => by
    have := sumOver_mul c f J
    simp only [sumOver, List.foldr_cons] at *; rw [this, Nat.mul_add]

/-- The contexts of domain `d`. -/
def inDomain {n : Nat} (cfg : Fin n → Config) (d : Nat) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide ((cfg j).domain = d))

/-- Admission bounds the domain's demand by its supply, in every interval: the
contexts' demand bounds sum to at most the supply bound. -/
theorem sum_dbf_le_sbf {n : Nat} {cfg : Fin n → Config} {d s C : Nat}
    (hadm : Admitted cfg d s C) (hC : 0 < C) (hsC : s ≤ C) (hc : ∀ j, (cfg j).valid)
    {v : Fin n} (hv : (cfg v).domain = d) (L : Nat) :
    sumOver (inDomain cfg d) (fun j => dbf (cfg j).budget (cfg j).period L) ≤ sbf s C L := by
  have hsum : sumOver (inDomain cfg d) (fun j => (cfg j).budget * (hadm.M / hadm.mult j))
      ≤ s * hadm.M := hadm.sum_le
  have hmem : ∀ j, j ∈ inDomain cfg d ↔ (cfg j).domain = d := by
    intro j; simp [inDomain]
  have hM := hadm.M_pos
  -- each context's factor
  have hfac : ∀ j, (cfg j).domain = d →
      0 < hadm.M / hadm.mult j ∧ hadm.mult j * (hadm.M / hadm.mult j) = hadm.M := by
    intro j hj
    obtain ⟨hpos, hdvd⟩ := hadm.mult_dvd j hj
    exact ⟨Nat.div_pos (Nat.le_of_dvd hM hdvd) hpos, Nat.mul_div_cancel' hdvd⟩
  have hterm : ∀ j ∈ inDomain cfg d,
      s * hadm.M * dbf (cfg j).budget (cfg j).period L ≤
        (cfg j).budget * (hadm.M / hadm.mult j) * sbf s C L := by
    intro j hj
    have hjd := (hmem j).mp hj
    obtain ⟨hcpos, hceq⟩ := hfac j hjd
    have hle : (cfg j).budget * (hadm.M / hadm.mult j) ≤ s * hadm.M :=
      Nat.le_trans (le_sumOver (f := fun j => (cfg j).budget * (hadm.M / hadm.mult j)) _ hj) hsum
    have hQ : (cfg j).budget ≤ s * hadm.mult j := by
      refine Nat.le_of_mul_le_mul_right (c := hadm.M / hadm.mult j) ?_ hcpos
      rw [Nat.mul_assoc, hceq]; exact hle
    have hmpos := (hadm.mult_dvd j hjd).1
    have key := dbf_le_share (cfg j).budget (hadm.mult j) s C L hC hmpos hsC hQ
    rw [hadm.period_eq j hjd]
    have := Nat.mul_le_mul_left (hadm.M / hadm.mult j) key
    calc s * hadm.M * dbf (cfg j).budget (hadm.mult j * C) L
        = hadm.M / hadm.mult j * (s * hadm.mult j * dbf (cfg j).budget (hadm.mult j * C) L) := by
          generalize hadm.M / hadm.mult j = c at hceq ⊢
          rw [← hceq]
          simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ hadm.M / hadm.mult j * ((cfg j).budget * sbf s C L) := this
      _ = (cfg j).budget * (hadm.M / hadm.mult j) * sbf s C L := by
          simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have h1 := sumOver_le _ hterm
  rw [sumOver_mul] at h1
  have h2 : sumOver (inDomain cfg d) (fun j => (cfg j).budget * (hadm.M / hadm.mult j) * sbf s C L)
      = sbf s C L * sumOver (inDomain cfg d) (fun j => (cfg j).budget * (hadm.M / hadm.mult j)) := by
    rw [← sumOver_mul]; congr 1; funext j; rw [Nat.mul_comm]
  rw [h2] at h1
  have h3 := Nat.le_trans h1 (Nat.mul_le_mul_left (sbf s C L) hsum)
  have hpos : 0 < s * hadm.M := by
    have hv' := (hmem v).mpr hv
    have := Nat.le_trans (le_sumOver (f := fun j => (cfg j).budget * (hadm.M / hadm.mult j)) _ hv') hsum
    have := Nat.mul_pos (hc v).1 (hfac v hv).1
    omega
  rw [Nat.mul_comm (sbf s C L)] at h3
  exact Nat.le_of_mul_le_mul_left h3 hpos


-- ============================================================================
-- Part 5: the charge positions of one context
-- ============================================================================

/-- Counting a list with one more entry. -/
theorem countIn_append_one (l : List Nat) (x a b : Nat) :
    countIn (l ++ [x]) a b = countIn l a b + (if a ≤ x ∧ x < b then 1 else 0) := by
  unfold countIn
  rw [List.filter_append, List.length_append]
  by_cases h : a ≤ x ∧ x < b
  · simp [h]
  · simp [h]

/-- What the charge positions a context has used since `t₁`, on windows closing
by `D`, satisfy: they rise, each lies in its window, the context cannot be
charged at or below any of them again, and in every window of length `period`
the positions used and the ticks still held below its end number at most the
budget. -/
structure Srv.PosInv (c : Config) (D t₁ : Nat) (pos : List Nat) (s : Srv) : Prop where
  /-- The positions rise. -/
  sorted : pos.Pairwise (· < ·)
  /-- Each position lies in a window that opens at or after `t₁` and closes by
  `D`. -/
  range : ∀ x ∈ pos, ∃ α, t₁ ≤ α ∧ α + c.period ≤ D ∧ α ≤ x ∧ x < α + c.budget
  /-- The context can only be charged past each position. -/
  floor : ∀ x ∈ pos, s.AtLeast (x + 1)
  /-- Positions used and ticks held in a window of length `period` fit the
  budget. -/
  count : ∀ a, countIn pos a (a + c.period) + s.pot (a + c.period) ≤ c.budget

/-- The ready choices keep the positions' invariant. -/
theorem Srv.PosInv.setReady {c : Config} {D t₁ now : Nat} {pos : List Nat} {s : Srv}
    (want : Bool) (hi : s.Inv c now) (h : s.PosInv c D t₁ pos) :
    (s.setReady c now want).PosInv c D t₁ pos :=
  ⟨h.sorted, h.range, fun x hx => (h.floor x hx).setReady want hi,
    fun a => by have := h.count a; have := Srv.pot_setReady c now (a + c.period) want s; omega⟩

/-- The release keeps the positions' invariant. -/
theorem Srv.PosInv.release {c : Config} {D t₁ now : Nat} {pos : List Nat} {s : Srv}
    (h : s.PosInv c D t₁ pos) : (s.release c now).PosInv c D t₁ pos :=
  ⟨h.sorted, h.range, fun x hx => (h.floor x hx).release,
    fun a => by have := h.count a; have := Srv.pot_release c now (a + c.period) s; omega⟩

/-- A charge that records no position keeps the invariant. -/
theorem Srv.PosInv.charge {c : Config} {D t₁ now : Nat} {pos : List Nat} {s : Srv}
    (hc : c.valid) (hi : s.Inv c now) (h : s.PosInv c D t₁ pos) :
    (s.charge c).PosInv c D t₁ pos := by
  refine ⟨h.sorted, h.range, fun x hx => (h.floor x hx).charge hc hi, fun a => ?_⟩
  have := h.count a
  by_cases h0 : s.head = 0
  · unfold Srv.charge; simp only [h0, ↓reduceIte]; exact this
  · have := Srv.pot_charge hi hc (by omega) (a + c.period); omega

/-- A charge of a ready head whose window closes by `D` records its position. -/
theorem Srv.PosInv.chargeUse {c : Config} {D t₁ now : Nat} {pos : List Nat} {s : Srv}
    (hc : c.valid) (hi : s.Inv c now) (ho : s.Opens c D t₁) (hr : s.ready = true)
    (hh : 0 < s.head) (hd : s.deadline ≤ D) (h : s.PosInv c D t₁ pos) :
    (s.charge c).PosInv c D t₁ (pos ++ [s.start]) := by
  obtain ⟨α, hα, hαs, hαe⟩ := hi.window hh
  have hop := ho.head hr hh hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine List.pairwise_append.mpr ⟨h.sorted, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy; subst hy
    have := (h.floor x hx).1 hh; omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.range x hx
    · rw [List.mem_singleton] at hx; subst hx
      exact ⟨α, by omega, by omega, hαs, by omega⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (h.floor x hx).charge hc hi
    · rw [List.mem_singleton] at hx; subst hx
      exact Srv.atLeast_charge hc hi hh
  · intro a
    have h1 := h.count a
    have h2 := Srv.pot_charge hi hc hh (a + c.period)
    rw [countIn_append_one]
    by_cases hx : a ≤ s.start ∧ s.start < a + c.period
    · have : s.start < a + c.period ∧ a + c.period ≤ s.start + c.period := by omega
      simp only [hx, this, and_self, ↓reduceIte] at h2 ⊢; omega
    · simp only [hx, ↓reduceIte] at h2 ⊢; omega

/-- The positions context `j` uses in the `k` ticks from `t₁`: the head's start
at each tick it runs on a window closing by `D`. -/
def Run.pos {n : Nat} {cfg : Fin n → Config} {slot : Nat → Nat} (R : Run n cfg slot)
    (j : Fin n) (D t₁ : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 =>
    if R.pick (t₁ + k) = some j ∧ (R.woken (t₁ + k) j).deadline ≤ D then
      R.pos j D t₁ k ++ [(R.woken (t₁ + k) j).start]
    else R.pos j D t₁ k

/-- The positions' invariant holds through a run from `t₁`, once the openings
hold there. -/
theorem Run.posInv {n : Nat} {cfg : Fin n → Config} {slot : Nat → Nat} (R : Run n cfg slot)
    (hc : ∀ j, (cfg j).valid) (h0 : ∀ j, (R.state 0 j).Inv (cfg j) 0) (j : Fin n) (D t₁ : Nat)
    (ho : (R.state t₁ j).Opens (cfg j) D t₁) :
    ∀ k, (R.state (t₁ + k) j).PosInv (cfg j) D t₁ (R.pos j D t₁ k) := by
  intro k
  induction k with
  | zero =>
    refine ⟨List.Pairwise.nil, fun x hx => by simp [Run.pos] at hx,
      fun x hx => by simp [Run.pos] at hx, fun a => ?_⟩
    have := Srv.pot_le_budget (R.inv hc h0 t₁ j) (a + (cfg j).period)
    simp only [Run.pos, countIn, List.filter_nil, List.length_nil, Nat.add_zero]
    simpa using this
  | succ k ih =>
    have hi := R.inv hc h0 (t₁ + k) j
    have hw := ih.setReady (R.want (t₁ + k) j) hi
    have hwi := hi.setReady (R.want (t₁ + k) j)
    have hwo := (R.opens hc h0 j D t₁ ho k).setReady (R.want (t₁ + k) j) hi (by omega)
    rw [show t₁ + (k + 1) = (t₁ + k) + 1 by omega, R.step]
    unfold Srv.afterTick
    by_cases hu : R.pick (t₁ + k) = some j ∧ (R.woken (t₁ + k) j).deadline ≤ D
    · have he := R.pick_eligible hu.1
      simp only [Run.pos, hu, and_self, ↓reduceIte, decide_true]
      exact (hw.chargeUse (hc j) hwi hwo he.1 he.2.1 hu.2).release
    · simp only [Run.pos, hu, ↓reduceIte]
      split
      · exact (hw.charge (hc j) hwi).release
      · exact hw.release

-- ============================================================================
-- Part 6: the busy interval
-- ============================================================================

/-- A used-up head at `now` means nothing pending is released yet. -/
def Srv.Released (now : Nat) (s : Srv) : Prop := s.head = 0 → ∀ r ∈ s.pend, now < r.time

/-- The release leaves nothing released behind a used-up head. -/
theorem Srv.released_release {c : Config} {now : Nat} {s : Srv} (hi : s.Inv c now) :
    (s.release c now).Released now := by
  unfold Srv.release Srv.Released
  split
  · split
    · rename_i r rest hpend
      split
      · intro h; have := hi.positive r (by rw [hpend]; simp); simp only at h; omega
      · rename_i hlt
        intro _ r' hr'
        rw [hpend] at hr'
        rcases List.mem_cons.mp hr' with h' | h'
        · subst h'; omega
        · have hord := hi.ordered; rw [hpend] at hord
          have := (List.pairwise_cons.mp hord).1 r' h'; omega
    · rename_i _ hpend; intro _ r hr; rw [hpend] at hr; simp at hr
  · rename_i h0; intro h; exact absurd h h0

/-- The ready choices keep a used-up head's refills unreleased. -/
theorem Srv.Released.setReady {c : Config} {now : Nat} {s : Srv} (want : Bool)
    (h : s.Released now) : (s.setReady c now want).Released now := by
  unfold Srv.setReady
  split
  · unfold Srv.wake
    split
    · exact h
    · split
      · rename_i _ hm
        intro h0
        unfold Srv.unblock at h0
        simp only [hm, ↓reduceIte] at h0
        have := mergeHead_grows now s.head s.pend
        have := hm.1; omega
      · exact h
  · exact h

/-- Every state of a run, after the first, has released what it could. -/
theorem Run.released {n : Nat} {cfg : Fin n → Config} {slot : Nat → Nat} (R : Run n cfg slot)
    (hc : ∀ j, (cfg j).valid) (h0 : ∀ j, (R.state 0 j).Inv (cfg j) 0)
    (hr0 : ∀ j, (R.state 0 j).Released 0) : ∀ t j, (R.state t j).Released t := by
  intro t j
  cases t with
  | zero => exact hr0 j
  | succ t =>
    rw [R.step]
    unfold Srv.afterTick
    apply Srv.released_release
    have hw := (R.inv hc h0 t j).setReady (c := cfg j) (R.want t j)
    split
    · exact hw.charge (hc j)
    · exact hw.mono (Nat.le_succ _)

/-- Every window the context holds closes after `D`. -/
structure Srv.Late (c : Config) (D : Nat) (s : Srv) : Prop where
  /-- The head's window closes after `D`. -/
  head : 0 < s.head → D < s.deadline
  /-- Every pending refill's window closes after `D`. -/
  pend : ∀ r ∈ s.pend, D < r.time + c.period

/-- A context whose windows all close after `D` opens none by `D`. -/
theorem Srv.Late.opens {c : Config} {D t₁ : Nat} {s : Srv} (h : s.Late c D) : s.Opens c D t₁ :=
  ⟨fun _ hh hd => absurd (h.head hh) (by omega), fun r hr => Or.inr (Or.inl (h.pend r hr))⟩

/-- A head whose window closes after `D` makes the context late. -/
theorem Srv.late_of_head {c : Config} {D now : Nat} {s : Srv} (hi : s.Inv c now)
    (hh : 0 < s.head) (hd : D < s.deadline) : s.Late c D := by
  obtain ⟨α, hα, hαs, _⟩ := hi.window hh
  exact ⟨fun _ => hd, fun r hr => by have := hi.afterHead r hr; omega⟩

/-- The charge keeps the context late. -/
theorem Srv.Late.charge {c : Config} {D now : Nat} {s : Srv} (hi : s.Inv c now)
    (h : s.Late c D) : (s.charge c).Late c D := by
  unfold Srv.charge
  by_cases h0 : s.head = 0
  · simp only [h0, ↓reduceIte]; exact h
  have hd := h.head (by omega)
  obtain ⟨α, hα, hαs, _⟩ := hi.window (by omega)
  have hu : D < s.start + c.period + c.period := by omega
  simp only [h0, ↓reduceIte]
  split
  · exact ⟨fun h' => by simp at h', scheduleUsed_time _ _ (fun t => D < t + c.period)
      (fun a b hab h => by omega) _ h.pend hu⟩
  · exact ⟨fun _ => hd, scheduleUsed_time _ _ (fun t => D < t + c.period)
      (fun a b hab h => by omega) _ h.pend hu⟩

/-- The release keeps the context late. -/
theorem Srv.Late.release {c : Config} {D now : Nat} {s : Srv} (h : s.Late c D) :
    (s.release c now).Late c D := by
  unfold Srv.release
  split
  · split
    · rename_i r rest hpend
      split
      · have hp := h.pend; rw [hpend] at hp
        exact ⟨fun _ => hp r (by simp), fun r' hr' => hp r' (List.mem_cons_of_mem _ hr')⟩
      · exact h
    · exact h
  · exact h

/-- A used-up head whose refills are released no earlier than `t₁`, released at
`t₁`, opens its windows at or after `t₁`. -/
theorem Srv.opens_release {c : Config} {D t₁ : Nat} {s : Srv} (h0 : s.head = 0)
    (hp : ∀ r ∈ s.pend, t₁ ≤ r.time) : (s.release c t₁).Opens c D t₁ := by
  unfold Srv.release
  simp only [h0, ↓reduceIte]
  split
  · rename_i r rest hpend
    rw [hpend] at hp
    split
    · exact ⟨fun _ _ _ => by have := hp r (by simp); simp only; omega,
        fun r' hr' => Or.inl (hp r' (List.mem_cons_of_mem _ hr'))⟩
    · exact ⟨fun _ hh _ => by simp only [h0] at hh; omega, fun r' hr' => Or.inl (hp r' (by
        rw [hpend] at hr'; exact hr'))⟩
  · exact ⟨fun _ hh _ => by simp only [h0] at hh; omega, fun r hr => Or.inl (hp r hr)⟩

/-- The last time before `k` that `bad` holds, plus one, or `0`. -/
def busyStart (bad : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => if bad k then k + 1 else busyStart bad k

/-- The busy start is at most its bound. -/
theorem busyStart_le (bad : Nat → Bool) : ∀ k, busyStart bad k ≤ k
  | 0 => Nat.le_refl _
  | k + 1 => by
    have := busyStart_le bad k
    unfold busyStart; split <;> omega

/-- Nothing is bad from the busy start to its bound. -/
theorem busyStart_good (bad : Nat → Bool) : ∀ k t, busyStart bad k ≤ t → t < k → bad t = false
  | 0, _, _, h => absurd h (by omega)
  | k + 1, t, h1, h2 => by
    unfold busyStart at h1
    split at h1
    · omega
    · rename_i hb
      by_cases htk : t = k
      · subst htk; simpa using hb
      · exact busyStart_good bad k t h1 (by omega)

/-- The busy start is `0` or follows a bad time. -/
theorem busyStart_bad (bad : Nat → Bool) :
    ∀ k, busyStart bad k = 0 ∨ ∃ b, busyStart bad k = b + 1 ∧ bad b = true
  | 0 => Or.inl rfl
  | k + 1 => by
    unfold busyStart
    split
    · rename_i hb; exact Or.inr ⟨k, rfl, hb⟩
    · exact busyStart_bad bad k

/-- At the busy start, every context of the domain opens its windows closing
by `D` at or after it: the start is `0`, or follows a slot of the domain that
ran no window closing by `D`. -/
theorem Run.opens_start {n : Nat} {cfg : Fin n → Config} {slot : Nat → Nat} (R : Run n cfg slot)
    (hc : ∀ j, (cfg j).valid) (h0 : ∀ j, (R.state 0 j).Inv (cfg j) 0)
    (hr0 : ∀ j, (R.state 0 j).Released 0) {d D : Nat} (j : Fin n) (hjd : (cfg j).domain = d)
    (bad : Nat → Bool)
    (hbad : ∀ b, bad b = true → slot b = d ∧ ∀ i, R.pick b = some i → D < (R.woken b i).deadline)
    (k : Nat) : (R.state (busyStart bad k) j).Opens (cfg j) D (busyStart bad k) := by
  rcases busyStart_bad bad k with h | ⟨b, hb, hbb⟩
  · rw [h]
    exact ⟨fun _ hh _ => by obtain ⟨α, hα, _, _⟩ := (h0 j).window hh; omega,
      fun _ _ => Or.inl (Nat.zero_le _)⟩
  rw [hb]
  obtain ⟨hsl, hpk⟩ := hbad b hbb
  rw [R.step]
  change ((R.woken b j).afterTick (cfg j) b (decide (R.pick b = some j))).Opens (cfg j) D (b + 1)
  have hwi := R.inv_woken hc h0 b j
  -- `j` is not run unless it is eligible
  have hnot : ¬ (R.woken b j).eligible (cfg j) (slot b) ∨ D < (R.woken b j).deadline := by
    by_cases he : (R.woken b j).eligible (cfg j) (slot b)
    · right
      have hedf := R.pick_edf b
      cases hp : R.pick b with
      | none => rw [hp] at hedf; exact absurd he (hedf j)
      | some i =>
        rw [hp] at hedf
        have := hedf.2 j he
        have := hpk i hp
        simp only [Run.woken] at *
        omega
    · left; exact he
  by_cases hh : 0 < (R.woken b j).head
  · by_cases hd : D < (R.woken b j).deadline
    · have hl := Srv.late_of_head hwi hh hd
      unfold Srv.afterTick
      apply Srv.Late.opens
      apply Srv.Late.release
      split
      · exact hl.charge hwi
      · exact hl
    · have hne : ¬ (R.woken b j).eligible (cfg j) (slot b) := by
        rcases hnot with h' | h'
        · exact h'
        · exact absurd h' hd
      have hnr : (R.woken b j).ready = false := by
        cases hr : (R.woken b j).ready with
        | false => rfl
        | true => exact absurd ⟨hr, hh, by rw [hsl]; exact hjd⟩ hne
      have hpj : decide (R.pick b = some j) = false := by
        simp only [decide_eq_false_iff_not]
        intro hp; exact hne (R.pick_eligible hp)
      rw [hpj]
      unfold Srv.afterTick Srv.release
      have h0' : ¬ (R.woken b j).head = 0 := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, h0']
      exact ⟨fun hr => by rw [hnr] at hr; exact absurd hr (by simp),
        fun _ _ => Or.inr (Or.inr ⟨hnr, hh⟩)⟩
  · have h0' : (R.woken b j).head = 0 := by omega
    have hpj : decide (R.pick b = some j) = false := by
      simp only [decide_eq_false_iff_not]
      intro hp; have := (R.pick_eligible hp).2.1; omega
    rw [hpj]
    unfold Srv.afterTick
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hrel := ((R.released hc h0 hr0 b j).setReady (c := cfg j) (R.want b j)) h0'
    exact Srv.opens_release h0' (fun r hr => hrel r hr)

/-- The sum of two functions over a list. -/
theorem sumOver_add {n : Nat} (f g : Fin n → Nat) :
    ∀ J : List (Fin n), sumOver J (fun j => f j + g j) = sumOver J f + sumOver J g
  | [] => rfl
  | j :: J => by
    have := sumOver_add f g J
    simp only [sumOver, List.foldr_cons] at *; omega

/-- The domain's slots from `t₁` are at most the ticks its contexts run on
windows closing by `D`, when every slot of the domain in `[t₁, D)` runs one. -/
theorem Run.slots_le_uses {n : Nat} {cfg : Fin n → Config} {slot : Nat → Nat}
    (R : Run n cfg slot) {d D t₁ : Nat}
    (hgood : ∀ t, t₁ ≤ t → t < D → slot t = d →
      ∃ i, R.pick t = some i ∧ (R.woken t i).deadline ≤ D) :
    ∀ k, t₁ + k ≤ D →
      slotCount slot d t₁ k ≤ sumOver (inDomain cfg d) (fun j => (R.pos j D t₁ k).length) := by
  intro k
  induction k with
  | zero => intro _; simp [slotCount]
  | succ k ih =>
    intro hk
    have hs : slotCount slot d t₁ (k + 1) =
        slotCount slot d t₁ k + (if slot (t₁ + k) = d then 1 else 0) := by
      unfold slotCount
      rw [List.range'_concat, List.filter_append, List.length_append]
      by_cases h : slot (t₁ + k) = d <;> simp [h]
    have hp : (fun j => (R.pos j D t₁ (k + 1)).length) = (fun j => (R.pos j D t₁ k).length +
        (if R.pick (t₁ + k) = some j ∧ (R.woken (t₁ + k) j).deadline ≤ D then 1 else 0)) := by
      funext j
      simp only [Run.pos]
      split <;> simp
    rw [hs, hp, sumOver_add]
    have := ih (by omega)
    by_cases hsl : slot (t₁ + k) = d
    · obtain ⟨i, hpi, hdi⟩ := hgood (t₁ + k) (by omega) (by omega) hsl
      have hi : i ∈ inDomain cfg d := by
        have := (R.pick_eligible hpi).2.2
        simp only [inDomain, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        rw [this, hsl]
      have := le_sumOver (f := fun j =>
        if R.pick (t₁ + k) = some j ∧ (R.woken (t₁ + k) j).deadline ≤ D then 1 else 0) _ hi
      simp only [hpi, hdi, and_self, ↓reduceIte, hsl] at this ⊢
      omega
    · simp only [hsl, ↓reduceIte]; omega

-- ============================================================================
-- Part 7: the guarantee
-- ============================================================================

/-- The charge leaves readiness alone. -/
theorem Srv.charge_ready (c : Config) (s : Srv) : (s.charge c).ready = s.ready := by
  unfold Srv.charge; split
  · rfl
  · split <;> rfl

/-- The release leaves readiness alone. -/
theorem Srv.release_ready (c : Config) (now : Nat) (s : Srv) : (s.release c now).ready = s.ready := by
  unfold Srv.release; split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- A context whose thread wants to run is ready after the tick. -/
theorem Run.ready_of_want {n : Nat} {cfg : Fin n → Config} {slot : Nat → Nat}
    (R : Run n cfg slot) {t : Nat} {j : Fin n} (hw : R.want t j = true) :
    (R.state (t + 1) j).ready = true := by
  rw [R.step]
  have hr : ((R.state t j).setReady (cfg j) t (R.want t j)).ready = true := by
    unfold Srv.setReady Srv.wake
    simp only [hw, ↓reduceIte]
    split
    · assumption
    · split <;> rfl
  unfold Srv.afterTick
  rw [Srv.release_ready]
  split
  · rw [Srv.charge_ready]; exact hr
  · exact hr

/-- **The guarantee.**  On one core under EDF over seL4-MCS sporadic refills,
with domain `d` given at least `s` slots in every cycle of `C` and admitted
(every context of `d` has a period a whole multiple of `C`, and their budgets'
shares sum to at most `s / C`): a context of `d` that at `t₀` is ready and holds
budget in a window closing at `D > t₀`, and whose thread wants to run until
`D`, uses that window's budget by `D` — at some time in `(t₀, D]` its head is
used up or no longer closes at `D`.  Blocking and waking of every other thread,
and EDF's ties, are the adversary's. -/
theorem guarantee {n : Nat} {cfg : Fin n → Config} {slot : Nat → Nat} (R : Run n cfg slot)
    (hc : ∀ j, (cfg j).valid) (h0 : ∀ j, (R.state 0 j).Inv (cfg j) 0)
    (hr0 : ∀ j, (R.state 0 j).Released 0)
    {d s C : Nat} (hC : 0 < C) (hsC : s ≤ C) (hsup : SupplyBound slot d s C)
    (hadm : Admitted cfg d s C) {v : Fin n} (hvd : (cfg v).domain = d) {t₀ D : Nat}
    (hlt : t₀ < D) (hvr : (R.state t₀ v).ready = true) (hvh : 0 < (R.state t₀ v).head)
    (hvd' : (R.state t₀ v).deadline = D)
    (hwant : ∀ t, t₀ ≤ t → t < D → R.want t v = true) :
    ∃ t, t₀ < t ∧ t ≤ D ∧ ¬ (0 < (R.state t v).head ∧ (R.state t v).deadline = D) := by
  apply Classical.byContradiction
  intro hno
  have hheld : ∀ t, t₀ ≤ t → t ≤ D → 0 < (R.state t v).head ∧ (R.state t v).deadline = D := by
    intro t h1 h2
    by_cases ht : t = t₀
    · subst ht; exact ⟨hvh, hvd'⟩
    · exact Decidable.byContradiction fun hn => hno ⟨t, by omega, h2, hn⟩
  have hready : ∀ t, t₀ ≤ t → t ≤ D → (R.state t v).ready = true := by
    intro t h1 h2
    cases t with
    | zero => have : t₀ = 0 := by omega
              subst this; exact hvr
    | succ t =>
      by_cases ht : t + 1 = t₀
      · rw [ht]; exact hvr
      · exact R.ready_of_want (hwant t (by omega) (by omega))
  have hwoken : ∀ t, t₀ ≤ t → t < D → R.woken t v = R.state t v := by
    intro t h1 h2
    unfold Run.woken Srv.setReady Srv.wake
    simp only [hwant t h1 h2, hready t h1 (by omega), ↓reduceIte]
  -- every slot of the domain from `t₀` to `D` runs a window closing by `D`
  have hgood0 : ∀ t, t₀ ≤ t → t < D → slot t = d →
      ∃ i, R.pick t = some i ∧ (R.woken t i).deadline ≤ D := by
    intro t h1 h2 hsl
    have hw := hwoken t h1 h2
    have hh := hheld t h1 (by omega)
    have he : (R.woken t v).eligible (cfg v) (slot t) :=
      ⟨by rw [hw]; exact hready t h1 (by omega), by rw [hw]; exact hh.1, by rw [hvd, hsl]⟩
    have hedf := R.pick_edf t
    cases hp : R.pick t with
    | none => rw [hp] at hedf; exact absurd he (hedf v)
    | some i =>
      rw [hp] at hedf
      have := hedf.2 v he
      refine ⟨i, rfl, ?_⟩
      simp only [Run.woken] at this hw ⊢
      rw [hw] at this; omega
  -- the busy interval
  let bad : Nat → Bool := fun t => decide (slot t = d) &&
    !(List.finRange n).any (fun j => decide (R.pick t = some j ∧ (R.woken t j).deadline ≤ D))
  have hbad : ∀ b, bad b = true → slot b = d ∧ ∀ i, R.pick b = some i → D < (R.woken b i).deadline := by
    intro b hb
    simp only [bad, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false,
      List.mem_finRange, true_implies, decide_eq_true_eq] at hb
    refine ⟨hb.1, fun i hi => ?_⟩
    have := hb.2 i
    simp only [hi, true_and] at this
    omega
  have hgoodb : ∀ b, slot b = d → (∃ i, R.pick b = some i ∧ (R.woken b i).deadline ≤ D) →
      bad b = false := by
    intro b hsl ⟨i, hi, hd⟩
    simp only [bad, hsl, decide_true, Bool.true_and, Bool.not_eq_false', List.any_eq_true,
      List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨i, hi, hd⟩
  let t₁ := busyStart bad t₀
  have ht₁ : t₁ ≤ t₀ := busyStart_le bad t₀
  have hgood : ∀ t, t₁ ≤ t → t < D → slot t = d →
      ∃ i, R.pick t = some i ∧ (R.woken t i).deadline ≤ D := by
    intro t h1 h2 hsl
    by_cases ht : t₀ ≤ t
    · exact hgood0 t ht h2 hsl
    · have hb := busyStart_good bad t₀ t h1 (by omega)
      apply Classical.byContradiction
      intro hn
      have : bad t = true := by
        simp only [bad, hsl, decide_true, Bool.true_and, Bool.not_eq_true', List.any_eq_false,
          List.mem_finRange, true_implies, decide_eq_true_eq]
        intro i hi
        exact hn ⟨i, hi.1, hi.2⟩
      rw [hb] at this; exact absurd this (by simp)
  -- each context's demand
  have hL : t₁ + (D - t₁) = D := by omega
  have hpos : ∀ j, (cfg j).domain = d →
      (R.state D j).PosInv (cfg j) D t₁ (R.pos j D t₁ (D - t₁)) := by
    intro j hj
    have := R.posInv hc h0 j D t₁ (R.opens_start hc h0 hr0 j hj bad hbad t₀) (D - t₁)
    rw [hL] at this; exact this
  have hdem : ∀ j ∈ inDomain cfg d,
      (R.pos j D t₁ (D - t₁)).length ≤ dbf (cfg j).budget (cfg j).period (D - t₁) := by
    intro j hj
    have hjd : (cfg j).domain = d := by simpa [inDomain] using hj
    have hp := hpos j hjd
    exact length_le_dbf _ _ t₁ D (by have := hc j; unfold Config.valid at this; omega) (hc j).2 _
      hp.sorted hp.range (fun a => by have := hp.count a; omega)
  -- the victim still holds a tick of its window at `D`
  have hvdem : (R.pos v D t₁ (D - t₁)).length + 1 ≤
      dbf (cfg v).budget (cfg v).period (D - t₁) := by
    have hp := hpos v hvd
    have hi := R.inv hc h0 D v
    have hh := hheld D (by omega) (Nat.le_refl _)
    have hr := hready D (by omega) (Nat.le_refl _)
    obtain ⟨α, hα, hαs, hαe⟩ := hi.window hh.1
    have ho := (R.opens hc h0 v D t₁ (R.opens_start hc h0 hr0 v hvd bad hbad t₀) (D - t₁))
    rw [hL] at ho
    have hop := ho.head hr hh.1 (by omega)
    have := length_le_dbf (cfg v).budget (cfg v).period t₁ D
      (by have := hc v; unfold Config.valid at this; omega) (hc v).2
      (R.pos v D t₁ (D - t₁) ++ [(R.state D v).start])
      (by
        refine List.pairwise_append.mpr ⟨hp.sorted, List.pairwise_singleton _ _, ?_⟩
        intro x hx y hy
        rw [List.mem_singleton] at hy; subst hy
        have := (hp.floor x hx).1 hh.1; omega)
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hp.range x hx
        · rw [List.mem_singleton] at hx; subst hx
          exact ⟨α, by omega, by omega, hαs, by omega⟩)
      (by
        intro a
        have h1 := hp.count a
        rw [countIn_append_one]
        unfold Srv.pot at h1
        split <;> omega)
    simpa using this
  -- the count
  have hsum := sumOver_lt (f := fun j => (R.pos j D t₁ (D - t₁)).length)
    (g := fun j => dbf (cfg j).budget (cfg j).period (D - t₁)) hvdem (inDomain cfg d)
    (by simp [inDomain, hvd]) hdem
  have hsb := sum_dbf_le_sbf hadm hC hsC hc hvd (D - t₁)
  have hsl := hsup t₁ (D - t₁)
  have hsu := R.slots_le_uses hgood (D - t₁) (by omega)
  omega

-- ============================================================================
-- Part 8: the one-block domain schedule meets the supply bound
-- ============================================================================

/-- How many times before `x` the one-block schedule gives its domain. -/
def blockPrefix (off s cyc x : Nat) : Nat := s * (x / cyc) + min s (x % cyc - off)

/-- One more time adds one exactly when it is the domain's. -/
theorem blockPrefix_succ {d off s cyc other : Nat} (hC : 0 < cyc) (hs : off + s ≤ cyc)
    (hne : other ≠ d) (x : Nat) :
    blockPrefix off s cyc (x + 1) =
      blockPrefix off s cyc x + (if blockSlot d off s cyc other x = d then 1 else 0) := by
  unfold blockPrefix blockSlot
  have hd := Nat.div_add_mod x cyc
  have hr := Nat.mod_lt x hC
  have hq := div_mod_of_lt (P := cyc) (x / cyc) hr
  generalize x / cyc = q at hd hq ⊢
  generalize x % cyc = r at hd hr hq ⊢
  subst hd
  by_cases hw : r + 1 < cyc
  · have h1 := div_mod_of_lt (P := cyc) q hw
    rw [show cyc * q + r + 1 = cyc * q + (r + 1) by omega, h1.1, h1.2]
    by_cases hin : off ≤ r ∧ r < off + s
    · simp only [hin, and_self, ↓reduceIte]; omega
    · simp only [hin, ↓reduceIte, hne]; omega
  · have hr1 : r + 1 = cyc := by omega
    have h1 := div_mod_of_lt (P := cyc) (q + 1) hC
    rw [show cyc * q + r + 1 = cyc * (q + 1) + 0 by rw [Nat.mul_succ]; omega, h1.1, h1.2,
      Nat.mul_succ]
    by_cases hin : off ≤ r ∧ r < off + s
    · simp only [hin, and_self, ↓reduceIte]; omega
    · simp only [hin, ↓reduceIte, hne]; omega

/-- The one-block schedule's count over `[a, a + l)` is a difference of
prefixes. -/
theorem slotCount_blockSlot {d off s cyc other : Nat} (hC : 0 < cyc) (hs : off + s ≤ cyc)
    (hne : other ≠ d) (a : Nat) :
    ∀ l, slotCount (blockSlot d off s cyc other) d a l + blockPrefix off s cyc a =
      blockPrefix off s cyc (a + l)
  | 0 => by simp [slotCount]
  | l + 1 => by
    have ih := slotCount_blockSlot hC hs hne a l
    have hsucc := blockPrefix_succ hC hs hne (d := d) (other := other) (a + l)
    have hc : slotCount (blockSlot d off s cyc other) d a (l + 1) =
        slotCount (blockSlot d off s cyc other) d a l +
          (if blockSlot d off s cyc other (a + l) = d then 1 else 0) := by
      unfold slotCount
      rw [List.range'_concat, List.filter_append, List.length_append]
      by_cases h : blockSlot d off s cyc other (a + l) = d <;> simp [h]
    rw [hc, show a + (l + 1) = a + l + 1 by omega, hsucc]
    omega

/-- **The one-block domain schedule meets the supply premise**: a domain given
the block `[off, off + s)` of every cycle of `cyc`, and no other slot, has at
least `sbf s cyc l` slots in every interval of length `l`. -/
theorem blockSlot_supply {d off s cyc other : Nat} (hC : 0 < cyc) (hs : off + s ≤ cyc)
    (hne : other ≠ d) : SupplyBound (blockSlot d off s cyc other) d s cyc := by
  intro a l
  have h := slotCount_blockSlot hC hs hne (d := d) a l
  unfold blockPrefix at h
  unfold sbf
  have ha := Nat.div_add_mod a cyc
  have hra := Nat.mod_lt a hC
  have hl := Nat.div_add_mod l cyc
  have hrl := Nat.mod_lt l hC
  have hqa := div_mod_of_lt (P := cyc) (a / cyc) hra
  generalize a / cyc = qa at ha hqa h ⊢
  generalize a % cyc = ra at ha hra hqa h ⊢
  generalize l / cyc = ql at hl ⊢
  generalize l % cyc = rl at hl hrl ⊢
  subst ha hl
  by_cases hcarry : ra + rl < cyc
  · have h1 := div_mod_of_lt (P := cyc) (qa + ql) hcarry
    rw [show cyc * qa + ra + (cyc * ql + rl) = cyc * (qa + ql) + (ra + rl) by
      rw [Nat.mul_add]; omega, h1.1, h1.2, Nat.mul_add] at h
    omega
  · have hlt : ra + rl - cyc < cyc := by omega
    have h1 := div_mod_of_lt (P := cyc) (qa + ql + 1) hlt
    rw [show cyc * qa + ra + (cyc * ql + rl) = cyc * (qa + ql + 1) + (ra + rl - cyc) by
      rw [Nat.mul_succ, Nat.mul_add]; omega, h1.1, h1.2, Nat.mul_succ, Nat.mul_add] at h
    omega

end SeLe4n.Kernel.EdfModel
