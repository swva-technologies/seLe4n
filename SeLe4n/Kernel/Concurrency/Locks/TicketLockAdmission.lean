-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Concurrency.Locks.TicketLock
import SeLe4n.Kernel.Concurrency.Locks.RwLock

/-!
# Ticket-lock admission in steps and in cycles

`ticketLock_bounded_wait` bounds the ticket lock's **queue occupancy**: a wf
state has `nextTicket ≤ serving + numCores`.  That says how many cores can be
ahead of a waiter; it does not say the waiter is ever admitted.  This module
proves the admission itself, as `RwLock.lean` does for the reader-writer lock
(`rwLock_writer_liveness`, `rwLock_reader_liveness`).

* `TicketLockExecution` — a run of the lock from a reachable state: the
  kernel-facing step `TicketLockState.kernelStep` (the release is the composed
  `releaseAndPromote`, as `KernelStep` has it) folded over a list of
  operations, with a per-step cost in counter cycles that every construction
  site declares.
* `TicketLockExecution.FairTrace` — every holder releases within `maxDelay`
  steps of being admitted, stated on the transition edge as the reader-writer
  lock's `FairTrace` is.
* `ticketLock_admission` — a core waiting with ticket `t` holds the lock
  within `(t - serving) × (maxDelay + 1)` steps, having waited through exactly
  `t - serving ≤ numCores - 1` critical sections.
* `ticketLock_admitted_within_cycle_budget` — the same bound in cycles, under a
  per-critical-section ceiling, and `ticketLock_cycle_budget_at_unit_cost`, the
  check that it is the step bound at unit cost.

The ticket lock has no withdrawal, so unlike the reader-writer bounds nothing
here takes a no-cancel window; and a fair trace cannot end with the lock held
(the holder's release must be a step of the trace), so nothing here takes a
window-inside-the-trace premise either.
-/

namespace SeLe4n.Kernel.Concurrency

-- ============================================================================
-- The kernel-facing step function
-- ============================================================================

/-- The kernel-facing transition on one operation: an acquire is
`applyOp .tryAcquire`, a release the composed `releaseAndPromote` (the raw
`applyOp .release` does not preserve wf and is no kernel step), an observation
`applyOp .observeServing`.  The function form of `KernelStep`. -/
def TicketLockState.kernelStep (s : TicketLockState) : TicketLockOp → TicketLockState
  | .tryAcquire core => s.applyOp (.tryAcquire core)
  | .release core => s.releaseAndPromote core
  | .observeServing core observed => s.applyOp (.observeServing core observed)

/-- `kernelStep` takes exactly the steps `KernelStep` allows. -/
theorem TicketLockState.kernelStep_isKernelStep (s : TicketLockState) (op : TicketLockOp) :
    KernelStep s (s.kernelStep op) := by
  cases op with
  | tryAcquire core => exact .acquire s core
  | release core => exact .release s core
  | observeServing core observed => exact .observe s core observed

/-- A reachable state stays reachable along any run of kernel steps. -/
theorem TicketLockState.kernelStep_foldl_reachable :
    ∀ (ops : List TicketLockOp) (s : TicketLockState),
      Reachable s → Reachable (ops.foldl TicketLockState.kernelStep s)
  | [], _, h => h
  | op :: rest, s, h =>
      TicketLockState.kernelStep_foldl_reachable rest (s.kernelStep op)
        (.step h (s.kernelStep_isKernelStep op))

/-- In a wf state, a waiter implies a holder: with no holder, count parity
puts `|pending|` distinct tickets strictly between `serving` and
`serving + |pending|`, which has room for one fewer. -/
theorem TicketLockState.wf_held_of_pending {s : TicketLockState} (h : s.wf)
    {p : CoreId × Nat} (hp : p ∈ s.pending) : ∃ x, s.held = some x := by
  cases hHeld : s.held with
  | some x => exact ⟨x, rfl⟩
  | none =>
    exfalso
    have hCnt := s.wf_countParity h
    have hCount : s.heldCount = 0 := by
      unfold TicketLockState.heldCount; rw [hHeld]
    rw [hCount] at hCnt
    have hRange := s.wf_pendingInRange h
    have hSub : ∀ x ∈ s.pending.map Prod.snd,
        x ∈ List.range' (s.serving + 1) (s.pending.length - 1) := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have := hRange q hq
      rw [List.mem_range'_1]
      omega
    have hLe := nodup_subset_length_le _ _ (s.wf_pendingTicketsNodup h) hSub
    rw [List.length_map, List.length_range'] at hLe
    have hPos : 0 < s.pending.length := List.length_pos_of_mem hp
    omega

/-- Two entries of a list whose first components are distinct, sharing a first
component, are the same entry. -/
theorem pair_eq_of_fst_nodup {α β : Type _} :
    ∀ {l : List (α × β)} {a : α} {b b' : β},
      (l.map Prod.fst).Nodup → (a, b) ∈ l → (a, b') ∈ l → b = b'
  | [], _, _, _, _, h, _ => absurd h List.not_mem_nil
  | q :: rest, a, b, b', hNd, hb, hb' => by
    rw [List.map_cons, List.nodup_cons] at hNd
    rcases List.mem_cons.mp hb with hq | hb <;>
      rcases List.mem_cons.mp hb' with hq' | hb'
    · rw [← hq] at hq'; exact (Prod.mk.inj hq').2.symm
    · exact absurd (List.mem_map.mpr ⟨(a, b'), hb', by rw [← hq]⟩) hNd.1
    · exact absurd (List.mem_map.mpr ⟨(a, b), hb, by rw [← hq']⟩) hNd.1
    · exact pair_eq_of_fst_nodup hNd.2 hb hb'

/-- **A waiter leaves the queue only by being admitted.**  In a wf state, after
any kernel step a waiting `(c, t)` is still waiting or holds the lock.  The
ticket lock has no withdrawal, so there is no third outcome. -/
theorem TicketLockState.kernelStep_waiter_persists_or_admitted
    {s : TicketLockState} (h : s.wf) {c : CoreId} {t : Nat}
    (hp : (c, t) ∈ s.pending) (op : TicketLockOp) :
    (c, t) ∈ (s.kernelStep op).pending ∨ (s.kernelStep op).held = some (c, t) := by
  have hRange := s.wf_pendingInRange h (c, t) hp
  cases op with
  | observeServing core observed =>
    left; simpa [TicketLockState.kernelStep, TicketLockState.applyOp] using hp
  | tryAcquire core =>
    left
    simp only [TicketLockState.kernelStep, TicketLockState.applyOp]
    split
    · exact hp
    · split
      · exact hp
      · split
        · rw [List.mem_filter]
          refine ⟨List.mem_cons_of_mem _ hp, ?_⟩
          simp only [decide_eq_true_eq]
          omega
        · exact List.mem_cons_of_mem _ hp
  | release core =>
    simp only [TicketLockState.kernelStep, TicketLockState.releaseAndPromote]
    -- The release writes `serving` and `held` only; the queue is `s`'s.
    generalize hr : s.applyOp (.release core) = r
    have hPend : r.pending = s.pending := by
      rw [← hr]; simp only [TicketLockState.applyOp]
      split
      · rfl
      · split <;> rfl
    unfold TicketLockState.promotePending
    split
    · rename_i c' t' _ hFind
      have hMem : (c', t') ∈ r.pending := List.mem_of_find?_eq_some hFind
      by_cases hc : c' = c
      · subst hc
        right
        rw [hPend] at hMem
        rw [pair_eq_of_fst_nodup (s.wf_pendingCoresNodup h) hMem hp]
      · left
        rw [List.mem_filter, hPend]
        exact ⟨hp, by simpa using Ne.symm hc⟩
    · left; rw [hPend]; exact hp

/-- **A holder leaves only by releasing, and a release advances `serving`.**
In a wf state, a kernel step that changes the holder away from `x` raises
`serving` by exactly one. -/
theorem TicketLockState.kernelStep_serving_of_holder_changes
    {s : TicketLockState} {x : CoreId × Nat} (hx : s.held = some x)
    (op : TicketLockOp) (hChange : (s.kernelStep op).held ≠ some x) :
    (s.kernelStep op).serving = s.serving + 1 := by
  cases op with
  | observeServing core observed =>
    exact absurd (by simpa [TicketLockState.kernelStep, TicketLockState.applyOp] using hx)
      hChange
  | tryAcquire core =>
    exfalso; apply hChange
    simp only [TicketLockState.kernelStep, TicketLockState.applyOp, hx]
    split
    · exact hx
    · split
      · exact hx
      · simp
  | release core =>
    obtain ⟨c₀, t₀⟩ := x
    simp only [TicketLockState.kernelStep, TicketLockState.releaseAndPromote,
      TicketLockState.applyOp, hx] at hChange ⊢
    by_cases hc : c₀ = core
    · simp only [hc, ite_true] at hChange ⊢
      unfold TicketLockState.promotePending
      split <;> rfl
    · exfalso; apply hChange
      simp only [hc, ite_false]
      unfold TicketLockState.promotePending
      simp [hx]

/-- At most `numCores - 1` tickets stand between a waiter and `serving`: the
waiter's ticket is below `nextTicket ≤ serving + numCores`
(`ticketLock_bounded_wait`). -/
theorem TicketLockState.wf_waiter_ahead_bounded {s : TicketLockState} (h : s.wf)
    {c : CoreId} {t : Nat} (hp : (c, t) ∈ s.pending) :
    t - s.serving ≤ numCores - 1 := by
  have hRange := s.wf_pendingInRange h (c, t) hp
  have hBound := ticketLock_bounded_wait s h
  simp only at hRange
  omega

-- ============================================================================
-- Executions
-- ============================================================================

/-- A run of the ticket lock: a reachable initial state, the operations applied
to it by `kernelStep`, and the cost in counter cycles of the interval between
step `k` and step `k + 1` (the critical section, when step `k` admits a
holder).  The cost has no default, as `RwLockExecution.stepCost` has none: a
step bound read as a time is valid only under a cost model, and the
construction site is where a reviewer sees which one. -/
structure TicketLockExecution where
  /-- The initial state of the execution. -/
  initial           : TicketLockState
  /-- The operations applied to `initial`, in order. -/
  ops               : List TicketLockOp
  /-- `initial` is reachable from `unheld` by kernel steps. -/
  initial_reachable : Reachable initial
  /-- The cost, in counter cycles, of the interval between step `k` and
  step `k + 1`. -/
  stepCost          : Nat → Nat

/-- The state after the first `k` operations of an execution (the final state
for every `k` past the end). -/
def TicketLockExecution.stateAt (e : TicketLockExecution) (k : Nat) : TicketLockState :=
  (e.ops.take k).foldl TicketLockState.kernelStep e.initial

/-- The state before any operation is the initial state. -/
@[simp] theorem TicketLockExecution.stateAt_zero (e : TicketLockExecution) :
    e.stateAt 0 = e.initial := by
  simp [TicketLockExecution.stateAt]

/-- Every state of an execution is reachable. -/
theorem TicketLockExecution.stateAt_reachable (e : TicketLockExecution) (k : Nat) :
    Reachable (e.stateAt k) :=
  TicketLockState.kernelStep_foldl_reachable _ _ e.initial_reachable

/-- Every state of an execution is wf. -/
theorem TicketLockExecution.stateAt_wf (e : TicketLockExecution) (k : Nat) :
    (e.stateAt k).wf :=
  ticketLock_reachability _ (e.stateAt_reachable k)

/-- Each step of an execution is a kernel step of the state before it, or,
past the end of the operations, no change. -/
theorem TicketLockExecution.stateAt_succ_cases (e : TicketLockExecution) (k : Nat) :
    e.stateAt (k + 1) = e.stateAt k ∨
      ∃ op, e.stateAt (k + 1) = (e.stateAt k).kernelStep op := by
  unfold TicketLockExecution.stateAt
  by_cases hk : k < e.ops.length
  · right
    exact ⟨e.ops[k], by rw [List.take_succ_eq_append_getElem hk, List.foldl_append]; rfl⟩
  · left
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-- The cycles an execution spends between two of its steps, under its own cost
model. -/
noncomputable def TicketLockExecution.elapsed (e : TicketLockExecution) (a b : Nat) : Nat :=
  elapsedBetween e.stepCost a b

/-- The deployment hypothesis that turns a step count into a time: no interval
of the execution costs more than `tCs` cycles. -/
def TicketLockExecution.BoundedCriticalSection (e : TicketLockExecution) (tCs : Nat) : Prop :=
  ∀ k, e.stepCost k ≤ tCs

/-- **Release fairness.**  Every admission of a holder is followed, within
`maxDelay` steps, by that holder's release, stated on the transition edge as
the reader-writer lock's `FairTrace` is: `x` holds at `k_rel` and does not at
`k_rel + 1`.  `maxDelay` is the critical-section bound the kernel's lock users
must meet, in lock operations. -/
structure TicketLockExecution.FairTrace (e : TicketLockExecution) (maxDelay : Nat) : Prop where
  /-- Every holder admitted at step `k_acq` releases within `maxDelay` steps. -/
  release_fairness :
    ∀ k_acq x,
      1 ≤ k_acq →
      (e.stateAt k_acq).held = some x →
      (e.stateAt (k_acq - 1)).held ≠ some x →
      ∃ k_rel, k_acq ≤ k_rel ∧ k_rel ≤ k_acq + maxDelay ∧
        (e.stateAt k_rel).held = some x ∧
        (e.stateAt (k_rel + 1)).held ≠ some x

/-- **A holder seen at any step releases within `maxDelay` steps of it.**  The
fairness edge is stated from the admission; from any later step the holder is
still seen at, the same release is no further away. -/
theorem TicketLockExecution.FairTrace.holder_releases
    {e : TicketLockExecution} {maxDelay : Nat} (hFair : e.FairTrace maxDelay)
    (hInit : e.initial = TicketLockState.unheld) :
    ∀ (k : Nat) (x : CoreId × Nat), (e.stateAt k).held = some x →
      ∃ k_rel, k ≤ k_rel ∧ k_rel ≤ k + maxDelay ∧
        (e.stateAt k_rel).held = some x ∧ (e.stateAt (k_rel + 1)).held ≠ some x
  | 0, x, hx => by
    rw [TicketLockExecution.stateAt_zero, hInit] at hx
    exact absurd hx (by simp [TicketLockState.unheld])
  | k + 1, x, hx => by
    by_cases hPrev : (e.stateAt k).held = some x
    · obtain ⟨k_rel, h₁, h₂, h₃, h₄⟩ := hFair.holder_releases hInit k x hPrev
      have hNe : k_rel ≠ k := by
        rintro rfl; exact h₄ hx
      exact ⟨k_rel, by omega, by omega, h₃, h₄⟩
    · exact hFair.release_fairness (k + 1) x (by omega) hx (by simpa using hPrev)

/-- Over any stretch of an execution, a waiter stays waiting or is admitted
somewhere in it. -/
theorem TicketLockExecution.waiter_persists_or_admitted (e : TicketLockExecution)
    {c : CoreId} {t : Nat} {k : Nat} (hp : (c, t) ∈ (e.stateAt k).pending) :
    ∀ n, (c, t) ∈ (e.stateAt (k + n)).pending ∨
      ∃ i, i ≤ n ∧ (e.stateAt (k + i)).held = some (c, t)
  | 0 => .inl hp
  | n + 1 => by
    rcases e.waiter_persists_or_admitted hp n with hn | ⟨i, hi, hAdm⟩
    · rcases e.stateAt_succ_cases (k + n) with hEq | ⟨op, hEq⟩
      · left; rw [← Nat.add_assoc, hEq]; exact hn
      · rcases TicketLockState.kernelStep_waiter_persists_or_admitted
            (e.stateAt_wf (k + n)) hn op with h' | h'
        · left; rw [← Nat.add_assoc, hEq]; exact h'
        · right; exact ⟨n + 1, Nat.le_refl _, by rw [← Nat.add_assoc, hEq]; exact h'⟩
    · exact .inr ⟨i, by omega, hAdm⟩

/-- **Ticket-lock admission in steps.**  Under release fairness, from an
`unheld` start, a core waiting at step `k` with ticket `t` holds the lock at a
step `k_admit` within `(t - serving) × (maxDelay + 1)` steps of `k`, and it
waited through exactly `t - serving` critical sections, at most
`numCores - 1` of them.

Each round of the induction is one critical section: the current holder
releases within `maxDelay` steps (`FairTrace.holder_releases`), its release
raises `serving` by one (`kernelStep_serving_of_holder_changes`), and the waiter
is then admitted or still waiting one ticket closer.  A waiter is never
dropped from the queue (`kernelStep_waiter_persists_or_admitted`). -/
theorem ticketLock_admission
    (e : TicketLockExecution) (maxDelay : Nat) (hFair : e.FairTrace maxDelay)
    (hInit : e.initial = TicketLockState.unheld)
    (c : CoreId) (t k : Nat) (hp : (c, t) ∈ (e.stateAt k).pending) :
    ∃ k_admit, k ≤ k_admit ∧
      k_admit ≤ k + (t - (e.stateAt k).serving) * (maxDelay + 1) ∧
      (e.stateAt k_admit).held = some (c, t) ∧
      (e.stateAt k_admit).serving - (e.stateAt k).serving = t - (e.stateAt k).serving ∧
      t - (e.stateAt k).serving ≤ numCores - 1 := by
  suffices hMain : ∀ d k, (c, t) ∈ (e.stateAt k).pending → t - (e.stateAt k).serving ≤ d →
      ∃ k_admit, k ≤ k_admit ∧ k_admit ≤ k + d * (maxDelay + 1) ∧
        (e.stateAt k_admit).held = some (c, t) by
    obtain ⟨k_admit, h₁, h₂, h₃⟩ := hMain _ k hp (Nat.le_refl _)
    have hServ := (e.stateAt_wf k_admit).2.2.1
    have hAt := (TicketLockState.holderTicketIsServing_iff _).mp hServ (c, t) h₃
    exact ⟨k_admit, h₁, h₂, h₃, by simp only at hAt; omega,
      TicketLockState.wf_waiter_ahead_bounded (e.stateAt_wf k) hp⟩
  intro d
  induction d with
  | zero =>
    intro k hp hd
    have := TicketLockState.wf_pendingInRange (e.stateAt_wf k) (c, t) hp
    simp only at this
    omega
  | succ d ih =>
    intro k hp hd
    obtain ⟨x, hx⟩ := TicketLockState.wf_held_of_pending (e.stateAt_wf k) hp
    obtain ⟨k_rel, hk₁, hk₂, hRelHeld, hRelGone⟩ := hFair.holder_releases hInit k x hx
    have hServK := TicketLockState.wf_holderTicketIsServing (e.stateAt_wf k) x hx
    have hServRel := TicketLockState.wf_holderTicketIsServing (e.stateAt_wf k_rel) x hRelHeld
    -- The release step: the holder changes, so it is a kernel step that raised `serving`.
    have hServNext : (e.stateAt (k_rel + 1)).serving = (e.stateAt k).serving + 1 := by
      rcases e.stateAt_succ_cases k_rel with hEq | ⟨op, hEq⟩
      · exact absurd (hEq ▸ hRelHeld) hRelGone
      · rw [hEq] at hRelGone ⊢
        rw [TicketLockState.kernelStep_serving_of_holder_changes hRelHeld op hRelGone]
        omega
    have hStretch := e.waiter_persists_or_admitted hp (k_rel + 1 - k)
    rw [show k + (k_rel + 1 - k) = k_rel + 1 by omega] at hStretch
    rcases hStretch with hStill | ⟨i, hi, hAdm⟩
    · obtain ⟨k_admit, h₁, h₂, h₃⟩ := ih (k_rel + 1) hStill (by omega)
      refine ⟨k_admit, by omega, ?_, h₃⟩
      rw [Nat.succ_mul]
      omega
    · refine ⟨k + i, by omega, ?_, hAdm⟩
      rw [Nat.succ_mul]
      omega

/-- **Ticket-lock admission in cycles.**  Under a per-critical-section ceiling of
`tCs` cycles, the admission of `ticketLock_admission` comes within
`(t - serving) × (maxDelay + 1) × tCs` cycles of the waiting step. -/
theorem ticketLock_admitted_within_cycle_budget
    (e : TicketLockExecution) (maxDelay tCs : Nat) (hFair : e.FairTrace maxDelay)
    (hInit : e.initial = TicketLockState.unheld)
    (c : CoreId) (t k : Nat) (hp : (c, t) ∈ (e.stateAt k).pending)
    (hCost : e.BoundedCriticalSection tCs) :
    ∃ k_admit, k ≤ k_admit ∧ (e.stateAt k_admit).held = some (c, t) ∧
      e.elapsed k k_admit ≤ (t - (e.stateAt k).serving) * (maxDelay + 1) * tCs := by
  obtain ⟨k_admit, h₁, h₂, h₃, -⟩ := ticketLock_admission e maxDelay hFair hInit c t k hp
  refine ⟨k_admit, h₁, h₃, ?_⟩
  calc e.elapsed k k_admit ≤ (k_admit - k) * tCs := elapsedBetween_le e.stepCost tCs hCost k k_admit
    _ ≤ (t - (e.stateAt k).serving) * (maxDelay + 1) * tCs :=
        Nat.mul_le_mul_right tCs (by omega)

/-- **The cycle bound is the step bound at unit cost.**  With every interval
costing one cycle, `ticketLock_admitted_within_cycle_budget` gives back the step
figure of `ticketLock_admission`, so the denomination traded nothing away. -/
theorem ticketLock_cycle_budget_at_unit_cost
    (e : TicketLockExecution) (maxDelay : Nat) (hFair : e.FairTrace maxDelay)
    (hInit : e.initial = TicketLockState.unheld)
    (c : CoreId) (t k : Nat) (hp : (c, t) ∈ (e.stateAt k).pending)
    (hUnit : e.stepCost = fun _ => 1) :
    ∃ k_admit, k ≤ k_admit ∧ (e.stateAt k_admit).held = some (c, t) ∧
      k_admit - k ≤ (t - (e.stateAt k).serving) * (maxDelay + 1) := by
  obtain ⟨k_admit, h₁, h₂, h₃⟩ := ticketLock_admitted_within_cycle_budget e maxDelay 1 hFair
    hInit c t k hp (fun k => by rw [hUnit]; exact Nat.le_refl 1)
  refine ⟨k_admit, h₁, h₂, ?_⟩
  have hGe : (k_admit - k) * 1 ≤ e.elapsed k k_admit :=
    elapsedBetween_ge e.stepCost 1 (fun k => by rw [hUnit]; exact Nat.le_refl 1) k k_admit
  rw [Nat.mul_one] at h₃
  omega

end SeLe4n.Kernel.Concurrency
