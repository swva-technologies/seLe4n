-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

/-! # A one-core EDF model over seL4-MCS refills

A model, not kernel code: nothing in the kernel imports it.  It asks whether
earliest-deadline-first scheduling over seL4-MCS's sporadic refills
(`SchedContext/Budget.lean`) makes "a context receives its budget in every
window" a theorem, on one core, with domain slices.

Each context holds its refills as the kernel does, read here over `Nat`
(`Srv`): the head refill being consumed (`head` ticks from `start`) and the
pending refills behind it.  The refill operations are the kernel's, read over
`Nat` (`Refinement.lean` proves each equal to the kernel's function):

- `Srv.charge`: one tick charged (`refill_budget_check` of one tick, with
  `schedule_used`), as seL4-MCS charges a **sporadic** context: the head is
  not moved to the run's start first;
- `Srv.release`: a used-up head replaced by the first pending refill once it
  is released (`releaseReadyHead`);
- `Srv.unblock`: the head moved to now and the refills it overlaps merged in
  (`refill_unblock_check`), which a sporadic context runs when it wakes.

The model adds one field the kernel does not have, the deadline, and its
rule: a head made by a release has deadline `time + period` of the refill it
came from; a head moved by a wake has deadline `now + period`.  A charge never
moves it.  Each tick the selector runs an eligible context of the slot's
domain with the earliest deadline, ties broken by the adversary; which
contexts block and wake is the adversary's too. -/

namespace SeLe4n.Kernel.EdfModel

/-- A refill: `amount` ticks released at `time`. -/
structure Refill where
  /-- The ticks it holds. -/
  amount : Nat
  /-- When it is released. -/
  time : Nat

/-- A context's fixed configuration. -/
structure Config where
  /-- The budget, in ticks per period. -/
  budget : Nat
  /-- The period, in ticks. -/
  period : Nat
  /-- The most refills the context may hold, its head among them (seL4-MCS's
  `scRefillMax`). -/
  limit : Nat
  /-- The domain the context's threads run in. -/
  domain : Nat

/-- A context's state: its refills, its deadline and whether its thread is
ready. -/
structure Srv where
  /-- The head refill's remaining ticks (the kernel's `budgetRemaining`). -/
  head : Nat
  /-- The head refill's start (the kernel's `periodStart`). -/
  start : Nat
  /-- The pending refills, oldest first (the kernel's `replenishments`). -/
  pend : List Refill
  /-- The deadline the selector orders by. -/
  deadline : Nat
  /-- Whether the context's thread is ready to run. -/
  ready : Bool

/-- The sum of the refills' amounts. -/
def sumAmounts : List Refill → Nat
  | [] => 0
  | r :: rs => r.amount + sumAmounts rs

/-- seL4-MCS's `schedule_used` over `Nat`: the used refill `u` is merged into
the last pending one when it touches it, added behind it when the refills are
not at their limit, and otherwise merged into the last, which moves later so
the two are adjacent. -/
def scheduleUsed (full : Bool) (u : Refill) : List Refill → List Refill
  | [] => [u]
  | [l] =>
    if u.time ≤ l.time + l.amount then [⟨l.amount + u.amount, l.time⟩]
    else if full then [⟨l.amount + u.amount, u.time - l.amount⟩]
    else [l, u]
  | x :: y :: rest => x :: scheduleUsed full u (y :: rest)

/-- How many refills the context holds, its head among them. -/
def Srv.size (s : Srv) : Nat := (if 0 < s.head then 1 else 0) + s.pend.length

/-- One tick charged to the head, as seL4-MCS charges a sporadic context: the
tick is scheduled one period after the head's start; a head of one tick is
used up, a larger one keeps the rest from one tick later. -/
def Srv.charge (c : Config) (s : Srv) : Srv :=
  if s.head = 0 then s
  else if s.head ≤ 1 then
    { s with head := 0,
             pend := scheduleUsed (decide (c.limit ≤ s.pend.length))
               ⟨1, s.start + c.period⟩ s.pend }
  else
    { s with head := s.head - 1, start := s.start + 1,
             pend := scheduleUsed (decide (c.limit ≤ 1 + s.pend.length))
               ⟨1, s.start + c.period⟩ s.pend }

/-- The release of a used-up head at `now`: the first pending refill, once
released, becomes the head, with deadline one period after its time. -/
def Srv.release (c : Config) (now : Nat) (s : Srv) : Srv :=
  if s.head = 0 then
    match s.pend with
    | r :: rest =>
      if r.time ≤ now then
        { s with head := r.amount, start := r.time, pend := rest,
                 deadline := r.time + c.period }
      else s
    | [] => s
  else s

/-- `refill_unblock_check`'s merge over `Nat`: while the first pending refill
is released by the head's end, it joins the head.  Returns the head's amount
and the refills left. -/
def mergeHead (start : Nat) : Nat → List Refill → Nat × List Refill
  | h, [] => (h, [])
  | h, r :: rest =>
    if r.time ≤ start + h then mergeHead start (h + r.amount) rest else (h, r :: rest)

/-- Whether a wake at `now` moves the head: it holds budget and has started. -/
def Srv.moves (now : Nat) (s : Srv) : Prop := 0 < s.head ∧ s.start ≤ now

instance (now : Nat) (s : Srv) : Decidable (s.moves now) := by
  unfold Srv.moves; infer_instance

/-- `refill_unblock_check` at `now`: a head that holds budget and has started
is moved to `now`, and the refills it overlaps merge into it. -/
def Srv.unblock (now : Nat) (s : Srv) : Srv :=
  if s.moves now then
    { s with head := (mergeHead now s.head s.pend).1, start := now,
             pend := (mergeHead now s.head s.pend).2 }
  else s

/-- A wake at `now`: the thread is ready, and a head that moves takes the
deadline one period from now.  A thread already ready is unchanged. -/
def Srv.wake (c : Config) (now : Nat) (s : Srv) : Srv :=
  if s.ready then s
  else if s.moves now then
    { s.unblock now with ready := true, deadline := now + c.period }
  else { s with ready := true }

/-- A block: the thread is not ready. -/
def Srv.block (s : Srv) : Srv := { s with ready := false }

/-- The adversary's choice for one context at one tick: ready or not. -/
def Srv.setReady (c : Config) (now : Nat) (want : Bool) (s : Srv) : Srv :=
  if want then s.wake c now else s.block

/-- A context may run in a slot of domain `dom`: ready, with budget, in the
domain. -/
def Srv.eligible (c : Config) (dom : Nat) (s : Srv) : Prop :=
  s.ready = true ∧ 0 < s.head ∧ c.domain = dom

/-- The EDF selector's answer `p` over the contexts `σ` in a slot of domain
`dom`: no context when none is eligible, otherwise an eligible one whose
deadline is no later than any eligible one's.  Ties are the adversary's. -/
def EdfPick {n : Nat} (cfg : Fin n → Config) (dom : Nat) (σ : Fin n → Srv) :
    Option (Fin n) → Prop
  | none => ∀ j, ¬ (σ j).eligible (cfg j) dom
  | some i => (σ i).eligible (cfg i) dom ∧
      ∀ j, (σ j).eligible (cfg j) dom → (σ i).deadline ≤ (σ j).deadline

/-- One context's state after the tick: charged when it ran, then released at
the next time. -/
def Srv.afterTick (c : Config) (now : Nat) (ran : Bool) (s : Srv) : Srv :=
  (if ran then s.charge c else s).release c (now + 1)

/-- A run of the model: at each time, the state after the releases of that
time (`state`), the adversary's ready choices (`want`), and the selector's
answer (`pick`) over the contexts after those choices. -/
structure Run (n : Nat) (cfg : Fin n → Config) (slot : Nat → Nat) where
  /-- The contexts at each time, after that time's releases. -/
  state : Nat → Fin n → Srv
  /-- The adversary's ready choices at each time. -/
  want : Nat → Fin n → Bool
  /-- The context the selector runs at each time. -/
  pick : Nat → Option (Fin n)
  /-- The selector's answer is EDF's over the contexts after the choices. -/
  pick_edf : ∀ t, EdfPick cfg (slot t)
    (fun j => (state t j).setReady (cfg j) t (want t j)) (pick t)
  /-- Each tick charges the context run, then releases at the next time. -/
  step : ∀ t j, state (t + 1) j =
    ((state t j).setReady (cfg j) t (want t j)).afterTick (cfg j) t
      (decide (pick t = some j))

/-- The contexts at time `t` after the adversary's ready choices. -/
def Run.woken {n : Nat} {cfg : Fin n → Config} {slot : Nat → Nat} (R : Run n cfg slot)
    (t : Nat) (j : Fin n) : Srv :=
  (R.state t j).setReady (cfg j) t (R.want t j)

/-- How many ticks in `[a, b)` the run gives context `j`. -/
def Run.ticks {n : Nat} {cfg : Fin n → Config} {slot : Nat → Nat} (R : Run n cfg slot)
    (j : Fin n) (a b : Nat) : Nat :=
  ((List.range' a (b - a)).filter (fun t => decide (R.pick t = some j))).length

/-- A configuration the model covers: a positive budget no larger than a
positive period. -/
def Config.valid (c : Config) : Prop := 0 < c.budget ∧ c.budget ≤ c.period

/-- The refills' shape every operation keeps: they hold the budget once, every
pending amount is positive, the pending refills start after the head ends and
do not overlap one another, a head was released by now, and a head belongs to
a window `[α, α + period)` that opened at or before its start, with its start
and remainder within the budget of that window. -/
structure Srv.Inv (c : Config) (now : Nat) (s : Srv) : Prop where
  /-- The head and the pending refills hold the budget. -/
  conserved : s.head + sumAmounts s.pend = c.budget
  /-- Every pending refill holds time. -/
  positive : ∀ r ∈ s.pend, 0 < r.amount
  /-- Every pending refill starts after the head ends. -/
  afterHead : ∀ r ∈ s.pend, s.start + s.head ≤ r.time
  /-- The pending refills do not overlap and are in order. -/
  ordered : s.pend.Pairwise (fun r r' => r.time + r.amount ≤ r'.time)
  /-- A head with budget has started by now. -/
  started : 0 < s.head → s.start ≤ now
  /-- A head with budget belongs to the window its deadline closes. -/
  window : 0 < s.head → ∃ α, s.deadline = α + c.period ∧ α ≤ s.start ∧
    s.start + s.head ≤ α + c.budget

/-- The demand bound: the most ticks a context of budget `q` and period `p` can
be owed, with deadlines inside an interval of length `l`, by windows that open
inside it. -/
def dbf (q p l : Nat) : Nat := if l < p then 0 else q * (l / p) + (l % p + q - p)

/-- The supply bound: the fewest slots a domain with `s` slots in every cycle
of `cyc` receives in an interval of length `l`, when its slots are one block
per cycle. -/
def sbf (s cyc l : Nat) : Nat := s * (l / cyc) + (l % cyc + s - cyc)

/-- How many times in `[a, a + l)` the slot function gives domain `d`. -/
def slotCount (slot : Nat → Nat) (d a l : Nat) : Nat :=
  ((List.range' a l).filter (fun t => decide (slot t = d))).length

/-- A slot function gives domain `d` at least the supply bound of `s` slots per
cycle of `cyc`, in every interval. -/
def SupplyBound (slot : Nat → Nat) (d s cyc : Nat) : Prop :=
  ∀ a l, sbf s cyc l ≤ slotCount slot d a l

/-- The domain schedule of one block per domain: slot `t` is domain `d`'s when
`t mod cyc` lies in `[off, off + s)`, and otherwise another domain's. -/
def blockSlot (d off s cyc other : Nat) (t : Nat) : Nat :=
  if off ≤ t % cyc ∧ t % cyc < off + s then d else other

/-- Admission for domain `d`, as a premise: every context of the domain has a
period that is a whole multiple `m j` of the cycle, and the budgets' shares sum
to at most the domain's share `s / cyc`, over a common multiple `M` of the
`m j` (`Σ q_j / (m_j · cyc) ≤ s / cyc`, multiplied through by `M · cyc`). -/
structure Admitted {n : Nat} (cfg : Fin n → Config) (d s cyc : Nat) where
  /-- Each context's period over the cycle. -/
  mult : Fin n → Nat
  /-- The common multiple. -/
  M : Nat
  /-- The common multiple is positive. -/
  M_pos : 0 < M
  /-- Each context of the domain has a period that is its multiple of the
  cycle. -/
  period_eq : ∀ j, (cfg j).domain = d → (cfg j).period = mult j * cyc
  /-- Each multiple is positive and divides `M`. -/
  mult_dvd : ∀ j, (cfg j).domain = d → 0 < mult j ∧ mult j ∣ M
  /-- The shares fit the domain's. -/
  sum_le : ((List.finRange n).filter (fun j => decide ((cfg j).domain = d))).foldr
    (fun j acc => (cfg j).budget * (M / mult j) + acc) 0 ≤ s * M

end SeLe4n.Kernel.EdfModel
