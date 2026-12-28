-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.SchedulingPoint

/-! # Steps that keep the ledger, chained through their results

Most kernel steps record no physical write: they keep the ledger
(`physicalWrites`) and its drained flag.  For a step that returns a state the
two field lemmas are simp lemmas; for a step that may refuse
(`Except KernelError …`) they take the step's `.ok` equation, and each is
registered as an alternative of `ledger_step`, which rewrites a goal
`s.f = t.f` across one such equation found among the hypotheses.
`ledger_close` closes a field goal by simp, the registered steps and `rfl`;
`ledger_ok h` closes one by cases on the branches of `h`. -/

namespace SeLe4n.Kernel.LedgerKept

open SeLe4n.Model

/-- Rewrites a ledger-field goal across one `.ok` equation among the
hypotheses; each refusable step that keeps the ledger adds an alternative. -/
syntax "ledger_step" : tactic
macro_rules | `(tactic| ledger_step) => `(tactic| fail "no ledger step applies")

/-- A state taken out of a pair is the pair's first component. -/
theorem fst_physicalWrites {α : Type} {p : SystemState × α} {a : SystemState} {b : α}
    (h : p = (a, b)) : a.physicalWrites = p.1.physicalWrites := by subst h; rfl

/-- A state taken out of a pair is the pair's first component. -/
theorem fst_physicalWritesDrained {α : Type} {p : SystemState × α} {a : SystemState} {b : α}
    (h : p = (a, b)) : a.physicalWritesDrained = p.1.physicalWritesDrained := by subst h; rfl

macro_rules | `(tactic| ledger_step) => `(tactic| first
  | refine Eq.trans (fst_physicalWrites (by assumption)) ?_
  | refine Eq.trans (fst_physicalWritesDrained (by assumption)) ?_)

/-- Closes a ledger-field goal: simp with the field lemmas, then the
registered steps across the hypotheses' `.ok` equations, then `rfl`. -/
macro "ledger_close" : tactic => `(tactic| (repeat' (first | rfl | ledger_step | simp | split)))

/-- Closes a ledger-field goal over a step's branches. -/
macro "ledger_pure" : tactic => `(tactic| ((repeat' split) <;> ledger_close))

/-- Closes a ledger-field goal from a refusable step's `.ok` equation `h`,
by cases on its branches; a step that only calls another refusable step closes
by that step's lemma. -/
macro "ledger_ok " h:ident : tactic => `(tactic| ((try simp only [Except.map] at $h:ident) <;> (repeat' split at $h:ident) <;>
  first | (cases $h:ident; done) | (cases $h:ident; ledger_close; done) | (ledger_close; done)))

end SeLe4n.Kernel.LedgerKept
