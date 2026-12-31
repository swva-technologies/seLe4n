-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Scheduler.Invariant
import SeLe4n.Kernel.Concurrency.Sgi
import SeLe4n.Kernel.Scheduler.IdleThread
import SeLe4n.Kernel.Scheduler.RunQueueLinkFrame


namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (bootCoreId CoreId SgiKind)

-- ============================================================================
-- Z4-C: Budget eligibility predicate
-- ============================================================================

/-- Z4-C: Check whether a thread has sufficient CBS budget to be scheduled.

For unbound threads (legacy mode), returns `true` — they use the existing
`timeSlice` mechanism and are always budget-eligible. For SchedContext-bound
threads, returns `true` only if `budgetRemaining > 0`.

Fail-closed: missing SchedContext → insufficient budget (defense-in-depth;
unreachable under `schedContextStoreConsistent` invariant). -/
def hasSufficientBudget (st : SystemState) (tcb : TCB) : Bool :=
  match tcb.schedContextBinding with
  | .unbound => true
  | .bound scId | .donated scId _ =>
    -- AN10-B (DEF-AK7-F.reader.hygiene): typed-helper migration.
    match st.getSchedContext? scId with
    | some sc => sc.budgetRemaining.isPositive
    | none    => false

/-- Z4-C: Unbound threads always have sufficient budget. -/
theorem hasSufficientBudget_unbound (st : SystemState) (tcb : TCB)
    (h : tcb.schedContextBinding = .unbound) :
    hasSufficientBudget st tcb = true := by
  simp [hasSufficientBudget, h]

/-- The priority a thread's run-queue re-entry is made at (budget refill,
yield, bind): its own.  A lookup failure, unreachable under
`crossSubsystemInvariant`, falls back to the lowest priority (seL4's
`seL4_MinPrio`). -/
@[inline] def resolveInsertPriority (st : SystemState) (tid : SeLe4n.ThreadId) :
    SeLe4n.Priority :=
  match st.getTcb? tid with
  | some tcb => tcb.priority
  | none     => ⟨0⟩

-- ============================================================================
-- Per-core thread selection
-- ============================================================================

/-- The scheduling key of a thread: its priority and its domain, the two words
the ready queue files it under.  A scheduling context carries neither, as in
seL4 (`tcb->tcbPriority`, `tcb->tcbDomain`). -/
@[inline] def _root_.SeLe4n.Model.TCB.schedKey (t : TCB) : SeLe4n.Priority × SeLe4n.DomainId :=
  (t.priority, t.domain)

/-- **Core `c`'s selection, as a thread word** (seL4's `chooseThread`): the head
of the highest non-empty ready queue of `c`'s active domain, read off the
domain's priority bitmap in constant time (`RunQueueEnds.pick`), where that
thread holds budget, and `0` otherwise.  A head without budget is not selected;
the scheduling point takes it off the queue (`parkUnfundedHeadOnCore`), so it
stands before the threads behind it for one entry at most. -/
def chooseThreadEffectiveOnCoreCode (st : SystemState) (c : CoreId) : UInt64 :=
  let dom := st.scheduler.activeDomainOnCore c
  let k := (st.scheduler.runQueueEndsOnCore c).pick dom
  if k = 0 then 0 else
    match st.getTcb? ⟨k⟩ with
    | some tcb => if tcb.domain = dom ∧ hasSufficientBudget st tcb = true then k else 0
    | none => 0

set_option compiler.extract_closed false in
/-- Core `c`'s selection: the thread `chooseThreadEffectiveOnCoreCode` names, if
any.  A pure read of `c`'s ready-queue ends and active domain and of the picked
thread's TCB and scheduling context; it never refuses. -/
noncomputable def chooseThreadEffectiveOnCore (st : SystemState) (c : CoreId) :
    Except KernelError (Option SeLe4n.ThreadId) :=
  if chooseThreadEffectiveOnCoreCode st c = 0 then .ok none
  else .ok (some ⟨chooseThreadEffectiveOnCoreCode st c⟩)

theorem chooseThreadEffectiveOnCore_eq_code (st : SystemState) (c : CoreId) :
    chooseThreadEffectiveOnCore st c =
      if chooseThreadEffectiveOnCoreCode st c = 0 then .ok none
      else .ok (some ⟨chooseThreadEffectiveOnCoreCode st c⟩) := rfl

/-- Core `c`'s selection names a thread the store holds, in `c`'s active domain,
with budget. -/
theorem chooseThreadEffectiveOnCoreCode_ne_zero {st : SystemState} {c : CoreId} {k : UInt64}
    (hk : k ≠ 0) (h : chooseThreadEffectiveOnCoreCode st c = k) :
    k = (st.scheduler.runQueueEndsOnCore c).pick (st.scheduler.activeDomainOnCore c) ∧
    ∃ tcb, st.getTcb? ⟨k⟩ = some tcb ∧ tcb.domain = st.scheduler.activeDomainOnCore c ∧
      hasSufficientBudget st tcb = true := by
  unfold chooseThreadEffectiveOnCoreCode at h
  dsimp only at h
  split at h
  · exact absurd h.symm hk
  · split at h
    · rename_i tcb hT
      split at h
      · rename_i hE; subst h; exact ⟨rfl, tcb, hT, hE⟩
      · exact absurd h.symm hk
    · exact absurd h.symm hk

/-- The thread at the head of core `c`'s highest ready queue in the active
domain, as its word, where it holds no budget; `0` otherwise. -/
def unfundedHeadCodeOnCore (st : SystemState) (c : CoreId) : UInt64 :=
  let k := (st.scheduler.runQueueEndsOnCore c).pick (st.scheduler.activeDomainOnCore c)
  if k = 0 then 0 else
    match st.getTcb? ⟨k⟩ with
    | some tcb => if hasSufficientBudget st tcb then 0 else k
    | none => 0

/-- **The end of a scheduling point that selected nothing.**  With no unfunded
thread at the head of core `c`'s queue the decision is final and `c`'s flag is
cleared.  Otherwise that thread leaves the queue, as seL4's `postpone` moves one
to the release queue (its refill places it again), and `c`'s flag stays up: the
core owes itself the decision over what stood behind it.  One thread a
scheduling point, so the work is constant however many unfunded threads a user
program has queued. -/
def parkUnfundedHeadOnCore (st : SystemState) (c : CoreId) : SystemState :=
  let k := unfundedHeadCodeOnCore st c
  if k = 0 then st.clearReschedulePendingOnCore c
  else (st.runRemoveOnCore c ⟨k⟩).markReschedulePendingOnCore c

/-- The two outcomes of `parkUnfundedHeadOnCore`. -/
theorem parkUnfundedHeadOnCore_cases (st : SystemState) (c : CoreId) :
    parkUnfundedHeadOnCore st c = st.clearReschedulePendingOnCore c ∨
      ∃ t, parkUnfundedHeadOnCore st c =
        (st.runRemoveOnCore c t).markReschedulePendingOnCore c := by
  unfold parkUnfundedHeadOnCore
  dsimp only
  split
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

/-- WS-H12c/H-03/V5-D: Save the outgoing (current) thread's machine registers into
its TCB `registerContext` field. If no thread is current, returns the state
unchanged. This is an internal helper used inline by `schedule`.

V5-D (M-DEF-4): When `current = some tid` but the TCB lookup fails (non-TCB
object or missing ObjId), the state is returned unchanged — the save is silently
dropped. Under `currentThreadValid` (part of `schedulerInvariantBundle`), this
branch is unreachable: the invariant guarantees the current thread resolves to
a valid TCB. The `saveOutgoingContextChecked` variant below provides an explicit
success indicator for callers that need to detect this (unreachable) failure. -/
noncomputable def saveOutgoingContext (st : SystemState) : SystemState :=
  match (st.scheduler.currentOnCore bootCoreId) with
  | none => st
  | some outTid =>
      -- One TCB rewritten in place through the lookup that is its own witness.
      st.updateTcb outTid fun outTcb => { outTcb with registerContext := st.machine.regs }

/-- V5-D (M-DEF-4): Checked variant of `saveOutgoingContext` that returns a
    success indicator. Returns `(state, true)` on successful save (or no current
    thread), `(state, false)` when the current thread's TCB lookup fails.

    Under `currentThreadValid`, the `false` branch is unreachable. This variant
    exists for defense-in-depth: callers at API boundaries can assert on the
    success flag to surface invariant violations early. -/
noncomputable def saveOutgoingContextChecked (st : SystemState) : SystemState × Bool :=
  match (st.scheduler.currentOnCore bootCoreId) with
  | none => (st, true)
  | some outTid =>
      match st.getTcbWitnessed? outTid with
      | some ⟨outTcb, h⟩ =>
          (st.rewriteObject outTid.toObjId
              (.tcb { outTcb with registerContext := st.machine.regs })
              (SystemState.rewriteAdmissible_tcb h _),
           true)
      | none => (st, false)

/-- AI3-C (L-09): Under `currentThreadValid`, `saveOutgoingContext` always succeeds.
The silent-return-on-TCB-miss path (line 495) is unreachable because
`currentThreadValid` guarantees the current thread resolves to a TCB.

This theorem formally proves the unreachability, making the design decision
explicit: the unchecked variant is safe under invariants, and the checked
variant (`saveOutgoingContextChecked`) provides defense-in-depth at API
boundaries.

Design rationale for keeping `SystemState` return type (not `Except`):
- 20+ preservation theorems unfold `saveOutgoingContext` by name
- The unreachability proof below provides equivalent formal assurance
- `saveOutgoingContextChecked` at API boundaries catches any invariant violation -/
theorem saveOutgoingContext_always_succeeds_under_currentThreadValid
    (st : SystemState)
    (hCTV : currentThreadValid st) :
    (saveOutgoingContextChecked st).2 = true := by
  unfold saveOutgoingContextChecked currentThreadValid at *
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none => rfl
  | some outTid =>
    simp only [hCur] at hCTV
    obtain ⟨tcb, hTcb⟩ := hCTV
    -- `currentThreadValid` is stated over the store; the transition reads
    -- through the witnessed `getTcb?`, so the witness crosses by the accessor's
    -- own iff and the witnessed lookup's equation.
    simp only [SystemState.getTcbWitnessed?_eq_some
      ((SystemState.getTcb?_eq_some_iff st outTid tcb).mpr hTcb)]

/-- V5-D: The checked variant agrees with the unchecked variant on the state component. -/
theorem saveOutgoingContextChecked_fst_eq (st : SystemState) :
    (saveOutgoingContextChecked st).1 = saveOutgoingContext st := by
  unfold saveOutgoingContextChecked saveOutgoingContext
  cases (st.scheduler.currentOnCore bootCoreId) with
  | none => rfl
  | some outTid =>
      -- Two-way on the accessor both sides read, through the witnessed lookup's
      -- two equations and the typed update's two.
      cases h : st.getTcb? outTid with
      | none =>
          simp only [SystemState.getTcbWitnessed?_eq_none h, SystemState.updateTcb_eq_self_of_none h]
      | some t =>
          simp only [SystemState.getTcbWitnessed?_eq_some h, SystemState.updateTcb_eq_of_some h]
          rfl

/-- WS-H12c/H-03/V5-E: Restore the incoming thread's register context into the
machine register file. If the incoming TCB is not found, returns the state
unchanged (unreachable under `currentThreadValid`).

V5-E (M-DEF-5): When the TCB lookup fails, the restore is silently skipped.
Under `currentThreadValid`, this branch is unreachable. The checked variant
`restoreIncomingContextChecked` provides an explicit success indicator. -/
noncomputable def restoreIncomingContext (st : SystemState) (tid : SeLe4n.ThreadId) : SystemState :=
  match st.getTcb? tid with
  | some inTcb =>
      { st with machine := st.machine.setRegsOnCore bootCoreId inTcb.registerContext }
  | none => st

/-- V5-E (M-DEF-5): Checked variant of `restoreIncomingContext` that returns a
    success indicator. Returns `(state, true)` on successful restore,
    `(state, false)` when the thread's TCB lookup fails.

    Under `currentThreadValid`, the `false` branch is unreachable. -/
noncomputable def restoreIncomingContextChecked (st : SystemState)
    (tid : SeLe4n.ThreadId) : SystemState × Bool :=
  match st.getTcb? tid with
  | some inTcb =>
      ({ st with machine := st.machine.setRegsOnCore bootCoreId inTcb.registerContext }, true)
  | none => (st, false)

/-- V5-E: The checked variant agrees with the unchecked variant on the state component. -/
theorem restoreIncomingContextChecked_fst_eq (st : SystemState)
    (tid : SeLe4n.ThreadId) :
    (restoreIncomingContextChecked st tid).1 = restoreIncomingContext st tid := by
  unfold restoreIncomingContextChecked restoreIncomingContext
  cases h : st.getTcb? tid with
  | none => simp_all
  | some _ => simp_all

-- ============================================================================
-- WS-SM SM5.I — per-core context restore (writes the *operated* core's bank)
-- ============================================================================

/-- WS-SM SM5.I (per-core register banks): restore `tid`'s register context into
**core `c`'s** register bank.  The per-core analogue of `restoreIncomingContext`
(which writes the boot core's bank via the SM5.I `MachineState.regs` accessor);
the per-core scheduler dispatch (`switchToThreadOnCore`, `scheduleEffectiveOnCore`,
`dispatchIdleOnCore`) uses this so each core's bank holds its **own** current
thread's context — the substance behind the `∀ c` `contextMatchesCurrentOnCore`
invariant (a dispatch on core `c` touches only `c`'s bank, leaving every sibling
core's bank framed). -/
noncomputable def restoreIncomingContextOnCore (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : SystemState :=
  match st.getTcb? tid with
  | some inTcb =>
      { st with machine := st.machine.setRegsOnCore c inTcb.registerContext }
  | none => st

/-- WS-ZA ZA4: **the compiled restore.**  The incoming thread's words are
written into the file the core's bank already owns (`modifyRegsOnCore`,
`RegisterFile.overwriteWith`) rather than the bank taking the thread's file:
a file both held would be shared, and the next trap's save into either
(`InFlightContext.snapshotInto`) would copy it. -/
def restoreIncomingContextOnCoreImpl (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : SystemState :=
  match st.getTcb? tid with
  | some inTcb =>
      let m := st.machine.modifyRegsOnCore c (SeLe4n.RegisterFile.overwriteWith inTcb.registerContext)
      { st with machine := m }
  | none => st

@[csimp] theorem restoreIncomingContextOnCore_eq_impl :
    @restoreIncomingContextOnCore = @restoreIncomingContextOnCoreImpl := by
  funext st c tid
  unfold restoreIncomingContextOnCore restoreIncomingContextOnCoreImpl
  split
  · simp only [MachineState.modifyRegsOnCore_eq, SeLe4n.RegisterFile.overwriteWith_eq]
  · rfl

/-- WS-SM SM5.I: the per-core restore leaves the scheduler unchanged. -/
@[simp] theorem restoreIncomingContextOnCore_scheduler (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : (restoreIncomingContextOnCore st c tid).scheduler = st.scheduler := by
  unfold restoreIncomingContextOnCore; split <;> rfl

/-- WS-SM SM5.I: the per-core restore leaves the object store unchanged. -/
@[simp] theorem restoreIncomingContextOnCore_objects (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : (restoreIncomingContextOnCore st c tid).objects = st.objects := by
  unfold restoreIncomingContextOnCore; split <;> rfl

/-- WS-SM SM5.I: the per-core restore frames every thread's TCB resolution. -/
theorem restoreIncomingContextOnCore_getTcb? (st : SystemState) (c : CoreId)
    (tid t : SeLe4n.ThreadId) : (restoreIncomingContextOnCore st c tid).getTcb? t = st.getTcb? t := by
  unfold SystemState.getTcb?; rw [restoreIncomingContextOnCore_objects]

/-- WS-SM SM5.I: the per-core restore leaves the machine timer unchanged. -/
@[simp] theorem restoreIncomingContextOnCore_machine_timer (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) :
    (restoreIncomingContextOnCore st c tid).machine.timer = st.machine.timer := by
  unfold restoreIncomingContextOnCore; split
  · exact MachineState.setRegsOnCore_timer _ _ _
  · rfl

/-- WS-SM SM5.I: at the boot core the per-core restore coincides with the
single-core `restoreIncomingContext` (definitional bridge). -/
theorem restoreIncomingContextOnCore_bootCore (st : SystemState) (tid : SeLe4n.ThreadId) :
    restoreIncomingContextOnCore st bootCoreId tid = restoreIncomingContext st tid := rfl

/-- WS-SM SM5.I (contextMatches establishment): after restoring `tid` (a TCB) on
core `c`, core `c`'s register bank equals `tid`'s saved register context. -/
theorem restoreIncomingContextOnCore_regsOnCore_self (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (hTcb : st.getTcb? tid = some tcb) :
    (restoreIncomingContextOnCore st c tid).machine.regsOnCore c = tcb.registerContext := by
  -- The transition discriminates on `getTcb?` itself, so the caller's typed
  -- hypothesis drives the match directly; no crossing to the store form.
  simp only [restoreIncomingContextOnCore, hTcb,
    MachineState.regsOnCore_setRegsOnCore_self]

/-- WS-SM SM5.I (sibling-core frame): the per-core restore on core `c` leaves
every *other* core's register bank untouched. -/
theorem restoreIncomingContextOnCore_regsOnCore_ne (st : SystemState) (c c' : CoreId)
    (tid : SeLe4n.ThreadId) (h : c ≠ c') :
    (restoreIncomingContextOnCore st c tid).machine.regsOnCore c' = st.machine.regsOnCore c' := by
  unfold restoreIncomingContextOnCore; split
  · exact MachineState.regsOnCore_setRegsOnCore_ne _ c c' _ h
  · rfl

/-- WS-SM SM5.B (PR #814 review P2-1, self-switch guard): restore `tid`'s saved
register context into core `c`'s bank **unless** `tid` is already core `c`'s
current (running) thread.  A running thread's authoritative registers live in
`regsOnCore c`; its saved `registerContext` may be stale until the next context
save, so restoring it on a self-switch would roll the running context back at the
hardware/FFI refinement boundary.  In the abstract model the two agree for the
current thread (the maintained `contextMatchesCurrentOnCore` invariant gives
`regsOnCore c == registerContext`), so the guard changes no reachable model
behaviour — it makes the transition hardware-faithful.  Writes only
`machine.coreRegs` (and only off the self-switch). -/
noncomputable def restoreIncomingContextOnCoreUnlessCurrent (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : SystemState :=
  if st.scheduler.currentOnCore c == some tid then st
  else restoreIncomingContextOnCore st c tid

/-- WS-ZA ZA4.7: the compiled `restoreIncomingContextOnCoreUnlessCurrent`: the
current slot is compared in place (`Option.isEqSome`), with no `some tid` cell
built to compare against. -/
def restoreIncomingContextOnCoreUnlessCurrentImpl (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : SystemState :=
  if (st.scheduler.currentOnCore c).isEqSome tid then st
  else restoreIncomingContextOnCore st c tid

@[csimp] theorem restoreIncomingContextOnCoreUnlessCurrent_eq_impl :
    @restoreIncomingContextOnCoreUnlessCurrent = @restoreIncomingContextOnCoreUnlessCurrentImpl := by
  funext st c tid
  unfold restoreIncomingContextOnCoreUnlessCurrent restoreIncomingContextOnCoreUnlessCurrentImpl
  cases st.scheduler.currentOnCore c with
  | none => rfl
  | some x => simp [Option.isEqSome]

/-- The self-switch case: when `tid` is already current, the conditional restore is
the identity (no register roll-back). -/
theorem restoreIncomingContextOnCoreUnlessCurrent_self (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (h : st.scheduler.currentOnCore c = some tid) :
    restoreIncomingContextOnCoreUnlessCurrent st c tid = st := by
  unfold restoreIncomingContextOnCoreUnlessCurrent; rw [ite_eq_left (by simp [h])]

/-- The non-self-switch case: the conditional restore coincides with the plain
restore. -/
theorem restoreIncomingContextOnCoreUnlessCurrent_of_ne (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (h : st.scheduler.currentOnCore c ≠ some tid) :
    restoreIncomingContextOnCoreUnlessCurrent st c tid = restoreIncomingContextOnCore st c tid := by
  unfold restoreIncomingContextOnCoreUnlessCurrent
  rw [ite_eq_right (by simp only [beq_iff_eq]; exact h)]

@[simp] theorem restoreIncomingContextOnCoreUnlessCurrent_scheduler (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) :
    (restoreIncomingContextOnCoreUnlessCurrent st c tid).scheduler = st.scheduler := by
  unfold restoreIncomingContextOnCoreUnlessCurrent; split
  · rfl
  · exact restoreIncomingContextOnCore_scheduler st c tid

@[simp] theorem restoreIncomingContextOnCoreUnlessCurrent_objects (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) :
    (restoreIncomingContextOnCoreUnlessCurrent st c tid).objects = st.objects := by
  unfold restoreIncomingContextOnCoreUnlessCurrent; split
  · rfl
  · exact restoreIncomingContextOnCore_objects st c tid

theorem restoreIncomingContextOnCoreUnlessCurrent_getTcb? (st : SystemState) (c : CoreId)
    (tid t : SeLe4n.ThreadId) :
    (restoreIncomingContextOnCoreUnlessCurrent st c tid).getTcb? t = st.getTcb? t := by
  unfold SystemState.getTcb?; rw [restoreIncomingContextOnCoreUnlessCurrent_objects]

@[simp] theorem restoreIncomingContextOnCoreUnlessCurrent_machine_timer (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) :
    (restoreIncomingContextOnCoreUnlessCurrent st c tid).machine.timer = st.machine.timer := by
  unfold restoreIncomingContextOnCoreUnlessCurrent; split
  · rfl
  · exact restoreIncomingContextOnCore_machine_timer st c tid

/-- The restore writes a register bank and no core's resident thread. -/
@[simp] theorem restoreIncomingContextOnCore_residentCode (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) :
    (restoreIncomingContextOnCore st c tid).machine.residentCode = st.machine.residentCode := by
  unfold restoreIncomingContextOnCore
  split <;> rfl

@[simp] theorem restoreIncomingContextOnCore_fpOwnerCode (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) :
    (restoreIncomingContextOnCore st c tid).machine.fpOwnerCode = st.machine.fpOwnerCode := by
  unfold restoreIncomingContextOnCore
  split <;> rfl

/-- ...with the current-thread guard. -/
@[simp] theorem restoreIncomingContextOnCoreUnlessCurrent_residentCode (st : SystemState)
    (c : CoreId) (tid : SeLe4n.ThreadId) :
    (restoreIncomingContextOnCoreUnlessCurrent st c tid).machine.residentCode =
      st.machine.residentCode := by
  unfold restoreIncomingContextOnCoreUnlessCurrent restoreIncomingContextOnCore
  split
  · rfl
  · split <;> rfl

@[simp] theorem restoreIncomingContextOnCoreUnlessCurrent_fpOwnerCode (st : SystemState)
    (c : CoreId) (tid : SeLe4n.ThreadId) :
    (restoreIncomingContextOnCoreUnlessCurrent st c tid).machine.fpOwnerCode =
      st.machine.fpOwnerCode := by
  unfold restoreIncomingContextOnCoreUnlessCurrent restoreIncomingContextOnCore
  split
  · rfl
  · split <;> rfl

theorem restoreIncomingContextOnCoreUnlessCurrent_regsOnCore_ne (st : SystemState) (c c' : CoreId)
    (tid : SeLe4n.ThreadId) (h : c ≠ c') :
    (restoreIncomingContextOnCoreUnlessCurrent st c tid).machine.regsOnCore c' = st.machine.regsOnCore c' := by
  unfold restoreIncomingContextOnCoreUnlessCurrent; split
  · rfl
  · exact restoreIncomingContextOnCore_regsOnCore_ne st c c' tid h

/-- Off the self-switch, the conditional restore sets core `c`'s bank to `tid`'s
saved context (as the plain restore does) — the contextMatches-establishment path. -/
theorem restoreIncomingContextOnCoreUnlessCurrent_regsOnCore_self_of_ne (st : SystemState)
    (c : CoreId) (tid : SeLe4n.ThreadId) (tcb : TCB) (hTcb : st.getTcb? tid = some tcb)
    (hNe : st.scheduler.currentOnCore c ≠ some tid) :
    (restoreIncomingContextOnCoreUnlessCurrent st c tid).machine.regsOnCore c = tcb.registerContext := by
  rw [restoreIncomingContextOnCoreUnlessCurrent_of_ne st c tid hNe]
  exact restoreIncomingContextOnCore_regsOnCore_self st c tid tcb hTcb

-- ============================================================================
-- WS-SM SM5.B — Per-core context switch (`switchToThreadOnCore`)
-- ============================================================================
--
-- The per-core analogue of seL4's `switchToThread`: dispatch a chosen thread
-- `tid` on a specific core `c`.  Unlike the read-only `chooseThreadEffectiveOnCore`
-- (SM5.A), this is a state *transition* (it mutates the run queue, the current
-- thread, and the machine register file), so its definition lives here in the
-- production `Selection.lean` module alongside the other switch primitives
-- (`saveOutgoingContext` / `restoreIncomingContext`).
--
-- The forward-looking SM5.B theorems (sets-current, preempts-previous,
-- rejects-remote, run-queue-excludes-current, cross-core independence,
-- lock-set, totality, decidability) live in the staged module
-- `Scheduler.Operations.PerCoreSwitchToThread`, mirroring how SM5.A split the
-- production `chooseThreadEffectiveOnCore` (here) from its staged theorem collection
-- (`PerCoreChooseThread`).  SM5.C's cross-core wake / SGI handler is the first
-- runtime exerciser.

/-- WS-SM SM5.B.4: does core `c` admit running `tcb`?

A thread with no CPU affinity (`cpuAffinity = none`) is *unbound* and admitted
on any core; a thread bound to `some c'` only on `c'`.  An unbound thread is homed
on the boot core (`determineTargetCore`), and the placement invariant
(`currentDequeuedUnique`, WS-ZA ZA6.3) keeps it there, so the gate's wider
admission is never what places it.  This is the predicate
`switchToThreadOnCore` consults for its reject-remote gate (Theorem 3.2.3): a
switch onto a core the thread is not admitted on is rejected with
`KernelError.threadOnDifferentCore` rather than silently migrating the thread. -/
def affinityAdmitsCore (tcb : TCB) (c : SeLe4n.Kernel.Concurrency.CoreId) : Bool :=
  match tcb.cpuAffinity with
  | none    => true
  | some c' => c' == c

/-- WS-SM SM5.B.4: an unbound thread (`cpuAffinity = none`) is admitted on
every core. -/
@[simp] theorem affinityAdmitsCore_none (tcb : TCB) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (h : tcb.cpuAffinity = none) : affinityAdmitsCore tcb c = true := by
  simp [affinityAdmitsCore, h]

/-- WS-SM SM5.B.4: a thread bound to `some c'` is admitted on core `c` iff
`c' = c`. -/
theorem affinityAdmitsCore_some (tcb : TCB) (c c' : SeLe4n.Kernel.Concurrency.CoreId)
    (h : tcb.cpuAffinity = some c') : affinityAdmitsCore tcb c = (c' == c) := by
  simp [affinityAdmitsCore, h]

/-- WS-SM SM5.B.3 (plan §3.2, Theorem 3.2.2): preempt core `c`'s current
thread in favour of an `incoming` thread.

Saves the outgoing thread's machine registers into its TCB `registerContext`
(so the preempted thread resumes exactly where it left off) and re-enqueues it
into core `c`'s run queue at its effective priority (`TCB.priority`,
i.e. the thread's own priority, the one every other re-enqueue site uses).
This is the "preempted thread goes back to the run queue" discipline.

No-op in three cases:
- core `c` has no current thread (`currentOnCore c = none`);
- the current thread *is* `incoming` (switching to the already-running thread —
  nothing to preempt);
- the current thread fails to resolve to a TCB (unreachable under
  `currentThreadValid`; fail-safe identity rather than corrupting state).

Only core `c`'s run-queue slot and the outgoing TCB are written; every other
core's scheduler slot is untouched (the cross-core-independence frame,
SM5.B.6). -/
noncomputable def preemptCurrentOnCore (st : SystemState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (incoming : SeLe4n.ThreadId) : SystemState :=
  match st.scheduler.currentOnCore c with
  | none => st
  | some prevTid =>
    if prevTid == incoming then st
    else
      match st.getTcbWitnessed? prevTid with
      | some ⟨prevTcb, h⟩ =>
        -- The context save is an in-place rewrite (the lookup is its witness);
        -- the re-enqueue then writes the thread's run-queue links in its TCB
        -- (WS-ZA ZA4.5, `runEnqueueOnCore`).
        (st.rewriteObject prevTid.toObjId
            (.tcb { prevTcb with registerContext := st.machine.regsOnCore c })
            (SystemState.rewriteAdmissible_tcb h _)).runEnqueueOnCore c prevTid
          prevTcb.priority
      | none => st

/-- WS-ZA ZA5.2: **the compiled preemption.**  The core's words are written
into the file the outgoing TCB already owns (`RegisterFile.overwriteWith`),
read off the machine before the store is written, and the TCB is rewritten in
its slot (`updateTcb`), as `saveOutgoingContextOnCoreImpl` does: a TCB rebuilt
from the copy the lookup returned was a fresh 41-field record, and a file the
TCB and the core's bank both held was copied by the incoming thread's restore.
Proven equal (`preemptCurrentOnCore_eq_impl`). -/
def preemptCurrentOnCoreImpl (st : SystemState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (incoming : SeLe4n.ThreadId) : SystemState :=
  match st.scheduler.currentOnCore c with
  | none => st
  | some prevTid =>
    if prevTid == incoming then st
    else
      match st.getTcb? prevTid with
      | some prevTcb =>
        let regs := st.machine.regsOnCore c
        let prio := prevTcb.priority
        (st.updateTcb prevTid fun t =>
            { t with registerContext := SeLe4n.RegisterFile.overwriteWith regs t.registerContext }
          ).runEnqueueOnCore c prevTid prio
      | none => st

@[csimp] theorem preemptCurrentOnCore_eq_impl :
    @preemptCurrentOnCore = @preemptCurrentOnCoreImpl := by
  funext st c incoming
  unfold preemptCurrentOnCore preemptCurrentOnCoreImpl
  split
  · rfl
  · split
    · rfl
    · rename_i prevTid _ _
      split
      · next prevTcb hT _ =>
        simp only [hT, SeLe4n.RegisterFile.overwriteWith_eq]
        rw [SystemState.rewriteObject_tcb_eq_updateTcb hT
          (fun t => { t with registerContext := st.machine.regsOnCore c })]
      · next hN =>
        have hT : st.getTcb? prevTid = none := by
          cases hT : st.getTcb? prevTid with
          | none => rfl
          | some t => rw [SystemState.getTcbWitnessed?_eq_some hT] at hN; cases hN
        simp only [hT]

/-- WS-SM SM5.B.3 (frame): `preemptCurrentOnCore` never writes *any* core's
`current` slot — it only saves the outgoing thread's context (objects) and
re-enqueues it into core `c`'s run queue (scheduler).  So *every* core's
current thread is preserved.

**WS-RR RR7.36** moved this from the staged `PerCoreSwitchToThread` to sit
beside the transition it frames: `Operations/Core.lean`'s thread-state
preservation needs it and cannot import a staged module, and a second copy
there would be one question with two answers. -/
theorem preemptCurrentOnCore_currentOnCore (st : SystemState) (c : CoreId)
    (incoming : SeLe4n.ThreadId) (c' : CoreId) :
    (preemptCurrentOnCore st c incoming).scheduler.currentOnCore c'
      = st.scheduler.currentOnCore c' := by
  unfold preemptCurrentOnCore
  split
  · rfl
  · split
    · rfl
    · split
      · simp [SystemState.rewriteObject_scheduler]
      · rfl

/-- `preemptCurrentOnCore` queues nothing on another core: it re-enqueues on its
own core only, and its context save keeps every run-queue core. -/
theorem preemptCurrentOnCore_queuedOn_ne (st : SystemState) (c : CoreId)
    (incoming : SeLe4n.ThreadId) (hInv : st.objects.invExt) (c' : CoreId) (h : c ≠ c')
    (y : SeLe4n.ThreadId) (hq : (preemptCurrentOnCore st c incoming).queuedOn c' y = true) :
    st.queuedOn c' y = true := by
  unfold preemptCurrentOnCore at hq
  split at hq
  · exact hq
  · split at hq
    · exact hq
    · split at hq
      · rename_i prevTid _ _ prevTcb hT _
        rw [SystemState.runEnqueueOnCore_queuedOn] at hq
        split at hq
        · exact absurd (of_decide_eq_true hq) (Ne.symm h)
        · rwa [(SystemState.RunCoresAgree.rewriteObject_tcb (tcb' := { prevTcb with registerContext := st.machine.regsOnCore c }) hT _ hInv rfl).queuedOn] at hq
      · exact hq

set_option compiler.extract_closed false in
/-- WS-SM SM5.B.1 (plan §3.2): per-core context switch to `tid` on core `c`.

Performs, in order:
1. **Preempt** core `c`'s current thread (`preemptCurrentOnCore`): save its
   context + re-enqueue it (SM5.B.3 / Theorem 3.2.2).
2. **Dequeue** `tid` from core `c`'s run queue — dequeue-on-dispatch, matching
   seL4's `switchToThread` → `tcbSchedDequeue` (SM5.B.5: the new current thread
   is not simultaneously in the run queue).
3. **Restore** `tid`'s register context into the machine register file
   (`restoreIncomingContext`).
4. **Set** core `c`'s current thread to `tid` (SM5.B.1 / Theorem 3.2.1).

Failure modes are explicit (fail-closed `Except`):
- `tid` does not resolve to a TCB → `.schedulerInvariantViolation`.  A chosen
  thread must be a real TCB; a corrupted run-queue entry is surfaced, never
  silently dispatched (mirrors `chooseThreadEffectiveOnCore`'s discipline).
- `tid`'s `cpuAffinity` binds it to a core `c' ≠ c` → `.threadOnDifferentCore`
  (SM5.B.4 / Theorem 3.2.3): cross-core migration is a separate explicit
  operation, never an implicit side effect of a context switch.

Returns the updated `SystemState` on success.  The single-state form (rather
than the `Kernel` monad) mirrors `chooseThreadEffectiveOnCore`: SM5.C wraps it in the
per-core dispatch loop and the `withLockSet` acquisition over
`switchToThreadOnCoreLockSet` (the object-store + run-queue write locks).

**Relationship to `scheduleEffectiveOnCore` (deliberately distinct, not a missed
unification).**  `scheduleEffectiveOnCore` *drops* the outgoing thread —
under dequeue-on-dispatch the previous current was already removed from the run
queue when it was dispatched, so it is not re-enqueued
(re-enqueue-on-preemption is the caller's job: `timerTickOnCore` / `yieldOnCore` /
`switchDomainOnCore`).  `switchToThreadOnCore` is the higher-level *preemptive* switch:
it **does** re-enqueue the preempted thread (Theorem 3.2.2), as the SM5.C
cross-core wake / SGI handler requires when it preempts a running thread to
admit a higher-priority one.  Because the preempt-vs-drop semantics genuinely
differ, the two are *not* unified into one primitive; they share
only the conceptual dequeue→restore→set-current tail.

**Per-core register model (SM4.B per-core banks).**  The abstract machine
carries a per-core register bank `MachineState.coreRegs : Vector RegisterFile
numCores` (accessor `regsOnCore c` / `setRegsOnCore c`);
`switchToThreadOnCore` restores `tid`'s context into **core `c`'s own bank**
(via `restoreIncomingContextOnCore c`), so the switch is correct for core `c`
without disturbing any sibling core's registers.  This is what makes
`contextMatchesCurrentOnCore` (which reads `regsOnCore c`) a genuine ∀-core
invariant: see `schedulerInvariantStructuralReg_smp` in
`Scheduler/Invariant/PerCoreInvariantSuite.lean`. -/
noncomputable def switchToThreadOnCore (st : SystemState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (tid : SeLe4n.ThreadId) : Except KernelError SystemState :=
  match st.getTcb? tid with
  | some tidTcb =>
    if affinityAdmitsCore tidTcb c then
      let stPreempt := preemptCurrentOnCore st c tid
      let stDequeued := stPreempt.runRemoveOnCore c tid
      -- WS-SM SM5.B (PR #814 review P2-1, self-switch guard): restore `tid`'s
      -- context into core `c`'s bank UNLESS `tid` is already current — a running
      -- thread's live registers in `regsOnCore c` are authoritative, and
      -- restoring its (possibly stale) saved context would roll it back at the
      -- hardware/FFI boundary.  `stDequeued.currentOnCore c = st.currentOnCore c`
      -- (preempt + dequeue preserve `current`), so the helper detects the
      -- self-switch correctly.  The preempt no-ops (never re-enqueues the
      -- incoming thread), the dequeue no-ops for the current thread
      -- (dequeue-on-dispatch ⇒ not queued), and set-current is the identity, so a
      -- self-switch is observably a no-op.
      let stRestored := restoreIncomingContextOnCoreUnlessCurrent stDequeued c tid
      .ok { stRestored with scheduler := stRestored.scheduler.setCurrentOnCore c (some tid) }
    else
      .error .threadOnDifferentCore
  | none => .error .schedulerInvariantViolation

-- ============================================================================
-- WS-SM SM5.C — Cross-core wake via SGI (production transitions)
-- ============================================================================
--
-- The cross-core wake protocol (plan §3.3, §4.4): when a thread becomes
-- runnable, enqueue it on its *target* core (determined by its CPU affinity)
-- and — if that core is not the one currently executing the wake — emit a
-- `.reschedule` SGI so the target core re-runs its scheduler.  As with SM5.A's
-- `chooseThreadEffectiveOnCore` and SM5.B's `switchToThreadOnCore`, the transitions live
-- here in production `Selection.lean`; the forward-looking SM5.C theorems
-- (lock-sets, wake / SGI / handler semantics, losslessness, the SGI delivery
-- latency bound, the affinity-control op) live in the staged module
-- `Scheduler.Operations.PerCoreWake`.  SM5.D's per-core timer tick is the first
-- runtime exerciser (the cross-core CBS-replenish wake at §3.4 calls `wakeThread`).

/-- WS-SM SM5.C.1 (audit-pass-3 / Codex-P2): is `tid` already runnable on *some*
core's run queue?  The global single-placement test the cross-core wake uses to
avoid a second placement of the same thread (which two SGI handlers could
otherwise dispatch concurrently).  Reads every per-core run queue via
`RunQueue.contains` over `Concurrency.allCores`. -/
noncomputable def runnableOnSomeCore (st : SystemState) (tid : SeLe4n.ThreadId) : Bool :=
  (SeLe4n.Kernel.Concurrency.allCores).any
    (fun c => st.queuedOn c tid)

/-- WS-ZA ZA4.7: the compiled `runnableOnSomeCore`: the thread's run-core code
read once and compared with the core range, with no closure over the core list
and one lookup instead of one per core (`runnableOnSomeCore_eq_impl`). -/
@[inline] def runnableOnSomeCoreImpl (st : SystemState) (tid : SeLe4n.ThreadId) : Bool :=
  match st.getTcb? tid with
  | some tcb => decide (tcb.runCoreCode < Concurrency.numCores)
  | none => false

@[csimp] theorem runnableOnSomeCore_eq_impl :
    @runnableOnSomeCore = @runnableOnSomeCoreImpl := by
  funext st tid
  unfold runnableOnSomeCore runnableOnSomeCoreImpl
  cases h : st.objects[tid.toObjId]? with
  | none => simp [SystemState.queuedOn, SystemState.getTcb?, h]
  | some o =>
    cases o with
    | tcb tcb =>
      simp only [SystemState.queuedOn, SystemState.getTcb?, h]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨c, _, hc⟩; rw [hc]; exact c.isLt
      · intro hlt
        exact ⟨⟨tcb.runCoreCode, hlt⟩, SeLe4n.Kernel.Concurrency.mem_allCores _, rfl⟩
    | _ => simp [SystemState.queuedOn, SystemState.getTcb?, h]

/-- WS-SM SM5.D.4 (audit-pass-2 / Codex-P2): is `tid` the *current* (running)
thread on *some* core?  A running thread is dequeued-on-dispatch, so it is absent
from every run queue — `runnableOnSomeCore` (run-queue membership) does NOT catch
it.  The cross-core CBS-replenish wake (`processOneReplenishmentOnCore`) uses this
to suppress re-enqueueing a thread that is currently running on a *different* core
than its `determineTargetCore` (the deferred-affinity-migration case): without it,
the thread would be both current on the old core and runnable on the new — the same
TCB dispatchable on two cores.  Reads every per-core `currentOnCore` slot via
`Concurrency.allCores`. -/
noncomputable def runningOnSomeCore (st : SystemState) (tid : SeLe4n.ThreadId) : Bool :=
  (SeLe4n.Kernel.Concurrency.allCores).any
    (fun c => st.scheduler.currentOnCore c == some tid)

/-- WS-ZA ZA5.2: whether a core runs a thread, asked of the core's
current-thread code, so no `some` cell is built for the comparison. -/
theorem currentOnCore_beq_some (st : SystemState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (tid : SeLe4n.ThreadId) :
    (st.scheduler.currentOnCore c == some tid) =
      SeLe4n.ThreadId.linkIs (st.scheduler.currentCode.get c) tid := by
  cases h : SeLe4n.ThreadId.linkIs (st.scheduler.currentCode.get c) tid
  · rw [beq_eq_false_iff_ne]
    intro h'; rw [(SchedulerState.currentOnCore_eq_some_iff _ _ _).mp h'] at h; cases h
  · rw [beq_iff_eq]; exact (SchedulerState.currentOnCore_eq_some_iff _ _ _).mpr h

/-- WS-ZA ZA5.2: `runningOnSomeCore` over a core list, each core's current-thread
code compared with the thread's, by recursion, so no predicate closure or `some`
cell is built (`runningOnSomeCore_eq_impl`). -/
def runningOnCoresImpl (st : SystemState) (tid : SeLe4n.ThreadId) :
    List SeLe4n.Kernel.Concurrency.CoreId → Bool
  | [] => false
  | c :: cs => SeLe4n.ThreadId.linkIs (st.scheduler.currentCode.get c) tid || runningOnCoresImpl st tid cs

/-- WS-ZA ZA5.2: the compiled `runningOnSomeCore`. -/
@[inline] def runningOnSomeCoreImpl (st : SystemState) (tid : SeLe4n.ThreadId) : Bool :=
  runningOnCoresImpl st tid SeLe4n.Kernel.Concurrency.allCores

@[csimp] theorem runningOnSomeCore_eq_impl : @runningOnSomeCore = @runningOnSomeCoreImpl := by
  funext st tid
  unfold runningOnSomeCore runningOnSomeCoreImpl
  induction SeLe4n.Kernel.Concurrency.allCores with
  | nil => rfl
  | cons c cs ih => rw [List.any_cons, runningOnCoresImpl, ← ih, currentOnCore_beq_some]

/-- **PR #895 review round 10: the core a thread is actually placed on.**

`runnableOnSomeCore` and `runningOnSomeCore` answer *whether* a thread is
placed; nothing answered **where**, so every caller needing the core reached for
a *proxy* — `determineExecutingCore`, which finds a core the thread is CURRENT
on and otherwise falls back to `bootCoreId`, or `determineTargetCore`, which
reads `cpuAffinity`.  Both are wrong for a removal:

* a thread queued but not current matches `determineExecutingCore` nowhere, so it
  resolves to the boot core and a deschedule there edits a queue the thread is
  not on;
* `determineTargetCore` names where the thread is homed, which is where it is
  placed only because the placement invariant (`currentDequeuedUnique`'s
  `currentHome` / `queuedHome`, WS-ZA ZA6.3) says so; a removal that read the home
  would be correct on committed states and wrong on any state that invariant is
  not yet known of, so the resolver reads the placement itself.

This is this project's *a proxy is not the fact* (PR #889 review round 23) at the
scheduler: the fact a removal is about is **queue membership**, and
`removeRunnableOnCore` acts on the run queue *and* the current slot of the core
it is handed, so the witness has to cover both.  `find?` over `allCores` in the
model's own core order makes the answer deterministic. -/
noncomputable def placedCoreOf? (st : SystemState) (tid : SeLe4n.ThreadId) : Option CoreId :=
  (SeLe4n.Kernel.Concurrency.allCores).find?
    (fun c => st.queuedOn c tid
      || st.scheduler.currentOnCore c == some tid)

/-- `find?` succeeds exactly where `any` does.  Stated locally rather than
reached for by name so the resolver's tie-back below is elementary. -/
private theorem isSome_find?_eq_any {α : Type _} (p : α → Bool) :
    ∀ l : List α, (l.find? p).isSome = l.any p
  | [] => rfl
  | a :: t => by
      simp only [List.find?, List.any_cons]
      cases hp : p a with
      | true => simp
      | false => simpa [hp] using isSome_find?_eq_any p t

/-- The witness answers exactly when the predicate holds: `placedCoreOf?` is
`some` iff the thread is queued or running somewhere.  Stated so the resolver and
the two predicates cannot drift — the defect this resolver exists to close came
from a *second* answer to one question, and a third one would be the same
mistake. -/
theorem placedCoreOf?_isSome_iff (st : SystemState) (tid : SeLe4n.ThreadId) :
    (placedCoreOf? st tid).isSome
      = (runnableOnSomeCore st tid || runningOnSomeCore st tid) := by
  unfold placedCoreOf? runnableOnSomeCore runningOnSomeCore
  rw [isSome_find?_eq_any]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨c, hc, (h1 | h2)⟩
    · exact Or.inl ⟨c, hc, h1⟩
    · exact Or.inr ⟨c, hc, h2⟩
  · rintro (⟨c, hc, h1⟩ | ⟨c, hc, h2⟩)
    · exact ⟨c, hc, Or.inl h1⟩
    · exact ⟨c, hc, Or.inr h2⟩

/-- A thread the resolver places on core `c` really is on `c` — queued or
running.  This is what licenses `removeRunnableOnCore` at that core. -/
theorem placedCoreOf?_sound (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) (h : placedCoreOf? st tid = some c) :
    st.queuedOn c tid
      || st.scheduler.currentOnCore c == some tid := by
  simpa using List.find?_some h

/-- WS-ZA ZA4.5: does a wake on core `c` leave `tid` where it is?  It does when
the thread is already runnable on some core (the single-placement guard below),
or when its run-queue links do not admit `c` (`runEnqueueAdmits`: its links
already place it on another core's queue, seL4's `tcbQueued`).  Both are the
one test, so a wake either places the thread or changes nothing. -/
def wakeDeclines (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId) : Bool :=
  runnableOnSomeCore st tid || !st.runEnqueueAdmits c tid

theorem wakeDeclines_eq_false_iff {st : SystemState} {c : CoreId} {tid : SeLe4n.ThreadId} :
    wakeDeclines st c tid = false ↔
      runnableOnSomeCore st tid = false ∧ st.runEnqueueAdmits c tid = true := by
  unfold wakeDeclines
  cases runnableOnSomeCore st tid <;> cases st.runEnqueueAdmits c tid <;> simp

/-- Under the link agreement, a thread runnable on no core is admitted
everywhere, so a wake declines it only when it is already runnable. -/
theorem wakeDeclines_of_refined {st : SystemState} {c : CoreId} {tid : SeLe4n.ThreadId}
    (hR : st.runQueueRefined) (hT : (st.getTcb? tid).isSome)
    (hF : runnableOnSomeCore st tid = false) (hI : isIdleThreadId tid = false)
    (ht0 : tid.val ≠ 0) (hFit : tid.word.toNat < 2 ^ 32) :
    wakeDeclines st c tid = false := by
  refine wakeDeclines_eq_false_iff.mpr
    ⟨hF, SystemState.runEnqueueAdmits_of_refined hR hT ?_ hI ht0 hFit⟩
  intro c' _
  have hC := List.any_eq_false.mp hF c' (SeLe4n.Kernel.Concurrency.mem_allCores c')
  rw [← (hR c').queuedOn]
  simpa using hC

/-- WS-SM SM5.C.1 (plan §3.3): enqueue `tid` as a runnable thread on core `c`.

The per-core "make `tid` runnable on core `c`" primitive — the per-core
analogue of the IPC wake helper `IPC.ensureRunnable`, lifted to an explicit
`CoreId` and extended to also discharge the IPC↔scheduler coherence the
single-core helper assumed its caller had already established.

Concretely it (a) sets `tid`'s `ipcState := .ready` so the woken thread
satisfies `runnableThreadIpcReady` and is no longer flagged `blockedOn*` — the
exact field the per-core IPC↔scheduler invariants
(`runnableThreadIpcReady_perCore`, `blockedOn*NotRunnable_perCore`) gate
run-queue membership on (`threadState` is *not* gated by any run-queue
invariant, so it is left unchanged); and (b) inserts `tid` into core `c`'s run
queue at its effective priority (`TCB.priority`, i.e.
the thread's own priority, the one every other re-enqueue site uses).

**Single-placement guard (SM5.C.1 audit-pass-3 / Codex-P2).**  Before inserting,
the wake checks `runnableOnSomeCore`: if `tid` is ALREADY runnable on *some*
core's run queue, the wake is a no-op (identity).  This extends `RunQueue.insert`'s
per-core idempotency (its internal `contains` guard) to a *global* single-
placement invariant — a thread is runnable on at most one core — so a stale
placement (e.g. after an affinity change whose run-queue migration is deferred to
SM5.H.4) cannot leave the same TCB eligible on two cores, which two SGI handlers
could otherwise dispatch concurrently (the same thread running on two cores).
Fail-closed: a `tid` that does not resolve to a TCB is a no-op (identity),
mirroring `IPC.ensureRunnable`'s `none => st` discipline.

Footprint: WRITES core `c`'s run-queue slot and `tid`'s TCB — the TCB through
`SystemState.rewriteObject` under the witnessed lookup (`getTcbWitnessed?`), so
the wake's object-store write is one in-place table insert whose admissibility
proof is erased; the single-placement guard additionally READS every per-core
run queue.  `wakeThreadLockSet` declares
the write footprint; the guard's all-core read coverage is formalised when the
wake is wired under `withLockSet` at SM5.D (the lock set's runtime consumption is
SM5.D+).  Every other thread's TCB and every other core's `current` slot are
framed out (the cross-core-independence + per-thread frame lemmas in
`PerCoreWake`). -/
noncomputable def enqueueRunnableOnCore (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : SystemState :=
  match st.getTcbWitnessed? tid with
  | some ⟨tcb, h⟩ =>
      -- WS-ZA ZA4.5: a thread its links already place on a queue is not
      -- placed again (`wakeDeclines`, seL4's `tcbQueued`).
      if wakeDeclines st c tid then st
      else
        -- WS-ZA ZA4.5: the insert writes the thread's run-queue links
        -- (`runEnqueueAdmitted`), after the `.ready` mark.
        let st' := (st.rewriteObject tid.toObjId (.tcb (tcb.setIpcState .ready))
            (SystemState.rewriteAdmissible_tcb h _)).runEnqueueAdmitted c tid tcb.priority
        -- The reschedule-SGI accumulator (KSC-1): a run-queue insert on `c`
        -- stales `c`'s decision (the diff's wake rule).
        { st' with scheduler := st'.scheduler.markReschedulePendingOnCore c }
  | none => st

/-- WS-ZA ZA4.7: the compiled `enqueueRunnableOnCore`.  The `.ready` mark is
written into the thread's own slot (`ObjectStore.modify`), with the priority read
first, so on an exclusively owned state the TCB is not copied
(`enqueueRunnableOnCore_eq_impl`). -/
def enqueueRunnableOnCoreImpl (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : SystemState :=
  match st.getTcb? tid with
  | some tcb =>
      let prio := tcb.priority
      if wakeDeclines st c tid then st
      else
        let st' := (st.modifyObject tid.toObjId
          (SystemState.mapTcbObject fun t => (t.setIpcState .ready))).runEnqueueAdmitted c tid prio
        { st' with scheduler := st'.scheduler.markReschedulePendingOnCore c }
  | none => st

@[csimp] theorem enqueueRunnableOnCore_eq_impl :
    @enqueueRunnableOnCore = @enqueueRunnableOnCoreImpl := by
  funext st c tid
  unfold enqueueRunnableOnCore enqueueRunnableOnCoreImpl
  have hNone : (∀ t, st.objects[tid.toObjId]? ≠ some (.tcb t)) →
      st.getTcbWitnessed? tid = none := by
    intro hN
    unfold SystemState.getTcbWitnessed?
    split
    · next t hx => exact absurd hx (hN t)
    · rfl
  cases hx : st.objects[tid.toObjId]? with
  | none => rw [hNone (by intro t h; rw [hx] at h; cases h)]; simp only [SystemState.getTcb?, hx]
  | some o =>
    cases o with
    | tcb tcb =>
      rw [SystemState.getTcbWitnessed?_eq_some ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hx)]
      simp only [SystemState.getTcb?, hx]
      split
      · rfl
      · rw [SystemState.modifyObject, ObjectStore.modify_of_getElem? hx]
        rfl
    | _ => rw [hNone (by intro t h; rw [hx] at h; cases h)]; simp only [SystemState.getTcb?, hx]

/-- WS-ZA ZA4.5: the enqueue writes only the object store (the `.ready` mark
and the woken thread's run-queue links) and the scheduler. -/
theorem enqueueRunnableOnCore_onlyObjectsSchedulerDiffer (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) :
    (enqueueRunnableOnCore st c tid).onlyObjectsSchedulerDiffer st := by
  unfold enqueueRunnableOnCore
  split
  · split
    · exact .refl _
    · exact ((SystemState.runEnqueueAdmitted_onlyObjectsSchedulerDiffer _ c tid _).withScheduler
        _).trans (.rewriteObject _ _ _ _)
  · exact .refl _

/-- WS-UC UC3: the enqueue never shrinks the object store. -/
@[simp] theorem le_enqueueRunnableOnCore_objects_capacity {n : Nat} (st : SystemState)
    (c : CoreId) (tid : SeLe4n.ThreadId) (hn : n ≤ st.objects.capacity) :
    n ≤ (enqueueRunnableOnCore st c tid).objects.capacity := by
  unfold enqueueRunnableOnCore
  split
  · split
    · exact hn
    · simp only [SystemState.runEnqueueAdmitted_objects_capacity]
      exact SystemState.le_rewriteObject_objects_capacity _ _ _ _ hn
  · exact hn

/-- WS-ZA ZA4.5: the enqueue keeps every core's run queue in agreement with
the threads' links: the `.ready` mark moves no link, the append is the proven
link append onto a thread no core holds, and the reschedule mark touches no
queue. -/
theorem enqueueRunnableOnCore_runQueueRefined {st : SystemState} (c : CoreId)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) (hR : st.runQueueRefined) :
    (enqueueRunnableOnCore st c tid).runQueueRefined := by
  unfold enqueueRunnableOnCore
  split
  · rename_i tcb hT _
    split
    · exact hR
    · rename_i hNot
      have hAdm := (wakeDeclines_eq_false_iff.mp (by simpa using hNot)).2
      refine SystemState.runQueueRefined_of_frame (fun _ _ => rfl) rfl rfl ?_
      refine SystemState.runEnqueueAdmitted_refined
        (SystemState.rewriteObject_tcb_runQueueRefined _ hInv hT (fun _ => rfl) hR) ?_
        (SystemState.runEnqueueAdmits_ne_zero hAdm) (SystemState.runEnqueueAdmits_fits hAdm) ?_
      · rw [SystemState.rewriteObject_tcb_getTcb?_self _ _ _ _ hInv]; rfl
      · intro c' hne
        show (st.scheduler.runQueueOnCore c').contains tid = false
        exact SystemState.runEnqueueAdmits_not_contains hR hAdm c' hne
  · exact hR

/-- WS-ZA ZA4.5: the enqueue is the identity, or it inserts `tid` into core
`c`'s run queue (ghost queue and concrete ends) and marks `c` for rescheduling. -/
theorem enqueueRunnableOnCore_scheduler_cases (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) :
    (enqueueRunnableOnCore st c tid).scheduler = st.scheduler ∨
      ∃ (E : RunQueueEnds) (p : SeLe4n.Priority),
        (enqueueRunnableOnCore st c tid).scheduler =
          ((st.scheduler.setRunQueueEndsOnCore c E).setRunQueueOnCore c
            ((st.scheduler.runQueueOnCore c).insert tid p)).markReschedulePendingOnCore c := by
  unfold enqueueRunnableOnCore
  split
  · split
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, by simp only [SystemState.runEnqueueAdmitted_scheduler]; rfl⟩
  · exact Or.inl rfl

/-- SM6.D.2 micro-frame (cross-core): `enqueueRunnableOnCore` only *adds* `tid`
to core `c`'s run queue — it never removes any thread from any core's queue.
So every pre-state run-queue member is preserved. -/
theorem enqueueRunnableOnCore_mem_old (st : SystemState) (c c' : CoreId)
    (tid x : SeLe4n.ThreadId)
    (hMem : x ∈ st.scheduler.runQueueOnCore c') :
    x ∈ (enqueueRunnableOnCore st c tid).scheduler.runQueueOnCore c' := by
  rcases enqueueRunnableOnCore_scheduler_cases st c tid with h | ⟨E, p, h⟩ <;> rw [h]
  · exact hMem
  · rw [SchedulerState.markReschedulePendingOnCore_runQueueOnCore]
    by_cases hcc : c' = c
    · subst hcc
      rw [SchedulerState.setRunQueueOnCore_runQueueOnCore_self]
      exact RunQueue.mem_insert_of_mem _ _ _ hMem
    · rw [SchedulerState.setRunQueueOnCore_runQueueOnCore_ne _ _ _ _ (Ne.symm hcc),
        SchedulerState.setRunQueueEndsOnCore_runQueueOnCore]
      exact hMem

/-- WS-ZA ZA4.5: the wake moves no thread's run-queue membership but the woken
one's, which it puts on `c` when it does not decline. -/
theorem enqueueRunnableOnCore_queuedOn (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (c' : CoreId) (y : SeLe4n.ThreadId) :
    (enqueueRunnableOnCore st c tid).queuedOn c' y =
      if y = tid ∧ (st.getTcb? tid).isSome ∧ wakeDeclines st c tid = false then decide (c' = c)
      else st.queuedOn c' y := by
  cases hT : st.getTcb? tid with
  | none =>
    have hW : st.getTcbWitnessed? tid = none := SystemState.getTcbWitnessed?_eq_none hT
    simp only [enqueueRunnableOnCore, hW, Option.isSome_none, Bool.false_eq_true, false_and,
      and_false, ite_false]
  | some tcb =>
    simp only [enqueueRunnableOnCore, SystemState.getTcbWitnessed?_eq_some hT,
      Option.isSome_some, true_and]
    cases hD : wakeDeclines st c tid
    · simp only [Bool.false_eq_true, ite_false, and_true]
      show (SystemState.runEnqueueAdmitted _ c tid _).queuedOn c' y = _
      rw [SystemState.runEnqueueAdmitted_queuedOn,
        SystemState.rewriteObject_tcb_getTcb?_self _ _ _ _ hInv]
      by_cases hy : y = tid
      · rw [ite_eq_left hy, ite_eq_left hy]; rfl
      · rw [ite_eq_right hy, ite_eq_right hy]
        apply SystemState.queuedOn_of_getTcb?
        simp only [SystemState.rewriteObject, SystemState.getTcb?]
        rw [ObjectStore.getElem?_insert_ne st.objects _
          (fun hh => hy (SeLe4n.ThreadId.toObjId_injective _ _ hh)) hInv]
    · rw [ite_eq_left rfl, ite_eq_right (fun h => Bool.noConfusion h.2)]

/-- WS-ZA ZA4.5: on a thread that resolves to a TCB and is not yet runnable, the
enqueue inserts it into core `c`'s run queue at its priority. -/
theorem enqueueRunnableOnCore_scheduler_of_fresh (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (hTcb : st.getTcb? tid = some tcb)
    (hFresh : wakeDeclines st c tid = false) :
    ∃ E : RunQueueEnds, (enqueueRunnableOnCore st c tid).scheduler =
      ((st.scheduler.setRunQueueEndsOnCore c E).setRunQueueOnCore c
        ((st.scheduler.runQueueOnCore c).insert tid tcb.priority)).markReschedulePendingOnCore c := by
  simp only [enqueueRunnableOnCore, SystemState.getTcbWitnessed?_eq_some hTcb, hFresh,
    Bool.false_eq_true, ite_false]
  exact ⟨_, by simp only [SystemState.runEnqueueAdmitted_scheduler]; rfl⟩

/-- WS-ZA ZA4.5: on a thread that resolves to a TCB and is not yet runnable, the
enqueue's object store is the `.ready` mark — one insert at the thread's key —
up to TCB run-queue fields (the enqueue also writes the thread's and its
neighbours' run-queue links). -/
theorem enqueueRunnableOnCore_objectsAgree_marked (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (hTcb : st.getTcb? tid = some tcb)
    (hFresh : wakeDeclines st c tid = false) :
    (enqueueRunnableOnCore st c tid).objectsAgreeOffRunLinks
      { st with objects := st.objects.insert tid.toObjId (.tcb (tcb.setIpcState .ready)) } := by
  simp only [enqueueRunnableOnCore, SystemState.getTcbWitnessed?_eq_some hTcb, hFresh,
    Bool.false_eq_true, ite_false]
  exact SystemState.objectsAgreeOffRunLinks.congr rfl rfl
    (SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks _ c tid _)

/-- WS-SM SM5.C.1 (preservation): `enqueueRunnableOnCore` preserves the
RobinHood object-store invariant.  Its object-store writes are the woken
thread's `ipcState := .ready` save (an `insert` at an existing key) and the
run-queue link writes (in-place rewrites of resident TCBs), each of which
preserves `invExt`; the non-TCB branch is the identity. -/
theorem enqueueRunnableOnCore_preserves_objects_invExt (st : SystemState)
    (c : CoreId) (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    (enqueueRunnableOnCore st c tid).objects.invExt := by
  cases hTcb : st.getTcb? tid with
  | none => simp only [enqueueRunnableOnCore, SystemState.getTcbWitnessed?_eq_none hTcb]; exact hInv
  | some tcb =>
      simp only [enqueueRunnableOnCore, SystemState.getTcbWitnessed?_eq_some hTcb]
      split
      · exact hInv
      · exact SystemState.runEnqueueAdmitted_objects_invExt _ c tid _
          (ObjectStore.invExt_insert st.objects _ _ hInv)

/-- WS-ZA ZA4.5: the enqueue keeps the object store's kernel-level table
invariant — the `.ready` mark is an insert at a resident key and the link
writes rewrite resident values. -/
theorem enqueueRunnableOnCore_objects_invExtK (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (hK : st.objects.invExtK) :
    (enqueueRunnableOnCore st c tid).objects.invExtK := by
  unfold enqueueRunnableOnCore
  split
  · split
    · exact hK
    · exact SystemState.runEnqueueAdmitted_objects_invExtK _ c tid _
        (ObjectStore.invExtK_insert _ _ _ hK)
  · exact hK

/-- **WS-RR RR8.16** (`v0.35.199`): the enqueue is a `kindPreservingWrite` — its
one object write is the `rewriteObject` that marks the woken thread `.ready`, at
a key the enqueue has already resolved to a TCB.

The shape register row 85's two bundle frames consume; the wake lifts it through
`wakeThread_state_eq_enqueue`. -/
theorem enqueueRunnableOnCore_kindPreservingWrite (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    kindPreservingWrite st (enqueueRunnableOnCore st c tid) := by
  unfold enqueueRunnableOnCore
  cases hT : st.getTcbWitnessed? tid with
  | none => exact kindPreservingWrite.refl _
  | some p =>
    obtain ⟨tcb, hw⟩ := p
    simp only
    split
    · exact kindPreservingWrite.refl _
    · exact ((SystemState.rewriteObject_tcb_kindPreservingWrite hw _ hInv
        (by exact ⟨rfl, rfl, rfl⟩)).trans
        (SystemState.runEnqueueAdmitted_kindPreservingWrite _ c tid _)).trans
        (.of_objects_eq rfl)

/-- The enqueue keeps the lifecycle metadata's consistency with the object
store: it writes no metadata, and every object it writes keeps its kind. -/
theorem enqueueRunnableOnCore_preserves_objectTypeMetadataConsistent (st : SystemState)
    (c : CoreId) (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt)
    (h : SystemState.objectTypeMetadataConsistent st) :
    SystemState.objectTypeMetadataConsistent (enqueueRunnableOnCore st c tid) := by
  intro oid
  have hL : SystemState.lookupObjectTypeMeta (enqueueRunnableOnCore st c tid) oid =
      SystemState.lookupObjectTypeMeta st oid := by
    have hD := (enqueueRunnableOnCore_onlyObjectsSchedulerDiffer st c tid).eq
    rw [hD]; rfl
  rw [hL, h oid]
  rcases enqueueRunnableOnCore_kindPreservingWrite st c tid hInv oid with e | ⟨pre, post, h1, h2, h3, _⟩
  · rw [e]
  · rw [h1, h2]; simp only [Option.map_some, h3]

/-- **WS-RR RR8.16** (`v0.35.199`): ...and it writes neither CDT table — the
enqueue's two writes are one object and one run-queue slot. -/
theorem enqueueRunnableOnCore_cdt (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) :
    (enqueueRunnableOnCore st c tid).cdt = st.cdt := by
  have h := (enqueueRunnableOnCore_onlyObjectsSchedulerDiffer st c tid).eq
  rw [h]

/-- WS-SM SM5.I: `enqueueRunnableOnCore` leaves every core's replenish-queue slot
unchanged — it writes only objects (`ipcState := .ready`) and a run queue.

Declared in the **staged** `Scheduler/Operations/PerCoreTickCbsPreservation.lean`
until `v0.35.167`, where production could not read it: the live `.tcbResume`
arm's scheduler-domain footprint needs exactly this to declare an empty replenish
segment.  Moved beside the definition it frames. -/
theorem enqueueRunnableOnCore_replenishQueueOnCore (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (c' : CoreId) :
    (enqueueRunnableOnCore st c tid).scheduler.replenishQueueOnCore c'
      = st.scheduler.replenishQueueOnCore c' := by
  rcases enqueueRunnableOnCore_scheduler_cases st c tid with h | ⟨E, p, h⟩ <;> rw [h]
  simp only [SchedulerState.markReschedulePendingOnCore_replenishQueueOnCore,
    SchedulerState.setRunQueueOnCore_replenishQueueOnCore,
    SchedulerState.setRunQueueEndsOnCore_replenishQueueOnCore]

@[simp] theorem enqueueRunnableOnCore_releaseSlots (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) :
    (enqueueRunnableOnCore st c tid).scheduler.releaseSlots = st.scheduler.releaseSlots := by
  rcases enqueueRunnableOnCore_scheduler_cases st c tid with h | ⟨E, p, h⟩ <;> rw [h] <;> rfl

/-- WS-ZA ZA6.3: the wake holds the release queues — it marks a thread ready
and links it into a run queue. -/
theorem enqueueRunnableOnCore_releaseStateAgree (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    SystemState.releaseStateAgree (enqueueRunnableOnCore st c tid) st := by
  cases hT : st.getTcb? tid with
  | none =>
    simp only [enqueueRunnableOnCore, SystemState.getTcbWitnessed?_eq_none hT]
    exact .refl st
  | some tcb =>
    cases hD : wakeDeclines st c tid with
    | true =>
      simp only [enqueueRunnableOnCore, SystemState.getTcbWitnessed?_eq_some hT, hD, ite_true]
      exact .refl st
    | false =>
      have hPre := (SystemState.getTcb?_eq_some_iff st tid tcb).mp hT
      let st1 : SystemState :=
        { st with objects := st.objects.insert tid.toObjId (.tcb (tcb.setIpcState .ready)) }
      have a1 : SystemState.releaseStateAgree st1 st :=
        ⟨.insert hInv rfl (fun _ => by rw [hPre]; rfl), rfl⟩
      refine (SystemState.releaseStateAgree.of_agreeOffRunLinks (st := st1)
        (enqueueRunnableOnCore_objectsAgree_marked st c tid tcb hT hD) ?_).trans a1
      rcases enqueueRunnableOnCore_scheduler_cases st c tid with h | ⟨E, p, h⟩ <;> rw [h] <;> rfl

/-- WS-ZA ZA6.4: the wake keeps every context's refill view: it writes the
woken thread's state and run-queue links, no context. -/
theorem enqueueRunnableOnCore_refillViewsKept (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    RefillViewsKept (enqueueRunnableOnCore st c tid) st := by
  cases hT : st.getTcb? tid with
  | none =>
    simp only [enqueueRunnableOnCore, SystemState.getTcbWitnessed?_eq_none hT]
    exact .refl st
  | some tcb =>
    cases hD : wakeDeclines st c tid with
    | true =>
      simp only [enqueueRunnableOnCore, SystemState.getTcbWitnessed?_eq_some hT, hD, ite_true]
      exact .refl st
    | false =>
      have hPre := (SystemState.getTcb?_eq_some_iff st tid tcb).mp hT
      let st1 : SystemState :=
        { st with objects := st.objects.insert tid.toObjId (.tcb (tcb.setIpcState .ready)) }
      have a1 : RefillViewsKept st1 st := .insert hInv rfl (by rw [hPre]; rfl)
      exact (RefillViewsKept.of_agreeOffRunLinks (st := st1)
        (enqueueRunnableOnCore_objectsAgree_marked st c tid tcb hT hD)).trans a1

/-- WS-ZA ZA6.6: the wake keeps every yield code: it writes the woken thread's
state and run-queue links, no context. -/
theorem enqueueRunnableOnCore_yieldLinksKept (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    YieldLinksKept (enqueueRunnableOnCore st c tid) st := by
  cases hT : st.getTcb? tid with
  | none =>
    simp only [enqueueRunnableOnCore, SystemState.getTcbWitnessed?_eq_none hT]
    exact .refl st
  | some tcb =>
    cases hD : wakeDeclines st c tid with
    | true =>
      simp only [enqueueRunnableOnCore, SystemState.getTcbWitnessed?_eq_some hT, hD, ite_true]
      exact .refl st
    | false =>
      have hPre := (SystemState.getTcb?_eq_some_iff st tid tcb).mp hT
      let st1 : SystemState :=
        { st with objects := st.objects.insert tid.toObjId (.tcb (tcb.setIpcState .ready)) }
      have a1 : YieldLinksKept st1 st := .insert hInv rfl (by rw [hPre]; rfl)
      exact (YieldLinksKept.of_agreeOffRunLinks (st := st1)
        (enqueueRunnableOnCore_objectsAgree_marked st c tid tcb hT hD)).trans a1

/-- WS-SX SX8.3: the wake keeps every notification-link code: it writes the
woken thread alone. -/
theorem enqueueRunnableOnCore_notificationLinksKept (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    NotificationLinksKept (enqueueRunnableOnCore st c tid) st := by
  cases hT : st.getTcb? tid with
  | none =>
    simp only [enqueueRunnableOnCore, SystemState.getTcbWitnessed?_eq_none hT]
    exact .refl st
  | some tcb =>
    cases hD : wakeDeclines st c tid with
    | true =>
      simp only [enqueueRunnableOnCore, SystemState.getTcbWitnessed?_eq_some hT, hD, ite_true]
      exact .refl st
    | false =>
      have hPre := (SystemState.getTcb?_eq_some_iff st tid tcb).mp hT
      let st1 : SystemState :=
        { st with objects := st.objects.insert tid.toObjId (.tcb (tcb.setIpcState .ready)) }
      have a1 : NotificationLinksKept st1 st := .insert hInv rfl (by rw [hPre]; rfl)
      exact (NotificationLinksKept.of_agreeOffRunLinks (st := st1)
        (enqueueRunnableOnCore_objectsAgree_marked st c tid tcb hT hD)).trans a1

/-- WS-SM SM5.C.2/.9 (plan §3.3): the core a thread is woken onto.

A thread bound to `some c'` (`cpuAffinity = some c'`) wakes onto `c'`; an
*unbound* thread (`cpuAffinity = none`, the TCB field default) wakes onto the
boot core (`bootCoreId`) — this is the SM5.C.9 "boot-time default affinity =
`bootCoreId`" rule, realised as the default *wake target* rather than by
mutating the field (keeping the trace byte-identical).  It is the thread's home:
the placement invariant (`currentDequeuedUnique`, WS-ZA ZA6.3) keeps every thread
current or queued only on the core this names, as seL4 keeps a thread on its
`tcbAffinity` core, although `affinityAdmitsCore` alone admits an unbound thread
on any core.  A `tid` that does not resolve to a TCB also defaults to `bootCoreId`
(fail-safe).

Pure function of `(st, tid)`; deterministic; total (`CoreId` is inhabited by
`bootCoreId`). -/
def determineTargetCore (st : SystemState) (tid : SeLe4n.ThreadId) : CoreId :=
  match st.getTcb? tid with
  | some tcb =>
      match tcb.cpuAffinity with
      | some c' => c'
      | none    => bootCoreId
  | none => bootCoreId

/-- WS-ZA ZA6.3: a thread is homed on the core `determineTargetCore` names. -/
theorem homedOn_determineTargetCore (st : SystemState) (tid : SeLe4n.ThreadId) :
    st.homedOn tid (determineTargetCore st tid) := fun x hx => by
  unfold determineTargetCore; simp only [hx]; cases hA : x.cpuAffinity <;> simp

/-- WS-ZA ZA6.3: ...and a thread with a TCB homed on `c` has `c` for its
`determineTargetCore`. -/
theorem determineTargetCore_eq_of_homedOn {st : SystemState} {tid : SeLe4n.ThreadId}
    {c : CoreId} {x : TCB} (hx : st.getTcb? tid = some x) (h : st.homedOn tid c) :
    determineTargetCore st tid = c := by
  have := h x hx
  unfold determineTargetCore; rw [hx]; cases hA : x.cpuAffinity <;> simp_all

/-- WS-ZA ZA6.3: an active thread homed on `c` has `c` for its
`determineTargetCore`. -/
theorem determineTargetCore_eq_of_active_homedOn {st : SystemState} {tid : SeLe4n.ThreadId}
    {c : CoreId} (ha : st.activeAt tid) (h : st.homedOn tid c) :
    determineTargetCore st tid = c :=
  let ⟨_, hx, _⟩ := ha; determineTargetCore_eq_of_homedOn hx h

/-- WS-SM SM6.E (PR #831 review 4, P1): the core **actually running** `tid` —
the first core whose current slot holds it (`none` when not current anywhere).
`determineTargetCore` is the wake/queue *home* (affinity defaulting to boot).
On a committed state the two agree: an affinity change that moves a running
thread's home takes it off the core it ran on in the same transition
(`setThreadCpuAffinityWithMigration`'s vacate, WS-ZA ZA6.3), so the placement
invariant (`currentDequeuedUnique`'s `currentHome`) holds.  A suspend still
deschedules and pokes the core that is running the thread, read here, rather
than its home: the core it acts on is then the one whose slot it clears, whether
or not that invariant is known of the state it is handed.  Completeness of the
first-match scan rests on `currentThreadUniqueAcrossCores`
(`Scheduler/Invariant/PerCore.lean`, audit closure): a thread is current on
at most one core.

**Lives here, beside `determineTargetCore`, not in `Lifecycle/Suspend.lean`
(PR #861 review round 39) and no longer in `Scheduler/Operations/Core.lean`
(the reschedule-SGI accumulator, KSC-1).**  The unbind path needs it — its
preemption guard was keyed on `determineTargetCore` while the wrapper's
reschedule was keyed on this, and those diverge for exactly the case the
paragraph above describes — and so does `markKeyChangeFor`
(`Scheduler/Operations/ReschedulePending.lean`), which `Core.lean`'s import
chain sits above; the two homes of a
thread's placement are answered side by side.  `Lifecycle.Suspend.runningCoreOf?`
remains a working name via an `export`, so every existing qualified reference
is unchanged. -/
noncomputable def runningCoreOf? (st : SystemState) (tid : SeLe4n.ThreadId) : Option CoreId :=
  SeLe4n.Kernel.Concurrency.allCores.find? (fun c =>
    st.scheduler.currentOnCore c == some tid)

/-- WS-ZA ZA5.2: every core, each as the `some` the running-core search answers:
a closed list, so an answer drawn from it is never built. -/
def allCoresSome : List (Option CoreId) := SeLe4n.Kernel.Concurrency.allCores.map some

/-- WS-ZA ZA5.2: the running-core search over cores already wrapped in `some`,
each core's current-thread code compared with the thread's, so the answer is the
list's own cell and no closure is built (`runningCoreOf?_eq_impl`). -/
def runningCoreOfOver (st : SystemState) (tid : SeLe4n.ThreadId) :
    List (Option CoreId) → Option CoreId
  | [] => none
  | o :: os =>
    match o with
    | some c => if SeLe4n.ThreadId.linkIs (st.scheduler.currentCode.get c) tid then o
                else runningCoreOfOver st tid os
    | none => runningCoreOfOver st tid os

/-- WS-ZA ZA5.2: the compiled `runningCoreOf?`. -/
@[inline] def runningCoreOfImpl (st : SystemState) (tid : SeLe4n.ThreadId) : Option CoreId :=
  runningCoreOfOver st tid allCoresSome

@[csimp] theorem runningCoreOf?_eq_impl : @runningCoreOf? = @runningCoreOfImpl := by
  funext st tid
  unfold runningCoreOf? runningCoreOfImpl allCoresSome
  induction SeLe4n.Kernel.Concurrency.allCores with
  | nil => rfl
  | cons c cs ih =>
    rw [List.find?_cons, List.map_cons, runningCoreOfOver, currentOnCore_beq_some]
    cases hc : SeLe4n.ThreadId.linkIs (st.scheduler.currentCode.get c) tid
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · rfl

/-- WS-ZA ZA5.2: the placement search over cores already wrapped in `some`, each
core asked of the thread's own run-queue link and the core's current-thread
code, so the answer is the list's own cell and no closure is built
(`placedCoreOf?_eq_impl`). -/
def placedCoreOfOver (st : SystemState) (tid : SeLe4n.ThreadId) :
    List (Option CoreId) → Option CoreId
  | [] => none
  | o :: os =>
    match o with
    | some c => if st.queuedOn c tid || SeLe4n.ThreadId.linkIs (st.scheduler.currentCode.get c) tid then o
                else placedCoreOfOver st tid os
    | none => placedCoreOfOver st tid os

/-- WS-ZA ZA5.2: the compiled `placedCoreOf?`. -/
@[inline] def placedCoreOfImpl (st : SystemState) (tid : SeLe4n.ThreadId) : Option CoreId :=
  placedCoreOfOver st tid allCoresSome

@[csimp] theorem placedCoreOf?_eq_impl : @placedCoreOf? = @placedCoreOfImpl := by
  funext st tid
  unfold placedCoreOf? placedCoreOfImpl allCoresSome
  induction SeLe4n.Kernel.Concurrency.allCores with
  | nil => rfl
  | cons c cs ih =>
    rw [List.find?_cons, List.map_cons, placedCoreOfOver, currentOnCore_beq_some]
    cases hc : (st.queuedOn c tid || SeLe4n.ThreadId.linkIs (st.scheduler.currentCode.get c) tid)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · rfl

/-- A thread no core runs is current on no core. -/
theorem runningCoreOf?_none_currentOnCore {st : SystemState} {tid : SeLe4n.ThreadId}
    (h : runningCoreOf? st tid = none) (c : CoreId) : st.scheduler.currentOnCore c ≠ some tid := by
  intro hc
  have := List.find?_eq_none.mp h c (SeLe4n.Kernel.Concurrency.mem_allCores c)
  simp [hc] at this

/-- The core `runningCoreOf?` names runs the thread. -/
theorem runningCoreOf?_some_currentOnCore {st : SystemState} {tid : SeLe4n.ThreadId} {r : CoreId}
    (h : runningCoreOf? st tid = some r) : st.scheduler.currentOnCore r = some tid := by
  simpa using List.find?_some h

/-- **WS-RR RR7.30**: the routing decision never names a PE the board does not
have.

`setThreadCpuAffinityWithMigration` refuses an affinity at or above
`machine.declaredCoreCount` and `bootAffinitiesDeclared` refuses a configured
one, so every *pinned* thread is already inside the declared set.  This is the
other half — the unpinned one — and it is the half nothing stated: a thread with
`cpuAffinity = none`, and a `tid` that resolves to no TCB at all, both route to
`bootCoreId`, which is core `0`, and every binding declares at least one PE
(`PlatformBinding.coreCountPos`, carried onto the machine by
`declaredCoreCountAgrees`).  Together with the two refusals, no thread is ever
enqueued on a core `chooseThreadEffectiveOnCore` would find empty.

Stated against `machine.declaredCoreCount` rather than against a binding's
`coreCount` because that is what a kernel transition can read; the hypothesis is
the pinned invariant the two refusals maintain, supplied rather than assumed. -/
theorem determineTargetCore_lt_declaredCoreCount (st : SystemState)
    (tid : SeLe4n.ThreadId) (hPos : 0 < st.machine.declaredCoreCount)
    (hAff : ∀ tcb, st.getTcb? tid = some tcb →
        ∀ c, tcb.cpuAffinity = some c → c.val < st.machine.declaredCoreCount) :
    (determineTargetCore st tid).val < st.machine.declaredCoreCount := by
  unfold determineTargetCore
  cases hT : st.getTcb? tid with
  | none => simpa [bootCoreId] using hPos
  | some tcb =>
    cases hA : tcb.cpuAffinity with
    | none => simp only [hA]; simpa [bootCoreId] using hPos
    | some c => simp only [hA]; simpa using hAff tcb hT c hA

/-- WS-SM SM5.C.2 / WS-RR RR2.3: `determineTargetCore` depends on the thread only
through its TCB's `cpuAffinity` — two states whose `getTcb?` agree up to
`cpuAffinity` route the thread to the same core.  The congruence that lets a
wake's SGI target be read at the pre-state rather than at the post-store wake
site, and that lets the cross-core donation arms resolve the replenishment
migration's endpoints before the rebinding runs.

Lives here, beside the definition, since RR2.3: it used to sit in
`IPC/CrossCore/NotificationSignal.lean`, which the donation operations cannot
see, and a second copy of a four-line congruence is exactly the duplication this
project treats as debt. -/
theorem determineTargetCore_congr (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (h : (st'.getTcb? tid).map (·.cpuAffinity) = (st.getTcb? tid).map (·.cpuAffinity)) :
    determineTargetCore st' tid = determineTargetCore st tid := by
  cases hT' : st'.getTcb? tid with
  | none => cases hT : st.getTcb? tid with
    | none => simp [determineTargetCore, hT', hT]
    | some t => rw [hT', hT] at h; simp at h
  | some t' => cases hT : st.getTcb? tid with
    | none => rw [hT', hT] at h; simp at h
    | some t =>
      have hAff : t'.cpuAffinity = t.cpuAffinity := by rw [hT', hT] at h; simpa using h
      simp [determineTargetCore, hT', hT, hAff]

/-- WS-ZA ZA4.5: a step that writes only run-queue links moves no thread's home
core — `determineTargetCore` reads `cpuAffinity`, which is off the links. -/
theorem determineTargetCore_of_objectsAgreeOffRunLinks {st st' : SystemState}
    (h : st'.objectsAgreeOffRunLinks st) (tid : SeLe4n.ThreadId) :
    determineTargetCore st' tid = determineTargetCore st tid :=
  determineTargetCore_congr st st' tid
    (TCB.map_proj_eq_of_map_withoutRunLinks_eq (·.cpuAffinity) (h.getTcb? tid))

-- ============================================================================
-- The placement primitives — a removal at a core, at a pre-resolved placement,
-- and at the placement the state resolves
-- ============================================================================
--
-- **Relocated from `IPC/CrossCore/EndpointCall.lean` at `v0.35.158`.**
-- `removeRunnableOnCore` (SM6.A.1) and the state-resolved `descheduleAt` /
-- `descheduleAtPlacement` (WS-RR RR8.6, PR #895 review round 10) were declared
-- in the IPC cross-core layer because the `.call` rendezvous was their first
-- consumer.  They are scheduler operations — a run queue and a current slot are
-- all they read or write — and the cancellation reclaim's holder deschedule
-- (`descheduleUnboundHolder`, `Lifecycle/Suspend.lean`) is an asker that layer
-- cannot reach: `Lifecycle/Suspend.lean` and `IPC/CrossCore/EndpointCall.lean`
-- both import this module and neither imports the other.  *When a question has
-- one owner and an asker that cannot see it, the owner is in the wrong layer.*
-- The definitions sit beside `placedCoreOf?`, the resolver the state-resolved
-- form is defined by, and beside `determineTargetCore_congr`, which their home
-- core frames consume.  The `SeLe4n.Kernel` namespace is unchanged, so nothing
-- in the tree is renamed; the bridge to the single-core `removeRunnable`
-- (`removeRunnableOnCore_bootCoreId`) stays in the IPC layer, which is the
-- first layer that can name both sides of it.

/-- WS-SM SM6.A.1 (plan §3.2 steps 5–6): the per-core generalisation of
`removeRunnable`. Removes `tid` from core `c`'s run queue and, if `tid` is
core `c`'s current thread, clears `c`'s current slot. Only core `c`'s
scheduler slots are touched; every other core is framed out.

The single-core `removeRunnable` (bootCore-pinned) is exactly the `bootCoreId`
instance — see `removeRunnableOnCore_bootCoreId`. -/
def removeRunnableOnCore (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId) :
    SystemState :=
  -- WS-ZA ZA4.5: the dequeue unlinks the thread's run-queue links in the TCBs.
  st.runDescheduleOnCore c tid

/-- WS-ZA ZA4.5: the dequeue writes only the object store (the run-queue links
of the dequeued thread and its neighbours) and the scheduler. -/
theorem removeRunnableOnCore_onlyObjectsSchedulerDiffer (st : SystemState)
    (tid : SeLe4n.ThreadId) (c : CoreId) :
    (removeRunnableOnCore st tid c).onlyObjectsSchedulerDiffer st :=
  SystemState.runDescheduleOnCore_onlyObjectsSchedulerDiffer st c tid

/-- WS-UC UC3: the dequeue keeps the store's capacity. -/
@[simp] theorem removeRunnableOnCore_objects_capacity (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) : (removeRunnableOnCore st tid c).objects.capacity = st.objects.capacity :=
  SystemState.runDescheduleOnCore_objects_capacity st c tid

@[simp] theorem removeRunnableOnCore_lifecycle (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId) :
    (removeRunnableOnCore st tid c).lifecycle = st.lifecycle :=
  (congrArg SystemState.lifecycle (removeRunnableOnCore_onlyObjectsSchedulerDiffer st tid c).eq :)
@[simp] theorem removeRunnableOnCore_idPools (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId) :
    (removeRunnableOnCore st tid c).idPools = st.idPools :=
  (congrArg SystemState.idPools (removeRunnableOnCore_onlyObjectsSchedulerDiffer st tid c).eq :)
@[simp] theorem removeRunnableOnCore_asidPools (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId) :
    (removeRunnableOnCore st tid c).asidPools = st.asidPools :=
  (congrArg SystemState.asidPools (removeRunnableOnCore_onlyObjectsSchedulerDiffer st tid c).eq :)

/-- WS-ZA ZA4.5: the dequeue changes no object off the run-queue links (was
`removeRunnableOnCore_preserves_objects` while the links lived in the
scheduler). -/
theorem removeRunnableOnCore_objectsAgreeOffRunLinks (st : SystemState)
    (tid : SeLe4n.ThreadId) (c : CoreId) :
    (removeRunnableOnCore st tid c).objectsAgreeOffRunLinks st :=
  SystemState.runDescheduleOnCore_objectsAgreeOffRunLinks st c tid

/-- WS-SX SX53.2 part 8: the dequeue is a kind-preserving write. -/
theorem removeRunnableOnCore_kindPreservingWrite (st : SystemState)
    (tid : SeLe4n.ThreadId) (c : CoreId) : kindPreservingWrite st (removeRunnableOnCore st tid c) :=
  (removeRunnableOnCore_objectsAgreeOffRunLinks st tid c).kindPreserving
    (removeRunnableOnCore_onlyObjectsSchedulerDiffer st tid c).ghostsKept

/-- WS-ZA ZA4.5: what the dequeue does to the scheduler — core `c`'s ghost
queue loses `tid`, its concrete ends are the unlinked ends, and its `current`
slot is cleared if `tid` held it. -/
theorem removeRunnableOnCore_scheduler (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) :
    (removeRunnableOnCore st tid c).scheduler =
      SchedulerState.markReschedulePendingOnCoreIf
        (((st.scheduler.setRunQueueEndsOnCore c (st.runRemoveEnds c tid)).setRunQueueOnCore c
          ((st.scheduler.runQueueOnCore c).remove tid)).setCurrentOnCore c
          (if (st.scheduler.currentOnCore c) = some tid then none
            else (st.scheduler.currentOnCore c)))
        c (st.scheduler.currentOnCore c == some tid) :=
  SystemState.runDescheduleOnCore_scheduler st c tid

theorem removeRunnableOnCore_objects_invExt (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) (hInv : st.objects.invExt) :
    (removeRunnableOnCore st tid c).objects.invExt :=
  SystemState.runDescheduleOnCore_objects_invExt st c tid hInv

/-- **WS-RR RR8.6**: remove `tid` from a placement its caller has already
resolved — `descheduleAtPlacement`'s body, split out so a transition that must
declare its footprint *before* it runs can resolve the placement on the
pre-state and remove at it later, through the one primitive the state-resolved
form is defined by.  `suspendThreadOnCore` is that transition: its scheduler
footprint (`suspendThreadOnCoreLockSet`) is declared over `placedCoreOf?`
of the syscall's pre-state, and nothing between the resolution and this removal
moves a thread between scheduler slots — the IPC teardown and both donation
arms write no run queue and no current slot — so the
pre-resolved placement is the placement the removal finds.

A removal at `none` is the identity: a thread the state places nowhere is on no
scheduler slot to be taken off. -/
def descheduleAt (st : SystemState) (tid : SeLe4n.ThreadId) (placed : Option CoreId) :
    SystemState :=
  match placed with
  | some c => removeRunnableOnCore st tid c
  | none => st

/-- **Deschedule `tid` wherever it actually is.**

The one step for "take this thread off the scheduler", for the reason round 10
gave and then did not finish applying: `removeRunnableOnCore` accepts a core
from *anyone*, so protecting one named wrapper leaves every direct caller free
to hand it a proxy.  Round 10 removed the core parameter from
`replyRecvHolderDeschedule` and left its sibling arm calling the primitive
directly with `determineExecutingCore`'s answer, so the same defect survived
twenty-five lines away (PR #895 review round 11).

A caller that knows the core — the executing core of a syscall, a wake target
it just computed — still calls `removeRunnableOnCore` directly and should.  This
is for the other case: a thread *resolved from the state*, whose placement is a
fact to look up rather than a parameter to pass. -/
def descheduleAtPlacement (st : SystemState) (tid : SeLe4n.ThreadId) : SystemState :=
  descheduleAt st tid (placedCoreOf? st tid)

/-- The cores `descheduleAtPlacement` may write, read off the SAME resolver the
step itself uses — so a footprint and its transition cannot name different
cores, which is the divergence round 10's cut introduced. -/
noncomputable def descheduleAtPlacementCores (st : SystemState) (tid : SeLe4n.ThreadId) : List CoreId :=
  match placedCoreOf? st tid with
  | some c => [c]
  | none => []

/-- WS-ZA ZA4.5: the dequeue keeps the run queues in agreement with the links. -/
theorem removeRunnableOnCore_runQueueStage (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) : SystemState.RunQueueStage st (removeRunnableOnCore st tid c) :=
  SystemState.RunQueueStage.runDescheduleOnCore st c tid

/-- ...and so does the removal at a resolved placement, on either arm. -/
theorem descheduleAt_runQueueStage (st : SystemState) (tid : SeLe4n.ThreadId)
    (placed : Option CoreId) : SystemState.RunQueueStage st (descheduleAt st tid placed) := by
  unfold descheduleAt
  cases placed with
  | none => exact SystemState.RunQueueStage.refl st
  | some c => exact removeRunnableOnCore_runQueueStage st tid c

/-- WS-RR RR2.9 (frame): descheduling a thread on a core writes that core's run
queue and current slot and nothing else — in particular **no** replenish queue.
The reply path's donation return composes the SM5.H replenishment migration with
this deschedule, so the affinity invariant the migration establishes has to
survive it. -/
@[simp] theorem removeRunnableOnCore_replenishQueueOnCore (st : SystemState)
    (tid : SeLe4n.ThreadId) (c c' : CoreId) :
    (removeRunnableOnCore st tid c).scheduler.replenishQueueOnCore c'
      = st.scheduler.replenishQueueOnCore c' := by
  simp [removeRunnableOnCore]

@[simp] theorem removeRunnableOnCore_releaseSlots (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) :
    (removeRunnableOnCore st tid c).scheduler.releaseSlots = st.scheduler.releaseSlots :=
  SystemState.runDescheduleOnCore_releaseSlots st c tid



/-- **WS-RR RR8.16** (`v0.35.200`): ...and not the derivation tree, for the same
reason.  Stated beside the object frame because the capability bundle reads
`cdt` exactly as it reads the store, and both IPC spines end in
this removal. -/
@[simp] theorem removeRunnableOnCore_cdt (st : SystemState)
    (tid : SeLe4n.ThreadId) (c : CoreId) :
    (removeRunnableOnCore st tid c).cdt = st.cdt := by
  have h := removeRunnableOnCore_onlyObjectsSchedulerDiffer st tid c
  replace h := h.eq
  rw [h]

/-- The step writes no object off the run-queue links, at either branch
(WS-ZA ZA4.5; was an object-store equality while the links lived in the
scheduler). -/
theorem descheduleAtPlacement_objectsAgreeOffRunLinks (st : SystemState)
    (tid : SeLe4n.ThreadId) : (descheduleAtPlacement st tid).objectsAgreeOffRunLinks st := by
  unfold descheduleAtPlacement descheduleAt
  split
  · exact removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _
  · exact .refl _

/-- WS-WQ WQ3.3: …and it is a run write (`objectsRunStep`): it rewrites the
shared pair of queued threads alone. -/
theorem descheduleAtPlacement_objectsRunStep (st : SystemState) (tid : SeLe4n.ThreadId)
    (hR : st.runQueueRefined) : (descheduleAtPlacement st tid).objectsRunStep st := by
  unfold descheduleAtPlacement descheduleAt
  split
  · exact SystemState.runDescheduleOnCore_objectsRunStep tid (hR _)
  · exact .refl _

/-- ...and it writes only the object store and the scheduler. -/
theorem descheduleAtPlacement_onlyObjectsSchedulerDiffer (st : SystemState)
    (tid : SeLe4n.ThreadId) : (descheduleAtPlacement st tid).onlyObjectsSchedulerDiffer st := by
  unfold descheduleAtPlacement descheduleAt
  split
  · exact removeRunnableOnCore_onlyObjectsSchedulerDiffer _ _ _
  · exact .refl _

/-- WS-UC UC3: the deschedule keeps the store's capacity. -/
@[simp] theorem descheduleAtPlacement_objects_capacity (st : SystemState) (tid : SeLe4n.ThreadId) :
    (descheduleAtPlacement st tid).objects.capacity = st.objects.capacity := by
  unfold descheduleAtPlacement descheduleAt
  split
  · exact removeRunnableOnCore_objects_capacity _ _ _
  · rfl

/-- WS-SX SX53.2 part 8: the deschedule is a kind-preserving write. -/
theorem descheduleAtPlacement_kindPreservingWrite (st : SystemState) (tid : SeLe4n.ThreadId) :
    kindPreservingWrite st (descheduleAtPlacement st tid) :=
  (descheduleAtPlacement_objectsAgreeOffRunLinks st tid).kindPreserving
    (descheduleAtPlacement_onlyObjectsSchedulerDiffer st tid).ghostsKept

@[simp] theorem descheduleAtPlacement_lifecycle (st : SystemState) (tid : SeLe4n.ThreadId) :
    (descheduleAtPlacement st tid).lifecycle = st.lifecycle :=
  (congrArg SystemState.lifecycle (descheduleAtPlacement_onlyObjectsSchedulerDiffer st tid).eq :)
@[simp] theorem descheduleAtPlacement_objectIndex (st : SystemState) (tid : SeLe4n.ThreadId) :
    (descheduleAtPlacement st tid).objectIndex = st.objectIndex :=
  (congrArg SystemState.objectIndex (descheduleAtPlacement_onlyObjectsSchedulerDiffer st tid).eq :)
@[simp] theorem descheduleAtPlacement_objectIndexSet (st : SystemState) (tid : SeLe4n.ThreadId) :
    (descheduleAtPlacement st tid).objectIndexSet = st.objectIndexSet :=
  (congrArg SystemState.objectIndexSet (descheduleAtPlacement_onlyObjectsSchedulerDiffer st tid).eq :)
@[simp] theorem descheduleAtPlacement_idPools (st : SystemState) (tid : SeLe4n.ThreadId) :
    (descheduleAtPlacement st tid).idPools = st.idPools :=
  (congrArg SystemState.idPools (descheduleAtPlacement_onlyObjectsSchedulerDiffer st tid).eq :)
@[simp] theorem descheduleAtPlacement_asidPools (st : SystemState) (tid : SeLe4n.ThreadId) :
    (descheduleAtPlacement st tid).asidPools = st.asidPools :=
  (congrArg SystemState.asidPools (descheduleAtPlacement_onlyObjectsSchedulerDiffer st tid).eq :)
/-- **WS-RR RR8.12 Cut C6e**: and so it keeps object-store integrity — the form
every consumer that hands a descheduled state to a step reading `invExt` wants.
Stated here rather than re-derived: it was spelled inline at three sites in
`Kernel/API.lean`, which is the duplication this project retires. -/
theorem descheduleAtPlacement_preserves_objects_invExt (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    (descheduleAtPlacement st tid).objects.invExt := by
  unfold descheduleAtPlacement descheduleAt
  split
  · exact removeRunnableOnCore_objects_invExt _ _ _ hInv
  · exact hInv

/-- ...and the derivation tree itself (`v0.35.199`). -/
@[simp] theorem descheduleAtPlacement_cdt (st : SystemState)
    (tid : SeLe4n.ThreadId) :
    (descheduleAtPlacement st tid).cdt = st.cdt := by
  have h := descheduleAtPlacement_onlyObjectsSchedulerDiffer st tid
  replace h := h.eq
  rw [h]

/-- WS-RR RR8.11: ...and hence moves no thread's home core.  Stated beside the
object frame it is derived from, because the SM5.H replenish-affinity invariant
reads `determineTargetCore` at whichever thread a scheduling context is bound to
and the cancellation composite ends in this removal. -/
@[simp] theorem descheduleAtPlacement_determineTargetCore (st : SystemState)
    (tid x : SeLe4n.ThreadId) :
    determineTargetCore (descheduleAtPlacement st tid) x = determineTargetCore st x :=
  determineTargetCore_of_objectsAgreeOffRunLinks
    (descheduleAtPlacement_objectsAgreeOffRunLinks st tid) x


/-- **WS-RR RR8.12**: the bare removal moves no thread's home core either.

`removeRunnableOnCore` writes only `scheduler`, and `determineTargetCore` reads
`cpuAffinity` through the object store -- so a *pre-state* scheduler footprint
may name a core that a deschedule-shaped step later writes at, rather than
assuming the two coincide.  The sibling of
`descheduleAtPlacement_determineTargetCore` above, at the primitive that one
composes. -/
@[simp] theorem removeRunnableOnCore_determineTargetCore (st : SystemState)
    (tid x : SeLe4n.ThreadId) (c : CoreId) :
    determineTargetCore (removeRunnableOnCore st tid c) x = determineTargetCore st x :=
  determineTargetCore_of_objectsAgreeOffRunLinks
    (removeRunnableOnCore_objectsAgreeOffRunLinks st tid c) x

/-- `placedCoreOf?` reads each thread's run-queue core (from its TCB) and each
core's current slot, so a step that keeps every thread's run-queue core
(`RunCoresAgree`) and every current slot places every thread alike. -/
theorem placedCoreOf?_congr_of_runCores_current_eq {st st' : SystemState}
    (tid : SeLe4n.ThreadId) (hQ : SystemState.RunCoresAgree st' st)
    (h : ∀ c : CoreId, st'.scheduler.currentOnCore c = st.scheduler.currentOnCore c) :
    placedCoreOf? st' tid = placedCoreOf? st tid := by
  unfold placedCoreOf?
  have hp : (fun c : CoreId => st'.queuedOn c tid
      || st'.scheduler.currentOnCore c == some tid)
      = (fun c : CoreId => st.queuedOn c tid
      || st.scheduler.currentOnCore c == some tid) := by
    funext c; rw [hQ.queuedOn c tid, h c]
  rw [hp]

/-- ...and the core list it produces moves with it. -/
theorem descheduleAtPlacementCores_congr_of_runCores_current_eq {st st' : SystemState}
    (tid : SeLe4n.ThreadId) (hQ : SystemState.RunCoresAgree st' st)
    (h : ∀ c : CoreId, st'.scheduler.currentOnCore c = st.scheduler.currentOnCore c) :
    descheduleAtPlacementCores st' tid = descheduleAtPlacementCores st tid := by
  unfold descheduleAtPlacementCores
  rw [placedCoreOf?_congr_of_runCores_current_eq tid hQ h]

/-- The core list is the resolver's answer as a list — the shape a pre-resolved
removal's write set (`descheduleAt … placed`, confined to `placed.toList`) is
stated in, so the two spellings of "the cores a placement removal writes" are
one fact rather than two definitions a reader must compare. -/
theorem descheduleAtPlacementCores_eq_toList (st : SystemState) (tid : SeLe4n.ThreadId) :
    descheduleAtPlacementCores st tid = (placedCoreOf? st tid).toList := by
  unfold descheduleAtPlacementCores
  cases placedCoreOf? st tid <;> rfl

/-- A thread placed on exactly one core — queued or current on `w`, and on no
other core — is placed there by the resolver.  The `find?` takes the first
satisfying core, and with one candidate there is no other to take. -/
theorem placedCoreOf?_eq_some_of_unique (st : SystemState) (tid : SeLe4n.ThreadId)
    (w : CoreId)
    (hw : (st.queuedOn w tid
      || st.scheduler.currentOnCore w == some tid) = true)
    (hOther : ∀ c : CoreId, c ≠ w →
      (st.queuedOn c tid
        || st.scheduler.currentOnCore c == some tid) = false) :
    placedCoreOf? st tid = some w := by
  cases hp : placedCoreOf? st tid with
  | none =>
    have hIs := placedCoreOf?_isSome_iff st tid
    rw [hp, Option.isSome_none] at hIs
    have hAny : (runnableOnSomeCore st tid || runningOnSomeCore st tid) = true := by
      unfold runnableOnSomeCore runningOnSomeCore
      rcases Bool.or_eq_true_iff.mp hw with h1 | h2
      · exact Bool.or_eq_true_iff.mpr (Or.inl
          (List.any_eq_true.mpr ⟨w, SeLe4n.Kernel.Concurrency.mem_allCores w, h1⟩))
      · exact Bool.or_eq_true_iff.mpr (Or.inr
          (List.any_eq_true.mpr ⟨w, SeLe4n.Kernel.Concurrency.mem_allCores w, h2⟩))
    rw [hAny] at hIs
    exact absurd hIs Bool.false_ne_true
  | some x =>
    have hx := placedCoreOf?_sound st tid x hp
    by_cases hxw : x = w
    · rw [hxw]
    · rw [hOther x hxw] at hx
      exact absurd hx Bool.false_ne_true

/-- ...and never advances the machine timer, at either branch (`v0.35.37`).  The
reply path's donation return composes this step, and its `machine` frame reaches
back to the return through it. -/
@[simp] theorem descheduleAtPlacement_machine_eq (st : SystemState)
    (tid : SeLe4n.ThreadId) : (descheduleAtPlacement st tid).machine = st.machine := by
  have h := descheduleAtPlacement_onlyObjectsSchedulerDiffer st tid
  replace h := h.eq
  rw [h]

/-- ...and no replenish queue, at either branch.  All three facts are proved HERE
rather than at each consumer: a caller that re-derives them per core is how the
`serverCore` parameter got threaded into three proofs and one of them kept it
after the transition stopped using it. -/
@[simp] theorem descheduleAtPlacement_replenishQueueOnCore (st : SystemState)
    (tid : SeLe4n.ThreadId) (c : CoreId) :
    (descheduleAtPlacement st tid).scheduler.replenishQueueOnCore c
      = st.scheduler.replenishQueueOnCore c := by
  unfold descheduleAtPlacement descheduleAt
  split
  · exact removeRunnableOnCore_replenishQueueOnCore _ _ _ _
  · rfl

@[simp] theorem descheduleAtPlacement_releaseSlots (st : SystemState) (tid : SeLe4n.ThreadId) :
    (descheduleAtPlacement st tid).scheduler.releaseSlots = st.scheduler.releaseSlots := by
  unfold descheduleAtPlacement descheduleAt
  split
  · exact removeRunnableOnCore_releaseSlots _ _ _
  · rfl

/-- `removeRunnableOnCore` preserves every `getTcb?` lookup off the run-queue
links (WS-ZA ZA4.5). -/
theorem removeRunnableOnCore_getTcb? (st : SystemState)
    (tid : SeLe4n.ThreadId) (c : CoreId) (x : SeLe4n.ThreadId) :
    ((removeRunnableOnCore st tid c).getTcb? x).map TCB.withoutRunLinks
      = (st.getTcb? x).map TCB.withoutRunLinks :=
  (removeRunnableOnCore_objectsAgreeOffRunLinks st tid c).getTcb? x

/-- `removeRunnableOnCore` writes core `c`'s run-queue slot to `remove tid`. -/
@[simp] theorem removeRunnableOnCore_runQueueOnCore_self (st : SystemState)
    (tid : SeLe4n.ThreadId) (c : CoreId) :
    (removeRunnableOnCore st tid c).scheduler.runQueueOnCore c
      = (st.scheduler.runQueueOnCore c).remove tid := by
  simp [removeRunnableOnCore]

/-- `removeRunnableOnCore` clears core `c`'s current slot when it held `tid`. -/
theorem removeRunnableOnCore_currentOnCore_self (st : SystemState)
    (tid : SeLe4n.ThreadId) (c : CoreId) :
    (removeRunnableOnCore st tid c).scheduler.currentOnCore c
      = if st.scheduler.currentOnCore c = some tid then none
        else st.scheduler.currentOnCore c := by
  simp [removeRunnableOnCore]

/-- After `removeRunnableOnCore`, `tid` is not in core `c`'s run queue. -/
theorem removeRunnableOnCore_not_mem_self (st : SystemState)
    (tid : SeLe4n.ThreadId) (c : CoreId) :
    tid ∉ (removeRunnableOnCore st tid c).scheduler.runQueueOnCore c := by
  rw [removeRunnableOnCore_runQueueOnCore_self]
  exact RunQueue.not_mem_remove_self _ tid

/-- WS-ZA ZA4.5: the removal takes `tid` off core `c`'s queue and moves no
other thread, nor `tid` on any other core, on or off a queue. -/
theorem removeRunnableOnCore_queuedOn (st : SystemState) (tid : SeLe4n.ThreadId) (c c' : CoreId)
    (y : SeLe4n.ThreadId) :
    (removeRunnableOnCore st tid c).queuedOn c' y =
      if y = tid ∧ c' = c then false else st.queuedOn c' y :=
  SystemState.runDescheduleOnCore_queuedOn st c tid c' y

/-- After `removeRunnableOnCore`, `tid` is not core `c`'s current thread. -/
theorem removeRunnableOnCore_currentOnCore_ne_self (st : SystemState)
    (tid : SeLe4n.ThreadId) (c : CoreId) :
    (removeRunnableOnCore st tid c).scheduler.currentOnCore c ≠ some tid := by
  rw [removeRunnableOnCore_currentOnCore_self]
  split
  · simp
  · assumption

/-- Cross-core frame: `removeRunnableOnCore` on core `c` leaves a *different*
core `c'`'s run-queue slot untouched (per-core locality). -/
theorem removeRunnableOnCore_runQueueOnCore_ne (st : SystemState)
    (tid : SeLe4n.ThreadId) (c c' : CoreId) (h : c ≠ c') :
    (removeRunnableOnCore st tid c).scheduler.runQueueOnCore c'
      = st.scheduler.runQueueOnCore c' := by
  simp [removeRunnableOnCore, SchedulerState.setCurrentOnCore_runQueueOnCore,
    SchedulerState.setRunQueueOnCore_runQueueOnCore_ne, h]

/-- Cross-core frame: `removeRunnableOnCore` on core `c` leaves a *different*
core `c'`'s current slot untouched (per-core locality). -/
theorem removeRunnableOnCore_currentOnCore_ne (st : SystemState)
    (tid : SeLe4n.ThreadId) (c c' : CoreId) (h : c ≠ c') :
    (removeRunnableOnCore st tid c).scheduler.currentOnCore c'
      = st.scheduler.currentOnCore c' := by
  simp [removeRunnableOnCore, SchedulerState.setRunQueueOnCore_currentOnCore,
    SchedulerState.setCurrentOnCore_currentOnCore_ne, h]

/-- `enqueueRunnableOnCore` leaves every core's active-domain slot untouched. -/
theorem enqueueRunnableOnCore_activeDomainOnCore (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (c' : CoreId) :
    (enqueueRunnableOnCore st c tid).scheduler.activeDomainOnCore c'
      = st.scheduler.activeDomainOnCore c' := by
  rcases enqueueRunnableOnCore_scheduler_cases st c tid with h | ⟨E, p, h⟩ <;> rw [h]
  simp only [SchedulerState.markReschedulePendingOnCore_activeDomainOnCore,
    SchedulerState.setRunQueueOnCore_activeDomainOnCore, SchedulerState.setRunQueueEndsOnCore_activeDomainOnCore]

/-- `enqueueRunnableOnCore` leaves every core's domain-time-remaining slot. -/
theorem enqueueRunnableOnCore_domainTimeRemainingOnCore (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (c' : CoreId) :
    (enqueueRunnableOnCore st c tid).scheduler.domainTimeRemainingOnCore c'
      = st.scheduler.domainTimeRemainingOnCore c' := by
  rcases enqueueRunnableOnCore_scheduler_cases st c tid with h | ⟨E, p, h⟩ <;> rw [h]
  simp only [SchedulerState.markReschedulePendingOnCore_domainTimeRemainingOnCore,
    SchedulerState.setRunQueueOnCore_domainTimeRemainingOnCore, SchedulerState.setRunQueueEndsOnCore_domainTimeRemainingOnCore]

/-- `enqueueRunnableOnCore` leaves every core's domain-schedule-index slot. -/
theorem enqueueRunnableOnCore_domainScheduleIndexOnCore (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (c' : CoreId) :
    (enqueueRunnableOnCore st c tid).scheduler.domainScheduleIndexOnCore c'
      = st.scheduler.domainScheduleIndexOnCore c' := by
  rcases enqueueRunnableOnCore_scheduler_cases st c tid with h | ⟨E, p, h⟩ <;> rw [h]
  simp only [SchedulerState.markReschedulePendingOnCore_domainScheduleIndexOnCore,
    SchedulerState.setRunQueueOnCore_domainScheduleIndexOnCore, SchedulerState.setRunQueueEndsOnCore_domainScheduleIndexOnCore]

/-- `enqueueRunnableOnCore` leaves the machine registers untouched. -/
@[simp] theorem enqueueRunnableOnCore_machineEq (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : (enqueueRunnableOnCore st c tid).machine = st.machine := by
  have h := (enqueueRunnableOnCore_onlyObjectsSchedulerDiffer st c tid).eq
  rw [h]

/-- `removeRunnableOnCore` leaves every core's machine registers untouched. -/
theorem removeRunnableOnCore_machine_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) : (removeRunnableOnCore st tid c).machine = st.machine := by
  have h := removeRunnableOnCore_onlyObjectsSchedulerDiffer st tid c
  replace h := h.eq
  rw [h]

/-- `removeRunnableOnCore` leaves every core's active-domain slot untouched. -/
theorem removeRunnableOnCore_activeDomainOnCore (st : SystemState) (tid : SeLe4n.ThreadId)
    (c c' : CoreId) :
    (removeRunnableOnCore st tid c).scheduler.activeDomainOnCore c'
      = st.scheduler.activeDomainOnCore c' := by
  simp [removeRunnableOnCore, SchedulerState.setCurrentOnCore_activeDomainOnCore,
    SchedulerState.setRunQueueOnCore_activeDomainOnCore]

/-- `removeRunnableOnCore` leaves every core's domain-time-remaining slot. -/
theorem removeRunnableOnCore_domainTimeRemainingOnCore (st : SystemState)
    (tid : SeLe4n.ThreadId) (c c' : CoreId) :
    (removeRunnableOnCore st tid c).scheduler.domainTimeRemainingOnCore c'
      = st.scheduler.domainTimeRemainingOnCore c' := by
  simp [removeRunnableOnCore, SchedulerState.setCurrentOnCore_domainTimeRemainingOnCore,
    SchedulerState.setRunQueueOnCore_domainTimeRemainingOnCore]

/-- `removeRunnableOnCore` leaves every core's domain-schedule-index slot. -/
theorem removeRunnableOnCore_domainScheduleIndexOnCore (st : SystemState)
    (tid : SeLe4n.ThreadId) (c c' : CoreId) :
    (removeRunnableOnCore st tid c).scheduler.domainScheduleIndexOnCore c'
      = st.scheduler.domainScheduleIndexOnCore c' := by
  simp [removeRunnableOnCore, SchedulerState.setCurrentOnCore_domainScheduleIndexOnCore,
    SchedulerState.setRunQueueOnCore_domainScheduleIndexOnCore]

/-- `v0.35.158`: `placedCoreOf?` reads one bit per core of each of its two
slices — *is `tid` in this queue*, *is `tid` this core's current thread* — so two
states agreeing on those two bits at every core place `tid` alike.  The finest of
the three congruences, and the one a removal of some OTHER thread satisfies: that
removal may clear a current slot, so the slot itself is not equal, but the bit
"is it `tid`" is. -/
theorem placedCoreOf?_congr_of_bits {st st' : SystemState} (tid : SeLe4n.ThreadId)
    (h : ∀ c : CoreId,
      st'.queuedOn c tid = st.queuedOn c tid
      ∧ (st'.scheduler.currentOnCore c == some tid)
        = (st.scheduler.currentOnCore c == some tid)) :
    placedCoreOf? st' tid = placedCoreOf? st tid := by
  unfold placedCoreOf?
  have hp : (fun c : CoreId => st'.queuedOn c tid
      || st'.scheduler.currentOnCore c == some tid)
      = (fun c : CoreId => st.queuedOn c tid
      || st.scheduler.currentOnCore c == some tid) := by
    funext c; rw [(h c).1, (h c).2]
  rw [hp]

/-- `v0.35.158`: the resolver's `none` is "on no scheduler slot at any core" —
the pointwise form of `placedCoreOf?_isSome_iff`, which is what a consumer
asserting *this thread consumes no CPU* reads. -/
theorem placedCoreOf?_none_iff (st : SystemState) (tid : SeLe4n.ThreadId) :
    placedCoreOf? st tid = none
      ↔ ∀ c : CoreId, st.queuedOn c tid = false
          ∧ st.scheduler.currentOnCore c ≠ some tid := by
  have hIs := placedCoreOf?_isSome_iff st tid
  constructor
  · intro hP c
    rw [hP, Option.isSome_none] at hIs
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hIs.symm
    unfold runnableOnSomeCore at h1
    unfold runningOnSomeCore at h2
    rw [List.any_eq_false] at h1 h2
    have h1c := h1 c (SeLe4n.Kernel.Concurrency.mem_allCores c)
    have h2c := h2 c (SeLe4n.Kernel.Concurrency.mem_allCores c)
    simp only [Bool.not_eq_true] at h1c h2c
    exact ⟨h1c, fun hCur => by rw [hCur] at h2c; simp at h2c⟩
  · intro h
    cases hP : placedCoreOf? st tid with
    | none => rfl
    | some c =>
      have hs := placedCoreOf?_sound st tid c hP
      rcases Bool.or_eq_true_iff.mp hs with h1 | h2
      · rw [(h c).1] at h1; exact absurd h1 Bool.false_ne_true
      · exact absurd (by simpa using h2) (h c).2

/-- `v0.35.158`: under single placement — the thread is queued or current on at
most one core — the state-resolved removal takes it off **every** scheduler
slot: the resolved core by the removal, every other core vacuously.  Stated at
the primitive, beside its definition, because the reply path's donation return
and the cancellation reclaim both perform this removal on the thread they unbind
and both want the same conclusion of it. -/
theorem descheduleAtPlacement_unplaced (st : SystemState) (tid : SeLe4n.ThreadId)
    (hUnique : ∀ c c' : CoreId,
        (st.queuedOn c tid = true ∨ st.scheduler.currentOnCore c = some tid) →
        (st.queuedOn c' tid = true ∨ st.scheduler.currentOnCore c' = some tid) →
        c = c') :
    placedCoreOf? (descheduleAtPlacement st tid) tid = none := by
  rw [placedCoreOf?_none_iff]
  intro c
  cases hP : placedCoreOf? st tid with
  | none =>
    simp only [descheduleAtPlacement, descheduleAt, hP]
    exact (placedCoreOf?_none_iff st tid).mp hP c
  | some p =>
    simp only [descheduleAtPlacement, descheduleAt, hP]
    by_cases hc : c = p
    · subst hc
      exact ⟨by rw [removeRunnableOnCore_queuedOn, ite_eq_left ⟨rfl, rfl⟩],
        removeRunnableOnCore_currentOnCore_ne_self st tid c⟩
    · rw [removeRunnableOnCore_queuedOn, ite_eq_right (fun h => hc h.2),
        removeRunnableOnCore_currentOnCore_ne st tid p c (fun h => hc h.symm)]
      have hp := placedCoreOf?_sound st tid p hP
      have hPlacedP : st.queuedOn p tid = true
          ∨ st.scheduler.currentOnCore p = some tid := by
        rcases Bool.or_eq_true_iff.mp hp with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by simpa using h2)
      refine ⟨?_, fun hCurC => hc (hUnique c p (Or.inr hCurC) hPlacedP)⟩
      cases hq : st.queuedOn c tid with
      | false => rfl
      | true => exact absurd (hUnique c p (Or.inl hq) hPlacedP) hc

/-- `v0.35.158`: the state-resolved removal of one thread places no OTHER thread
differently — the removal clears a current slot only where it held the removed
thread, and takes only the removed thread out of a queue.  The congruence the
cancellation composite reads for the victim after the reclaim has descheduled
the holder. -/
theorem descheduleAtPlacement_placedCoreOf?_ne (st : SystemState) (tid x : SeLe4n.ThreadId)
    (hne : x ≠ tid) :
    placedCoreOf? (descheduleAtPlacement st tid) x = placedCoreOf? st x := by
  apply placedCoreOf?_congr_of_bits x
  intro c
  unfold descheduleAtPlacement descheduleAt
  cases hP : placedCoreOf? st tid with
  | none => exact ⟨rfl, rfl⟩
  | some p =>
    by_cases hc : p = c
    · subst hc
      refine ⟨?_, ?_⟩
      · rw [removeRunnableOnCore_queuedOn, ite_eq_right (fun h => hne h.1)]
      · rw [removeRunnableOnCore_currentOnCore_self]
        split
        · rename_i hCur
          rw [hCur]
          apply Bool.eq_iff_iff.mpr
          constructor
          · intro h; simp at h
          · intro h
            simp only [beq_iff_eq, Option.some.injEq] at h
            exact absurd h.symm hne
        · rfl
    · rw [removeRunnableOnCore_queuedOn, ite_eq_right (fun h => hc h.2.symm),
        removeRunnableOnCore_currentOnCore_ne st tid p c hc]
      exact ⟨rfl, rfl⟩



/-- WS-SM SM5.C.2 (plan §3.3, Theorem 3.3.1): cross-core wake.

Determines `tid`'s target core (`determineTargetCore`), makes it runnable on
that core (`enqueueRunnableOnCore`), and decides whether a cross-core
`.reschedule` SGI is required: if the target core differs from the
`executingCore` (the core currently running the wake), the target must be poked
to re-run its scheduler, so the wake returns `some (target,
SgiKind.reschedule)`; if the target *is* the executing core, the local
scheduler will pick up the newly-runnable thread on its next decision, so no SGI
is needed (`none`).

Returns the post-wake state paired with the optional SGI to emit.  The pure
single-state-plus-SGI form (rather than the `BaseIO` form that actually fires
the SGI over the FFI) mirrors `chooseThreadEffectiveOnCore` / `switchToThreadOnCore`:
SM5.C's runtime dispatch loop reads the executing core from `TPIDR_EL1`
(`Concurrency.currentCoreId`), commits the state under the `wakeThreadLockSet`
`withLockSet` bracket, then emits the returned SGI via `Concurrency.emitWakeSgi`
*after* the state write is visible (the BKL-discipline ordering — SM5.C.4 —
guaranteed on the Rust side by the `dsb ish` that `ffi_send_sgi` emits before
writing `GICD_SGIR`). -/
noncomputable def wakeThread (st : SystemState) (tid : SeLe4n.ThreadId)
    (executingCore : CoreId) : SystemState × Option (CoreId × SgiKind) :=
  let target := determineTargetCore st tid
  let st' := enqueueRunnableOnCore st target tid
  -- SGI decision (SM5.C.4, audit-pass-1: ghost-wake guard).  Emit a cross-core
  -- `.reschedule` SGI iff the wake *actually* made `tid` runnable on a *remote*
  -- core — i.e. iff `tid` resolves to a TCB (so `enqueueRunnableOnCore` was not a
  -- fail-closed no-op) AND the target is not the executing core.  Guarding on
  -- `getTcb?` keeps the SGI emission *consistent with the state effect*: a wake
  -- of a thread that does not resolve to a TCB enqueues nothing, so it must not
  -- poke a remote core (which would otherwise run its scheduler for no reason —
  -- wasted cross-core work on a corrupted-state path).  Well-formed callers wake
  -- real threads, so the happy path is unchanged.
  let sgi : Option (CoreId × SgiKind) :=
    match st.getTcb? tid with
    | none   => none
    | some _ => if target == executingCore then none else some (target, SgiKind.reschedule)
  (st', sgi)

/-- WS-ZA ZA4.7: the compiled `wakeThread`.  The SGI is decided from the
pre-state before the enqueue writes, so nothing keeps the pre-state across the
writes (WS-ZA D1).  Inlined, so a caller
projects the state and the SGI where it uses them and the pair is never built.
Proven equal (`wakeThread_eq_impl`). -/
@[inline] def wakeThreadImpl (st : SystemState) (tid : SeLe4n.ThreadId)
    (executingCore : CoreId) : SystemState × Option (CoreId × SgiKind) :=
  let target := determineTargetCore st tid
  match st.getTcb? tid with
  | none => (enqueueRunnableOnCore st target tid, none)
  | some _ =>
      if target == executingCore then (enqueueRunnableOnCore st target tid, none)
      else (enqueueRunnableOnCore st target tid, some (target, SgiKind.reschedule))

@[csimp] theorem wakeThread_eq_impl : @wakeThread = @wakeThreadImpl := by
  funext st tid executingCore
  unfold wakeThread wakeThreadImpl
  cases st.getTcb? tid with
  | none => rfl
  | some _ => simp only; split <;> rfl

/-- Does the candidate `tid` outrank core `c`'s current thread?  An idle core
admits any candidate; otherwise the candidate's priority must be strictly
higher, so a thread of the current thread's own band waits its turn, as seL4's
fixed-priority policy has it.  The arm for a current thread that resolves to no
TCB (unreachable under `currentThreadValidOnCore`) admits the candidate, which
makes progress rather than keep a corrupt current. -/
noncomputable def candidateOutranksCurrentOnCore (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : Bool :=
  match st.scheduler.currentOnCore c with
  | none => true
  | some curTid =>
      match st.getTcb? curTid, st.getTcb? tid with
      | some curTcb, some tidTcb => decide (curTcb.priority.val < tidTcb.priority.val)
      | _, _ => true

/-- With a resolving current and candidate, the preemption gate is the strict
priority comparison. -/
theorem candidateOutranksCurrentOnCore_eq_lt (st : SystemState)
    (c : CoreId) (tid curTid : SeLe4n.ThreadId) (curTcb tidTcb : TCB)
    (hCur : st.scheduler.currentOnCore c = some curTid)
    (hCurTcb : st.getTcb? curTid = some curTcb)
    (hTidTcb : st.getTcb? tid = some tidTcb) :
    candidateOutranksCurrentOnCore st c tid =
      decide (curTcb.priority.val < tidTcb.priority.val) := by
  unfold candidateOutranksCurrentOnCore
  simp only [hCur, hCurTcb, hTidTcb]

/-- WS-ZA ZA5.2: the compiled `candidateOutranksCurrentOnCore`.  The core's
current thread is read as its word, so no `some` of the current slot is
built. -/
def candidateOutranksCurrentOnCoreImpl (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : Bool :=
  let k := st.scheduler.currentCode.get c
  if k = 0 then true else
    match st.getTcb? ⟨k⟩ with
    | none => true
    | some curTcb =>
      match st.getTcb? tid with
      | none => true
      | some tidTcb => decide (curTcb.priority.val < tidTcb.priority.val)

@[csimp] theorem candidateOutranksCurrentOnCore_eq_impl :
    @candidateOutranksCurrentOnCore = @candidateOutranksCurrentOnCoreImpl := by
  funext st c tid
  unfold candidateOutranksCurrentOnCore candidateOutranksCurrentOnCoreImpl
  simp only [SchedulerState.currentOnCore]
  generalize st.scheduler.currentCode.get c = k
  by_cases hk : k = 0
  · subst hk; rfl
  · simp only [SeLe4n.ThreadId.ofLinkCode, hk, ↓reduceIte]
    cases st.getTcb? ⟨k⟩ with
    | none => rfl
    | some curTcb => cases st.getTcb? tid <;> rfl

/-- Is core `c`'s current thread outside the core's active domain?  `false` for
an idle core, for the core's own idle thread (whose dispatch the idle fallback
gates on its domain, and which no scheduling context can bind, so no domain
write reaches it) and for a current thread that resolves to no TCB.  Under
`currentThreadInActiveDomainOnCore` it is always `false`; it turns `true` when
a state moves a running thread's `domain` out from under it — no kernel
transition writes a thread's domain since WS-SX SX6.4 retired the
scheduling-context reconfigure's propagation (a context carries no domain), but
the check reads the state rather than that history — and the reschedule flag
raised with such a state is what brings the core to
`handleRescheduleSgiOnCore`, which then drops the incumbent. -/
def currentOutsideActiveDomainOnCore (st : SystemState) (c : CoreId) : Bool :=
  match st.scheduler.currentOnCore c with
  | none => false
  | some tid =>
      if tid == idleThreadId c then false
      else
        match st.getTcb? tid with
        | some tcb => tcb.domain != st.scheduler.activeDomainOnCore c
        | none => false

/-- Take core `c`'s current thread off the core with nothing dispatched in its
place: save its context and put it back in core `c`'s run queue
(`preemptCurrentOnCore`, against the core's idle-thread id, which is never a
dispatched user thread), then clear the `current` slot — the legacy idle
representation a remote deschedule leaves.  The thread stays runnable. -/
def dropCurrentOnCore (st : SystemState) (c : CoreId) : SystemState :=
  let st1 := preemptCurrentOnCore st c (idleThreadId c)
  { st1 with scheduler := st1.scheduler.setCurrentOnCore c none }

/-- WS-SM SM5.C.5 (plan §4.4): the target core's `.reschedule` SGI handler.

When core `c` takes a `.reschedule` SGI (sent by a remote wake), it re-runs its
own scheduler: re-choose the highest-priority *budget-eligible* runnable thread
in its run queue (`chooseThreadEffectiveOnCore`, SM5.A §6 — the CBS/SchedContext
selector the production timer path uses, so a reschedule cannot dispatch a
budget-exhausted thread) and, **only if that candidate outranks the current
thread** (`candidateOutranksCurrentOnCore` — the selector's own
strict-preference order: a strictly higher priority), switch to it
(`switchToThreadOnCore`, SM5.B).  This handler is
exactly "switch iff the selector's best strictly beats the incumbent".
Consumed by the `.reschedule` SGI receiver (`PerCoreRescheduleEntry`), by
`resumeThreadOnCore` for its **local** wake arm (PR #811
P2-5 — no SGI can poke the core that is already executing), and — PR #880
round 7 — by `timerTickOnCore` after a local CBS-replenishment wake, the
tick's own local counterpart of the same receiver decision.

- `chooseThreadEffectiveOnCore` never errors (`chooseThreadEffectiveOnCore_ne_error`),
  and a candidate `switchToThreadOnCore` refuses is treated as no candidate,
  so the handler never refuses (`handleRescheduleSgiOnCore_eq_state`).
- returns `none` (no budget-eligible thread) → no switch; core `c` keeps running
  (or idles).  Identity (`.ok st`); never invents a dispatch — unless the
  incumbent is outside the core's active domain
  (`currentOutsideActiveDomainOnCore`), which the selector would never have
  picked: then it is dropped (`dropCurrentOnCore`, re-queued, core left idle).
- returns `some tid` and the incumbent is outside the active domain → switch to
  `tid` whatever their priorities (the incumbent is no contender).
- returns `some tid` and `tid` outranks current (or core idle) → switch to `tid`
  (`switchToThreadOnCore` preempts the old current back into the run queue and
  dispatches `tid`).
- returns `some tid` but current still outranks `tid` → **keep current**
  (`.ok st`).  This is the audit-pass-3 / Codex-P1 fix: a *lower*-priority
  cross-core wake must NOT preempt a higher-priority running thread (fixed-
  priority preemptive policy).  Because the current thread is not in the run
  queue (dequeue-on-dispatch), the candidate is compared against it explicitly
  rather than competing inside `chooseThreadEffectiveOnCore`.

Two audit-pass-3 / Codex-P1 fixes land here: (1) **budget-awareness** — the
selector is `chooseThreadEffectiveOnCore`, not the budget-skipping
`chooseThreadEffectiveOnCore`, matching the production CBS timer path; (2) **preemption
policy** — the explicit `candidateOutranksCurrentOnCore` gate.

Composes the SM5.A selection and SM5.B switch.  Its lock-set
(`handleRescheduleSgiOnCoreLockSet`) is the switch's (object-store + run-queue
write locks), which subsumes both the selection's reads and the
`candidateOutranksCurrentOnCore` priority-comparison reads on the same two
domains. -/
noncomputable def handleRescheduleSgiOnCore (st : SystemState) (c : CoreId) :
    Except KernelError SystemState :=
  -- The reschedule-SGI accumulator (KSC-1): this is a scheduling point on `c`,
  -- so every `.ok` arm ends by clearing `c`'s flag — AFTER the switch's own
  -- slot writes, which is what makes the flag mean "a point is owed" and not
  -- "a point was entered".
  match chooseThreadEffectiveOnCore st c with
  | .error e => .error e
  | .ok none =>
      -- An incumbent outside the active domain is dropped even with nothing to
      -- run in its place: the core idles rather than keep it.
      if currentOutsideActiveDomainOnCore st c then
        .ok (parkUnfundedHeadOnCore (dropCurrentOnCore st c) c)
      else .ok (parkUnfundedHeadOnCore st c)
  | .ok (some tid) =>
      -- Any in-domain candidate displaces an out-of-domain incumbent.
      if currentOutsideActiveDomainOnCore st c || candidateOutranksCurrentOnCore st c tid then
        match switchToThreadOnCore st c tid with
        | .ok st' => .ok (st'.clearReschedulePendingOnCore c)
        -- WS-ZA ZA5.2: a candidate the core cannot run (one whose affinity
        -- forbids `c`, which the kernel invariants keep off `c`'s queue) is
        -- not dispatched: the core decides as if nothing were eligible, as
        -- seL4's `schedule` never fails.  A scheduling point does not refuse,
        -- so the operations that end in one check everything before writing.
        | .error _ =>
          if currentOutsideActiveDomainOnCore st c then
            .ok (parkUnfundedHeadOnCore (dropCurrentOnCore st c) c)
          else .ok (parkUnfundedHeadOnCore st c)
      else .ok (st.clearReschedulePendingOnCore c)

/-- WS-ZA ZA5.2: core `c`'s decision when nothing is dispatched: an incumbent
outside the active domain is dropped, and the flag is cleared. -/
@[inline] def rescheduleNoCandidateOnCore (st : SystemState) (c : CoreId) : SystemState :=
  if currentOutsideActiveDomainOnCore st c then
    parkUnfundedHeadOnCore (dropCurrentOnCore st c) c
  else parkUnfundedHeadOnCore st c

/-- WS-ZA ZA5.2: `handleRescheduleSgiOnCore`'s state, which it always reaches
(`handleRescheduleSgiOnCore_eq_state`): the handler never refuses.  The
selection is read as a thread code (`chooseThreadEffectiveOnCore_eq_code`) and
the switch's two checks (`switchToThreadOnCore`'s lookups) precede its writes,
so nothing keeps the state for a refusal and the switch writes in place
(WS-ZA ZA4.7 wrote this form for the local successor rule). -/
def handleRescheduleOnCoreState (st : SystemState) (c : CoreId) : SystemState :=
  let k := chooseThreadEffectiveOnCoreCode st c
  if k = 0 then rescheduleNoCandidateOnCore st c else
    let tid : SeLe4n.ThreadId := ⟨k⟩
    if currentOutsideActiveDomainOnCore st c || candidateOutranksCurrentOnCore st c tid then
      match st.getTcb? tid with
      | some tidTcb =>
        if affinityAdmitsCore tidTcb c then
          let stPreempt := preemptCurrentOnCore st c tid
          let stDequeued := stPreempt.runRemoveOnCore c tid
          let stRestored := restoreIncomingContextOnCoreUnlessCurrent stDequeued c tid
          { stRestored with scheduler := (stRestored.scheduler.setCurrentOnCore c (some tid))
            |>.clearReschedulePendingOnCore c }
        else rescheduleNoCandidateOnCore st c
      | none => rescheduleNoCandidateOnCore st c
    else st.clearReschedulePendingOnCore c

theorem handleRescheduleSgiOnCore_eq_state (st : SystemState) (c : CoreId) :
    handleRescheduleSgiOnCore st c = .ok (handleRescheduleOnCoreState st c) := by
  unfold handleRescheduleSgiOnCore handleRescheduleOnCoreState rescheduleNoCandidateOnCore
  rw [chooseThreadEffectiveOnCore_eq_code]
  generalize chooseThreadEffectiveOnCoreCode st c = k
  by_cases hk : k = 0
  · subst hk
    by_cases hO : currentOutsideActiveDomainOnCore st c = true <;> simp only [hO, ↓reduceIte] <;> rfl
  · simp only [hk, ↓reduceIte]
    by_cases hG : (currentOutsideActiveDomainOnCore st c ||
        candidateOutranksCurrentOnCore st c ⟨k⟩) = true
    · simp only [hG, ↓reduceIte]
      unfold switchToThreadOnCore
      cases st.getTcb? ⟨k⟩ with
      | none =>
        by_cases hO : currentOutsideActiveDomainOnCore st c = true <;> simp only [hO] <;> rfl
      | some tidTcb =>
        by_cases hA : affinityAdmitsCore tidTcb c = true
        · simp only [hA, ↓reduceIte]; rfl
        · simp only [hA, Bool.false_eq_true, ↓reduceIte]
          by_cases hO : currentOutsideActiveDomainOnCore st c = true <;> simp only [hO] <;> rfl
    · simp only [hG, Bool.false_eq_true, ↓reduceIte]

/-- The reschedule as the compiler runs it: its state
(`handleRescheduleOnCoreState`), which it always reaches
(`handleRescheduleSgiOnCore_eq_state`), so a caller takes the result apart
without building it. -/
@[inline] def handleRescheduleSgiOnCoreCompiled (st : SystemState) (c : CoreId) :
    Except KernelError SystemState :=
  .ok (handleRescheduleOnCoreState st c)

@[csimp] theorem handleRescheduleSgiOnCore_eq_compiled :
    @handleRescheduleSgiOnCore = @handleRescheduleSgiOnCoreCompiled := by
  funext st c
  exact handleRescheduleSgiOnCore_eq_state st c

/-- WS-SM SM5.C.8 (plan §3.3, §4.1): set a thread's CPU affinity.

The affinity-control transition: bind `targetTid` to a specific core
(`affinity = some c`) or unbind it (`affinity = none`, homed on the boot core).
After this, `determineTargetCore` wakes the thread onto the bound core, and
`switchToThreadOnCore`'s reject-remote gate (`affinityAdmitsCore`) admits it
only on that core.

Looks the target TCB up via the typed `getTcb?` accessor; writes the new
`cpuAffinity` back; fail-closed with `.invalidArgument` when `targetTid` is not
a TCB (mirroring `setPriorityOnCore`'s missing-target discipline).  Only the target
TCB is written — the scheduler state (run queues, current threads) is untouched.

**Authority (security contract).**  This transition performs **no** in-op
authority check — any caller reaching it can rebind any thread's affinity.
Unlike `setPriorityOnCore`, whose authority (the caller's maximum controlled
priority) is an intrinsic TCB field and is therefore validated in-op, CPU-
affinity authority is a *capability* (scheduler control), so the gate belongs at
the syscall-dispatch layer, not in this primitive: the future `tcbSetAffinity`
syscall MUST resolve and verify a scheduler-control capability (via
`syscallLookupCap`) *before* invoking `setThreadCpuAffinity`, exactly as every
other capability-gated transition is reached only past its dispatch check.  At
SM5.C the primitive is deliberately unwired — there is no `OperationId` variant
and no `API` entry, so no dispatch path reaches it yet — and wiring it without
that capability gate would be a privilege-escalation (unauthorized thread-
placement / denial-of-service) regression.  Tracked as the SM5.C.8 dispatch
obligation for the SM5.D+ syscall surface.

**Migration note (SM5.H.4).**  Re-binding a thread that is *currently enqueued*
on a different core does not itself move it between run queues; the
SchedContext / run-queue migration on an affinity change is SM5.H.4.  At SM5.C
the field write is the affinity-control primitive; the new binding takes effect
on the thread's next wake (`determineTargetCore`) and the next reject-remote
check (`affinityAdmitsCore`). -/
noncomputable def setThreadCpuAffinity (st : SystemState) (targetTid : SeLe4n.ThreadId)
    (affinity : Option CoreId) : Except KernelError SystemState :=
  match st.getTcbWitnessed? targetTid with
  | some ⟨tcb, h⟩ =>
      .ok (st.rewriteObject targetTid.toObjId (.tcb { tcb with cpuAffinity := affinity })
        (SystemState.rewriteAdmissible_tcb h _))
  | none => .error (.invalidArgument 0)

/-- WS-SM SM8.B.2: after the affinity write the thread's home core **is** the
requested affinity (boot when unbound) — the bridge that lets a write set or a
scheduler footprint name the new core without mentioning the mid-state.

Declared in the **staged** `InformationFlow/NonInterferenceCrossCore.lean` until
`v0.35.167`, where production could not read it; moved beside the definition it
is about, so the live `.tcbSetAffinity` arm's footprint can state that the
replenish pair it declares is the migration's own. -/
theorem setThreadCpuAffinity_determineTargetCore_eq (st stSet : SystemState)
    (tid : SeLe4n.ThreadId) (affinity : Option CoreId) (hInv : st.objects.invExt)
    (hSet : setThreadCpuAffinity st tid affinity = .ok stSet) :
    determineTargetCore stSet tid = affinity.getD Concurrency.bootCoreId := by
  unfold setThreadCpuAffinity at hSet
  split at hSet
  · next tcb hTcb _ =>
    rw [Except.ok.injEq] at hSet
    subst hSet
    unfold determineTargetCore SystemState.getTcb?
    simp only [SystemState.rewriteObject_objects]
    rw [ObjectStore.getElem?_insert st.objects tid.toObjId
      (.tcb { tcb with cpuAffinity := affinity }) hInv tid.toObjId]
    simp only [beq_self_eq_true, ite_eq_left]
    cases affinity <;> rfl
  · exact absurd hSet (by simp)

/-- WS-SM SM8.B.2: the affinity write is one typed object rewrite, so it touches
no scheduler state at all. -/
@[simp] theorem setThreadCpuAffinity_scheduler_eq (st stSet : SystemState)
    (tid : SeLe4n.ThreadId) (affinity : Option CoreId)
    (hSet : setThreadCpuAffinity st tid affinity = .ok stSet) :
    stSet.scheduler = st.scheduler := by
  unfold setThreadCpuAffinity at hSet
  split at hSet
  · rw [Except.ok.injEq] at hSet; subst hSet; rfl
  · exact absurd hSet (by simp)

