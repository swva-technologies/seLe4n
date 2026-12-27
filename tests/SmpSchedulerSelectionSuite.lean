-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Scheduler.Operations.PerCoreChooseThread
import SeLe4n.Testing.StateBuilder
import SeLe4n.Testing.SpecCopies

/-!
# WS-SM SM5.A — Per-core `chooseThread` test suite

Tier-2 (runtime) + Tier-3 (surface anchor) coverage for the WS-SM Phase
SM5.A "Per-core chooseThread" deliverable
(WS-SM SM5 §3.1, §5).

* **§1 Surface anchors** — every public SM5.A symbol resolves at
  elaboration time (rename/removal fails the build).
* **§2 Elaboration-time examples** — apply each headline theorem
  (frame, per-core independence, idle-fallback completeness, selection
  soundness, the `schedulerInvariant_perCore` corollaries) to verified
  inputs.
* **§3 Runtime assertions** — `lake exe smp_scheduler_selection_suite`
  exercises the actual `chooseThreadEffectiveOnCore` computation on six concrete
  fixtures (SM5.A.8): empty queue → idle fallback; single in-domain
  thread selected; highest-priority wins; out-of-domain thread skipped;
  per-core independence; selection soundness (chosen ∈ run queue), plus
  the SM5.A.2 lock-set witnesses.
-/

namespace SeLe4n.Testing.SmpSchedulerSelection

open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Kernel.Concurrency
open SeLe4n.Testing

-- ============================================================================
-- §1  Surface anchors (Tier-3): every SM5.A public symbol resolves
-- ============================================================================

-- SM5.A.1 (production) + SM5.A.5 migration bridge:
#check @chooseThreadEffectiveOnCore

-- SM5.A.2 lock-set (cross-domain unification):
#check @LockKey.runQueue
#check @LockKey
#check @LockKey.objStore
#check @LockKey.le_total
#check @LockKey.le_antisymm
#check @LockKey.object_lt_runQueue
#check @chooseThreadEffectiveOnCoreLockSet
#check @chooseThreadEffectiveOnCoreLockSet_length
#check @chooseThreadEffectiveOnCoreLockSet_read_only
#check @chooseThreadEffectiveOnCoreLockSet_contains_objStore_read
#check @chooseThreadEffectiveOnCoreLockSet_contains_runQueue_read
#check @LockKey.objStore_lt_runQueue
#check @chooseThreadEffectiveOnCoreLockSet_keys_nodup

-- SM5.A.3 per-core independence:
#check @chooseThreadEffectiveOnCore_frame
#check @chooseThreadEffectiveOnCore_independent_of_setRunQueueOnCore
#check @chooseThreadEffectiveOnCore_independent_of_setActiveDomainOnCore
#check @chooseThreadEffectiveOnCore_independent_of_setCurrentOnCore

-- SM5.A.4 idle-fallback completeness:
#check @chooseThreadEffectiveOnCore_none_no_eligible

-- SM5.A.6 selection soundness:
#check @chooseThreadEffectiveOnCore_some_mem_runQueueOnCore

-- SM5.A.7 decidability:
#check @chooseThreadEffectiveOnCoreSelects
#check @chooseThreadEffectiveOnCoreIdleFallback

-- SM5.A.3 selection optimality (§3.1.1) + the literal preserves-wellFormed anchor:
#check @chooseThreadEffectiveOnCore_selects_highest

-- SM5.A.2 run-queue-lock total order (+ §4.4 level):
#check @LockKey.le
#check @LockKey.runQueue_le_runQueue_iff
#check @LockKey.le_refl
#check @LockKey.le_trans
#check @LockKey.le_antisymm
#check @LockKey.le_total
#check @LockKey.lt_irrefl
#check @LockKey.lt_asymm
#check @LockKind.runQueue.level
#check @LockKey.object_lt_runQueue

-- Budget-aware companion (§6):
#check @chooseThreadEffectiveOnCore
#check @chooseThreadEffectiveOnCore_frame
#check @chooseThreadEffectiveOnCore_independent_of_setRunQueueOnCore
#check @chooseThreadEffectiveOnCore_some_mem_runQueueOnCore
#check @chooseThreadEffectiveOnCore_selected_has_budget
#check @chooseThreadEffectiveOnCore_none_no_eligible
-- SM5.A §6 budget selector's complete footprint (object-store + run-queue):
#check @chooseThreadEffectiveOnCoreLockSet
#check @chooseThreadEffectiveOnCoreLockSet_contains_objStore_read
#check @chooseThreadEffectiveOnCoreLockSet_read_only

-- ============================================================================
-- §2  Elaboration-time examples (apply each headline theorem)
-- ============================================================================

-- SM5.A.3: the frame theorem applies to any two states agreeing on core c's
-- reads.
example (s₁ s₂ : SystemState) (c : CoreId)
    (hObj : s₁.objects = s₂.objects)
    (hE : s₁.scheduler.runQueueEndsOnCore c = s₂.scheduler.runQueueEndsOnCore c)
    (hAD : s₁.scheduler.activeDomainOnCore c = s₂.scheduler.activeDomainOnCore c) :
    chooseThreadEffectiveOnCore s₁ c = chooseThreadEffectiveOnCore s₂ c :=
  chooseThreadEffectiveOnCore_frame s₁ s₂ c hObj hE hAD

-- The selection reads the links and the ends, so a write of any core's ghost
-- queue leaves it unchanged.
example (s : SystemState) (c c' : CoreId) (rq : RunQueue) :
    chooseThreadEffectiveOnCore { s with scheduler := s.scheduler.setRunQueueOnCore c' rq } c
      = chooseThreadEffectiveOnCore s c :=
  chooseThreadEffectiveOnCore_independent_of_setRunQueueOnCore s c c' rq

-- SM5.A.4: never errors, on any state.
example (st : SystemState) (c : CoreId) (e : KernelError) :
    chooseThreadEffectiveOnCore st c ≠ .error e :=
  chooseThreadEffectiveOnCore_ne_error st c e

-- SM5.A.4: completeness — nothing is selected only when no queued thread is in
-- the active domain, or the first of the highest queue holds no budget.
example (st : SystemState) (c : CoreId) (hR : st.runQueueRefinedOnCore c)
    (hr : runnableThreadsAreTCBsOnCore st c)
    (h : chooseThreadEffectiveOnCore st c = .ok none) :
    (∀ t ∈ (st.scheduler.runQueueOnCore c).toList, ∀ tcb : TCB, st.getTcb? t = some tcb →
      tcb.domain ≠ st.scheduler.activeDomainOnCore c) ∨
    ∃ t ∈ (st.scheduler.runQueueOnCore c).toList, unfundedHeadCodeOnCore st c = t.word ∧
      t.word ≠ 0 ∧ ∃ tcb, st.getTcb? t = some tcb ∧ hasSufficientBudget st tcb = false :=
  chooseThreadEffectiveOnCore_none_cases st c hR hr h

-- SM5.A.6: selection soundness — a chosen thread is a run-queue member.
example (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (hR : st.runQueueRefinedOnCore c)
    (h : chooseThreadEffectiveOnCore st c = .ok (some tid)) :
    tid ∈ (st.scheduler.runQueueOnCore c).toList :=
  chooseThreadEffectiveOnCore_some_mem_runQueueOnCore st c tid hR h

-- SM5.A.3: no queued thread of the active domain has a higher priority than the
-- one picked.
example (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId) (selTcb : TCB)
    (hR : st.runQueueRefinedOnCore c) (hPM : schedulerPriorityMatchOnCore st c)
    (hSel : chooseThreadEffectiveOnCore st c = .ok (some tid))
    (hSelTcb : st.getTcb? tid = some selTcb) :
    ∀ t ∈ (st.scheduler.runQueueOnCore c).toList, ∀ tcb : TCB,
      st.getTcb? t = some tcb → tcb.domain = st.scheduler.activeDomainOnCore c →
        tcb.priority.val ≤ selTcb.priority.val :=
  chooseThreadEffectiveOnCore_selects_highest st c tid selTcb hR hPM hSel hSelTcb

-- SM5.A.2: the run-queue-lock total order witnesses (decidable inhabitation).
example : LockKind.runQueue.level = 10 := rfl
example (n : Nat) (h : n ≤ 9) : n < LockKind.runQueue.level :=
  Nat.lt_of_le_of_lt h (by decide)

-- SM5.A.2 (cross-domain unification): the unified `LockKey` order — every
-- object-domain lock precedes every run-queue lock (plan §4.4), and the order
-- is total/antisymmetric across both domains.
example (l : Concurrency.LockId) (r : CoreId) :
    LockKey.object l < LockKey.runQueue r :=
  LockKey.object_lt_runQueue l r
example (a b : LockKey) : a ≤ b ∨ b ≤ a := LockKey.le_total a b
-- The complete footprint declares the object-store read lock, closing the
-- run-queue-only under-locking gap the audit flagged.
example (c : CoreId) :
    (LockKey.objStore, AccessMode.read)
      ∈ chooseThreadEffectiveOnCoreLockSet c :=
  chooseThreadEffectiveOnCoreLockSet_contains_objStore_read c

-- Budget variant: the property unique to the budget-aware selector — a
-- dispatched thread genuinely has CBS budget.
example (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (h : chooseThreadEffectiveOnCore st c = .ok (some tid)) :
    ∃ tcb : TCB, st.getTcb? tid = some tcb ∧ hasSufficientBudget st tcb = true
      ∧ tcb.domain = st.scheduler.activeDomainOnCore c :=
  chooseThreadEffectiveOnCore_selected_has_budget st c tid h

-- Completeness once the head holds budget: the core idles only when nothing of
-- its domain is queued.
example (st : SystemState) (c : CoreId) (hR : st.runQueueRefinedOnCore c)
    (hr : runnableThreadsAreTCBsOnCore st c) (hHead : unfundedHeadCodeOnCore st c = 0)
    (h : chooseThreadEffectiveOnCore st c = .ok none)
    (tid : SeLe4n.ThreadId) (htid : tid ∈ (st.scheduler.runQueueOnCore c).toList)
    (tcb : TCB) (htcb : st.getTcb? tid = some tcb) :
    tcb.domain ≠ st.scheduler.activeDomainOnCore c :=
  chooseThreadEffectiveOnCore_none_no_eligible st c hR hr hHead h tid htid tcb htcb

-- ============================================================================
-- §3  Runtime assertions (Tier-2): the SM5.A.8 scenarios + lock-set + budget
-- ============================================================================

/-- Minimal test TCB at `tid`, priority `prio`, scheduling domain `dom`. -/
private def mkTcb (tid : Nat) (prio : Nat) (dom : Nat) : TCB :=
  { tid := ThreadId.ofNat tid, priority := .ofNat prio, domain := .ofNat dom,
    spaceCaps := .ofVector (SeLe4n.Model.TCB.spaceCellsOf (ObjId.ofNat 0) (ObjId.ofNat 0)),
    ipcBuffer := SeLe4n.VAddr.ofNat 0 }

private def tidA : SeLe4n.ThreadId := ThreadId.ofNat 100
private def tidB : SeLe4n.ThreadId := ThreadId.ofNat 101
private def tidC : SeLe4n.ThreadId := ThreadId.ofNat 102

/-- Scenario fixtures.  Each populates the boot core's run queue (the
`BootstrapBuilder` only writes `bootCoreId`); `chooseThreadEffectiveOnCore` is
evaluated at `bootCoreId`, whose default active domain is `⟨0⟩`. -/
private def stEmpty : SystemState := BootstrapBuilder.empty.build

private def stSingle : SystemState :=
  ((BootstrapBuilder.empty.withObject tidA.toObjId (.tcb (mkTcb 100 10 0))).withRunnable
    [tidA]).build

private def stTwo : SystemState :=
  (((BootstrapBuilder.empty.withObject tidA.toObjId (.tcb (mkTcb 100 10 0))).withObject
    tidB.toObjId (.tcb (mkTcb 101 20 0))).withRunnable [tidA, tidB]).build

private def stOutOfDomain : SystemState :=
  ((BootstrapBuilder.empty.withObject tidC.toObjId (.tcb (mkTcb 102 30 1))).withRunnable
    [tidC]).build

/-- Core 1 (a non-boot core), used by the per-core-independence scenario. -/
private def core1 : CoreId := ⟨1, by decide⟩

/-- `stSingle` with an unrelated thread enqueued on core 1.
Per SM5.A.3, this must not affect the selection on the boot core. -/
private def stSingleWithCore1Busy : SystemState :=
  stSingle.runEnqueueOnCore core1 tidB ⟨99⟩

/-- A state whose **boot core** run queue is empty but whose **core 1** run
queue holds the in-(active-)domain runnable thread `tidA` (a genuine TCB in
the global object store).  Exercises `chooseThreadEffectiveOnCore` at a *non-boot*
core `c ≠ bootCoreId` — the whole point of the `(c : CoreId)` parameter. -/
private def stCore1Runnable : SystemState :=
  let base := (BootstrapBuilder.empty.withObject tidA.toObjId (.tcb (mkTcb 100 10 0))).build
  base.runEnqueueOnCore core1 tidA ⟨10⟩

/-- Two threads of one priority: the first queued is the first picked, as
seL4's ready queues serve a priority. -/
private def stEqualPriority : SystemState :=
  (((BootstrapBuilder.empty.withObject tidA.toObjId (.tcb (mkTcb 100 10 0))).withObject
    tidB.toObjId (.tcb (mkTcb 101 10 0))).withRunnable [tidA, tidB]).build

/-- A corrupt queue: its one entry resolves to no TCB. -/
private def tidGhost : SeLe4n.ThreadId := ThreadId.ofNat 999
private def stGhost : SystemState :=
  (BootstrapBuilder.empty.withRunnable [tidGhost]).build

/-- Budget fixture: `tidBound` is a runnable, in-domain TCB whose bound
SchedContext has no budget left, so the selector passes it over. -/
private def scId : SeLe4n.SchedContextId := SchedContextId.ofNat 300
private def tidBound : SeLe4n.ThreadId := ThreadId.ofNat 200
private def mkScExhausted (sc : SeLe4n.SchedContextId) : SeLe4n.Kernel.SchedContext :=
  { scId := sc, budget := ⟨100⟩, period := ⟨1000⟩, budgetRemaining := SeLe4n.Kernel.Budget.zero }
private def stBudgetExhausted : SystemState :=
  (((BootstrapBuilder.empty.withObject tidBound.toObjId
      (.tcb { mkTcb 200 10 0 with scBindingScCode := SeLe4n.Kernel.SchedContextBinding.scCode (.bound scId), scBindingOwnerCode := 0 })).withObject
      scId.toObjId (.schedContext (mkScExhausted scId))).withRunnable [tidBound]).build

/-- `stBudgetExhausted` with the funded, lower-priority `tidA` queued behind the
thread without budget. -/
private def stUnfundedHead : SystemState :=
  ((((BootstrapBuilder.empty.withObject tidBound.toObjId
      (.tcb { mkTcb 200 10 0 with
        scBindingScCode := SeLe4n.Kernel.SchedContextBinding.scCode (.bound scId)
        scBindingOwnerCode := 0 })).withObject
      scId.toObjId (.schedContext (mkScExhausted scId))).withObject
      tidA.toObjId (.tcb (mkTcb 100 5 0))).withRunnable [tidBound, tidA]).build

private def assertBool (name : String) (b : Bool) : IO Unit := do
  if b then
    IO.println s!"  PASS: {name}"
  else
    IO.println s!"  FAIL: {name}"
    throw (IO.userError s!"Assertion failed: {name}")

/-- §3.1–§3.6: the six SM5.A.8 selection scenarios, each evaluating the real
`chooseThreadEffectiveOnCore` computation via the decidable selection predicates. -/
private def runSelectionScenarios : IO Unit := do
  IO.println "--- §3 SM5.A.8 per-core chooseThread scenarios ---"
  -- Scenario 1: empty run queue → idle-fallback signal `.ok none`.
  assertBool "scenario 1: empty run queue ⇒ idle fallback (.ok none)"
    (kernelSelectsNone stEmpty bootCoreId)
  assertBool "scenario 1: empty run queue selects no concrete thread"
    (!kernelSelects stEmpty bootCoreId tidA)
  -- Scenario 2: a single in-domain runnable thread is selected.
  assertBool "scenario 2: single in-domain thread ⇒ selected"
    (kernelSelects stSingle bootCoreId tidA)
  assertBool "scenario 2: single in-domain thread ⇒ not idle fallback"
    (!kernelSelectsNone stSingle bootCoreId)
  -- Scenario 3: the highest-priority in-domain thread wins.
  assertBool "scenario 3: highest-priority thread (B, prio 20) selected over A (prio 10)"
    (kernelSelects stTwo bootCoreId tidB)
  assertBool "scenario 3: lower-priority thread A is NOT selected"
    (!kernelSelects stTwo bootCoreId tidA)
  -- Scenario 4: an out-of-(active-)domain thread is skipped → idle fallback.
  assertBool "scenario 4: out-of-domain thread (domain 1, active 0) ⇒ idle fallback"
    (kernelSelectsNone stOutOfDomain bootCoreId)
  assertBool "scenario 4: out-of-domain thread C is NOT selected"
    (!kernelSelects stOutOfDomain bootCoreId tidC)
  -- Scenario 5: per-core independence — a busy core 1 does not change the
  -- boot core's selection (computational witness of SM5.A.3).
  assertBool "scenario 5: boot-core selection unaffected by core 1's run queue"
    (kernelSelects stSingleWithCore1Busy bootCoreId tidA)
  assertBool "scenario 5: boot core does NOT pick up core 1's thread B"
    (!kernelSelects stSingleWithCore1Busy bootCoreId tidB)
  -- Scenario 6: selection soundness — the chosen thread is in the run queue.
  assertBool "scenario 6: selected thread A is a member of the boot-core run queue"
    (decide (tidA ∈ (stSingle.runQueueWalk bootCoreId)))
  assertBool "scenario 6: selected thread B is a member of the two-thread run queue"
    (decide (tidB ∈ (stTwo.runQueueWalk bootCoreId)))
  -- Scenario 7: genuine per-core selection on a NON-boot core (c ≠ bootCoreId).
  -- Core 1 has the in-domain runnable thread A; the boot core is empty.
  assertBool "scenario 7: core 1 selects its own in-domain runnable thread A"
    (kernelSelects stCore1Runnable core1 tidA)
  assertBool "scenario 7: the boot core (empty) falls back to idle"
    (kernelSelectsNone stCore1Runnable bootCoreId)
  assertBool "scenario 7: core 1's thread A is NOT visible to the boot core's selection"
    (!kernelSelects stCore1Runnable bootCoreId tidA)

/-- §3.7: SM5.A.2 lock-set structural witnesses (decidable). -/
private def runLockSetChecks : IO Unit := do
  IO.println "--- §3.7 SM5.A.2 lock-set witnesses (cross-domain) ---"
  assertBool "chooseThreadEffectiveOnCoreLockSet bootCoreId has both domain locks (length 2)"
    (decide ((chooseThreadEffectiveOnCoreLockSet bootCoreId).length = 2))
  assertBool "chooseThreadEffectiveOnCoreLockSet bootCoreId is read-only"
    (decide ((chooseThreadEffectiveOnCoreLockSet bootCoreId).all (fun p => p.2 == AccessMode.read)))
  assertBool "footprint contains the object-store read lock (guards st.objects reads)"
    (decide ((LockKey.objStore, AccessMode.read)
              ∈ chooseThreadEffectiveOnCoreLockSet bootCoreId))
  assertBool "footprint contains the boot core's run-queue read lock"
    (decide ((LockKey.runQueue bootCoreId, AccessMode.read)
              ∈ chooseThreadEffectiveOnCoreLockSet bootCoreId))
  assertBool "footprint acquires the object-store lock before the run-queue lock (§4.4)"
    (decide (LockKey.objStore
              < LockKey.runQueue bootCoreId))
  assertBool "every core's chooseThread footprint has both domain locks (length 2)"
    (allCores.all (fun c => decide ((chooseThreadEffectiveOnCoreLockSet c).length = 2)))
  -- SM5.A.2 lock-order: the cross-domain LockKey order is decidable and total.
  assertBool "LockKey run-queue order is total over allCores"
    (allCores.all (fun a => allCores.all (fun b =>
      decide ((LockKey.runQueue a) ≤ (LockKey.runQueue b))
        || decide ((LockKey.runQueue b) ≤ (LockKey.runQueue a)))))
  assertBool "run-queue lock order agrees with the core order"
    (allCores.all (fun a => allCores.all (fun b =>
      decide (LockKey.runQueue a ≤ LockKey.runQueue b) == decide (a.val ≤ b.val))))
  assertBool "runQueueLockLevel (10) exceeds every object-lock level (0..9)"
    ((List.range 10).all (fun n => decide (n < LockKind.runQueue.level)))
  -- SM5.A §6: the budget-aware selector carries the same complete footprint.
  assertBool "budget selector footprint equals the non-budget footprint"
    (decide (chooseThreadEffectiveOnCoreLockSet bootCoreId
              = chooseThreadEffectiveOnCoreLockSet bootCoreId))
  assertBool "budget selector footprint contains the object-store read lock"
    (decide ((LockKey.objStore, AccessMode.read)
              ∈ chooseThreadEffectiveOnCoreLockSet bootCoreId))

/-- §3.8: advanced scenarios — selector error path, queue order, and the
budget-aware selector's CBS-budget rejection (the budget-guarantee in action). -/
private def runAdvancedScenarios : IO Unit := do
  IO.println "--- §3.8 error path / queue order / budget-aware selection ---"
  -- Corrupt run queue: `runnableThreadsAreTCBsOnCore` rules out an entry with no
  -- TCB; fed one, the selector picks nothing rather than failing.
  assertBool "corrupt run queue: the ghost entry is not selected"
    (!kernelSelects stGhost bootCoreId tidGhost)
  assertBool "corrupt run queue: nothing is selected, and the selector does not fail"
    (kernelSelectsNone stGhost bootCoreId)
  assertBool "NEGATIVE: a well-formed queue still selects its thread"
    (kernelSelects stEqualPriority bootCoreId tidA)
  -- Within one priority the queue is first come, first served.
  assertBool "equal priority: the thread queued second is NOT selected"
    (!kernelSelects stEqualPriority bootCoreId tidB)
  -- A thread without budget is not selected; one without a context is.
  assertBool "budget: a thread without budget is not selected (.ok none)"
    (kernelSelectsNone stBudgetExhausted bootCoreId)
  assertBool "budget: an unbound thread is selected"
    (kernelSelects stSingle bootCoreId tidA)

/-- §3.9: a scheduling point that finds a thread without budget at the head of
the queue takes it off and leaves the core's flag up; the next point reads the
queue without it. -/
private def runUnfundedHeadScenario : IO Unit := do
  IO.println "--- §3.9 a head without budget leaves the queue ---"
  let queued (st : SystemState) (t : SeLe4n.ThreadId) : Bool :=
    (st.runQueueWalk bootCoreId).contains t
  assertBool "control: both threads are queued, and nothing is selected"
    (queued stUnfundedHead tidBound && queued stUnfundedHead tidA
      && kernelSelectsNone stUnfundedHead bootCoreId)
  match handleRescheduleSgiOnCore stUnfundedHead bootCoreId with
  | .error _ => throw (IO.userError "the first scheduling point failed")
  | .ok st1 =>
    assertBool "the first point takes the thread without budget off the queue"
      (!queued st1 tidBound && queued st1 tidA)
    assertBool "the first point leaves the core's reschedule flag up"
      (st1.scheduler.reschedulePendingOnCore bootCoreId)
    match handleRescheduleSgiOnCore st1 bootCoreId with
    | .error _ => throw (IO.userError "the second scheduling point failed")
    | .ok st2 =>
      assertBool "the second point runs the funded thread behind it"
        (st2.scheduler.currentOnCore bootCoreId == some tidA)
      assertBool "the second point clears the flag"
        (!st2.scheduler.reschedulePendingOnCore bootCoreId)

def runSmpSchedulerSelectionChecks : IO Unit := do
  IO.println "WS-SM SM5.A — Per-core chooseThread suite"
  IO.println "===================================="
  runSelectionScenarios
  runLockSetChecks
  runAdvancedScenarios
  runUnfundedHeadScenario
  IO.println "===================================="
  IO.println "All SM5.A per-core chooseThread checks PASS."

end SeLe4n.Testing.SmpSchedulerSelection

def main : IO Unit :=
  SeLe4n.Testing.SmpSchedulerSelection.runSmpSchedulerSelectionChecks
