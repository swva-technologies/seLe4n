/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.CrossCore.TimeoutTick
import SeLe4n.Kernel.SchedLockBracket

/-!
# WS-SX SX69.1 — the timer entry's bracket, with the timeout fault

The timer tick with seL4-MCS's timeout fault (`perCoreTimerTickTimeoutStep`)
declares the tick's footprint (`declaredLockSetForTimerTick`): the object-store
table lock, every core's run queue and the executing core's release queue.  The
fault arm writes objects, the run queues the handler's wake and the core's
successor touch, and no release queue: it lends nothing, so it places no
context.  So the footprint is unchanged, and this file proves it covers the
fault arm too.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId numCores LockKey LockSet BracketSpec)

/-- The fault arm's state writes no release queue. -/
theorem timeoutTickDelivered?_replenishQueueOnCore {st st' : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} {scId : SchedContextId} (d : CoreId)
    (h : timeoutTickDelivered? st c tid scId = some st') :
    st'.scheduler.replenishQueueOnCore d = st.scheduler.replenishQueueOnCore d := by
  unfold timeoutTickDelivered? at h
  dsimp only at h
  split at h
  · cases h
  · rename_i sc _
    split at h
    · rename_i st3 _ _ hD
      cases h
      have h1 := congrArg
        (fun p : SystemState × FaultDeliveryResult => p.1.scheduler.replenishQueueOnCore d) hD
      simp only [timeoutFaultDeliverOnCore_replenishQueueOnCore] at h1
      exact h1.symm
    · cases h

/-- The core's successor writes no release queue. -/
theorem scheduleLocalSuccessorFrom_replenishQueueOnCore (caller? : Option SeLe4n.ThreadId)
    (post : SystemState) (e d : CoreId) :
    (CoreDispatch.scheduleLocalSuccessorFrom caller? post e).scheduler.replenishQueueOnCore d =
      post.scheduler.replenishQueueOnCore d := by
  unfold CoreDispatch.scheduleLocalSuccessorFrom
  split
  · split
    · rename_i st' h
      exact handleRescheduleSgiOnCore_replenishQueueOnCore post e st' d h
    · rfl
  · rfl

/-- The tick with the timeout fault writes no release queue but its own core's. -/
theorem timerTickTimeoutOnCore_replenishQueueOnCore_ne (ctx : LabelingContext)
    (st : SystemState) (c c' : CoreId) (hne : c ≠ c') :
    (timerTickTimeoutOnCore ctx st c).scheduler.replenishQueueOnCore c' =
      st.scheduler.replenishQueueOnCore c' := by
  unfold timerTickTimeoutOnCore
  dsimp only
  split
  · split
    · rename_i st2 h2
      rw [scheduleLocalSuccessorFrom_replenishQueueOnCore,
        timeoutTickDelivered?_replenishQueueOnCore c' h2]
      simp only [timerTickOnCorePrepared]
      exact processReplenishmentsDueOnCore_replenishQueueOnCore_ne _ c _ c' hne
    · exact timerTickOnCore_replenishQueueOnCore_ne st c c' hne
  · exact timerTickOnCore_replenishQueueOnCore_ne st c c' hne

/-- The run-loop step with the timeout fault writes no release queue but its
own core's. -/
theorem perCoreTimerTickTimeoutStep_replenishQueueOnCore_ne (ctx : LabelingContext)
    (st : SystemState) (coreId : UInt64) (c' : CoreId) (h : coreId.toNat < numCores)
    (hne : (⟨coreId.toNat, h⟩ : CoreId) ≠ c') :
    (perCoreTimerTickTimeoutStep ctx st coreId).1.scheduler.replenishQueueOnCore c' =
      st.scheduler.replenishQueueOnCore c' := by
  unfold perCoreTimerTickTimeoutStep
  rw [dite_eq_left h]
  show (scheduleDomainOnCoreState _ _).scheduler.replenishQueueOnCore c' = _
  rw [scheduleDomainOnCore_replenishQueueOnCore _ _ _ c' (scheduleDomainOnCore_eq_state _ _),
    timerTickTimeoutOnCore_replenishQueueOnCore_ne _ _ _ c' hne, tickClockedState_scheduler]

/-- **The timer entry's footprint covers the tick with the timeout fault**:
two clauses are vacuous by the footprint's width and the third is
`perCoreTimerTickTimeoutStep_replenishQueueOnCore_ne`. -/
theorem perCoreTimerTickTimeoutStep_coversWrites (ctx : LabelingContext) (st : SystemState)
    (coreId : UInt64) (h : coreId.toNat < numCores) :
    footprintCoversWrites
      ⟨timerTickOnCoreCompleteLockSet ⟨coreId.toNat, h⟩,
        timerTickOnCoreCompleteLockSet_keys_nodup _⟩
      st (perCoreTimerTickTimeoutStep ctx st coreId).1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hNot
    exact absurd List.mem_cons_self hNot
  · intro d hNot
    exact absurd
      (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_allCoreRunQueueLockSegment d))) hNot
  · intro d hNot
    have hne : (⟨coreId.toNat, h⟩ : CoreId) ≠ d := by
      rintro rfl
      exact hNot (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
    exact perCoreTimerTickTimeoutStep_replenishQueueOnCore_ne ctx st coreId d h hne

/-- The step with its clock-advance flag, as the entry commits it. -/
noncomputable def perCoreTimerTickTimeoutStepWithClockAdvance (ctx : LabelingContext)
    (st : SystemState) (coreId : UInt64) : (PerCoreFlags × Bool) × SystemState :=
  let result := perCoreTimerTickTimeoutStep ctx st coreId
  ((result.2, result.1.machine.timer != st.machine.timer), result.1)

/-- WS-SX SX69.1: **the timer entry's bracket**, the tick with seL4-MCS's
timeout fault under the tick's footprint.  Inlined, with `BracketSpec.run`, as
the bracket it replaces was. -/
noncomputable def timerTickTimeoutBracket (ctx : LabelingContext) (coreId : UInt64) :
    BracketSpec (PerCoreFlags × Bool) where
  declared := declaredLockSetForTimerTick coreId
  step := fun s => perCoreTimerTickTimeoutStepWithClockAdvance ctx s coreId
  inv := fun _ => True
  covers := by
    intro st S _ hS
    simp only [SeLe4n.GhostFn.read_ofFn] at hS
    by_cases h : coreId.toNat < numCores
    · rw [declaredLockSetForTimerTick_resolves coreId st h] at hS
      rw [← Option.some.inj hS]
      exact perCoreTimerTickTimeoutStep_coversWrites ctx st coreId h
    · rw [declaredLockSetForTimerTick_invalid_core coreId st h] at hS
      cases hS

end SeLe4n.Kernel
