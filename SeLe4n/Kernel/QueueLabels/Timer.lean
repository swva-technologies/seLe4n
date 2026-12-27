-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.QueueLabels.Finalise
import SeLe4n.Kernel.KernelRecords.Timer

/-! # The timer: frames

WS-SX SX11.2.  A timeout takes its thread off its endpoint's queue and makes it
`.ready`; the rest of the tick (the replenishments, the charge, the reschedule)
writes no IPC state.  So the tick moves no thread onto an endpoint.  The proofs
follow the records' own (`KernelRecords/Timer.lean`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

namespace RecordsFrame

/-! The tick's writes read through the full record views.  A run write keeps a
thread's ring-held links when the queues agree with the links and the thread it
enqueues is ready (`TCB.RunPairStep`), so each run write takes the run-queue
agreement at the state it starts from; the stages give it at every mid-state. -/

/-- One due replenishment: the refill and the wake of a runnable bound thread. -/
theorem processOneReplenishmentOnCore (st : SystemState) (c : CoreId)
    (scId : SeLe4n.SchedContextId) (now : UInt64) (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) :
    RecordsFrame st (_root_.SeLe4n.Kernel.processOneReplenishmentOnCore st c scId now) := by
  have hRefill : RecordsFrame st (refillSchedContext st scId now) := by
    unfold refillSchedContext; exact updateSchedContext _ _ _ hInv
  have hR1 : (refillSchedContext st scId now).runQueueRefined := by
    have hS : SystemState.RunQueueFrameStage (· = scId) st (refillSchedContext st scId now) := by
      unfold refillSchedContext
      exact updateSchedContext_runQueueFrameStage _ _ _ (fun sc => refillRecord_release sc now)
    exact (hS.1.links hInv hR).2
  unfold _root_.SeLe4n.Kernel.processOneReplenishmentOnCore
  refine RecordsFrame.andThen (b := refillWakeOnCore st c scId now) ?_ fun h =>
    of_objects_eq h (markRefillKeyChange_objects _ _ _)
      (markRefillKeyChange_extract_frame SystemState.asidPools _ _ _ fun _ _ => rfl)
      (markRefillKeyChange_extract_frame (fun x : SystemState => x.machine.physicalAddressWidth)
        _ _ _ fun _ _ => rfl)
  unfold refillWakeOnCore
  dsimp only
  split
  · rename_i tid hW
    split
    · exact hRefill
    · refine (hRefill.andThen fun h => wakeThread _ tid c h hR1 ?_).andThen fun h =>
        withScheduler _ _ h
      intro x hx
      have hA : ((refillSchedContext st scId now).getTcb? tid).any TCB.isRunnable = true := by
        unfold replenishWakeTarget at hW
        dsimp only at hW
        repeat' split at hW
        all_goals first | cases hW | exact (Option.filter_eq_some_iff.mp hW).2
      rw [hx] at hA
      simp only [Option.any_some, TCB.isRunnable, Bool.and_eq_true, decide_eq_true_eq] at hA
      exact hA.1
  · exact hRefill

/-- The replenishment drain: each pass refills core `c`'s head and places it
again, the queues agreeing with the links throughout. -/
theorem processReplenishmentsDueOnCore (st : SystemState) (c : CoreId) (now : UInt64)
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) :
    RecordsFrame st (_root_.SeLe4n.Kernel.processReplenishmentsDueOnCore st c now) := by
  unfold _root_.SeLe4n.Kernel.processReplenishmentsDueOnCore
  refine (drainDueOnCore_induction_pass (fun s => RecordsFrame st s ∧ SystemState.RunQueueStage st s)
    c now (fun s x h h0 hx => ?_) _ st ⟨refl hInv, SystemState.RunQueueStage.refl st⟩).1
  have F := processOneReplenishmentOnCore s c x now h.1.invExt (h.2.1.links hInv hR).2
  exact ⟨h.1.trans (F.trans (releasePlace _ c x F.invExt)),
    h.2.trans (drainPass_runQueueStage s c x now h0 hx)⟩

/-- An unbound thread's slice end: the slice reset and the enqueue of the ready
current thread. -/
theorem sliceExpireOnCore (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hTcb : st.getTcb? tid = some tcb) (hInv : st.objects.invExt) (hR : st.runQueueRefined)
    (hRdy : tcb.ipcState = .ready) :
    RecordsFrame st (_root_.SeLe4n.Kernel.sliceExpireOnCore st c tid tcb hTcb) := by
  unfold _root_.SeLe4n.Kernel.sliceExpireOnCore
  have hA := SystemState.rewriteAdmissible_tcb hTcb
    { tcb with timeSlice := st.scheduler.configDefaultTimeSlice }
  have h1 := rewriteObject_tcb hTcb { tcb with timeSlice := st.scheduler.configDefaultTimeSlice }
    rfl hA hInv
  have hR1 := SystemState.rewriteObject_tcb_runQueueRefined
    (t' := { tcb with timeSlice := st.scheduler.configDefaultTimeSlice }) hA hInv hTcb
    (fun _ => rfl) hR
  refine h1.trans (runEnqueueOnCore _ c _ _ (hR1 c) (fun x hx => .inr ?_) h1.invExt)
  rw [SystemState.rewriteObject_objects_self _ _ _ _ hInv] at hx
  cases hx; exact hRdy

/-- A bound thread's budget spend: the context rewrite, its placement and the
enqueue of the ready current thread. -/
theorem spendBudgetOnCore (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (sc : SchedContext) (hSc : st.getSchedContext? scId = some sc)
    (start ticks : UInt64) (hInv : st.objects.invExt) (hR : st.runQueueRefined)
    (hRdy : ∀ x, st.getTcb? tid = some x → x.ipcState = .ready) :
    RecordsFrame st (_root_.SeLe4n.Kernel.spendBudgetOnCore st c tid scId sc hSc start ticks) := by
  unfold _root_.SeLe4n.Kernel.spendBudgetOnCore
  dsimp only
  have hA := SystemState.rewriteAdmissible_schedContext hSc
    (sc.chargeBudget start ticks st.machine.timer)
  have h1 := (rewriteObject_schedContext hSc _ hA hInv).andThen fun h =>
    releasePlace _ c scId h
  obtain ⟨e1, e2, e3⟩ := spendRecord_release sc start ticks st.machine.timer
  have hF := (SystemState.RunQueueFrameStage.rewriteObject_schedContext hSc hA
      (fun _ => by simp only [SchedContext.releaseLinkOn, e1, e2, e3])).trans
    (SchedContextOps.releasePlace_runQueueFrameStage' _ c scId)
  refine h1.trans (runEnqueueOnCore _ c tid _ ((hF.1.links hInv hR).2 c)
    (fun x hx => .inr ?_) h1.invExt)
  have hT := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hx
  rw [SystemState.releasePlace_getTcb?, SystemState.rewriteObject_schedContext_getTcb? _ _ _ _ hInv]
    at hT
  exact hRdy x hT

/-- The tick's exhausted bound arm: the spend, the key hook, the quiet timeout
pass (`spendBudgetOnCore_timeoutPassQuiet`) and the diagnostic. -/
theorem budgetExhaustOnCore (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (k : SeLe4n.Priority × SeLe4n.DomainId)
    (scId : SeLe4n.SchedContextId) (sc : SchedContext) (hSc : st.getSchedContext? scId = some sc)
    (ticks : UInt64) (hInv : st.objects.invExt) (hR : st.runQueueRefined)
    (hB : sc.boundThread = some tid) (hRdy : ∀ x, st.getTcb? tid = some x → x.ipcState = .ready) :
    RecordsFrame st (_root_.SeLe4n.Kernel.budgetExhaustOnCore st c tid k scId sc hSc ticks) := by
  have F := (spendBudgetOnCore st c tid scId sc hSc (timeSub st.machine.timer ticks) ticks hInv hR
    hRdy).andThen fun h => markKeyChangeFor _ tid k h
  unfold _root_.SeLe4n.Kernel.budgetExhaustOnCore
  dsimp only
  rw [timeoutBlockedThreads_of_quiet (spendBudgetOnCore_timeoutPassQuiet st c tid k scId sc hSc _
    ticks hInv hB hRdy) c]
  exact F.andThen fun h => withScheduler _ _ h

/-- The tick's charge of core `c`'s ready current thread. -/
theorem timerTickBudgetOnCore {st : SystemState} {c : CoreId} {tid : SeLe4n.ThreadId} {tcb : TCB}
    {hTcb : st.getTcb? tid = some tcb} {r : SystemState × Bool} (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) (hRdy : tcb.ipcState = .ready)
    (hCur : st.scheduler.currentOnCore c = some tid) (hH : st.currentContextPlaceableOnCore c)
    (h : _root_.SeLe4n.Kernel.timerTickBudgetOnCore st c tid tcb hTcb = r) :
    RecordsFrame st r.1 := by
  subst h
  unfold _root_.SeLe4n.Kernel.timerTickBudgetOnCore
  split
  · split
    · exact sliceExpireOnCore st c tid tcb hTcb hInv hR hRdy
    · exact rewriteObject_tcb hTcb _ (by rfl) (SystemState.rewriteAdmissible_tcb hTcb _) hInv
  all_goals
    rename_i hBd
    split
    · rename_i sc hSc _
      dsimp only
      split
      · have hP := hH tid tcb _ sc hCur hTcb (by rw [hBd]; rfl) hSc
        exact budgetExhaustOnCore st c tid _ _ sc hSc 1 hInv hR hP.1
          fun t ht => by rw [hTcb] at ht; cases ht; exact hRdy
      · exact rewriteObject_schedContext hSc _
          (SystemState.rewriteAdmissible_schedContext hSc _) hInv
    · exact refl hInv

/-- The idle fallback: the idle thread's dequeue, restore and current-slot
write, or the current slot cleared. -/
theorem idleFallbackOnCore (st : SystemState) (c : CoreId) (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) : RecordsFrame st (_root_.SeLe4n.Kernel.idleFallbackOnCore st c) := by
  unfold _root_.SeLe4n.Kernel.idleFallbackOnCore dispatchIdleOnCore
  split
  · exact ((runRemoveOnCore st c _ (hR c) hInv).andThen fun h =>
      restoreIncomingContextOnCore _ c _ h).andThen fun h => withScheduler _ _ h
  · exact withScheduler _ _ hInv

/-- The reschedule: the register save, then the idle fallback and the unfunded
head's park, or the dequeue, restore and current-slot write of the chosen
thread. -/
theorem scheduleEffectiveOnCore {st st' : SystemState} {c : CoreId} (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) (h : _root_.SeLe4n.Kernel.scheduleEffectiveOnCore st c = .ok st') :
    RecordsFrame st st' := by
  have h0 := saveOutgoingContextOnCore st c hInv
  have hR0 := ((saveOutgoingContextOnCore_runQueueStage st c).1.links hInv hR).2
  unfold _root_.SeLe4n.Kernel.scheduleEffectiveOnCore at h
  split at h
  · cases h
  · rw [Except.ok.injEq] at h; subst h
    have h1 := h0.trans (idleFallbackOnCore _ c h0.invExt hR0)
    have hR1 := ((idleFallbackOnCore_runQueueDispatchStage _ c).1.links h0.invExt hR0).2
    exact h1.trans (parkUnfundedHeadOnCore _ c hR1 h1.invExt)
  · split at h
    · split at h
      · rw [Except.ok.injEq] at h; subst h
        rename_i tid _ _ _ _ _
        exact ((h0.andThen fun h => runRemoveOnCore _ c tid (hR0 c) h).andThen fun h =>
          restoreIncomingContextOnCore _ c tid h).andThen fun h => withScheduler _ _ h
      · cases h
    · cases h

/-- **The timer tick keeps the records' full reads** between scheduling points:
the diagnostic clear and the drain, the charge of the ready current thread, and
the reschedule. -/
theorem timerTickOnCore (st : SystemState) (c : CoreId) (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hH : (timerTickOnCorePrepared st c).currentContextPlaceableOnCore c) :
    RecordsFrame st (_root_.SeLe4n.Kernel.timerTickOnCore st c) := by
  have hP : RecordsFrame st (timerTickOnCorePrepared st c) :=
    (withScheduler st (st.scheduler.setLastTimeoutErrorsOnCore c []) hInv).andThen fun h =>
      processReplenishmentsDueOnCore _ c st.machine.timer h
        (SystemState.runQueueRefined_of_frame (fun _ _ => rfl) rfl rfl hR)
  have hS : SystemState.RunQueueStage st (timerTickOnCorePrepared st c) :=
    (SystemState.RunQueueStage.of_frame (st := st)
      (st' := { st with scheduler := st.scheduler.setLastTimeoutErrorsOnCore c [] })
      rfl rfl rfl).trans
      (processReplenishmentsDueOnCore_runQueueStage
      { st with scheduler := st.scheduler.setLastTimeoutErrorsOnCore c [] } c st.machine.timer)
  have hRP := (hS.1.links hInv hR).2
  have hDP := hS.entry.2 hInv hR hRP hD
  have hRs : ∀ s, RecordsFrame st s → SystemState.RunQueueStage st s →
      RecordsFrame st (rescheduleIfPendingOnCore s c) := fun s F S => by
    unfold rescheduleIfPendingOnCore
    split
    · have hRs := (S.1.links hInv hR).2
      exact F.trans (handleRescheduleSgiOnCore F.invExt hRs
        (currentReadyOn_of_dequeued (S.entry.2 hInv hR hRs hD) c)
        (handleRescheduleSgiOnCore_eq_state s c))
    · exact F
  rcases timerTickOnCore_cases st c with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨tid, tcb, hTcb, st3, hCur, hB, h⟩ |
      ⟨tid, tcb, hTcb, st3, hCur, hB, h⟩ <;> rw [h]
  · exact hRs _ hP hS
  · exact hRs _ hP hS
  · have hRdy := currentReadyOn_of_dequeued hDP c tid tcb hCur
      ((SystemState.getTcb?_eq_some_iff _ _ _).mp hTcb)
    have F3 := hP.trans (timerTickBudgetOnCore hP.invExt hRP hRdy hCur hH hB)
    have hR3 := ((timerTickBudgetOnCore_runQueueWindowStage hB hCur hH).1.links hP.invExt hRP).2
    exact F3.trans (scheduleEffectiveOnCore F3.invExt hR3 (scheduleEffectiveOnCore_eq_state st3 c))
  · have hRdy := currentReadyOn_of_dequeued hDP c tid tcb hCur
      ((SystemState.getTcb?_eq_some_iff _ _ _).mp hTcb)
    exact hRs _ (hP.trans (timerTickBudgetOnCore hP.invExt hRP hRdy hCur hH hB))
      (hS.trans (timerTickBudgetOnCore_runQueueStage_of_not_preempted hB))

/-- The yield's charge of core `c`'s current thread, `.ready` as every current
thread is: the slice end, or the budget forfeit with the key hook. -/
theorem yieldChargeOnCore {st st' : SystemState} {c : CoreId} {tid : SeLe4n.ThreadId}
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hCur : st.scheduler.currentOnCore c = some tid)
    (h : _root_.SeLe4n.Kernel.yieldChargeOnCore st c tid = .ok st') : RecordsFrame st st' := by
  unfold _root_.SeLe4n.Kernel.yieldChargeOnCore at h
  split at h
  · cases h
  · rename_i tcb hTcb _
    have hRdy := currentReadyOn_of_dequeued hD c tid tcb hCur
      ((SystemState.getTcb?_eq_some_iff _ _ _).mp hTcb)
    split at h
    · rw [Except.ok.injEq] at h; subst h
      exact sliceExpireOnCore st c tid tcb hTcb hInv hR hRdy
    all_goals
      split at h
      · rename_i sc hSc _
        rw [Except.ok.injEq] at h; subst h
        exact (spendBudgetOnCore st c tid _ sc hSc _ _ hInv hR fun x hx => by
          rw [hTcb] at hx; cases hx; exact hRdy).andThen fun h => markKeyChangeFor _ _ _ h
      · cases h

/-- **The yield keeps the records' full reads**: the charge and the reschedule. -/
theorem yieldOnCore {st st' : SystemState} {c : CoreId} (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hH : st.currentContextPlaceableOnCore c)
    (h : _root_.SeLe4n.Kernel.yieldOnCore st c = .ok st') : RecordsFrame st st' := by
  unfold _root_.SeLe4n.Kernel.yieldOnCore at h
  split at h
  · cases h
  · rename_i tid hCur
    split at h
    · cases h
    · rename_i hC
      have F := yieldChargeOnCore hInv hR hD hCur hC
      have hR1 := ((yieldChargeOnCore_runQueueWindowStage hC hCur hH).1.links hInv hR).2
      exact F.trans (scheduleEffectiveOnCore F.invExt hR1 h)

end RecordsFrame

/-- **The timer tick moves no thread onto an endpoint**, between scheduling
points. -/
theorem QueueLabelsFrame.timerTickOnCore (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hH : (timerTickOnCorePrepared st c).currentContextPlaceableOnCore c) :
    QueueLabelsFrame st (_root_.SeLe4n.Kernel.timerTickOnCore st c) :=
  .of_frame (RecordsFrame.timerTickOnCore st c hInv hR hD hH)

end SeLe4n.Kernel
