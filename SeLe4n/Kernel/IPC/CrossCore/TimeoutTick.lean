/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.CrossCore.TimeoutFault
import SeLe4n.Kernel.Scheduler.Operations.PerCoreRunLoop
import SeLe4n.Kernel.Scheduler.CoreDispatch

/-!
# WS-SX SX69.1 — the timer tick's timeout fault

seL4-MCS's `endTimeslice(canTimeoutFault)` (`thread.c`): when the running
thread's scheduling context runs out of budget on a timer interrupt, the
thread takes a timeout fault if the context is not round robin and the thread
has a valid timeout handler; otherwise its context waits for its refill.  The
tick's other arms are `timerTickOnCore`'s, unchanged.

The fault arm runs before the release queue's drain, as seL4's budget check
runs before `awaken`.  It charges the tick, places the used-up context on the
core's release queue by its refills (`replenishOnCore`, the placement
`endTimeslice`'s other branch makes), and sends the fault.  The thread is not
re-enqueued: it blocks on the handler's endpoint.

seL4's `handleTimeout` leaves the context off every queue until the handler
replies, and `doReplyTransfer` then postpones it.  Queueing it at the tick
instead is invisible to every program: release processing only refills a
context, it never wakes or enqueues a thread, so a blocked holder stays
blocked; and the scheduler dispatches a queued thread only when its context
has budget, so the answered thread runs at once when its refill is ready and
otherwise when it becomes ready, exactly as after seL4's postpone.  The one
trace left is a timer interrupt at the refill time, which is timing only.  It
keeps the stronger invariant: every unsuspended holder's pending context is on
a release queue, with no exempt state.

The message is the context's badge and the time it has consumed, and the read
restarts the count (`SchedContext.updateConsumed`, seL4's
`schedContext_updateConsumed`).
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId numCores)

/-- WS-SX SX69.1: **whether core `c`'s tick raises a timeout fault**, and on
which thread and context.  seL4's `endTimeslice` condition: the running
thread's context (bound or donated) is used up by this tick
(`SchedContext.tickExhausts`), it is not round robin (budget equal to period),
and the thread's timeout handler resolves and the flow gate admits it
(`timeoutHandlerAdmitted`). -/
noncomputable def timeoutFaultDueOnCore (ctx : LabelingContext) (st : SystemState) (c : CoreId) :
    Option (SeLe4n.ThreadId × SchedContextId) :=
  match st.scheduler.currentOnCore c with
  | none => none
  | some tid =>
      if isIdleThreadId tid then none else
      match st.getTcb? tid with
      | none => none
      | some tcb =>
          match tcb.schedContextBinding with
          | .unbound => none
          | .bound scId | .donated scId _ =>
              match st.getSchedContext? scId with
              | none => none
              | some sc =>
                  if sc.tickExhausts (timeSub st.machine.timer 1) &&
                      sc.budget.word != sc.period.word &&
                      timeoutHandlerAdmitted ctx st tid then
                    some (tid, scId)
                  else none

/-- **What a due timeout fault is**: core `c`'s current thread, no idle thread,
whose context (bound or donated) this tick uses up, not round robin, with an
admitted timeout handler. -/
theorem timeoutFaultDueOnCore_some {ctx : LabelingContext} {st : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} {scId : SchedContextId}
    (h : timeoutFaultDueOnCore ctx st c = some (tid, scId)) :
    st.scheduler.currentOnCore c = some tid ∧ isIdleThreadId tid = false ∧
      ∃ tcb sc, st.getTcb? tid = some tcb ∧ tcb.schedContextBinding.scId? = some scId ∧
        st.getSchedContext? scId = some sc ∧
        sc.tickExhausts (timeSub st.machine.timer 1) = true ∧
        (sc.budget.word != sc.period.word) = true ∧ timeoutHandlerAdmitted ctx st tid = true := by
  unfold timeoutFaultDueOnCore at h
  cases hC : st.scheduler.currentOnCore c with
  | none => rw [hC] at h; cases h
  | some t =>
    rw [hC] at h
    cases hI : isIdleThreadId t with
    | true => simp only [hI, ↓reduceIte] at h; cases h
    | false =>
    simp only [hI, Bool.false_eq_true, ↓reduceIte] at h
    cases hT : st.getTcb? t with
    | none => simp only [hT] at h; cases h
    | some tcb =>
      simp only [hT] at h
      cases hB : tcb.schedContextBinding with
      | unbound => simp only [hB] at h; cases h
      | bound s | donated s _ =>
        simp only [hB] at h
        cases hS : st.getSchedContext? s with
        | none => simp only [hS] at h; cases h
        | some sc =>
          simp only [hS] at h
          cases hc : (sc.tickExhausts (timeSub st.machine.timer 1) &&
              sc.budget.word != sc.period.word && timeoutHandlerAdmitted ctx st t) with
          | false => simp only [hc] at h; cases h
          | true =>
            simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [Bool.and_eq_true] at hc
            exact ⟨rfl, hI, tcb, sc, hT, by rw [hB]; rfl, hS, hc.1.1, hc.1.2, hc.2⟩

/-- WS-SX SX69.1: the context the fault arm writes back: the tick charged and
the consumed time restarted. -/
@[inline] def timeoutChargedContext (now : UInt64) (sc : SchedContext) : SchedContext :=
  (sc.chargeBudget (timeSub now 1) 1 now).updateConsumed

/-- WS-SX SX69.1: **the fault arm's writes to the context**: the tick charged
(`SchedContext.chargeBudget`, the unit just run, as the tick's other arms
charge it), the consumed time restarted after the message reads it
(`SchedContext.updateConsumed`), and the used-up context placed on core `c`'s
release queue by its refills (`replenishOnCore`, seL4-MCS's `postpone`), as
the budget spend places it (`spendBudgetOnCore`). -/
noncomputable def timeoutChargeState (st : SystemState) (c : CoreId) (scId : SchedContextId) :
    SystemState :=
  match h : st.getSchedContext? scId with
  | none => st
  | some sc =>
      replenishOnCore (st.rewriteObject scId.toObjId
        (.schedContext (timeoutChargedContext st.machine.timer sc))
        (SystemState.rewriteAdmissible_schedContext h _)) c scId

/-- The charge, read where the context is found. -/
theorem timeoutChargeState_of_some {st : SystemState} {c : CoreId} {scId : SchedContextId}
    {sc : SchedContext} (h : st.getSchedContext? scId = some sc) :
    timeoutChargeState st c scId =
      replenishOnCore (st.rewriteObject scId.toObjId
        (.schedContext (timeoutChargedContext st.machine.timer sc))
        (SystemState.rewriteAdmissible_schedContext h _)) c scId := by
  unfold timeoutChargeState
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i sc' h'; rw [h] at h'; cases h'; rfl

/-- WS-SX SX69.1: **the fault arm's state**, before the core's successor is
chosen: the tick charged to the context, the consumed time read into the
message and restarted, the context placed on core `c`'s release queue by its
refills (`timeoutChargeState`), and the fault sent to the timeout handler
without lending the context (`timeoutFaultDeliverOnCore`).  The restart address is the
thread's saved program counter: the tick interrupted it there.  `none` when the
Call is refused: seL4's `sendFaultIPC` to a valid handler always sends, and
here a refused send counts as no handler (`timerTickTimeoutOnCore`). -/
noncomputable def timeoutTickDelivered? (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (scId : SchedContextId) : Option SystemState :=
  match st.getSchedContext? scId with
  | none => none
  | some sc =>
      let sc' := sc.chargeBudget (timeSub st.machine.timer 1) 1 st.machine.timer
      let st2 := timeoutChargeState st c scId
      let pc := match st2.getTcb? tid with
        | some t => t.registerContext.pc
        | none => 0
      let fctx := Architecture.faultContextOfThread st2 tid pc 0
      let r := timeoutFaultDeliverOnCore st2 tid (.timeout sc'.badge sc'.consumed) fctx c
      match r.2.disposition with
      | .delivered _ => some r.1
      | .suspended => none

/-- **What a delivered timeout fault is**: on the charged state the timeout
handler resolves, the Call that lends nothing succeeds, and the state is that
Call's, with the woken handler's frame staged and the fault recorded. -/
theorem timeoutTickDelivered?_some {st : SystemState} {c : CoreId} {tid : SeLe4n.ThreadId}
    {scId : SchedContextId} {st2 : SystemState}
    (h : timeoutTickDelivered? st c tid scId = some st2) :
    ∃ f fctx tgt st' summary sgi?,
      resolveTimeoutHandler (timeoutChargeState st c scId) tid = .ok tgt ∧
      endpointCallWithCapsOnCore tgt.endpoint tid
        (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c (timeoutChargeState st c scId) =
          (st', .ok (summary, sgi?)) ∧
      st2 = recordPendingFault (Architecture.stageWokenDelivery st'
        (((timeoutChargeState st c scId).getEndpoint? tgt.endpoint).bind (·.recvHead))
        summary.capInfo) tid { fault := f, context := fctx } := by
  unfold timeoutTickDelivered? at h
  split at h
  · cases h
  · dsimp only at h
    generalize Fault.timeout _ _ = f at h
    generalize Architecture.faultContextOfThread _ tid _ 0 = fctx at h
    unfold timeoutFaultDeliverOnCore at h
    dsimp only at h
    cases hR : resolveTimeoutHandler (timeoutChargeState st c scId) tid with
    | error e => simp only [hR] at h; cases h
    | ok tgt =>
      simp only [hR] at h
      cases hC : endpointCallWithCapsOnCore tgt.endpoint tid
          (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c (timeoutChargeState st c scId) with
      | mk st' r =>
        cases r with
        | error e => simp only [hC] at h; cases h
        | ok p =>
          obtain ⟨summary, sgi?⟩ := p
          simp only [hC, Option.some.injEq] at h
          exact ⟨f, fctx, tgt, st', summary, sgi?, rfl, hC, h.symm⟩

/-- WS-SX SX69.1: **core `c`'s timer tick with seL4-MCS's timeout fault**.  In
seL4's order: the budget check and `endTimeslice` run at kernel entry, before
the release queue is drained (`awaken`, inside `schedule`).  So the fault test
reads the clocked state; when the fault is due and the handler takes it, the
fault arm runs, then the drain (`timerTickOnCorePrepared`), and the core picks
its successor, as the fault entry does
(`CoreDispatch.scheduleLocalSuccessorFrom`).  Otherwise the tick is
`timerTickOnCore`'s: the context waits for its refill, seL4's other branch of
`endTimeslice`. -/
noncomputable def timerTickTimeoutOnCore (ctx : LabelingContext) (st : SystemState) (c : CoreId) :
    SystemState :=
  match timeoutFaultDueOnCore ctx st c with
  | some (tid, scId) =>
      match timeoutTickDelivered? st c tid scId with
      | some st2 =>
          CoreDispatch.scheduleLocalSuccessorFrom (some tid) (timerTickOnCorePrepared st2 c) c
      | none => timerTickOnCore st c
  | none => timerTickOnCore st c

/-- With no fault due, the tick is `timerTickOnCore`'s. -/
theorem timerTickTimeoutOnCore_of_notDue (ctx : LabelingContext) (st : SystemState) (c : CoreId)
    (h : timeoutFaultDueOnCore ctx st c = none) :
    timerTickTimeoutOnCore ctx st c = timerTickOnCore st c := by
  unfold timerTickTimeoutOnCore; simp only [h]

/-- **The tick's two shapes**: `timerTickOnCore`'s, or the fault arm, its
drain and the successor. -/
theorem timerTickTimeoutOnCore_cases (ctx : LabelingContext) (st : SystemState) (c : CoreId) :
    timerTickTimeoutOnCore ctx st c = timerTickOnCore st c ∨
      ∃ tid scId st2, timeoutFaultDueOnCore ctx st c = some (tid, scId) ∧
        timeoutTickDelivered? st c tid scId = some st2 ∧
        timerTickTimeoutOnCore ctx st c =
          CoreDispatch.scheduleLocalSuccessorFrom (some tid) (timerTickOnCorePrepared st2 c) c := by
  unfold timerTickTimeoutOnCore
  cases hD : timeoutFaultDueOnCore ctx st c with
  | none => exact Or.inl rfl
  | some p =>
    obtain ⟨tid, scId⟩ := p
    cases hT : timeoutTickDelivered? st c tid scId with
    | none => left; simp only [hT]
    | some st2 => exact Or.inr ⟨tid, scId, st2, rfl, hT, by simp only [hT]⟩

/-- **The per-core run-loop timer step** (WS-SM SM5.I; the timeout fault WS-SX
SX69.1): drive the per-core timer tick on core `coreId` against state `st`,
returning the post-tick state paired with the reschedule flags the step raised —
one `.reschedule` SGI owed to each core whose flag went up.  Three pieces
compose, in order:

1. **Boot-core clock advance** (`tickClockedState`).  On the boot core — and
   only there — the shared machine clock advances by one before the tick reads
   it, so refills that fall due this tick fire.  A remote core's queue may then
   hold entries due at exactly the new clock until that core's own next step
   drains them — never strictly overdue
   (`tickClockedState_bootCore_replenish_ge`), and re-established strict by the
   owner's step
   (`perCoreTimerTickTimeoutStep_establishes_replenishmentPipelineOrderOnCore_self`).
2. **`timerTickTimeoutOnCore`** — the tick, total as seL4's `timerTick` is.
   When the current thread's context runs out on this tick and the thread has
   an admitted timeout handler, the tick raises seL4-MCS's timeout fault: the
   context is charged and queued for its refill, the fault is sent to the
   handler without the context (seL4's `handleTimeout`, `canDonate = false`),
   and the core takes its successor.  Otherwise it is `timerTickOnCore`'s
   budget accounting, refills and preemption.
3. **`scheduleDomainOnCore`** — the domain accounting, inert in single-domain
   mode (`scheduleDomainOnCore_singleDomain_inert`).

The SGIs are read off the flags, as every other entry's are: the step returns
the flags that went up between the pre-state and the commit
(`PerCoreFlags.raised`), so a core whose flag was already up is not poked
twice.  An out-of-range core id is the identity and raises nothing. -/
noncomputable def perCoreTimerTickTimeoutStep (ctx : LabelingContext) (st : SystemState)
    (coreId : UInt64) : SystemState × PerCoreFlags :=
  if h : coreId.toNat < numCores then
    let pending0 := reschedulePendingSnapshot st
    let st' := scheduleDomainOnCoreState
      (timerTickTimeoutOnCore ctx (tickClockedState st ⟨coreId.toNat, h⟩) ⟨coreId.toNat, h⟩)
      ⟨coreId.toNat, h⟩
    (st', pending0.raised st'.scheduler.reschedulePending)
  else (st, PerCoreFlags.none)

/-- On a valid core the step commits the domain accounting over the tick over
the clocked state. -/
theorem perCoreTimerTickTimeoutStep_state (ctx : LabelingContext) (st : SystemState)
    (coreId : UInt64) (h : coreId.toNat < numCores) :
    (perCoreTimerTickTimeoutStep ctx st coreId).1 =
      scheduleDomainOnCoreState
        (timerTickTimeoutOnCore ctx (tickClockedState st ⟨coreId.toNat, h⟩) ⟨coreId.toNat, h⟩)
        ⟨coreId.toNat, h⟩ := by
  unfold perCoreTimerTickTimeoutStep; rw [dite_eq_left h]

/-- An out-of-range core id is a no-op. -/
theorem perCoreTimerTickTimeoutStep_invalid_core (ctx : LabelingContext) (st : SystemState)
    (coreId : UInt64) (h : ¬ coreId.toNat < numCores) :
    perCoreTimerTickTimeoutStep ctx st coreId = (st, PerCoreFlags.none) := by
  unfold perCoreTimerTickTimeoutStep; rw [dite_eq_right h]

/-- The step with its clock-advance flag, as the entry commits it
(`modifyGetKernelState`'s get-value first, the state second).  The flag is
**definitionally the clock delta**
(`perCoreTimerTickTimeoutStepWithClockAdvance_flag_def`): `tickClockedState` is
the only writer of `machine.timer` in the composition, so the flag is `true`
exactly when the step committed the boot core's clock advance, and the entry
fires the HAL's shadow advance (`ffiTimerAdvanceTickCount`) on it. -/
noncomputable def perCoreTimerTickTimeoutStepWithClockAdvance (ctx : LabelingContext)
    (st : SystemState) (coreId : UInt64) : (PerCoreFlags × Bool) × SystemState :=
  let result := perCoreTimerTickTimeoutStep ctx st coreId
  ((result.2, result.1.machine.timer != st.machine.timer), result.1)

/-- The flagged step commits exactly the step's state. -/
@[simp] theorem perCoreTimerTickTimeoutStepWithClockAdvance_state (ctx : LabelingContext)
    (st : SystemState) (coreId : UInt64) :
    (perCoreTimerTickTimeoutStepWithClockAdvance ctx st coreId).2 =
      (perCoreTimerTickTimeoutStep ctx st coreId).1 := rfl

/-- The flagged step raises exactly the step's flags. -/
@[simp] theorem perCoreTimerTickTimeoutStepWithClockAdvance_raised (ctx : LabelingContext)
    (st : SystemState) (coreId : UInt64) :
    (perCoreTimerTickTimeoutStepWithClockAdvance ctx st coreId).1.1 =
      (perCoreTimerTickTimeoutStep ctx st coreId).2 := rfl

/-- **The clock-advance flag is the committed step's clock delta** — by
definition.  Everything the commit-coupled shadow clock claims reduces to this
equation and the entry's body (`perCoreTimerTickEntry_def`). -/
theorem perCoreTimerTickTimeoutStepWithClockAdvance_flag_def (ctx : LabelingContext)
    (st : SystemState) (coreId : UInt64) :
    (perCoreTimerTickTimeoutStepWithClockAdvance ctx st coreId).1.2 =
      ((perCoreTimerTickTimeoutStep ctx st coreId).1.machine.timer != st.machine.timer) := rfl

/-- The flag as a proposition: `true` iff the committed clock differs. -/
theorem perCoreTimerTickTimeoutStepWithClockAdvance_flag_iff (ctx : LabelingContext)
    (st : SystemState) (coreId : UInt64) :
    (perCoreTimerTickTimeoutStepWithClockAdvance ctx st coreId).1.2 = true ↔
      (perCoreTimerTickTimeoutStep ctx st coreId).1.machine.timer ≠ st.machine.timer := by
  rw [perCoreTimerTickTimeoutStepWithClockAdvance_flag_def]
  exact bne_iff_ne

/-- An out-of-range core id reports no clock advance. -/
theorem perCoreTimerTickTimeoutStepWithClockAdvance_flag_invalid_core (ctx : LabelingContext)
    (st : SystemState) (coreId : UInt64) (h : ¬ coreId.toNat < numCores) :
    (perCoreTimerTickTimeoutStepWithClockAdvance ctx st coreId).1.2 = false := by
  simp [perCoreTimerTickTimeoutStepWithClockAdvance,
    perCoreTimerTickTimeoutStep_invalid_core ctx st coreId h]

end SeLe4n.Kernel
