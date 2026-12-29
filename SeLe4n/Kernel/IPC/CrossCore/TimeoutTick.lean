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

The fault arm charges the tick (`tickChargedObject`) and nothing more: the
context does not go on the release queue and the thread is not re-enqueued,
because the thread blocks on the handler's endpoint.  Its refill is checked
when the handler replies (seL4's `doReplyTransfer` tail).  The message is the
context's badge and the time it has consumed, and the read restarts the count
(`SchedContext.updateConsumed`, seL4's `schedContext_updateConsumed`).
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

/-- WS-SX SX69.1: **the fault arm's writes to the context**: the tick charged
(`SchedContext.chargeBudget`, the unit just run, as the tick's other arms
charge it) and the consumed time restarted after the message reads it
(`SchedContext.updateConsumed`). -/
noncomputable def timeoutChargeState (st : SystemState) (scId : SchedContextId) : SystemState :=
  (st.updateSchedContext scId fun s =>
      s.chargeBudget (timeSub st.machine.timer 1) 1 st.machine.timer).updateSchedContext scId
    SchedContext.updateConsumed

/-- WS-SX SX69.1: **the fault arm's state**, before the core's successor is
chosen: the tick charged to the context, the consumed time read into the
message and restarted, and the fault sent to the timeout handler without
lending the context (`timeoutFaultDeliverOnCore`).  The restart address is the
thread's saved program counter: the tick interrupted it there.  `none` when the
Call is refused: seL4's `sendFaultIPC` to a valid handler always sends, and
here a refused send counts as no handler (`timerTickTimeoutOnCore`). -/
noncomputable def timeoutTickDelivered? (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (scId : SchedContextId) : Option SystemState :=
  match st.getSchedContext? scId with
  | none => none
  | some sc =>
      let sc' := sc.chargeBudget (timeSub st.machine.timer 1) 1 st.machine.timer
      let st2 := timeoutChargeState st scId
      let pc := match st2.getTcb? tid with
        | some t => t.registerContext.pc
        | none => 0
      let fctx := Architecture.faultContextOfThread st2 tid pc 0
      let r := timeoutFaultDeliverOnCore st2 tid (.timeout sc'.badge sc'.consumed) fctx c
      match r.2.disposition with
      | .delivered _ => some r.1
      | .suspended => none

/-- The tick after its drain: `timerTickOnCore`'s charge and scheduling point on
the drained state (`timerTickOnCore_eq_afterDrain`). -/
def timerTickAfterDrain (st1 : SystemState) (c : CoreId) : SystemState :=
  match st1.scheduler.currentOnCore c with
  | none => rescheduleIfPendingOnCore st1 c
  | some tid =>
      match timerTickChargeCurrentOnCore st1 c tid with
      | (st2, true) => scheduleEffectiveOnCoreState st2 c
      | (st2, false) => rescheduleIfPendingOnCore st2 c

theorem timerTickOnCore_eq_afterDrain (st : SystemState) (c : CoreId) :
    timerTickOnCore st c = timerTickAfterDrain (timerTickOnCorePrepared st c) c := rfl

/-- WS-SX SX69.1: **core `c`'s timer tick with seL4-MCS's timeout fault**.  The
drain runs first (`timerTickOnCorePrepared`); when the fault is due and the
handler takes it, the fault arm runs and the core picks its successor, as the
fault entry does (`CoreDispatch.scheduleLocalSuccessorFrom`); otherwise the
tick is `timerTickOnCore`'s: the context waits for its refill, seL4's other
branch of `endTimeslice`. -/
noncomputable def timerTickTimeoutOnCore (ctx : LabelingContext) (st : SystemState) (c : CoreId) :
    SystemState :=
  let st1 := timerTickOnCorePrepared st c
  match timeoutFaultDueOnCore ctx st1 c with
  | some (tid, scId) =>
      match timeoutTickDelivered? st1 c tid scId with
      | some st2 => CoreDispatch.scheduleLocalSuccessorFrom (some tid) st2 c
      | none => timerTickAfterDrain st1 c
  | none => timerTickAfterDrain st1 c

/-- With no fault due, the tick is `timerTickOnCore`'s. -/
theorem timerTickTimeoutOnCore_of_notDue (ctx : LabelingContext) (st : SystemState) (c : CoreId)
    (h : timeoutFaultDueOnCore ctx (timerTickOnCorePrepared st c) c = none) :
    timerTickTimeoutOnCore ctx st c = timerTickOnCore st c := by
  unfold timerTickTimeoutOnCore; simp only [h]; rfl

/-- WS-SX SX69.1: the per-core timer step with the timeout fault: as
`perCoreTimerTickStep`, with the tick `timerTickTimeoutOnCore`. -/
noncomputable def perCoreTimerTickTimeoutStep (ctx : LabelingContext) (st : SystemState)
    (coreId : UInt64) : SystemState × PerCoreFlags :=
  if h : coreId.toNat < numCores then
    let pending0 := reschedulePendingSnapshot st
    let st' := scheduleDomainOnCoreState
      (timerTickTimeoutOnCore ctx (tickClockedState st ⟨coreId.toNat, h⟩) ⟨coreId.toNat, h⟩)
      ⟨coreId.toNat, h⟩
    (st', pending0.raised st'.scheduler.reschedulePending)
  else (st, PerCoreFlags.none)

/-- The step with its clock-advance flag, as the entry commits it: the
flag is the clock's move, read off the two states. -/
noncomputable def perCoreTimerTickTimeoutStepWithClockAdvance (ctx : LabelingContext)
    (st : SystemState) (coreId : UInt64) : (PerCoreFlags × Bool) × SystemState :=
  let result := perCoreTimerTickTimeoutStep ctx st coreId
  ((result.2, result.1.machine.timer != st.machine.timer), result.1)

end SeLe4n.Kernel
