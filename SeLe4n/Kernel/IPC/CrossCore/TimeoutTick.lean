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
runs before `awaken`.  It charges the tick, sends the fault, and places the
used-up context on the core's release queue by its refills
(`replenishOnCore`, the placement `endTimeslice`'s other branch makes).  The
thread is not re-enqueued: it blocks on the handler's endpoint.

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
lending the context (`timeoutFaultDeliverOnCore`), then the context placed on
core `c`'s release queue by its refills (`replenishOnCore`).  The restart address is the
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
      | .delivered _ => some (replenishOnCore r.1 c scId)
      | .suspended => none

/-- **What a delivered timeout fault is**: on the charged state the timeout
handler resolves, the Call that lends nothing succeeds, and the state is that
Call's, with the woken handler's frame staged and the fault recorded. -/
theorem timeoutTickDelivered?_some {st : SystemState} {c : CoreId} {tid : SeLe4n.ThreadId}
    {scId : SchedContextId} {st2 : SystemState}
    (h : timeoutTickDelivered? st c tid scId = some st2) :
    ∃ f fctx tgt st' summary sgi?,
      resolveTimeoutHandler (timeoutChargeState st scId) tid = .ok tgt ∧
      endpointCallWithCapsOnCore tgt.endpoint tid
        (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c (timeoutChargeState st scId) =
          (st', .ok (summary, sgi?)) ∧
      st2 = replenishOnCore (recordPendingFault (Architecture.stageWokenDelivery st'
        (((timeoutChargeState st scId).getEndpoint? tgt.endpoint).bind (·.recvHead))
        summary.capInfo) tid { fault := f, context := fctx }) c scId := by
  unfold timeoutTickDelivered? at h
  split at h
  · cases h
  · dsimp only at h
    generalize Fault.timeout _ _ = f at h
    generalize Architecture.faultContextOfThread _ tid _ 0 = fctx at h
    unfold timeoutFaultDeliverOnCore at h
    dsimp only at h
    cases hR : resolveTimeoutHandler (timeoutChargeState st scId) tid with
    | error e => simp only [hR] at h; cases h
    | ok tgt =>
      simp only [hR] at h
      cases hC : endpointCallWithCapsOnCore tgt.endpoint tid
          (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c (timeoutChargeState st scId) with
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
