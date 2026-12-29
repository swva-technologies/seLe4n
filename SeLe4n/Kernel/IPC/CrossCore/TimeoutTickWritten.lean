/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.CrossCore.TimeoutTick
import SeLe4n.Kernel.IPC.CrossCore.TimeoutWritten

/-!
# WS-SX SX69.1 — the timer tick's timeout fault, compiled

`timerTickTimeoutOnCore` as the kernel runs it (`timerTickTimeoutOnCoreImpl`,
`timerTickTimeoutOnCore_eq_impl`).  Whether the fault is due, and whether the
handler's Call would refuse, are read off the drained state before anything is
written (`timeoutDueK`, `timeoutCallRefused`); the charge and the consumed
time's restart are then written in the context's slot, and the Call is the
in-place delivery that lends nothing (`timeoutDeliverHandledWords`).  A
scheduling-context write changes neither answer
(`timeoutCallRefused_modifyObject_mapSc`,
`resolveTimeoutHandler_modifyObject_mapSc`), which is what lets them be read
first.
-/

namespace SeLe4n.Kernel

open SeLe4n
open SeLe4n.Model
open SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency (CoreId numCores)

section
attribute [local irreducible] LookupFault.ofStored

set_option compiler.extract_closed false in
/-- **`timeoutFaultDueOnCore` in continuation form**: the due thread, its
context and the handler's endpoint and capability to `onDue`, nothing to
`onNone`, so no pair and no target is built. -/
@[inline] def timeoutDueK {α : Type} (ctx : LabelingContext) (st : SystemState) (c : CoreId)
    (onNone : Unit → α)
    (onDue : SeLe4n.ThreadId → SchedContextId → SeLe4n.ObjId → Capability → α) : α :=
  match st.scheduler.currentOnCore c with
  | none => onNone ()
  | some tid =>
      match st.getTcb? tid with
      | none => onNone ()
      | some tcb =>
          match tcb.schedContextBinding with
          | .unbound => onNone ()
          | .bound scId | .donated scId _ =>
              match st.getSchedContext? scId with
              | none => onNone ()
              | some sc =>
                  if sc.tickExhausts (timeSub st.machine.timer 1) &&
                      sc.budget.word != sc.period.word then
                    resolveTimeoutHandlerK st tid (fun _ => onNone ()) fun epId cap =>
                      if endpointFlowGate ctx epId (ctx.threadLabelOf tid)
                          (ctx.endpointLabelOf epId) then onDue tid scId epId cap
                      else onNone ()
                  else onNone ()

theorem timeoutDueK_eq {α : Type} (ctx : LabelingContext) (st : SystemState) (c : CoreId)
    (onNone : Unit → α)
    (onDue : SeLe4n.ThreadId → SchedContextId → SeLe4n.ObjId → Capability → α) :
    timeoutDueK ctx st c onNone onDue =
      (match timeoutFaultDueOnCore ctx st c with
       | none => onNone ()
       | some (tid, scId) =>
           match resolveTimeoutHandler st tid with
           | .ok tgt => onDue tid scId tgt.endpoint tgt.cap
           | .error _ => onNone ()) := by
  unfold timeoutDueK timeoutFaultDueOnCore timeoutHandlerAdmitted
  simp only [resolveTimeoutHandlerK_eq]
  cases hC : st.scheduler.currentOnCore c with
  | none => rfl
  | some tid =>
    simp only
    cases hT : st.getTcb? tid with
    | none => rfl
    | some tcb =>
      simp only
      cases tcb.schedContextBinding with
      | unbound => rfl
      | bound scId | donated scId _ =>
        simp only
        cases hS : st.getSchedContext? scId with
        | none => rfl
        | some sc =>
          simp only
          cases hR : resolveTimeoutHandler st tid with
          | error e =>
            cases sc.tickExhausts (timeSub st.machine.timer 1) &&
              sc.budget.word != sc.period.word <;> simp
          | ok tgt =>
            cases hG : endpointFlowGate ctx tgt.endpoint (ctx.threadLabelOf tid)
                (ctx.endpointLabelOf tgt.endpoint) <;>
              cases sc.tickExhausts (timeSub st.machine.timer 1) &&
                sc.budget.word != sc.period.word <;> simp [hR, hG]

/-- **The fault arm, written in place**: the charge and the consumed time's
restart in the context's slot, the badge and the count read between them, and
the Call that lends nothing handed the fault's words. -/
@[inline] def timeoutTickDeliveredWords (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (scId : SchedContextId) (epId : SeLe4n.ObjId) (cap : Capability) :
    SystemState :=
  let st1 := st.modifyObject scId.toObjId (tickChargedObject st.machine.timer)
  match st1.getSchedContext? scId with
  | none => st1
  | some sc =>
      let badge := sc.badge
      let consumed := sc.consumed
      let st2 := st1.modifyObject scId.toObjId
        (SystemState.mapSchedContextObject SchedContext.updateConsumed)
      match st2.getTcb? tid with
      | some t =>
          timeoutDeliverHandledWords st2 tid c epId cap.badgeWord cap.badged cap.canLinkReply
            5 false badge consumed 0 t.registerContext.pc t.registerContext.sp
            t.registerContext.x30 0 t.registerContext.x0 t.registerContext.x1
            t.registerContext.x2 t.registerContext.x3 t.registerContext.x4
            t.registerContext.x5 t.registerContext.x6 t.registerContext.x7
      | none =>
          timeoutDeliverHandledWords st2 tid c epId cap.badgeWord cap.badged cap.canLinkReply
            5 false badge consumed 0 0 0 0 0 0 0 0 0 0 0 0 0

/-- **The compiled tick with the timeout fault.**  The drain, then the fault's
condition and the Call's refusal read before any write; a due fault the Call
takes is written in place and the core picks its successor, anything else is
the tick after its drain. -/
@[inline] def timerTickTimeoutOnCoreImpl (ctx : LabelingContext) (st : SystemState)
    (c : CoreId) : SystemState :=
  let st1 := processReplenishmentsDueOnCore st c st.machine.timer
  timeoutDueK ctx st1 c (fun _ => timerTickAfterDrain st1 c) fun tid scId epId cap =>
    if timeoutCallRefused st1 tid epId cap.canLinkReply then timerTickAfterDrain st1 c
    else
      CoreDispatch.scheduleLocalSuccessorFrom (some tid)
        (timeoutTickDeliveredWords st1 c tid scId epId cap) c

/-- A due fault's handler is admitted. -/
theorem timeoutFaultDueOnCore_admitted {ctx : LabelingContext} {st : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} {scId : SchedContextId}
    (h : timeoutFaultDueOnCore ctx st c = some (tid, scId)) :
    timeoutHandlerAdmitted ctx st tid = true ∧ (st.getSchedContext? scId).isSome = true := by
  unfold timeoutFaultDueOnCore at h
  cases hC : st.scheduler.currentOnCore c with
  | none => rw [hC] at h; cases h
  | some t =>
    rw [hC] at h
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
            exact ⟨hc.2, by rw [hS]; rfl⟩

/-- A scheduling-context write reads back through `getSchedContext?` as the
context mapped. -/
theorem getSchedContext?_modifyObject_mapSc_self (X : SystemState) (scId : SchedContextId)
    (g : SchedContext → SchedContext) :
    (X.modifyObject scId.toObjId (SystemState.mapSchedContextObject g)).getSchedContext? scId =
      (X.getSchedContext? scId).map g := by
  unfold SystemState.modifyObject SystemState.getSchedContext?
  cases h : X.objects[scId.toObjId]? with
  | none => simp only [ObjectStore.modify_of_getElem?_none h, h, Option.map_none]
  | some o =>
    simp only [ObjectStore.modify_of_getElem? h,
      ObjectStore.getElem?_insert_self_of_findsKey _ (ObjectStore.findsKey_of_getElem? h)]
    cases o <;> rfl

/-- **The fault arm's specification, read as the compiled arm reads it**: for a
handler that resolves, delivered exactly when the Call does not refuse, the
state the in-place arm writes. -/
theorem timeoutTickDelivered?_eq_words (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (scId : SchedContextId) (tgt : FaultHandlerTarget)
    (hS : (st.getSchedContext? scId).isSome = true)
    (hR : resolveTimeoutHandler st tid = .ok tgt) :
    timeoutTickDelivered? st c tid scId =
      if timeoutCallRefused st tid tgt.endpoint tgt.cap.canLinkReply then none
      else some (timeoutTickDeliveredWords st c tid scId tgt.endpoint tgt.cap) := by
  obtain ⟨sc, hSc⟩ := Option.isSome_iff_exists.mp hS
  have hCharge : st.updateSchedContext scId (fun s =>
      s.chargeBudget (timeSub st.machine.timer 1) 1 st.machine.timer) =
      st.modifyObject scId.toObjId (tickChargedObject st.machine.timer) := by
    rw [SystemState.updateSchedContext_eq_impl]
    unfold SystemState.updateSchedContextImpl
    rw [hSc]; rfl
  have hSc1 : (st.modifyObject scId.toObjId (tickChargedObject st.machine.timer)).getSchedContext?
      scId = some (sc.chargeBudget (timeSub st.machine.timer 1) 1 st.machine.timer) := by
    rw [show tickChargedObject st.machine.timer = SystemState.mapSchedContextObject fun s =>
      s.chargeBudget (timeSub st.machine.timer 1) 1 st.machine.timer from rfl,
      getSchedContext?_modifyObject_mapSc_self, hSc]
    rfl
  have hCons : timeoutChargeState st scId =
      (st.modifyObject scId.toObjId (tickChargedObject st.machine.timer)).modifyObject
        scId.toObjId (SystemState.mapSchedContextObject SchedContext.updateConsumed) := by
    unfold timeoutChargeState
    rw [hCharge, SystemState.updateSchedContext_eq_impl]
    unfold SystemState.updateSchedContextImpl
    rw [hSc1]
  unfold timeoutTickDelivered? timeoutTickDeliveredWords
  dsimp only
  rw [hSc, hSc1]
  dsimp only
  rw [← hCons]
  generalize hX : timeoutChargeState st scId = X
  have hR' : resolveTimeoutHandler X tid = .ok tgt := by
    rw [← hX, hCons, show tickChargedObject st.machine.timer = SystemState.mapSchedContextObject
      fun s => s.chargeBudget (timeSub st.machine.timer 1) 1 st.machine.timer from rfl,
      resolveTimeoutHandler_modifyObject_mapSc, resolveTimeoutHandler_modifyObject_mapSc, hR]
  have hRef : timeoutCallRefused X tid tgt.endpoint tgt.cap.canLinkReply =
      timeoutCallRefused st tid tgt.endpoint tgt.cap.canLinkReply := by
    rw [← hX, hCons, show tickChargedObject st.machine.timer = SystemState.mapSchedContextObject
      fun s => s.chargeBudget (timeSub st.machine.timer 1) 1 st.machine.timer from rfl,
      timeoutCallRefused_modifyObject_mapSc, timeoutCallRefused_modifyObject_mapSc]
  rw [← hRef]
  cases hF : timeoutCallRefused X tid tgt.endpoint tgt.cap.canLinkReply with
  | true =>
    simp only [↓reduceIte]
    rw [timeoutFaultDeliverOnCore_refused _ _ _ _ _ _ hR' hF]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hT : X.getTcb? tid with
    | none =>
      simp only
      obtain ⟨hSt, hDisp⟩ := timeoutFaultDeliverOnCore_written X tid c
        (.timeout (sc.chargeBudget (timeSub st.machine.timer 1) 1 st.machine.timer).badge
          (sc.chargeBudget (timeSub st.machine.timer 1) 1 st.machine.timer).consumed)
        (Architecture.faultContextOfThread X tid 0 0) tgt hR' hF
      rw [hDisp]; simp only [Option.some.injEq]; rw [hSt]
      unfold Architecture.faultContextOfThread
      rw [hT]; rfl
    | some t =>
      simp only
      obtain ⟨hSt, hDisp⟩ := timeoutFaultDeliverOnCore_written X tid c
        (.timeout (sc.chargeBudget (timeSub st.machine.timer 1) 1 st.machine.timer).badge
          (sc.chargeBudget (timeSub st.machine.timer 1) 1 st.machine.timer).consumed)
        (Architecture.faultContextOfThread X tid t.registerContext.pc 0) tgt hR' hF
      rw [hDisp]; simp only [Option.some.injEq]; rw [hSt]
      unfold Architecture.faultContextOfThread
      rw [hT]; rfl

@[csimp] theorem timerTickTimeoutOnCore_eq_impl :
    @timerTickTimeoutOnCore = @timerTickTimeoutOnCoreImpl := by
  funext ctx st c
  unfold timerTickTimeoutOnCore timerTickTimeoutOnCoreImpl
  simp only [timeoutDueK_eq]
  generalize hS1 : timerTickOnCorePrepared st c = st1
  have hS1' : processReplenishmentsDueOnCore st c st.machine.timer = st1 := hS1
  rw [hS1']
  cases hD : timeoutFaultDueOnCore ctx st1 c with
  | none => rfl
  | some p =>
    obtain ⟨tid, scId⟩ := p
    simp only
    obtain ⟨hAdm, hS⟩ := timeoutFaultDueOnCore_admitted hD
    unfold timeoutHandlerAdmitted at hAdm
    cases hR : resolveTimeoutHandler st1 tid with
    | error e => rw [hR] at hAdm; cases hAdm
    | ok tgt =>
      simp only
      rw [timeoutTickDelivered?_eq_words st1 c tid scId tgt hS hR]
      cases timeoutCallRefused st1 tid tgt.endpoint tgt.cap.canLinkReply <;> rfl

end

/-- The clock's word, read out of line so it is read before the tick writes the
state in place. -/
@[noinline] def clockWordOf (st : SystemState) : UInt64 := st.machine.timer

/-- **The compiled step with its clock-advance flag**: the flags snapshotted
and the clock's word read before the tick, the tick and the domain accounting
over the state in place, and the flag the clock's move against the word read
first, so no pre-state is kept.  The core's number is tested and read on the
word (`wordLtNat`, `wordToNatSmall`). -/
@[inline] def perCoreTimerTickTimeoutStepWithClockAdvanceImpl (ctx : LabelingContext)
    (st : SystemState) (coreId : UInt64) : (PerCoreFlags × Bool) × SystemState :=
  if hc : wordLtNat coreId numCores = true then
    let c : CoreId := ⟨wordToNatSmall coreId, by
      have := (wordLtNat_iff _ _).mp hc
      rw [wordToNatSmall_eq (by have := SeLe4n.Kernel.Concurrency.numCores_lt_word32; omega)]
      exact this⟩
    let pending0 := reschedulePendingSnapshot st
    let pre := clockWordOf st
    let st' := scheduleDomainOnCoreState (timerTickTimeoutOnCore ctx (tickClockedState st c) c) c
    ((pending0.raised st'.scheduler.reschedulePending, st'.machine.timer != pre), st')
  else ((PerCoreFlags.none, false), st)

@[csimp] theorem perCoreTimerTickTimeoutStepWithClockAdvance_eq_impl :
    @perCoreTimerTickTimeoutStepWithClockAdvance =
      @perCoreTimerTickTimeoutStepWithClockAdvanceImpl := by
  funext ctx st coreId
  unfold perCoreTimerTickTimeoutStepWithClockAdvance
    perCoreTimerTickTimeoutStepWithClockAdvanceImpl perCoreTimerTickTimeoutStep
  by_cases hc : coreId.toNat < numCores
  · have hw : wordLtNat coreId numCores = true := (wordLtNat_iff _ _).mpr hc
    have hs : wordToNatSmall coreId = coreId.toNat :=
      wordToNatSmall_eq (by have := SeLe4n.Kernel.Concurrency.numCores_lt_word32; omega)
    rw [dite_eq_left hw]
    simp only [dite_eq_left hc, hs, clockWordOf, reschedulePendingSnapshot]
  · rw [dite_eq_right (fun h => hc ((wordLtNat_iff _ _).mp h))]
    simp only [dite_eq_right hc, bne_self_eq_false]

end SeLe4n.Kernel
