-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.PerCoreSchedulerNonInterference
import SeLe4n.Kernel.InformationFlow.CallNonInterference
import SeLe4n.Kernel.InformationFlow.FaultFlow
import SeLe4n.Kernel.IPC.CrossCore.TimeoutTick
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallNiPerCore
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.TimeoutTick
import SeLe4n.Kernel.ReschedulePendingArms.TimeoutTick
import SeLe4n.Kernel.QueueLabels.Entry
import SeLe4n.Kernel.MappingRecordStage.Entry

/-!
# The tick the kernel runs is invisible

WS-SX SX69.1.  The timer entry runs `timerTickTimeoutOnCore`: the plain tick
(`timerTickOnCore`), or, when the current thread's context runs out on this
tick and its timeout handler is admitted, seL4-MCS's timeout fault.  The fault
arm charges the context and queues it for its refill, sends the fault to the
handler without lending the context, drains the core's release queue and takes
the core's successor.

What stops a high thread's timeout from signalling a low handler is the gate
ordinary fault delivery reads: `timeoutHandlerAdmitted` asks
`endpointFlowGate ctx ep (threadLabelOf tid) (endpointLabelOf ep)`, a two-way
label gate, so the handler's endpoint carries the thread's own label
(`endpointFlowGate_implies_eq`), which implies `securityFlowsTo` both ways.  A
refused handler sends nothing: the thread's context waits for its refill
(`timerTickOnCore`).  So the fault Call writes only the hidden thread, its
endpoint and threads carrying the endpoint's label
(`endpointCallWithCapsOnCore_fault_lowEquivalent`), and the whole tick is
invisible on every core (`timerTickTimeoutOnCore_lowEquivalent`), under the
plain tick's premises and the fault arm's (`timeoutTickHidden`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Model.SystemState (MappingStage)
open SeLe4n.Kernel.Concurrency (CoreId)

section TimeoutTick

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **What every core's view reads off the scheduler and the machine**, equal
across a step: the filtered run queue, the projected current thread, the three
domain slots and the projected register bank.  With the shared projection, the
whole per-core view (`lowEquivalent_smp_of_schedulerViews`). -/
structure schedulerViewsAgree (ctx : LabelingContext) (observer : IfObserver)
    (st' st : SystemState) : Prop where
  run : ∀ c, projectRunnableOnCore ctx observer st' c = projectRunnableOnCore ctx observer st c
  current : ∀ c, projectCurrentOnCore ctx observer st' c = projectCurrentOnCore ctx observer st c
  activeDomain : ∀ c, st'.scheduler.activeDomainOnCore c = st.scheduler.activeDomainOnCore c
  domainTime : ∀ c,
    st'.scheduler.domainTimeRemainingOnCore c = st.scheduler.domainTimeRemainingOnCore c
  scheduleIndex : ∀ c,
    st'.scheduler.domainScheduleIndexOnCore c = st.scheduler.domainScheduleIndexOnCore c
  regs : ∀ c, projectMachineRegsOnCore ctx observer st' c = projectMachineRegsOnCore ctx observer st c

theorem schedulerViewsAgree.refl (st : SystemState) : schedulerViewsAgree ctx observer st st :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem schedulerViewsAgree.trans {a b d : SystemState} (h₂ : schedulerViewsAgree ctx observer d b)
    (h₁ : schedulerViewsAgree ctx observer b a) : schedulerViewsAgree ctx observer d a :=
  ⟨fun c => (h₂.run c).trans (h₁.run c), fun c => (h₂.current c).trans (h₁.current c),
    fun c => (h₂.activeDomain c).trans (h₁.activeDomain c),
    fun c => (h₂.domainTime c).trans (h₁.domainTime c),
    fun c => (h₂.scheduleIndex c).trans (h₁.scheduleIndex c),
    fun c => (h₂.regs c).trans (h₁.regs c)⟩

/-- A step that writes neither the scheduler nor the machine keeps every view. -/
theorem schedulerViewsAgree.of_eq {st st' : SystemState} (hS : st'.scheduler = st.scheduler)
    (hM : st'.machine = st.machine) : schedulerViewsAgree ctx observer st' st :=
  ⟨fun _ => by simp only [projectRunnableOnCore, hS],
    fun _ => by simp only [projectCurrentOnCore, hS],
    fun _ => by rw [hS], fun _ => by rw [hS], fun _ => by rw [hS],
    fun _ => by simp only [projectMachineRegsOnCore, hS, hM]⟩

/-- Descheduling a hidden thread keeps every view. -/
theorem schedulerViewsAgree_removeRunnableOnCore (st : SystemState) (t : SeLe4n.ThreadId)
    (e : CoreId) (hT : threadObservable ctx observer t = false) :
    schedulerViewsAgree ctx observer (removeRunnableOnCore st t e) st :=
  ⟨fun c => removeRunnableOnCore_projectRunnableOnCore_high ctx observer st t e c hT,
    fun c => removeRunnableOnCore_projectCurrentOnCore_high ctx observer st t e c hT,
    fun c => removeRunnableOnCore_activeDomainOnCore st t e c,
    fun c => removeRunnableOnCore_domainTimeRemainingOnCore st t e c,
    fun c => removeRunnableOnCore_domainScheduleIndexOnCore st t e c,
    fun c => removeRunnableOnCore_projectMachineRegsOnCore_high ctx observer st t e c hT⟩

/-- Waking a hidden thread on its home core keeps every view. -/
theorem schedulerViewsAgree_wakeThread (st : SystemState) (t : SeLe4n.ThreadId) (e : CoreId)
    (hT : threadObservable ctx observer t = false) :
    schedulerViewsAgree ctx observer (wakeThread st t e).1 st := by
  rw [wakeThread_state_eq_enqueue]
  exact ⟨fun c => enqueueRunnableOnCore_projectRunnableOnCore_high ctx observer st _ t c hT,
    fun c => by unfold projectCurrentOnCore; rw [enqueueRunnableOnCore_currentOnCore],
    fun c => enqueueRunnableOnCore_activeDomainOnCore st _ t c,
    fun c => enqueueRunnableOnCore_domainTimeRemainingOnCore st _ t c,
    fun c => enqueueRunnableOnCore_domainScheduleIndexOnCore st _ t c,
    fun c => by
      unfold projectMachineRegsOnCore
      rw [enqueueRunnableOnCore_currentOnCore, enqueueRunnableOnCore_machineEq]⟩

/-- **The shared projection and the scheduler views make every core's view.** -/
theorem lowEquivalent_smp_of_schedulerViews {st st' : SystemState}
    (hBase : projectState ctx observer st' = projectState ctx observer st)
    (hV : schedulerViewsAgree ctx observer st' st) : lowEquivalent_smp ctx observer st' st :=
  fun c => projectStateOnCore_congr_proj ctx observer hBase (hV.run c) (hV.current c)
    (hV.activeDomain c) (hV.domainTime c) (hV.scheduleIndex c) (hV.regs c)

/-- **The per-core Call keeps every core's scheduler view** at a hidden caller
whose endpoint's receive head, if any, is hidden: it deschedules the caller and
at most wakes the head on its home core; every other write is to objects. -/
theorem endpointCallOnCore_schedulerViewsAgree {epId : SeLe4n.ObjId}
    {caller : SeLe4n.ThreadId} {payload : SendPayload} {ec : CoreId} {st : SystemState}
    (hCallerHigh : threadObservable ctx observer caller = false)
    (hRecvHigh : ∀ ep r, st.getEndpoint? epId = some ep → ep.recvHead = some r →
      threadObservable ctx observer r = false) :
    schedulerViewsAgree ctx observer (endpointCallOnCore epId caller payload ec st).1 st := by
  unfold endpointCallOnCore
  cases hEp : st.getEndpoint? epId with
  | none => simp only []; split <;> exact .refl _
  | some ep =>
    have hObj := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp
    simp only []
    cases hHead : ep.recvHead with
    | none =>
      simp only []
      split
      · exact .refl _
      · rename_i st1 hEnq
        split
        · exact .refl _
        · rename_i st2 hS
          exact (schedulerViewsAgree.of_eq (recordSendCap_scheduler _ _ _ _ _) rfl).trans
            ((schedulerViewsAgree_removeRunnableOnCore _ caller ec hCallerHigh).trans
              (schedulerViewsAgree.of_eq
                ((storeTcbIpcStateAndMessage_scheduler_eq _ _ _ _ _ hS).trans
                  (endpointQueueEnqueue_scheduler_eq _ _ _ _ _ hEnq))
                ((storeTcbIpcStateAndMessage_machine_eq _ _ _ _ _ hS).trans
                  (endpointQueueEnqueue_machine_eq _ _ _ _ _ hEnq))))
    | some r =>
      have hR := hRecvHigh ep r hEp hHead
      have hHd : ∀ rr tcb0 s1, endpointQueuePopHead epId true st = .ok (rr, tcb0, s1) → rr = r := by
        intro rr tcb0 s1 hPop
        have h := endpointQueuePopHead_returns_head epId true st ep rr s1 hObj hPop
        simp only [Endpoint.headOf, ↓reduceIte, hHead, Option.some.injEq] at h
        exact h.symm
      simp only []
      split
      · split
        · exact .refl _
        · rename_i rr tcb0 s1 hPop
          obtain rfl := hHd rr tcb0 s1 hPop
          split
          · exact .refl _
          · rename_i s2 hS2
            split
            · exact .refl _
            · rename_i s4 hS4
              split
              · exact .refl _
              · rename_i s5 hL
                exact (schedulerViewsAgree_removeRunnableOnCore _ caller ec hCallerHigh).trans
                  ((schedulerViewsAgree.of_eq
                    ((linkServerStashedReply_scheduler_eq _ _ _ _ hL).trans
                      (storeTcbIpcStateAndMessage_scheduler_eq _ _ _ _ _ hS4))
                    ((linkServerStashedReply_machine_eq _ _ _ _ hL).trans
                      (storeTcbIpcStateAndMessage_machine_eq _ _ _ _ _ hS4))).trans
                  ((schedulerViewsAgree_wakeThread _ rr ec hR).trans
                  (schedulerViewsAgree.of_eq
                    ((storeTcbIpcStateAndMessage_scheduler_eq _ _ _ _ _ hS2).trans
                      (endpointQueuePopHead_scheduler_eq _ _ _ _ _ hPop))
                    ((storeTcbIpcStateAndMessage_machine_eq _ _ _ _ _ hS2).trans
                      (endpointQueuePopHead_machine_eq _ _ _ _ _ hPop)))))
      · split
        · exact .refl _
        · rename_i rr tcb0 s1 hPop
          obtain rfl := hHd rr tcb0 s1 hPop
          split
          · exact .refl _
          · rename_i s2 hS2
            split
            · exact .refl _
            · exact (schedulerViewsAgree.of_eq (SystemState.updateTcb_scheduler _ _ _)
                (SystemState.updateTcb_machine _ _ _)).trans
                ((schedulerViewsAgree_removeRunnableOnCore _ caller ec hCallerHigh).trans
                ((schedulerViewsAgree_wakeThread _ rr ec hR).trans
                (schedulerViewsAgree.of_eq
                  ((storeTcbReceiveComplete_scheduler_eq _ _ _ _ hS2).trans
                    (endpointQueuePopHead_scheduler_eq _ _ _ _ _ hPop))
                  ((storeTcbReceiveComplete_machine_eq _ _ _ _ hS2).trans
                    (endpointQueuePopHead_machine_eq _ _ _ _ _ hPop)))))

/-- **A refused per-core call changes nothing**: every refusal hands back the
state the call started from. -/
theorem endpointCallOnCore_error_fst {endpointId : SeLe4n.ObjId} {caller : SeLe4n.ThreadId}
    {payload : SendPayload} {c : CoreId} {st S : SystemState} {e : KernelError}
    (h : endpointCallOnCore endpointId caller payload c st = (S, .error e)) : S = st := by
  unfold endpointCallOnCore at h
  repeat' split at h
  all_goals first
    | (simp only [Prod.mk.injEq] at h; exact h.1.symm)
    | (simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h)

/-- A fault's Call transfers no capability: its state is the rendezvous leg's. -/
theorem endpointCallWithCapsOnCore_fault_fst (epId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (f : Fault) (fctx : FaultContext) (badge : Option SeLe4n.Badge) (linkReply : Bool)
    (ec : CoreId) (st : SystemState) :
    (endpointCallWithCapsOnCore epId caller (.fault f fctx badge linkReply) ec st).1 =
      (endpointCallOnCore epId caller (.fault f fctx badge linkReply) ec st).1 := by
  unfold endpointCallWithCapsOnCore
  rw [sendCapRequest_fault]
  generalize endpointCallOnCore epId caller (.fault f fctx badge linkReply) ec st = r
  obtain ⟨s1, res⟩ := r
  cases res <;> rfl

/-- **A fault's Call is invisible** at a hidden caller admitted to the
endpoint: it transfers no capability, so it is its rendezvous leg
(`endpointCallOnCore_preserves_projection`), or a refusal that changes
nothing. -/
theorem endpointCallWithCapsOnCore_fault_preserves_projection {epId : SeLe4n.ObjId}
    {caller : SeLe4n.ThreadId} {f : Fault} {fctx : FaultContext} {badge : Option SeLe4n.Badge}
    {linkReply : Bool} {ec : CoreId} {st : SystemState}
    (hValid : LabelingContextValid ctx)
    (hCallerHigh : threadObservable ctx observer caller = false)
    (hG : ctx.threadLabelOf caller = ctx.endpointLabelOf epId)
    (hQ : endpointQueueLabelsAgree ctx st)
    (hN : notificationLabelsAgree ctx st) (hRings : waitRingsConsistent st)
    (hObjInv : st.objects.invExt) (hIdx : objectIndexSetComplete st) :
    projectState ctx observer
      (endpointCallWithCapsOnCore epId caller (.fault f fctx badge linkReply) ec st).1 =
      projectState ctx observer st := by
  rw [endpointCallWithCapsOnCore_fault_fst]
  generalize hC : endpointCallOnCore epId caller (.fault f fctx badge linkReply) ec st = r
  obtain ⟨s1, res⟩ := r
  cases res with
  | error e => dsimp only; rw [endpointCallOnCore_error_fst hC]
  | ok sgi =>
    exact endpointCallOnCore_preserves_projection hValid hCallerHigh hG hQ hN hRings hObjInv hIdx
      hC

/-- **A fault's Call is invisible on every core** at a hidden caller admitted
to the endpoint: the shared projection, and the scheduler views, which the
caller's deschedule and the wake of the receive head (carrying the endpoint's
label, so the caller's) keep. -/
theorem endpointCallWithCapsOnCore_fault_lowEquivalent {epId : SeLe4n.ObjId}
    {caller : SeLe4n.ThreadId} {f : Fault} {fctx : FaultContext} {badge : Option SeLe4n.Badge}
    {linkReply : Bool} {ec : CoreId} {st : SystemState}
    (hValid : LabelingContextValid ctx)
    (hCallerHigh : threadObservable ctx observer caller = false)
    (hG : ctx.threadLabelOf caller = ctx.endpointLabelOf epId)
    (hQ : endpointQueueLabelsAgree ctx st)
    (hN : notificationLabelsAgree ctx st) (hRings : waitRingsConsistent st)
    (hObjInv : st.objects.invExt) (hIdx : objectIndexSetComplete st) :
    lowEquivalent_smp ctx observer
      (endpointCallWithCapsOnCore epId caller (.fault f fctx badge linkReply) ec st).1 st := by
  refine lowEquivalent_smp_of_schedulerViews
    (endpointCallWithCapsOnCore_fault_preserves_projection hValid hCallerHigh hG hQ hN hRings
      hObjInv hIdx) ?_
  rw [endpointCallWithCapsOnCore_fault_fst]
  refine endpointCallOnCore_schedulerViewsAgree hCallerHigh fun ep r hEp hHead => ?_
  have hEnds := hQ epId _ ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp)
  simp only [endpointQueueEntryLabelsAgree] at hEnds
  exact threadHigh_of_labelEq ((hEnds r (by
    simp only [Endpoint.recvHead] at hHead
    split at hHead <;> first | exact hHead | cases hHead)).trans hG.symm) hCallerHigh

/-- **The timeout fault's charge is invisible** when its context is hidden: a
rewrite of the context and its placement on core `c`'s release queue. -/
theorem timeoutChargeState_lowEquivalent (st : SystemState) (c : CoreId) (scId : SchedContextId)
    (hS : objectObservable ctx observer scId.toObjId = false) (hInv : st.objects.invExt) :
    lowEquivalent_smp ctx observer (timeoutChargeState st c scId) st := by
  unfold timeoutChargeState
  split
  · exact lowEquivalent_smp_refl _
  · exact lowEquivalent_smp_trans (replenishOnCore_lowEquivalent _ c scId hS)
      (rewriteObject_lowEquivalent st _ _ _ hInv hS)

/-- A hidden context rewritten keeping its bound thread stays hidden, and so
does core `c`'s release queue. -/
theorem releaseHiddenOn_rewriteSchedContext {st : SystemState} {c : CoreId}
    {scId : SchedContextId} {sc sc' : SchedContext} (hSc : st.getSchedContext? scId = some sc)
    (hA : st.rewriteAdmissible scId.toObjId (.schedContext sc')) (hInv : st.objects.invExt)
    (hb : sc'.boundThread = sc.boundThread) (hRH : releaseHiddenOn ctx observer st c)
    (hCH : contextHidden ctx observer st scId) :
    releaseHiddenOn ctx observer (st.rewriteObject scId.toObjId (.schedContext sc') hA) c ∧
      contextHidden ctx observer (st.rewriteObject scId.toObjId (.schedContext sc') hA) scId := by
  have hSelf : (st.rewriteObject scId.toObjId (.schedContext sc') hA).getSchedContext? scId =
      some sc' := by
    unfold SystemState.getSchedContext?
    rw [SystemState.rewriteObject_objects_self st _ _ hA hInv]
  have hCH' : contextHidden ctx observer (st.rewriteObject scId.toObjId (.schedContext sc') hA)
      scId := by
    refine ⟨hCH.1, fun x t hx ht => ?_⟩
    rw [hSelf] at hx
    cases hx
    exact hCH.2 sc t hSc (hb ▸ ht)
  refine ⟨fun x y hx hcode => ?_, hCH'⟩
  by_cases hxs : x = scId
  · subst hxs
    exact ⟨hCH'.1, fun t ht => hCH'.2 y t hx ht⟩
  · rw [SystemState.rewriteObject_getSchedContext?_ne _ _ _ _ hInv _
      (fun e => hxs (SeLe4n.SchedContextId.toObjId_injective _ _ e).symm)] at hx
    exact hRH x y hx hcode

/-- A hidden context placed on core `c`'s release queue keeps it hidden. -/
theorem releaseHiddenOn_releasePlace (s : SystemState) (c : CoreId) (scId : SchedContextId)
    (hRH : releaseHiddenOn ctx observer s c) (hCH : contextHidden ctx observer s scId) :
    releaseHiddenOn ctx observer (s.releasePlace c scId) c := by
  intro x sc' hx hcode
  by_cases hxs : x = scId
  · subst hxs
    refine ⟨hCH.1, fun t hb => ?_⟩
    have hB1 := replenishOnCore_boundThread s c x x
    unfold replenishOnCore at hB1
    rw [hx] at hB1
    cases hsc : s.getSchedContext? x with
    | none => rw [hsc] at hB1; cases hB1
    | some sc =>
      rw [hsc] at hB1
      have e : sc.boundThread = some t := by
        have := Option.some.inj hB1; simp only at this; rw [← this]; exact hb
      exact hCH.2 sc t hsc e
  · have e1 := releaseWriteAt.getSchedContext? (releaseWriteAt.releasePlace s c scId) hxs
    rw [hx] at e1
    cases hsc : s.getSchedContext? x with
    | none => rw [hsc] at e1; cases e1
    | some sc =>
      rw [hsc] at e1
      have e := Option.some.inj e1
      have hc : sc.releaseCoreCode = coreWord c := by
        rw [← hcode]; exact (congrArg SchedContext.releaseCoreCode e).symm
      have hb : sc.boundThread = sc'.boundThread :=
        (congrArg SchedContext.boundThread e).symm
      exact ⟨(hRH x sc hsc hc).1, fun t ht => (hRH x sc hsc hc).2 t (hb.trans ht)⟩

/-- **The charge keeps core `c`'s release queue hidden**: the one context it
writes and places is the hidden timed-out one, its bound thread kept. -/
theorem releaseHiddenOn_timeoutChargeState (st : SystemState) (c : CoreId) (scId : SchedContextId)
    (hInv : st.objects.invExt) (hRH : releaseHiddenOn ctx observer st c)
    (hCH : contextHidden ctx observer st scId) :
    releaseHiddenOn ctx observer (timeoutChargeState st c scId) c := by
  unfold timeoutChargeState
  split
  · exact hRH
  · rename_i sc hSc
    obtain ⟨r1, c1⟩ := releaseHiddenOn_rewriteSchedContext hSc
      (SystemState.rewriteAdmissible_schedContext hSc _) hInv
      (timeoutChargedContext_boundThread _ _) hRH hCH
    exact releaseHiddenOn_releasePlace _ c scId r1 c1

/-- **A delivered timeout fault is invisible on every core** and keeps core
`c`'s release queue hidden, at a hidden thread whose context is hidden: the
charge and placement of the context; the fault Call, whose gate
(`timeoutHandlerAdmitted`, read before the charge, which leaves the resolution
alone) gives the thread its handler endpoint's label, so the Call writes only
threads carrying that label (`endpointCallWithCapsOnCore_fault_lowEquivalent`);
the woken handler's staged frame; and the thread's own fault record.  None after
the charge writes a context. -/
theorem timeoutTickDelivered?_lowEquivalent {st st2 : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} {scId : SchedContextId}
    (h : timeoutTickDelivered? st c tid scId = some st2)
    (hValid : LabelingContextValid ctx) (hTH : threadHidden ctx observer tid)
    (hAdm : timeoutHandlerAdmitted ctx st tid = true)
    (hCH : contextHidden ctx observer st scId) (hRH : releaseHiddenOn ctx observer st c)
    (hW : endpointWaitersLabelsEqual ctx st) (hN : notificationLabelsAgree ctx st)
    (hQ : endpointQueueLabelsAgree ctx st) (hB : asidBindingsLabelled ctx st)
    (hRings : waitRingsConsistent st) (hK : st.bookkeepingAgrees) (hInv : st.objects.invExt) :
    lowEquivalent_smp ctx observer st2 st ∧ releaseHiddenOn ctx observer st2 c := by
  obtain ⟨f, fctx, tgt, st', summary, sgi?, hRes, hC, rfl⟩ := timeoutTickDelivered?_some h
  have hA := timeoutChargeState_agreeOffSchedContexts st c scId hInv
  have hI0 := timeoutChargeState_objects_invExt st c scId hInv
  have F0 : RecordsFrame st (timeoutChargeState st c scId) := by
    unfold timeoutChargeState
    split
    · exact .refl hInv
    · rename_i sc' hSc'
      exact (RecordsFrame.rewriteObject_schedContext hSc' _ _ hInv).andThen
        fun h => RecordsFrame.releasePlace _ c scId h
  have M0 : SystemState.MappingStage True st (timeoutChargeState st c scId) := by
    unfold timeoutChargeState
    split
    · exact SystemState.MappingStage.refl _
    · rename_i sc hSc
      exact (MappingStage.rewriteObject_schedContext hSc _ _).trans
        (releasePlace_mappingStage _ c scId)
  obtain ⟨-, hN0, hQ0, -⟩ := (QueueLabelsFrame.of_frame F0).stage ⟨hW, hN, hQ, hB⟩
  have hK0 : (timeoutChargeState st c scId).bookkeepingAgrees := (M0 hInv).2.2.1 hK
  have hIdx0 : objectIndexSetComplete (timeoutChargeState st c scId) :=
    fun oid hx => (hK0.indexSet oid).mpr hx
  have hGate : endpointFlowGate ctx tgt.endpoint (ctx.threadLabelOf tid)
      (ctx.endpointLabelOf tgt.endpoint) = true := by
    unfold timeoutHandlerAdmitted at hAdm
    rw [← hA.resolveTimeoutHandler, hRes] at hAdm
    exact hAdm
  have hL0 := timeoutChargeState_lowEquivalent st c scId hCH.1 hInv
  have hR0 := releaseHiddenOn_timeoutChargeState st c scId hInv hRH hCH
  have hL1 := endpointCallWithCapsOnCore_fault_lowEquivalent (ec := c) (f := f) (fctx := fctx)
    (badge := tgt.cap.badge) (linkReply := tgt.cap.canLinkReply) hValid hTH.1
    (endpointFlowGate_implies_eq ctx _ _ _ hGate) hQ0 hN0
    (waitRingsConsistent_of_agreeOffSchedContexts hRings hA) hI0 hIdx0
  have hI1 := (endpointCallWithCapsOnCore_stepCovers c (endpointId := tgt.endpoint) (caller := tid)
    (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply) (executingCore := c) hI0).2
  have hS1 := endpointCallWithCapsOnCore_getSchedContext? tgt.endpoint tid
    (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c _ hI0
  rw [hC] at hL1 hI1 hS1
  dsimp only at hL1 hI1 hS1
  -- The woken handler, the receive queue's head, carries the endpoint's label,
  -- which the gate made the thread's: hidden with the thread.
  have hWoken : ∀ t, ((timeoutChargeState st c scId).getEndpoint? tgt.endpoint).bind
      (·.recvHead) = some t → objectObservable ctx observer t.toObjId = false := by
    intro t ht
    obtain ⟨ep, hEp, hHead⟩ := Option.bind_eq_some_iff.mp ht
    have hEnds := hQ0 tgt.endpoint _ ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp)
    simp only [endpointQueueEntryLabelsAgree] at hEnds
    exact hValid.coherenceImpliesObjectHigh observer t (threadHigh_of_labelEq ((hEnds t (by
      simp only [Endpoint.recvHead] at hHead
      split at hHead <;> first | exact hHead | cases hHead)).trans
        (endpointFlowGate_implies_eq ctx _ _ _ hGate).symm) hTH.1)
  generalize ((timeoutChargeState st c scId).getEndpoint? tgt.endpoint).bind (·.recvHead) = w?
    at hWoken
  have hI2 := (stageWokenDelivery_keyFrame st' w? summary.capInfo hI1).2.2
  have hL2 : lowEquivalent_smp ctx observer (Architecture.stageWokenDelivery st' w? summary.capInfo)
      st' := lowEquivalent_smp_of_schedulerViews
    (stageWokenDelivery_preserves_projection ctx observer st' w? _ hWoken hI1)
    (.of_eq (Architecture.stageWokenDelivery_scheduler_eq _ _ _)
      (Architecture.stageWokenDelivery_machine_eq _ _ _))
  have hL3 := lowEquivalent_smp_of_schedulerViews (ctx := ctx) (observer := observer)
    (recordPendingFault_preserves_projection ctx observer
      (Architecture.stageWokenDelivery st' w? summary.capInfo) tid
      { fault := f, context := fctx } hTH.2 hI2)
    (.of_eq (recordPendingFault_scheduler_eq _ _ _) (recordPendingFault_machine _ _ _))
  refine ⟨lowEquivalent_smp_trans hL3 (lowEquivalent_smp_trans hL2 (lowEquivalent_smp_trans hL1 hL0)),
    fun x sc hx hcode => ?_⟩
  have e3 : (recordPendingFault (Architecture.stageWokenDelivery st' w? summary.capInfo) tid
      { fault := f, context := fctx }).getSchedContext? x =
      (Architecture.stageWokenDelivery st' w? summary.capInfo).getSchedContext? x := by
    unfold recordPendingFault; exact SystemState.updateTcb_getSchedContext? _ _ _ hI2 x
  rw [e3, stageWokenDelivery_getSchedContext? st' w? summary.capInfo hI1 x, hS1 x] at hx
  exact hR0 x sc hx hcode

/-- **What core `c`'s tick with the timeout fault reads, hidden**: what the
plain tick reads (`tickHidden`), and, for the fault arm, the entry invariants,
the labels the fault Call's projection reads, and the timed-out context hidden
with the thread it binds.  The thread itself is core `c`'s current one, hidden
by `tickHidden.current`; its handler endpoint carries its label by the gate the
fault arm reads (`timeoutHandlerAdmitted`), as ordinary fault delivery's does. -/
structure timeoutTickHidden (ctx : LabelingContext) (observer : IfObserver) (st : SystemState)
    (c : CoreId) : Prop extends tickHidden ctx observer st c where
  entry : EntryPremises st
  valid : LabelingContextValid ctx
  waiters : endpointWaitersLabelsEqual ctx st
  notifications : notificationLabelsAgree ctx st
  queues : endpointQueueLabelsAgree ctx st
  asids : asidBindingsLabelled ctx st
  bookkeeping : st.bookkeepingAgrees
  context : ∀ tid scId, timeoutFaultDueOnCore ctx st c = some (tid, scId) →
    contextHidden ctx observer st scId

/-- **The tick the kernel runs is invisible on every core** (WS-SX SX69.1):
`timerTickTimeoutOnCore`, the timer entry's tick.  Without a due timeout fault,
or when the handler refuses the fault Call, it is the plain tick
(`timerTickOnCore_lowEquivalent`).  The fault arm delivers the fault
(`timeoutTickDelivered?_lowEquivalent`), drains core `c`'s release queue, which
the charge kept hidden, and takes core `c`'s successor from a queue the delivery
kept hidden, with the faulted thread descheduled. -/
theorem timerTickTimeoutOnCore_lowEquivalent (st : SystemState) (c : CoreId)
    (h : timeoutTickHidden ctx observer st c) :
    lowEquivalent_smp ctx observer (timerTickTimeoutOnCore ctx st c) st := by
  rcases timerTickTimeoutOnCore_cases ctx st c with e | ⟨tid, scId, st2, hD, hT, e⟩ <;> rw [e]
  · exact timerTickOnCore_lowEquivalent st c h.totickHidden
  obtain ⟨hCur, hNI, tcb, -, hTcb, hBd, -, -, -, hAdm⟩ := timeoutFaultDueOnCore_some hD
  obtain ⟨hL2, hRH2⟩ := timeoutTickDelivered?_lowEquivalent hT h.valid (h.current tid hCur) hAdm
    (h.context tid scId hD) h.release h.waiters h.notifications h.queues h.asids h.entry.rings
    h.bookkeeping h.objects
  have S := timeoutTickDelivered?_runQueueEntryStage hT h.entry hCur hNI hTcb hBd
  obtain ⟨hI2, hR2⟩ := S.1.links h.objects h.runRefined
  have hRef2 := S.1.release h.objects h.runRefined h.releaseRefined
  have hQ2 := queueHiddenOn_of_lowEquivalent (hL2 c) h.queue
  have hC2 := currentHiddenOn_of_lowEquivalent hL2 (fun t ht => (h.current t ht).1)
  have hD3 := processReplenishmentsDueOnCore_drainHidden st2 c c st2.machine.timer hI2 hRef2 hRH2 hQ2
  obtain ⟨hI3, hR3⟩ := (processReplenishmentsDueOnCore_runQueueStage st2 c st2.machine.timer).1 hI2 hR2
  have hSP : schedulingPointHidden ctx observer (timerTickOnCorePrepared st2 c) c :=
    ⟨hI3, hR3, hD3.2.2.2.2, fun t ht => hC2 t (by
      unfold timerTickOnCorePrepared at ht
      rwa [processReplenishmentsDueOnCore_currentOnCore_eq] at ht), h.idle, h.coherent⟩
  have hL3 : lowEquivalent_smp ctx observer (timerTickOnCorePrepared st2 c) st :=
    lowEquivalent_smp_trans hD3.1 hL2
  unfold CoreDispatch.scheduleLocalSuccessorFrom
  split
  · split
    · rename_i st4 hH
      exact lowEquivalent_smp_trans (handleRescheduleSgiOnCore_lowEquivalent _ _ c hSP hH) hL3
    · exact hL3
  · exact hL3

end TimeoutTick

end SeLe4n.Kernel
