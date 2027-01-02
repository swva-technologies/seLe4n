-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.QueueLabels.Dispatch
import SeLe4n.Kernel.KernelRecords.SyscallEntry
import SeLe4n.Kernel.FaultEntry
import SeLe4n.Kernel.PerCoreRescheduleEntry
import SeLe4n.Kernel.IPC.Invariant.FaultPreservation
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.TimeoutTick

/-! # Every committing entry keeps the endpoint waiters

WS-SX SX11.2 (D38).  The seven committed entry states carry
`endpointWaitersLabelsEqual`: every thread blocked sending, calling or receiving
on an endpoint has that endpoint's label after the entry if it did before.  The
timer, reschedule, FP/SIMD and interrupt entries block no thread on an endpoint;
the syscall and the two fault entries block one only past the two-way gate the
entry checks on it (the send, the call, the receive, the reply-receive and the
fault delivery).  Each entry reads the store's invariant at the state it runs
from; the syscall entry reads it after the dispatch off the records' own stage
(`syscallDispatchFromAbi_recordsStage`), as the lenders' entry does.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

namespace RecordsFrame

/-- The outgoing thread's re-enqueue at a domain boundary: the context save,
then the admitted enqueue of core `c`'s current thread, `.ready` as every
current thread is. -/
theorem requeueOutgoingOnCore (st : SystemState) (c : CoreId) (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique) :
    RecordsFrame st (_root_.SeLe4n.Kernel.requeueOutgoingOnCore st c) := by
  have F := saveOutgoingContextOnCore st c hInv
  have S := saveOutgoingContextOnCore_runQueueStage st c
  have hR1 := (S.1.links hInv hR).2
  have hD1 := S.2.1 none hInv hR hR1 hD
  unfold _root_.SeLe4n.Kernel.requeueOutgoingOnCore; dsimp only
  split
  · exact F
  · rename_i tid hCur
    split
    · split
      · exact F.trans (runEnqueueAdmitted _ _ _ _ (hR1 c) (fun x hx => .inr
          (currentReadyOn_of_dequeued hD1 c tid x
            (by rw [saveOutgoingContextOnCore_scheduler]; exact hCur) hx)) F.invExt)
      · exact F
    · exact F

/-- The domain switch: the re-enqueue, then scheduler writes alone. -/
theorem switchDomainOnCore {st st' : SystemState} {c : CoreId} (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (h : _root_.SeLe4n.Kernel.switchDomainOnCore st c = .ok st') : RecordsFrame st st' := by
  rw [switchDomainOnCore_eq_state] at h
  cases h
  cases hcase : st.scheduler.domainSchedule.toList with
  | nil => rw [switchDomainOnCoreState_nil st c hcase]; exact refl hInv
  | cons hd tl =>
    rw [switchDomainOnCoreState_cons st c hd tl hcase]
    have F := requeueOutgoingOnCore st c hInv hR hD
    exact F.trans (of_objects_eq F.invExt rfl rfl)

/-- The domain accounting: the switch and the reschedule, or the budget's
scheduler write. -/
theorem scheduleDomainOnCore {st st' : SystemState} {c : CoreId} (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (h : _root_.SeLe4n.Kernel.scheduleDomainOnCore st c = .ok st') : RecordsFrame st st' := by
  unfold _root_.SeLe4n.Kernel.scheduleDomainOnCore at h
  split at h
  · cases h; exact refl hInv
  · split at h
    · split at h
      · cases h
      · rename_i stD hDs
        have F := switchDomainOnCore hInv hR hD hDs
        have hRD := ((switchDomainOnCore_runQueueEntryStage hDs).1.links hInv hR).2
        exact F.trans (scheduleEffectiveOnCore F.invExt hRD h)
    · cases h
      exact of_objects_eq hInv rfl rfl

/-- The reschedule interrupt's step. -/
theorem perCoreRescheduleStep (st : SystemState) (coreId : UInt64) (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique) :
    RecordsFrame st (_root_.SeLe4n.Kernel.perCoreRescheduleStep st coreId) := by
  unfold _root_.SeLe4n.Kernel.perCoreRescheduleStep
  split
  · split
    · rename_i hS; exact handleRescheduleSgiOnCore hInv hR (currentReadyOn_of_dequeued hD _) hS
    · exact refl hInv
  · exact refl hInv

/-- The nothing-received outcome keeps the full records: a placement deschedule
where the pop handed a context back, read through the run queues' agreement. -/
theorem replyRecvNothingReceived (c : CoreId)
    (ret? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (s : SystemState)
    (hInv : s.objects.invExt) (hR : s.runQueueRefined) :
    RecordsFrame s (_root_.SeLe4n.Kernel.replyRecvNothingReceived c ret? s) := by
  unfold _root_.SeLe4n.Kernel.replyRecvNothingReceived
  cases ret? with
  | none => exact refl hInv
  | some p =>
    obtain ⟨_, holder⟩ := p
    try dsimp only
    by_cases hK : s.scheduler.currentOnCore c = some holder
    · rw [descheduleKeepingCurrentOnCore_of_current s holder c hK]
      exact refl hInv
    rw [descheduleKeepingCurrentOnCore_of_not_current s holder c hK]
    exact descheduleAtPlacement s holder hR hInv

end RecordsFrame

/-- An entry stage carries the run queues' agreement and the dequeued current
threads to the state it reaches. -/
theorem runQueueEntryStage_carry {a b : SystemState} (S : SystemState.RunQueueEntryStage a b)
    (hInv : a.objects.invExt) (hR : a.runQueueRefined) (hD : a.currentDequeuedUnique) :
    b.runQueueRefined ∧ b.currentDequeuedUnique :=
  ⟨(S.1.links hInv hR).2, S.2 hInv hR (S.1.links hInv hR).2 hD⟩

/-- The settlement, the activation and the ledger drains every committing entry
ends with. -/
theorem QueueLabelsFrame.entryTail (st : SystemState) (coreId : UInt64) (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique) :
    QueueLabelsFrame st (Architecture.clearIcacheMaintenance (Architecture.clearPhysicalWrites
      (activateThreadAt (CoreDispatch.settleResidencyAt st coreId) coreId))) :=
  .of_frame (RecordsFrame.chain (fun h => RecordsFrame.settleResidencyAt st coreId hR hD h)
    (fun h => (RecordsFrame.activateThreadAt _ coreId h).trans
      (RecordsFrame.clearLedgers _ (RecordsFrame.activateThreadAt _ coreId h).invExt)) hInv)

/-! ### The timer, reschedule, FP/SIMD and interrupt entries -/

/-- **The delivered timeout fault keeps the endpoint waiters' labels**: the
charge writes contexts alone, and the fault Call's gate, two-way between the
thread and its timeout handler's endpoint (`timeoutHandlerAdmitted`, read before
the charge, which leaves the resolution alone), gives the thread the endpoint's
label before the Call can block it. -/
theorem timeoutTickDelivered?_queueLabelsStage {ctx : LabelingContext} {st st2 : SystemState}
    {c : CoreId} {tid : SeLe4n.ThreadId} {scId : SchedContextId} {tcb : TCB}
    (h : timeoutTickDelivered? st c tid scId = some st2)
    (hAdm : timeoutHandlerAdmitted ctx st tid = true) (E : EntryPremises st)
    (hCur : st.scheduler.currentOnCore c = some tid) (hT : st.getTcb? tid = some tcb)
    (hB : tcb.schedContextBinding.scId? = some scId) :
    QueueLabelsStage ctx st st2 ∧ st2.objects.invExt := by
  obtain ⟨sc, hSc⟩ := timeoutTickDelivered?_schedContext h
  obtain ⟨f, fctx, tgt, st', summary, sgi?, hRes, hC, rfl⟩ := timeoutTickDelivered?_some h
  have hP := E.placeable c tid tcb scId sc hCur hT hB hSc
  have s1 := timeoutChargeState_runQueueStage hSc (by rw [hP.1]; rfl) hP.2
  have hA := timeoutChargeState_agreeOffSchedContexts st c scId E.objInv
  have hI0 := timeoutChargeState_objects_invExt st c scId E.objInv
  have F0 : RecordsFrame st (timeoutChargeState st c scId) := by
    unfold timeoutChargeState
    split
    · exact .refl E.objInv
    · rename_i sc' hSc'
      exact (RecordsFrame.rewriteObject_schedContext hSc' _ _ E.objInv).andThen
        fun h => RecordsFrame.releasePlace _ c scId h
  have hGate : endpointFlowGate ctx tgt.endpoint (ctx.threadLabelOf tid)
      (ctx.endpointLabelOf tgt.endpoint) = true := by
    unfold timeoutHandlerAdmitted at hAdm
    rw [← hA.resolveTimeoutHandler, hRes] at hAdm
    exact hAdm
  have G := QueueLabelsGrowFrame.endpointCallWithCapsOnCore (endpointId := tgt.endpoint)
    (caller := tid) (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply) (c := c) hI0
    (waitRingsConsistent_of_agreeOffSchedContexts E.rings hA) (s1.1.links E.objInv E.refined).2
    (fun x hx => E.dequeued.unqueued hCur ((hA _ _ (fun _ e => KernelObject.noConfusion e)).mp hx))
  rw [hC] at G
  have G2 := (G.thenFrame (.of_frame (RecordsFrame.stageWokenDelivery st'
    (((timeoutChargeState st c scId).getEndpoint? tgt.endpoint).bind (·.recvHead))
    summary.capInfo G.invExt))).andThen
    fun h => .updateTcb _ tid (f := fun tcb =>
      { tcb.setPendingFault (some { fault := f, context := fctx }) with ipcFaultSend := true }) h
      fun _ => TcbWaitsKept.of_ipc rfl
  exact ⟨(QueueLabelsFrame.of_frame F0).stage.trans
    (G2.stage (endpointFlowGate_implies_eq ctx tgt.endpoint _ _ hGate)), G2.invExt⟩

/-- **Core `c`'s tick with the timeout fault keeps the endpoint waiters'
labels**: the plain tick, or the delivery, the drain and the core's successor. -/
theorem timerTickTimeoutOnCore_queueLabelsStage (ctx : LabelingContext) (st : SystemState)
    (c : CoreId) (E : EntryPremises st) (hRef : st.releaseQueueRefined)
    (hBi : schedContextBindingBidirectional st)
    (hAff : ∀ d, replenishQueueAffinityConsistentOnCore st d) :
    QueueLabelsStage ctx st (timerTickTimeoutOnCore ctx st c) ∧
      (timerTickTimeoutOnCore ctx st c).objects.invExt := by
  rcases timerTickTimeoutOnCore_cases ctx st c with hE | ⟨tid, scId, st2, hD, hT, hE⟩ <;> rw [hE]
  · have F := QueueLabelsFrame.timerTickOnCore st c E.objInv E.refined E.dequeued
      (timerTickOnCorePrepared_currentContextPlaceableOnCore st c E.objInv hRef E.dequeued hBi hAff)
    exact ⟨F.stage, F.invExt⟩
  · obtain ⟨hCur, hNI, tcb, -, hTcb, hB, -, -, -, hAdm⟩ := timeoutFaultDueOnCore_some hD
    obtain ⟨S, hI⟩ := timeoutTickDelivered?_queueLabelsStage hT hAdm E hCur hTcb hB
    have hR2 := ((timeoutTickDelivered?_runQueueEntryStage hT E hCur hNI hTcb hB).1.links
      E.objInv E.refined).2
    have F1 := RecordsFrame.processReplenishmentsDueOnCore st2 c st2.machine.timer hI hR2
    have hR3 := ((processReplenishmentsDueOnCore_runQueueStage st2 c st2.machine.timer).1.links
      hI hR2).2
    have F2 := RecordsFrame.scheduleLocalSuccessorFrom (some tid) _ c hR3 F1.invExt
    exact ⟨S.trans (QueueLabelsFrame.of_frame (F1.trans F2)).stage, F2.invExt⟩

/-- The per-core timer step with the timeout fault: the clock, the tick, the
domain accounting. -/
theorem perCoreTimerTickTimeoutStep_queueLabelsStage (ctx : LabelingContext) (st : SystemState)
    (coreId : UInt64) (E : EntryPremises st) (hRef : st.releaseQueueRefined)
    (hBi : schedContextBindingBidirectional st)
    (hAff : ∀ d, replenishQueueAffinityConsistentOnCore st d) :
    QueueLabelsStage ctx st (perCoreTimerTickTimeoutStep ctx st coreId).1 ∧
      (perCoreTimerTickTimeoutStep ctx st coreId).1.objects.invExt := by
  by_cases hc : coreId.toNat < Concurrency.numCores
  · rw [perCoreTimerTickTimeoutStep_state ctx st coreId hc]
    have hClk : QueueLabelsFrame st (tickClockedState st ⟨coreId.toNat, hc⟩) :=
      .of_objects_eq E.objInv (tickClockedState_objects _ _)
    have hCRef : (tickClockedState st ⟨coreId.toNat, hc⟩).releaseQueueRefined := by
      unfold tickClockedState; split <;> exact hRef
    have hCBi : schedContextBindingBidirectional (tickClockedState st ⟨coreId.toNat, hc⟩) := by
      unfold tickClockedState; split <;> exact hBi
    have hCAff : ∀ d, replenishQueueAffinityConsistentOnCore
        (tickClockedState st ⟨coreId.toNat, hc⟩) d := by
      unfold tickClockedState; split <;> exact hAff
    have EC := E.clocked ⟨coreId.toNat, hc⟩
    obtain ⟨S, hI⟩ := timerTickTimeoutOnCore_queueLabelsStage ctx _ ⟨coreId.toNat, hc⟩ EC hCRef
      hCBi hCAff
    obtain ⟨hTR, hTD⟩ := runQueueEntryStage_carry
      (timerTickTimeoutOnCore_runQueueEntryStage ctx _ ⟨coreId.toNat, hc⟩ EC hCRef hCBi hCAff)
      EC.objInv EC.refined EC.dequeued
    have F := RecordsFrame.scheduleDomainOnCore hI hTR hTD
      (scheduleDomainOnCore_eq_state _ ⟨coreId.toNat, hc⟩)
    exact ⟨(hClk.stage.trans S).trans (QueueLabelsFrame.of_frame F).stage, F.invExt⟩
  · rw [perCoreTimerTickTimeoutStep_invalid_core ctx st coreId hc]
    exact ⟨.refl _, E.objInv⟩

/-- **The timer entry's committed state keeps the endpoint waiters' labels.**
The tick's placement premises are read at the state the step runs from, as
the run queues' own entry reads them
(`perCoreTimerTickEntryState_runQueueEntryStage`); the timeout fault's gate is
checked under the entry's labelling. -/
theorem perCoreTimerTickEntryState_queueLabelsStage (lctx : LabelingContext) (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState) (E : EntryPremises st)
    (hRef : (Concurrency.saveCapturedTrapFrameAt st coreId frame).releaseQueueRefined)
    (hBi : schedContextBindingBidirectional (Concurrency.saveCapturedTrapFrameAt st coreId frame))
    (hAff : ∀ d, replenishQueueAffinityConsistentOnCore
      (Concurrency.saveCapturedTrapFrameAt st coreId frame) d) :
    QueueLabelsStage lctx st (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        ((timerTickTimeoutBracket lctx coreId).run
          (Concurrency.saveCapturedTrapFrameAt st coreId frame)).2 coreId) coreId))) := by
  have E0 := E.of_ipcFrame (saveCapturedTrapFrameAt_runQueueStage st coreId frame)
    (saveCapturedTrapFrameAt_ipcFrame st coreId frame)
  have F0 := RecordsFrame.saveCapturedTrapFrameAt st coreId frame E.objInv
  obtain ⟨S1, hI1⟩ := perCoreTimerTickTimeoutStep_queueLabelsStage lctx _ coreId E0 hRef hBi hAff
  obtain ⟨hR1, hD1⟩ := runQueueEntryStage_carry
    (perCoreTimerTickTimeoutStep_runQueueEntryStage lctx _ coreId E0 hRef hBi hAff)
    E0.objInv E0.refined E0.dequeued
  exact ((QueueLabelsFrame.of_frame F0).stage.trans S1).trans
    (QueueLabelsFrame.entryTail _ coreId hI1 hR1 hD1).stage

/-- **The reschedule entry's committed state keeps the endpoint waiters'
labels**: every step is a records' frame. -/
theorem perCoreRescheduleEntryState_queueLabelsStage (ctx : LabelingContext) (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState) (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique) :
    QueueLabelsStage ctx st (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        ((rescheduleBracket coreId).run
          (Concurrency.saveCapturedTrapFrameAt st coreId frame)).2 coreId) coreId))) := by
  have F0 := RecordsFrame.saveCapturedTrapFrameAt st coreId frame hInv
  obtain ⟨hR0, hD0⟩ := runQueueEntryStage_carry
    (saveCapturedTrapFrameAt_runQueueStage st coreId frame).entry hInv hR hD
  have F1 := RecordsFrame.perCoreRescheduleStep _ coreId F0.invExt hR0 hD0
  obtain ⟨hR1, hD1⟩ := runQueueEntryStage_carry
    (perCoreRescheduleStep_runQueueEntryStage _ coreId) F0.invExt hR0 hD0
  exact ((QueueLabelsFrame.of_frame (F0.trans F1)).trans
    (QueueLabelsFrame.entryTail _ coreId F1.invExt hR1 hD1)).stage

/-- **The FP/SIMD entry's committed state keeps the endpoint waiters' labels.** -/
theorem fpAccessEntryState_queueLabelsStage (ctx : LabelingContext) (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState) (hInv : st.objects.invExt) (hR : st.runQueueRefined)
    (hD : st.currentDequeuedUnique) :
    QueueLabelsStage ctx st (activateThreadAt (CoreDispatch.settleResidencyAt (fpAccessEntryStep
      (Concurrency.saveCapturedTrapFrameAt st coreId frame) coreId).2 coreId) coreId) := by
  have F1 := RecordsFrame.saveCapturedTrapFrameAt st coreId frame hInv
  obtain ⟨hR0, hD0⟩ := runQueueEntryStage_carry
    (saveCapturedTrapFrameAt_runQueueStage st coreId frame).entry hInv hR hD
  have SS : SystemState.RunQueueEntryStage (Concurrency.saveCapturedTrapFrameAt st coreId frame)
      (fpAccessEntryStep (Concurrency.saveCapturedTrapFrameAt st coreId frame) coreId).2 := by
    unfold fpAccessEntryStep
    split
    · exact (SystemState.RunQueueStage.refl _).entry
    · exact (fpAccessOnCore_runQueueStage _ _).entry.trans
        (dispatchVacatedCore_runQueueEntryStage _ _)
  have hStep : RecordsFrame (Concurrency.saveCapturedTrapFrameAt st coreId frame)
      (fpAccessEntryStep (Concurrency.saveCapturedTrapFrameAt st coreId frame) coreId).2 := by
    unfold fpAccessEntryStep
    split
    · exact RecordsFrame.refl F1.invExt
    · refine (RecordsFrame.fpAccessOnCore _ _ F1.invExt).trans
        (RecordsFrame.dispatchVacatedCore _ _ ?_
          (RecordsFrame.fpAccessOnCore _ _ F1.invExt).invExt)
      exact ((fpAccessOnCore_runQueueStage _ _).1.links F1.invExt hR0).2
  obtain ⟨hR2, hD2⟩ := runQueueEntryStage_carry SS F1.invExt hR0 hD0
  have F3 := (F1.trans hStep).trans (RecordsFrame.settleResidencyAt _ coreId hR2 hD2 hStep.invExt)
  exact (QueueLabelsFrame.of_frame (F3.trans (RecordsFrame.activateThreadAt _ coreId F3.invExt))).stage

/-- The interrupt step: seL4's `sendSignal`, which blocks no thread on an
endpoint, then the mask. -/
theorem QueueLabelsFrame.interruptEntryStep (st : SystemState)
    (coreId intId : UInt64) (E : EntryPremises st) :
    QueueLabelsFrame st (_root_.SeLe4n.Kernel.interruptEntryStep st coreId intId) :=
  interruptEntryStep_of (P := QueueLabelsFrame st) st coreId intId (.refl E.objInv) fun c _ _ =>
    handleInterruptOnCore_of (P := QueueLabelsFrame st) st c _
      (fun _ h => h.andThen fun hI => .of_objects_eq hI rfl) (.refl E.objInv)
      (fun _ _ _ => QueueLabelsFrame.sendSignalOnCore E)

/-- **The interrupt entry's committed state keeps the endpoint waiters'
labels.** -/
theorem interruptEntryState_queueLabelsStage (lctx : LabelingContext) (coreId intId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState) (E : EntryPremises st) :
    QueueLabelsStage lctx st (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (interruptEntryStep (Concurrency.saveCapturedTrapFrameAt st coreId frame) coreId intId)
        coreId) coreId))) := by
  have S0 := saveCapturedTrapFrameAt_runQueueStage st coreId frame
  have E0 := E.of_ipcFrame S0 (saveCapturedTrapFrameAt_ipcFrame st coreId frame)
  have F0 := RecordsFrame.saveCapturedTrapFrameAt st coreId frame E.objInv
  have F1 := QueueLabelsFrame.interruptEntryStep _ coreId intId E0
  obtain ⟨hR1, hD1⟩ := runQueueEntryStage_carry (interruptEntryStep_runQueueStage _ coreId intId E0).entry
    E0.objInv E0.refined E0.dequeued
  exact (((QueueLabelsFrame.of_frame F0).trans F1).trans
    (QueueLabelsFrame.entryTail _ coreId F1.invExt hR1 hD1)).stage

/-! ### The fault entries

Each step is read as its stage with the store's invariant at the state it
reaches, which the next step's frame reads. -/

/-- **The register spill, then the flow-checked delivery**: the delivery's gate,
two-way, gives the faulting thread its handler endpoint's label before the call
can block it. -/
theorem faultDeliveredState_queueLabelsStage (ctx : LabelingContext) (st : SystemState) (f : Fault)
    (ectx : Architecture.ExceptionContext) (w : FaultRegisterWindow) (c : CoreId)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) (hR : st.runQueueRefined)
    (hRings : waitRingsConsistent st)
    (hU : ∀ x, st.objects[tid.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode) :
    QueueLabelsStage ctx st (faultDeliveredState ctx st f ectx w c tid) ∧
      (faultDeliveredState ctx st f ectx w c tid).objects.invExt := by
  have F := QueueLabelsFrame.writeFaultRegistersToTcb st tid w hInv
  have hRw := ((writeFaultRegistersToTcb_runQueueStage st tid w).1.links hInv hR).2
  have hU' : ∀ x, (writeFaultRegistersToTcb st tid w).objects[tid.toObjId]? = some (.tcb x) →
      Concurrency.numCores ≤ x.runCoreCode := by
    intro x hx
    unfold writeFaultRegistersToTcb at hx
    cases hG : st.getTcb? tid with
    | none => rw [SystemState.updateTcb_eq_self_of_none hG] at hx; exact hU x hx
    | some y =>
      have hT := (SystemState.getTcb?_eq_some_iff st tid y).mp hG
      rw [updateTcb_objects_self_of_tcb _ hInv hT] at hx; cases hx; exact hU y hT
  have hRingsW : waitRingsConsistent (writeFaultRegistersToTcb st tid w) :=
    waitRingsConsistent_updateTcb_keeping hInv hRings
      (fun _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
  exact ⟨F.stage.trans (QueueLabelsStage.faultDeliverOnCoreChecked F.invExt hRingsW hRw hU'),
    faultDeliverOnCoreChecked_preserves_objects_invExt ctx _ tid f _ c F.invExt⟩

/-- The fault delivery both fault entries share: a vacated core's dispatch, or
the delivery and the core's own scheduling point. -/
theorem faultEntryDeliver_queueLabelsStage (ctx : LabelingContext) (st : SystemState) (f : Fault)
    (ectx : Architecture.ExceptionContext) (w : FaultRegisterWindow) (c : CoreId)
    (E : EntryPremises st) :
    QueueLabelsStage ctx st (faultEntryDeliver ctx st f ectx w c).2 ∧
      (faultEntryDeliver ctx st f ectx w c).2.objects.invExt := by
  unfold faultEntryDeliver
  split
  · have F := RecordsFrame.dispatchVacatedCore st c E.refined E.objInv
    exact ⟨(QueueLabelsFrame.of_frame F).stage, F.invExt⟩
  · rename_i tid hCur
    dsimp only
    split
    · exact ⟨.refl _, E.objInv⟩
    · rename_i hIdle
      have hU : ∀ x, st.objects[tid.toObjId]? = some (.tcb x) →
          Concurrency.numCores ≤ x.runCoreCode := fun _ hx => E.dequeued.unqueued hCur hx
      obtain ⟨S, hI⟩ := faultDeliveredState_queueLabelsStage ctx st f ectx w c tid E.objInv
        E.refined E.rings hU
      have hRd := ((faultDeliveredState_runQueueEntryStage ctx st f ectx w c _ E.objInv E.refined
        (E.dequeued.runnable hCur).activeAt E.endpointHeads E.rings hU hCur
        (by simpa using hIdle)).1.links E.objInv E.refined).2
      have F := RecordsFrame.scheduleLocalSuccessorFrom (some tid) _ c hRd hI
      exact ⟨S.trans (QueueLabelsFrame.of_frame F).stage, F.invExt⟩

theorem faultEntryStep_queueLabelsStage (ctx : LabelingContext) (st : SystemState)
    (ectx : Architecture.ExceptionContext) (w : FaultRegisterWindow) (coreId : UInt64)
    (E : EntryPremises st) :
    QueueLabelsStage ctx st (faultEntryStep ctx st ectx w coreId).2 ∧
      (faultEntryStep ctx st ectx w coreId).2.objects.invExt := by
  unfold faultEntryStep
  split
  · split
    · split
      · exact ⟨.refl _, E.objInv⟩
      · exact faultEntryDeliver_queueLabelsStage ctx st _ ectx w _ E
    · exact ⟨.refl _, E.objInv⟩
  · exact ⟨.refl _, E.objInv⟩

theorem unknownSyscallEntryStep_queueLabelsStage (ctx : LabelingContext) (st : SystemState)
    (ectx : Architecture.ExceptionContext) (w : FaultRegisterWindow) (coreId : UInt64)
    (E : EntryPremises st) :
    QueueLabelsStage ctx st (unknownSyscallEntryStep ctx st ectx w coreId).2 ∧
      (unknownSyscallEntryStep ctx st ectx w coreId).2.objects.invExt := by
  unfold unknownSyscallEntryStep
  split
  · split
    · exact faultEntryDeliver_queueLabelsStage ctx st _ _ w _ E
    · exact ⟨.refl _, E.objInv⟩
  · exact ⟨.refl _, E.objInv⟩

/-- **The fault entry's committed state keeps the endpoint waiters' labels.** -/
theorem faultEntryState_queueLabelsStage (ctx : LabelingContext) (coreId : UInt64)
    (frame : Architecture.InFlightContext) (ectx : Architecture.ExceptionContext)
    (w : FaultRegisterWindow) (st : SystemState) (E : EntryPremises st) :
    QueueLabelsStage ctx st (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (faultEntryStep ctx (Concurrency.saveCapturedTrapFrameAt st coreId (some frame)) ectx w
          coreId).2 coreId) coreId))) := by
  have S0 := saveCapturedTrapFrameAt_runQueueStage st coreId (some frame)
  have E0 := E.of_ipcFrame S0 (saveCapturedTrapFrameAt_ipcFrame st coreId _)
  have F1 := RecordsFrame.saveCapturedTrapFrameAt st coreId (some frame) E.objInv
  obtain ⟨S, hI⟩ := faultEntryStep_queueLabelsStage ctx _ ectx w coreId E0
  obtain ⟨hR2, hD2⟩ := runQueueEntryStage_carry
    (faultEntryStep_runQueueEntryStage ctx _ ectx w coreId E0) E0.objInv E0.refined E0.dequeued
  exact ((QueueLabelsFrame.of_frame F1).stage.trans S).trans
    (QueueLabelsFrame.entryTail _ coreId hI hR2 hD2).stage

/-- **The unknown-syscall entry's committed state keeps the endpoint waiters'
labels.** -/
theorem unknownSyscallEntryState_queueLabelsStage (ctx : LabelingContext) (coreId : UInt64)
    (frame : Architecture.InFlightContext) (ectx : Architecture.ExceptionContext)
    (w : FaultRegisterWindow) (st : SystemState) (E : EntryPremises st) :
    QueueLabelsStage ctx st (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (unknownSyscallEntryStep ctx
        (Concurrency.saveCapturedSyscallFrameAt st coreId (some frame)) ectx w coreId).2
        coreId) coreId))) := by
  have S0 := saveCapturedSyscallFrameAt_runQueueStage st coreId (some frame)
  have hF : IpcFrame st (Concurrency.saveCapturedSyscallFrameAt st coreId (some frame)) := by
    unfold Concurrency.saveCapturedSyscallFrameAt
    split
    · exact saveCapturedSyscallFrame_ipcFrame st _ _
    · exact IpcFrame.refl _
  have E0 := E.of_ipcFrame S0 hF
  have F1 := RecordsFrame.saveCapturedSyscallFrameAt st coreId (some frame) E.objInv
  obtain ⟨S, hI⟩ := unknownSyscallEntryStep_queueLabelsStage ctx _ ectx w coreId E0
  obtain ⟨hR2, hD2⟩ := runQueueEntryStage_carry
    (unknownSyscallEntryStep_runQueueEntryStage ctx _ ectx w coreId E0) E0.objInv E0.refined
    E0.dequeued
  exact ((QueueLabelsFrame.of_frame F1).stage.trans S).trans
    (QueueLabelsFrame.entryTail _ coreId hI hR2 hD2).stage

/-! ### The syscall entry -/

/-- **A refused receive's busy-reply cancel whose refusal raises a capability
fault** (`cancelReceiveBusyReply_cases_of_fault`): nothing, a reply holder's
cancel, or a reply-receive's after-reply stop where the fault fires
(`ReplyRecvAfterReplyEntry.fault_stop`): the state handed in, the state the
signal arm's reply left, or the nothing-received state after the reply step,
each a chain of frames (WS-SX SX36.1), save the signal arm's reply, whose timeout
tail may block the answered thread at its timeout handler's endpoint's label
(WS-SX SX69.2). -/
theorem QueueLabelsStage.cancelReceiveBusyReply_of_fault (ctx : LabelingContext) (e : CoreId)
    (st : SystemState) (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique) {ke : KernelError} {t : SeLe4n.ThreadId}
    {f : Fault} (hCur : st.scheduler.currentOnCore e = some t)
    (hE : syscallEntryChecked ctx SeLe4n.arm64DefaultLayout e 32 st = .error ke)
    (hF : Platform.FFI.syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout st
      (_root_.SeLe4n.Kernel.cancelReceiveBusyReply ctx e st) t ke = some f) :
    QueueLabelsStage ctx st (_root_.SeLe4n.Kernel.cancelReceiveBusyReply ctx e st) ∧
      (_root_.SeLe4n.Kernel.cancelReceiveBusyReply ctx e st).objects.invExt ∧
      (endpointWaitersLabelsEqual ctx st →
        endpointWaitersLabelsEqual ctx (_root_.SeLe4n.Kernel.cancelReceiveBusyReply ctx e st)) := by
  have ofF : ∀ {x}, QueueLabelsFrame st x → QueueLabelsStage ctx st x ∧ x.objects.invExt ∧
      (endpointWaitersLabelsEqual ctx st → endpointWaitersLabelsEqual ctx x) :=
    fun F => ⟨F.stage, F.invExt, F.waiters⟩
  rcases cancelReceiveBusyReply_cases_of_fault hInv hCur hE hF with hE' | ⟨_, holder, -, -, hE'⟩ | hB
  · rw [hE']; exact ofF (QueueLabelsFrame.refl hInv)
  · rw [hE']; exact ofF (QueueLabelsFrame.cancelReplyHolder st holder hInv hRings)
  rcases hB.fault_stop hInv hCur hE hF with ⟨s0, hTS, hS | ⟨prev, mi, regs, msg, grant, st1, hRep,
      hS⟩ | ⟨rid, prev, label, msg, grant, st1, popped, st1p, sgi, ret?, xs, hRep, hPop, hX, hS⟩⟩ <;>
    refine hTS (fun x => QueueLabelsStage ctx st x ∧ x.objects.invExt ∧
      (endpointWaitersLabelsEqual ctx st → endpointWaitersLabelsEqual ctx x)) (fun _ _ x hx =>
        have F : QueueLabelsFrame _ _ := .of_frame
          (RecordsFrame.of_agreeOffTaint (applySyscallTaint_objectsAgreeOffTaint _ _ _)
            (by rw [applySyscallTaint_frame]) (applySyscallTaint_invExt hx.2.1)
            (by rw [applySyscallTaint_machine]))
        ⟨hx.1.trans F.stage, F.invExt, fun h => F.waiters (hx.2.2 h)⟩) ?_ <;> rw [hS]
  · exact ofF (QueueLabelsFrame.refl hInv)
  · exact QueueLabelsStage.replyTransferOnCoreChecked hInv hR hD hRings hRep
  have F1 : QueueLabelsFrame st st1 := (QueueLabelsFrame.endpointReplyOnCore (replier := t)
    (target := prev) (msg := replyRecvLegMessage (replyRecvCallerFaultAnswer? st prev label msg) msg)
    (c := e) hInv hR).of_fst_eq hRep
  have hR1 : st1.runQueueRefined := by
    have h1 := ((endpointReplyOnCore_runQueueStage t prev
      (replyRecvLegMessage (replyRecvCallerFaultAnswer? st prev label msg) msg) e st
      (blockedCurrentNowhere_of_currentDequeuedUnique hD)).1 hInv hR).2
    rwa [hRep] at h1
  have F2 := F1.trans (QueueLabelsFrame.of_frame (RecordsFrame.replyRecvPopDonation F1.invExt hPop))
  have hR2 := ((replyRecvPopDonation_runQueueStage hPop).1 F1.invExt hR1).2
  rw [replyRecvReplyTransfer_eq_receiveTransferCaps] at hX
  have F3 := F2.trans (QueueLabelsFrame.of_frame (RecordsFrame.receiveTransferCaps F2.invExt hX))
  have hR3 := ((receiveTransferCaps_runQueueStage hX).1 F2.invExt hR2).2
  have F4 : QueueLabelsFrame st (replyRecvAnswerCaller (replyRecvCallerFaultAnswer? st prev label msg)
      st1p prev xs.capInfo) := by
    refine F3.trans ?_
    cases replyRecvCallerFaultAnswer? st prev label msg with
    | none => exact .of_frame (RecordsFrame.stageDeliveredMessage st1p prev xs.capInfo F3.invExt)
    | some o => exact QueueLabelsFrame.faultReplyApplyOnCore st1p prev o F3.invExt hR3
  have hR4 := ((replyRecvAnswerCaller_runQueueLinkStage
    (replyRecvCallerFaultAnswer? st prev label msg) st1p prev xs.capInfo) F3.invExt hR3).2
  exact ofF (F4.trans (.of_frame (RecordsFrame.replyRecvNothingReceived e ret? _ F4.invExt hR4)))

/-- **A refused reply-receive's legs are frames** (WS-SX SX34): every leg whose
state it reports is a frame -- a refused receive leg reports the state the
receive was handed.  The run queues' agreement is carried leg by leg: the reply
reads the dequeued current threads, every later leg only the agreement. -/
theorem QueueLabelsFrame.replyRecvTransferStoppedState {epId : SeLe4n.ObjId}
    {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat}
    {msg : IpcMessage} {grant : Bool} {core : CoreId} {st : SystemState}
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique) :
    QueueLabelsFrame st
      (_root_.SeLe4n.Kernel.replyRecvTransferStoppedState epId tid rid prevCaller label msg grant core st) := by
  rcases replyRecvTransferStoppedState_cases epId tid rid prevCaller label msg grant core st with
    hE | ⟨hA, e, hB⟩
  · rw [hE]; exact QueueLabelsFrame.refl hInv
  generalize _root_.SeLe4n.Kernel.replyRecvTransferStoppedState epId tid rid prevCaller label msg grant core st = s
    at hB ⊢
  revert hB
  generalize replyRecvCallerFaultAnswer? st prevCaller label msg = answer
  generalize replyRecvLegMessage answer msg = m
  generalize (if answer.isSome = true then none else replyCapRequest st tid grant) = req
  generalize receiverCapTarget? st prevCaller = target
  intro hB
  rcases endpointReplyRecvAnsweringBodyR_stopped hInv hA hB with
    ⟨-, hS⟩ | ⟨sgi, ret?, popped, -, hPop1, -, hTail⟩
  · rw [hS]; exact QueueLabelsFrame.refl hInv
  have F1 := QueueLabelsFrame.endpointReplyOnCore (replier := tid) (target := prevCaller)
    (msg := m) (c := core) hInv hR
  have hR1 := ((endpointReplyOnCore_runQueueStage tid prevCaller m core st
    (blockedCurrentNowhere_of_currentDequeuedUnique hD)).1 hInv hR).2
  have F2 := F1.trans (QueueLabelsFrame.of_frame (RecordsFrame.replyRecvPopDonation F1.invExt hPop1))
  have hR2 := ((replyRecvPopDonation_runQueueStage hPop1).1 F1.invExt hR1).2
  have hX := receiveTransferCaps_eq_done req none target popped
  generalize receiveTransferCapsDone req none target popped = Dn at hX hTail
  obtain ⟨xs, st1p⟩ := Dn
  dsimp only at hTail
  have F3 := F2.trans (QueueLabelsFrame.of_frame (RecordsFrame.receiveTransferCaps F2.invExt hX))
  have hR3 := ((receiveTransferCaps_runQueueStage hX).1 F2.invExt hR2).2
  have F4 : QueueLabelsFrame st (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) := by
    refine F3.trans ?_
    cases answer with
    | none => exact .of_frame (RecordsFrame.stageDeliveredMessage st1p prevCaller xs.capInfo F3.invExt)
    | some o => exact QueueLabelsFrame.faultReplyApplyOnCore st1p prevCaller o F3.invExt hR3
  have hR4 := ((replyRecvAnswerCaller_runQueueLinkStage answer st1p prevCaller xs.capInfo)
    F3.invExt hR3).2
  generalize replyRecvAnswerCaller answer st1p prevCaller xs.capInfo = st1a at F4 hR4 hTail
  rw [hTail]
  have F5 := F4.trans (QueueLabelsFrame.of_frame (receiveReturnSchedContext_induct
    (fun a b => RecordsFrame a b) true st1a tid (RecordsFrame.refl F4.invExt)
    (fun vS _ _ _ => RecordsFrame.schedContextReturnPerform vS tid F4.invExt)))
  have hR5 := ((receiveReturnSchedContext_runQueueStage true st1a tid).1 F4.invExt hR4).2
  exact F5.trans (.of_frame (RecordsFrame.replyRecvNothingReceived core ret? _ F5.invExt hR5))

/-- **A refused reply-receive admitted by its gate carries the waiters' labels**:
the receive leg's gate, two-way, gives the server the endpoint's label. -/
theorem QueueLabelsStage.replyRecvTransferStoppedState {ctx : LabelingContext}
    {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId}
    {prevCaller : SeLe4n.ThreadId} {label : Nat} {msg : IpcMessage} {grant : Bool} {core : CoreId}
    {st : SystemState} (hInv : st.objects.invExt) (hR : st.runQueueRefined)
    (hD : st.currentDequeuedUnique)
    (hGate : endpointFlowGate ctx epId (ctx.endpointLabelOf epId) (ctx.threadLabelOf tid) = true) :
    QueueLabelsStage ctx st
      (replyRecvTransferStoppedState epId tid rid prevCaller label msg grant core st) :=
  ((QueueLabelsFrame.replyRecvTransferStoppedState hInv hR hD).growAt tid epId).stage
    (endpointFlowGate_implies_eq ctx epId _ _ hGate).symm

/-- **A reply-receive whose receive is read after its reply carries the
waiters' labels where it stops** (WS-SX SX36.1): every leg whose state it
reports is a frame -- a refused receive leg reports the state the receive was
handed. -/
theorem QueueLabelsStage.replyRecvTransferThenStoppedState {ctx : LabelingContext}
    {gate : SyscallGate} {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId}
    {prevCaller : SeLe4n.ThreadId} {label : Nat} {msg : IpcMessage} {grant : Bool} {c : CoreId}
    {st : SystemState} (hInv : st.objects.invExt) (hR : st.runQueueRefined)
    (hD : st.currentDequeuedUnique) :
    QueueLabelsStage ctx st (_root_.SeLe4n.Kernel.RefusalCarrying.stoppedState
      (replyRecvTransferThenR (replyRecvReceiveEndpoint ctx gate tid) tid rid prevCaller label msg
        grant c) st) ∧
      (_root_.SeLe4n.Kernel.RefusalCarrying.stoppedState
        (replyRecvTransferThenR (replyRecvReceiveEndpoint ctx gate tid) tid rid prevCaller label msg
          grant c) st).objects.invExt := by
  rcases replyRecvTransferThenR_stoppedState_cases (replyRecvReceiveEndpoint ctx gate tid) tid rid
      prevCaller label msg grant c st with hE | ⟨hA, e, hB⟩
  · rw [hE]; exact ⟨QueueLabelsStage.refl _, hInv⟩
  generalize _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState
    (replyRecvTransferThenR (replyRecvReceiveEndpoint ctx gate tid) tid rid prevCaller label msg
      grant c) st = s at hB ⊢
  revert hB
  generalize replyRecvCallerFaultAnswer? st prevCaller label msg = answer
  generalize replyRecvLegMessage answer msg = m
  generalize (if answer.isSome = true then none else replyCapRequest st tid grant) = req
  generalize receiverCapTarget? st prevCaller = target
  intro hB
  rcases endpointReplyRecvAnsweringBodyThenR_stopped hInv hA hB with
    ⟨-, hS⟩ | ⟨sgi, ret?, popped, -, hPop1, -, hTail⟩
  · rw [hS]; exact ⟨QueueLabelsStage.refl _, hInv⟩
  have F1 := QueueLabelsFrame.endpointReplyOnCore (replier := tid) (target := prevCaller)
    (msg := m) (c := c) hInv hR
  have hR1 := ((endpointReplyOnCore_runQueueStage tid prevCaller m c st
    (blockedCurrentNowhere_of_currentDequeuedUnique hD)).1 hInv hR).2
  have F2 := F1.trans (QueueLabelsFrame.of_frame (RecordsFrame.replyRecvPopDonation F1.invExt hPop1))
  have hR2 := ((replyRecvPopDonation_runQueueStage hPop1).1 F1.invExt hR1).2
  have hX := receiveTransferCaps_eq_done req none target popped
  generalize receiveTransferCapsDone req none target popped = Dn at hX hTail
  obtain ⟨xs, st1p⟩ := Dn
  dsimp only at hTail
  have F3 := F2.trans (QueueLabelsFrame.of_frame (RecordsFrame.receiveTransferCaps F2.invExt hX))
  have hR3 := ((receiveTransferCaps_runQueueStage hX).1 F2.invExt hR2).2
  have F4 : QueueLabelsFrame st (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) := by
    refine F3.trans ?_
    cases answer with
    | none => exact .of_frame (RecordsFrame.stageDeliveredMessage st1p prevCaller xs.capInfo F3.invExt)
    | some o => exact QueueLabelsFrame.faultReplyApplyOnCore st1p prevCaller o F3.invExt hR3
  have hR4 := ((replyRecvAnswerCaller_runQueueLinkStage answer st1p prevCaller xs.capInfo)
    F3.invExt hR3).2
  generalize replyRecvAnswerCaller answer st1p prevCaller xs.capInfo = st1a at F4 hR4 hTail
  rcases hTail with ⟨-, -, hS⟩ | ⟨epId, -, hS⟩
  · rw [hS]
    have F := F4.trans (.of_frame (RecordsFrame.replyRecvNothingReceived c ret? _ F4.invExt hR4))
    exact ⟨F.stage, F.invExt⟩
  rw [hS]
  have F5 := F4.trans (QueueLabelsFrame.of_frame (receiveReturnSchedContext_induct
    (fun a b => RecordsFrame a b) true st1a tid (RecordsFrame.refl F4.invExt)
    (fun vS _ _ _ => RecordsFrame.schedContextReturnPerform vS tid F4.invExt)))
  have hR5 := ((receiveReturnSchedContext_runQueueStage true st1a tid).1 F4.invExt hR4).2
  have F := F5.trans (.of_frame (RecordsFrame.replyRecvNothingReceived c ret? _ F5.invExt hR5))
  exact ⟨F.stage, F.invExt⟩

/-- **The state a refusal of the checked entry reports carries the waiters'
labels** (WS-SX SX34): the state itself, its busy reply's holder cancelled, or
a reply-receive's stopped state, admitted by its receive gate. -/
theorem QueueLabelsStage.cancelReceiveBusyReply (ctx : LabelingContext) (e : CoreId)
    (st : SystemState) (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique) :
    QueueLabelsStage ctx st (_root_.SeLe4n.Kernel.cancelReceiveBusyReply ctx e st) ∧
      (_root_.SeLe4n.Kernel.cancelReceiveBusyReply ctx e st).objects.invExt := by
  rcases cancelReceiveBusyReply_cases_holder ctx e st with hE | ⟨_, holder, -, -, hE⟩ | hA | hB
  · rw [hE]; exact ⟨QueueLabelsStage.refl _, hInv⟩
  · rw [hE]
    have F := QueueLabelsFrame.cancelReplyHolder st holder hInv hRings
    exact ⟨F.stage, F.invExt⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, hFlow, hS⟩ := hA.stopped
    rw [hS]
    refine replyRecvEntryRefusalTaint_induct
      (fun x => QueueLabelsStage ctx st x ∧ x.objects.invExt)
      (fun _ _ x hx =>
        have F := RecordsFrame.of_agreeOffTaint (applySyscallTaint_objectsAgreeOffTaint _ _ _)
          (by rw [applySyscallTaint_frame]) (applySyscallTaint_invExt hx.2)
          (by rw [applySyscallTaint_machine])
        ⟨hx.1.trans (QueueLabelsStage.of_frame F), F.invExt⟩) ?_
    exact ⟨QueueLabelsStage.replyRecvTransferStoppedState hInv hR hD hFlow,
      replyRecvTransferStoppedState_objects_invExt hInv⟩
  · obtain ⟨tid, -, decoded, gate, rid, prevCaller, replyBadge, replyGrant, -, -, -, -, -, -, hS⟩ := hB
    rw [hS]
    refine replyRecvAfterReplyRefusalTaint_induct
      (fun x => QueueLabelsStage ctx st x ∧ x.objects.invExt)
      (fun _ _ x hx =>
        have F := RecordsFrame.of_agreeOffTaint (applySyscallTaint_objectsAgreeOffTaint _ _ _)
          (by rw [applySyscallTaint_frame]) (applySyscallTaint_invExt hx.2)
          (by rw [applySyscallTaint_machine])
        ⟨hx.1.trans (QueueLabelsStage.of_frame F), F.invExt⟩) ?_
    rcases replyRecvAnsweringThenR_stoppedState_cases ctx (replyRecvReceiveEndpoint ctx gate tid)
        decoded tid e rid prevCaller replyBadge replyGrant st with hE | ⟨st1, hRep, hE⟩ | hE
    · rw [hE]; exact ⟨QueueLabelsStage.refl _, hInv⟩
    · rw [hE]
      have F := QueueLabelsStage.replyTransferOnCoreChecked hInv hR hD hRings hRep
      exact ⟨F.1, F.2.1⟩
    · rw [hE]; exact QueueLabelsStage.replyRecvTransferThenStoppedState hInv hR hD

/-- **The checked syscall entry keeps the endpoint waiters' labels**: the
dispatch of the request the running caller's registers decode to. -/
theorem syscallEntryChecked_queueLabelsStage {ctx : LabelingContext}
    {layout : SeLe4n.SyscallRegisterLayout} {e : CoreId} {regCount : Nat}
    {st st' : SystemState} (E : EntryPremises st) (hReady : st.retypeReady)
    (hNI : ∀ tid, st.scheduler.currentOnCore e = some tid → isIdleThreadId tid = false)
    (hDel : reachableDeleteBundle st) (hCR : CurrentReady st)
    (h : syscallEntryChecked ctx layout e regCount st = .ok ((), st')) :
    QueueLabelsStage ctx st st' := by
  unfold syscallEntryChecked at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i tid hCur
  split at h
  · cases h
  split at h
  · cases h
  rename_i decoded hDec
  have hF := SystemState.RunQueueStage.of_frame (st := st) (st' := st) rfl rfl rfl
  exact dispatchSyscallChecked_queueLabelsStage ctx decoded tid e st st'
    ((E.of_ipcFrame hF (IpcFrame.of_frame rfl fun _ => rfl)).arm hCur (hNI tid hCur) hReady)
    hDel (hCR e tid hCur) h

/-- **The ABI dispatch keeps the endpoint waiters' labels**: the argument spill,
then the checked entry, or the busy-reply cancel and a dropped fault's record, a
capability fault's delivery (past its own gate) or the refusal's record.  The
run queues' agreement and the dequeued current threads reach the fault's
delivery through the run-queue twin's stages. -/
theorem syscallDispatchFromAbi_queueLabelsStage {ctx : LabelingContext} {e : CoreId}
    {syscallNum : UInt32} {x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64}
    {st st' : SystemState} {outcome : Architecture.SyscallOutcome} (E : EntryPremises st)
    (hReady : st.retypeReady) (PR : RecordsArmPremises st) (hCR : CurrentReady st)
    (h : Platform.FFI.syscallDispatchFromAbi ctx e syscallNum x0 x1 x2 x3 x4 x5
      x6 elr spsr spEl0 x30 st = .ok (outcome, st')) :
    QueueLabelsStage ctx st st' := by
  unfold Platform.FFI.syscallDispatchFromAbi at h
  split at h
  · cases h; exact QueueLabelsStage.refl _
  rename_i tid hCur
  split at h
  · cases h; exact QueueLabelsStage.refl _
  rename_i hIdle
  have hNI : isIdleThreadId tid = false := by simpa using hIdle
  have F1 : QueueLabelsFrame st
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) := by
    unfold Platform.FFI.writeFfiRegistersToTcb
    exact QueueLabelsFrame.updateTcb st tid E.objInv fun _ => TcbWaitsKept.of_ipc rfl
  have hW : SystemState.RunQueueStage st
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) := by
    unfold Platform.FFI.writeFfiRegistersToTcb
    exact SystemState.RunQueueStage.updateTcb _ _ (fun _ _ => rfl)
  have E1 : EntryPremises (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) :=
    E.of_ipcFrame hW (by
      unfold Platform.FFI.writeFfiRegistersToTcb
      exact IpcFrame.updateTcb _ _ fun _ => rfl)
  have hCur1 : (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6).scheduler.currentOnCore e
      = some tid := by rw [Platform.FFI.writeFfiRegistersToTcb_scheduler]; exact hCur
  dsimp only at h
  split at h
  · rename_i ke hE
    have hS := cancelReceiveBusyReply_runQueueEntryStage ctx e E1 hCur1 hNI
    have hFF := cancelReceiveBusyReply_faultFacts E1 hCur1 hE
    obtain ⟨hIR, hRR⟩ := hS.1.links E1.objInv E1.refined
    have hDR := hS.2 E1.objInv E1.refined hRR E1.dequeued
    have FS := (QueueLabelsStage.cancelReceiveBusyReply ctx e _ E1.objInv E1.rings E1.refined
      E1.dequeued).1
    have FSt := F1.stage.trans FS
    generalize _root_.SeLe4n.Kernel.cancelReceiveBusyReply ctx e
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallNum x0 x1 x2 x3 x4 x5 x6) = stR
      at h hS hFF hIR hRR hDR FSt
    -- the entry clears the report slot, which writes no object and no queue
    have hP : SystemState.RunQueueStage stR stR.popEntryReport :=
      SystemState.RunQueueStage.of_frame rfl rfl rfl rfl (hS := rfl) (hRes := rfl)
    replace FSt := FSt.trans (QueueLabelsStage.of_objects_eq (st' := stR.popEntryReport) rfl rfl)
    split at h
    · split at h
      · cases h
        obtain ⟨L, hL⟩ := Platform.FFI.recordDroppedFault_frame ctx e _ tid x0 _ stR.popEntryReport
        rw [hL]
        exact FSt.trans (QueueLabelsStage.of_objects_eq rfl rfl)
      · rename_i fault hF _
        obtain ⟨-, hCurR, hRingsR⟩ := hFF fault hF
        cases h
        unfold Platform.FFI.deliverSyscallCapFault
        have W := QueueLabelsFrame.writeFaultRegistersToTcb stR.popEntryReport tid
          (Platform.FFI.syscallWindow syscallNum x0 x1 x2 x3 x4 x5 x6 spEl0 x30) hIR
        have hW2 := writeFaultRegistersToTcb_runQueueStage stR.popEntryReport tid
          (Platform.FFI.syscallWindow syscallNum x0 x1 x2 x3 x4 x5 x6 spEl0 x30)
        obtain ⟨-, hR2⟩ := hW2.1.links hIR hRR
        have hD2 : SystemState.currentDequeuedUnique _ := hW2.2.1 none hIR hRR hR2 (hP.entry.2 hIR hRR hRR hDR)
        have hCur2 : (writeFaultRegistersToTcb stR.popEntryReport tid
            (Platform.FFI.syscallWindow syscallNum x0 x1 x2 x3 x4 x5 x6 spEl0 x30)).scheduler.currentOnCore e
            = some tid := by rw [writeFaultRegistersToTcb_scheduler]; exact hCurR
        exact (FSt.trans W.stage).trans (QueueLabelsStage.faultDeliverOnCoreChecked W.invExt
          (waitRingsConsistent_updateTcb_keeping hIR
            (waitRingsConsistent_of_objects_eq (SystemState.popEntryReport_objects stR) hRingsR)
            fun _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩) hR2
          (fun _ hx => hD2.unqueued hCur2 hx))
    · split at h
      · cases h
        exact FSt.trans (QueueLabelsStage.of_objects_eq
          ((Platform.FFI.recordSyscallRefusal_objects_eq _ _ _ _ _ _ _).trans
            (Architecture.recordErrorOverflow_objects _ _ _))
          ((Platform.FFI.recordSyscallRefusal_asidPools _ _ _ _ _ _ _).trans
            (Architecture.recordErrorOverflow_asidPools _ _ _)))
      · cases h
        exact FSt.trans (QueueLabelsStage.of_objects_eq
          (Platform.FFI.recordSyscallRefusal_objects_eq _ _ _ _ _ _ _)
          (Platform.FFI.recordSyscallRefusal_asidPools _ _ _ _ _ _ _))
  · rename_i hE
    cases h
    exact F1.stage.trans (syscallEntryChecked_queueLabelsStage E1
      (retypeReady_writeFfiRegistersToTcb tid syscallNum x0 x1 x2 x3 x4 x5 x6 hReady)
      (fun t ht => by rw [hCur1] at ht; cases ht; exact hNI)
      (PR.writeFfiRegistersToTcb tid syscallNum x0 x1 x2 x3 x4 x5 x6).deletes
      (hCR.writeFfiRegistersToTcb tid syscallNum x0 x1 x2 x3 x4 x5 x6 E.objInv) hE)
      |>.trans (QueueLabelsStage.of_objects_eq (st' := SystemState.popEntryReport _) rfl rfl)

/-- **The syscall step keeps the endpoint waiters' labels**: the ABI dispatch,
then the caller's return staging, the local scheduling point, the residency
settlement, the activation and the ledger drains, each a records' frame.  The
run queues' agreement and the dequeued current threads after the dispatch are
the run-queue twin's (`syscallDispatchFromAbi_runQueueEntryStage`). -/
theorem syscallDispatchCrossCoreStep_queueLabelsStage {ctx : LabelingContext} {e : CoreId}
    {syscallNum : UInt32} {x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64}
    {st : SystemState} (E : EntryPremises st) (hReady : st.retypeReady)
    (PR : RecordsArmPremises st) (hCR : CurrentReady st) :
    QueueLabelsStage ctx st (syscallDispatchCrossCoreStep ctx e syscallNum x0 x1 x2 x3 x4 x5
      x6 elr spsr spEl0 x30 st).2 := by
  obtain ⟨outcome, st', hD⟩ := Platform.FFI.syscallDispatchFromAbi_total ctx e syscallNum
    x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st
  rw [syscallDispatchCrossCoreStep_of_ok hD]
  have S := syscallDispatchFromAbi_runQueueEntryStage E hReady hD
  obtain ⟨hI, hR0⟩ := S.1.links E.objInv E.refined
  have hD0 := S.2 E.objInv E.refined hR0 E.dequeued
  have S0 := stageCallerReturnFor_runQueueStage (st.scheduler.currentOnCore e) st' e outcome
  have F0 := RecordsFrame.stageCallerReturnFor (st.scheduler.currentOnCore e) _ e outcome hI
  obtain ⟨-, hR1⟩ := S0.1.links hI hR0
  have S1 := S0.entry.trans (dropReturnedContextCaller_runQueueStage
    (contextReturnableAtEntry (syscallNumberIsReplyRecv syscallNum) st (st.scheduler.currentOnCore e))
    (st.scheduler.currentOnCore e) _ e).entry
  have F1 := F0.trans (RecordsFrame.dropReturnedContextCaller
    (contextReturnableAtEntry (syscallNumberIsReplyRecv syscallNum) st (st.scheduler.currentOnCore e))
    (st.scheduler.currentOnCore e) _ e hR1 F0.invExt)
  obtain ⟨-, hR2⟩ := S1.1.links hI hR0
  have S2 := S1.trans (scheduleLocalSuccessorFrom_runQueueEntryStage (st.scheduler.currentOnCore e) _ e)
  have F2 := F1.trans (RecordsFrame.scheduleLocalSuccessorFrom (st.scheduler.currentOnCore e) _ e
    hR2 F1.invExt)
  obtain ⟨-, hR3⟩ := S2.1.links hI hR0
  have hD3 := S2.2 hI hR0 hR3 hD0
  have F3 := F2.trans (RecordsFrame.settleResidencyOnCore _ e hR3 hD3 F2.invExt)
  have F4 := F3.trans (RecordsFrame.activateThreadOnCore _ e F3.invExt)
  exact (syscallDispatchFromAbi_queueLabelsStage E hReady PR hCR hD).trans
    (QueueLabelsFrame.of_frame (F4.trans (RecordsFrame.clearLedgers _ F4.invExt))).stage

/-- **The syscall entry's committed state keeps the endpoint waiters' labels**:
the trap-frame save, the entry's IPC-buffer words handed to the state, the
step, and the committed state dropping the words.  The premises are read off
the state the step runs from, carried from the entry state across the save. -/
theorem syscallDispatchEntryState_queueLabelsStage (ctx : LabelingContext) (e : CoreId)
    (trapped : Architecture.InFlightContext)
    (frame : Option Architecture.InFlightContext) (bytes : ByteArray) (n : Nat)
    (st : SystemState) (E : EntryPremises st) (hReady : st.retypeReady)
    (PR : RecordsArmPremises (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n))
    (hCR : CurrentReady (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n)) :
    QueueLabelsStage ctx st (Architecture.IpcBufferRead.clearUserWords
      (syscallDispatchCrossCoreBracketedStepWords ctx e trapped
        (Architecture.IpcBufferRead.syncUserWords
          (Architecture.saveCapturedSyscallFrame st e frame) bytes n)).2) := by
  have hS := (saveCapturedSyscallFrame_runQueueStage st e frame).trans
    (SystemState.RunQueueStage.of_frame (Architecture.IpcBufferRead.syncUserWords_objects
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n)
      (by rw [Architecture.IpcBufferRead.syncUserWords_scheduler])
      (by rw [Architecture.IpcBufferRead.syncUserWords_scheduler])
      (by rw [Architecture.IpcBufferRead.syncUserWords_scheduler])
      (hS := by rw [Architecture.IpcBufferRead.syncUserWords_scheduler])
      (hRes := by unfold Architecture.IpcBufferRead.syncUserWords; split <;> rfl))
  have hF := (saveCapturedSyscallFrame_ipcFrame st e frame).trans
    (IpcFrame.of_frame (Architecture.IpcBufferRead.syncUserWords_objects
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n)
      fun _ => by rw [Architecture.IpcBufferRead.syncUserWords_scheduler])
  have F := RecordsFrame.saveCapturedSyscallFrame st e frame E.objInv
  have F2 := F.trans (RecordsFrame.syncUserWords _ bytes n F.invExt)
  exact ((QueueLabelsFrame.of_frame F2).stage.trans
    (syscallDispatchCrossCoreStep_queueLabelsStage (E.of_ipcFrame hS hF)
      (retypeReady_syscallEntrySynced e frame bytes n hReady) PR hCR)).trans
    (QueueLabelsStage.of_objects_eq rfl rfl)

end SeLe4n.Kernel
