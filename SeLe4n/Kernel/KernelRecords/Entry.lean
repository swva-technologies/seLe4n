-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.KernelRecords.Dispatch
import SeLe4n.Kernel.SyscallDispatchEntry
import SeLe4n.Kernel.FaultEntry
import SeLe4n.Kernel.PerCoreTimerEntry
import SeLe4n.Kernel.PerCoreRescheduleEntry
import SeLe4n.Kernel.IPC.CrossCore.InterruptDelivery
import SeLe4n.Kernel.IPC.CrossCore.TimeoutChargeFrame

/-! # Every committing entry keeps the records

WS-ZA ZA6.37.  The pure step each state-committing entry runs (the timer tick,
the reschedule interrupt, the device interrupt, the two fault entries, the
FP/SIMD access and the syscall) is a records stage: the trap-frame save, the step
itself, the local scheduling point, the residency settlement and the ledger
drains, each a stage.  The timer, reschedule and FP/SIMD entries read no
premise.  The interrupt's bound signal and the fault deliveries read the
reachable state and the running thread,
off the state the step runs from, as the delete's coverage reads its bundle
there (`syscallDispatchEntryState_preserves_residentsHaveTcbs`).
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId SgiKind)

/-! ### The scheduler's own steps -/

namespace RecordsCoreFrame

/-- The outgoing thread's re-enqueue at a domain boundary: the context save,
then the admitted enqueue of core `c`'s current thread. -/
theorem requeueOutgoingOnCore (st : SystemState) (c : CoreId) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (_root_.SeLe4n.Kernel.requeueOutgoingOnCore st c) := by
  have F := (RecordsFrame.saveOutgoingContextOnCore st c hInv).core
  unfold _root_.SeLe4n.Kernel.requeueOutgoingOnCore; dsimp only
  split
  · exact F
  · split
    · split
      · exact F.trans (runEnqueueAdmitted _ _ _ _ F.invExt)
      · exact F
    · exact F

/-- The domain switch: the re-enqueue, then scheduler writes alone. -/
theorem switchDomainOnCore {st st' : SystemState} {c : CoreId} (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.switchDomainOnCore st c = .ok st') : RecordsCoreFrame st st' := by
  rw [switchDomainOnCore_eq_state] at h
  cases h
  cases hcase : st.scheduler.domainSchedule.toList with
  | nil => rw [switchDomainOnCoreState_nil st c hcase]; exact refl hInv
  | cons hd tl =>
    rw [switchDomainOnCoreState_cons st c hd tl hcase]
    have F := requeueOutgoingOnCore st c hInv
    exact F.trans (RecordsFrame.core (RecordsFrame.of_objects_eq F.invExt rfl rfl))

theorem scheduleDomainOnCore {st st' : SystemState} {c : CoreId} (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.scheduleDomainOnCore st c = .ok st') : RecordsCoreFrame st st' := by
  unfold _root_.SeLe4n.Kernel.scheduleDomainOnCore at h
  split at h
  · cases h; exact refl hInv
  · split at h
    · split at h
      · cases h
      · rename_i stD hD
        have F := switchDomainOnCore hInv hD
        exact F.trans (scheduleEffectiveOnCore F.invExt h)
    · cases h
      exact RecordsFrame.core (RecordsFrame.of_objects_eq hInv rfl rfl)

/-- The reschedule interrupt's step. -/
theorem perCoreRescheduleStep (st : SystemState) (coreId : UInt64) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (_root_.SeLe4n.Kernel.perCoreRescheduleStep st coreId) := by
  unfold _root_.SeLe4n.Kernel.perCoreRescheduleStep
  split
  · split
    · rename_i hR; exact handleRescheduleSgiOnCore hInv hR
    · exact refl hInv
  · exact refl hInv

end RecordsCoreFrame

namespace RecordsFrame

/-- The lazy FP/SIMD switch writes the core's owner slot and nothing else. -/
theorem fpAccessOnCore (st : SystemState) (c : CoreId) (hInv : st.objects.invExt) : RecordsFrame st (Architecture.fpAccessOnCore st c).2 := by
  have hSet : ∀ (s : SystemState) (t? : Option SeLe4n.ThreadId), RecordsFrame st s →
      RecordsFrame st (Architecture.setFpOwner s c t?) := fun s _ F =>
    F.trans (of_objects_eq F.invExt rfl rfl)
  unfold Architecture.fpAccessOnCore
  split
  · exact refl hInv
  · split
    · exact refl hInv
    · split
      · exact refl hInv
      · split
        · exact refl hInv
        · exact hSet _ _ (refl hInv)

end RecordsFrame

/-- The queue heads read endpoints and threads alone, which a write to
scheduling contexts keeps. -/
theorem queueHeadBlockedConsistent_of_agreeOffSchedContexts {st st' : SystemState}
    (h : queueHeadBlockedConsistent st) (hA : objectsAgreeOffSchedContexts st' st) :
    queueHeadBlockedConsistent st' := fun epId ep hd tcb hE hT =>
  h epId ep hd tcb ((hA _ _ (fun _ e => KernelObject.noConfusion e)).mp hE)
    ((hA _ _ (fun _ e => KernelObject.noConfusion e)).mp hT)

/-- **The timeout fault's delivery keeps the records**: the charge writes a
context's budget and release links, the Call parks its caller, the woken
handler's frame writes registers, and the fault record lands on the parked
caller. -/
theorem RecordsStep.timeoutTickDelivered {st st2 : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} {scId : SchedContextId}
    (h : timeoutTickDelivered? st c tid scId = some st2) (hInv : st.objects.invExt)
    (hQ : queueHeadBlockedConsistent st) : RecordsStep st st2 := by
  obtain ⟨f, fctx, tgt, st', summary, sgi?, -, hC, rfl⟩ := timeoutTickDelivered?_some h
  have F0 : RecordsFrame st (timeoutChargeState st c scId) := by
    unfold timeoutChargeState
    split
    · exact RecordsFrame.refl hInv
    · rename_i sc hSc
      have F := RecordsFrame.rewriteObject_schedContext hSc _
        (SystemState.rewriteAdmissible_schedContext hSc (timeoutChargedContext st.machine.timer sc))
        hInv
      exact F.trans (RecordsFrame.releasePlace _ c scId F.invExt)
  have hQ0 := queueHeadBlockedConsistent_of_agreeOffSchedContexts hQ
    (timeoutChargeState_agreeOffSchedContexts st c scId hInv)
  have S := RecordsStep.endpointCallWithCapsOnCore (endpointId := tgt.endpoint) (caller := tid)
    (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply) (c := c) F0.invExt hQ0
  have P := endpointCallWithCapsOnCore_callerParked (endpointId := tgt.endpoint) (caller := tid)
    (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply) (c := c) F0.invExt hQ0
  rw [hC] at S P
  dsimp only at S P
  have F2 := RecordsFrame.stageWokenDelivery st'
    (((timeoutChargeState st c scId).getEndpoint? tgt.endpoint).bind (·.recvHead)) summary.capInfo
    S.invExt
  exact ((RecordsStep.of_frame F0).trans (S.trans (RecordsStep.of_frame F2))).trans
    (RecordsStep.recordPendingFault _ F2.invExt ((P _ rfl).frame F2))

namespace RecordsStage

/-- **The tick with the timeout fault keeps the records**: the plain tick, or
the fault's delivery, the drain and the core's successor. -/
theorem timerTickTimeoutOnCore (ctx : LabelingContext) (st : SystemState) (c : CoreId)
    (hQ : queueHeadBlockedConsistent st) :
    RecordsStage st (_root_.SeLe4n.Kernel.timerTickTimeoutOnCore ctx st c) := by
  rcases timerTickTimeoutOnCore_cases ctx st c with hE | ⟨tid, scId, st2, -, hT, hE⟩ <;> rw [hE]
  · exact timerTickOnCore st c
  · intro hK
    have S := RecordsStep.timeoutTickDelivered hT (KernelRecords.objects_invExt hK) hQ
    exact (((of_step S).trans (of_coreFrameK
      (RecordsCoreFrame.processReplenishmentsDueOnCore st2 c st2.machine.timer))).trans
      (of_coreFrameK fun h => RecordsCoreFrame.scheduleLocalSuccessorFrom _ _ c h)) hK

/-- The per-core timer step with the timeout fault: the boot core's clock, the
tick, the domain accounting. -/
theorem perCoreTimerTickTimeoutStep (ctx : LabelingContext) (st : SystemState) (coreId : UInt64)
    (hQ : queueHeadBlockedConsistent st) :
    RecordsStage st (_root_.SeLe4n.Kernel.perCoreTimerTickTimeoutStep ctx st coreId).1 := by
  by_cases hc : coreId.toNat < Concurrency.numCores
  · rw [perCoreTimerTickTimeoutStep_state ctx st coreId hc]
    have hClk : RecordsStage st (tickClockedState st ⟨coreId.toNat, hc⟩) :=
      of_frameK fun h => RecordsFrame.of_objects_eq h (tickClockedState_objects _ _)
        (by unfold tickClockedState; split <;> rfl) (by unfold tickClockedState; split <;> rfl)
    have hKQ : queueHeadBlockedConsistent (tickClockedState st ⟨coreId.toNat, hc⟩) := by
      unfold queueHeadBlockedConsistent; rw [tickClockedState_objects]; exact hQ
    exact (hClk.trans (timerTickTimeoutOnCore ctx _ _ hKQ)).trans
      (of_coreFrameK fun h => RecordsCoreFrame.scheduleDomainOnCore h (scheduleDomainOnCore_eq_state _ _))
  · rw [perCoreTimerTickTimeoutStep_invalid_core ctx st coreId hc]
    exact refl _

end RecordsStage

/-- The settlement, the activation and the ledger drains every committing entry
ends with. -/
theorem RecordsStage.entryTail (st : SystemState) (coreId : UInt64) :
    RecordsStage st (Architecture.clearIcacheMaintenance (Architecture.clearPhysicalWrites
      (activateThreadAt (CoreDispatch.settleResidencyAt st coreId) coreId))) :=
  ((RecordsStage.of_coreFrameK fun h => RecordsCoreFrame.settleResidencyAt st coreId h).trans
    (RecordsStage.of_frameK fun h => RecordsFrame.activateThreadAt _ coreId h)).trans
    (RecordsStage.of_frameK fun h => RecordsFrame.clearLedgers _ h)

/-! ### The timer, reschedule and FP/SIMD entries -/

/-- **The timer entry's committed state keeps the records**: the trap-frame
save, the tick with its timeout fault, the residency settlement, the activation
and the ledger drains.  The fault's Call reads the queue heads at the state the
tick runs from, the saved one. -/
theorem perCoreTimerTickEntryState_recordsStage (lctx : LabelingContext) (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState)
    (hQ : queueHeadBlockedConsistent (Concurrency.saveCapturedTrapFrameAt st coreId frame)) :
    RecordsStage st (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        ((timerTickTimeoutBracket lctx coreId).run
          (Concurrency.saveCapturedTrapFrameAt st coreId frame)).2 coreId) coreId))) :=
  ((RecordsStage.of_frameK fun h => RecordsFrame.saveCapturedTrapFrameAt st coreId frame h).trans
    (RecordsStage.perCoreTimerTickTimeoutStep lctx _ coreId hQ)).trans (RecordsStage.entryTail _ coreId)

/-- **The reschedule entry's committed state keeps the records** (the secondary
core's first entry is this one). -/
theorem perCoreRescheduleEntryState_recordsStage (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState) :
    RecordsStage st (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        ((rescheduleBracket coreId).run
          (Concurrency.saveCapturedTrapFrameAt st coreId frame)).2 coreId) coreId))) :=
  ((RecordsStage.of_frameK fun h => RecordsFrame.saveCapturedTrapFrameAt st coreId frame h).trans
    (RecordsStage.of_coreFrameK fun h => RecordsCoreFrame.perCoreRescheduleStep _ coreId h)).trans
    (RecordsStage.entryTail _ coreId)

/-- **The FP/SIMD entry's committed state keeps the records.** -/
theorem fpAccessEntryState_recordsStage (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState) :
    RecordsStage st (activateThreadAt (CoreDispatch.settleResidencyAt (fpAccessEntryStep
      (Concurrency.saveCapturedTrapFrameAt st coreId frame) coreId).2 coreId) coreId) := by
  refine (RecordsStage.of_frameK fun h =>
    RecordsFrame.saveCapturedTrapFrameAt st coreId frame h).trans ?_
  refine RecordsStage.trans ?_ (RecordsStage.of_frameK fun h => RecordsFrame.activateThreadAt _ coreId h)
  refine RecordsStage.trans ?_
    (RecordsStage.of_coreFrameK fun h => RecordsCoreFrame.settleResidencyAt _ coreId h)
  unfold fpAccessEntryStep
  split
  · exact RecordsStage.refl _
  · exact RecordsStage.of_coreFrameK fun h =>
      (RecordsFrame.fpAccessOnCore _ _ h).core.trans
        (RecordsCoreFrame.dispatchVacatedCore _ _ (RecordsFrame.fpAccessOnCore _ _ h).invExt)

/-! ### The interrupt entry -/

/-- WS-ZA ZA6.32: the interrupt step: seL4's `sendSignal` (the bound signal, the
stash clear and the donation), then the mask, which writes no object.  The signal reads
the reachable state the step runs from. -/
theorem RecordsStage.interruptEntryStep (st : SystemState)
    (coreId intId : UInt64) (hR : ipcReachable st) :
    RecordsStage st (_root_.SeLe4n.Kernel.interruptEntryStep st coreId intId) :=
  interruptEntryStep_of (P := RecordsStage st) st coreId intId (.refl st) fun c _ _ =>
    handleInterruptOnCore_of (P := RecordsStage st) st c _
      (fun _ h => h.trans (.of_frameK fun hI => RecordsFrame.of_objects_eq hI rfl rfl)) (.refl st)
      (fun ntfn _ _ => sendSignalOnCore_recordsStage hR)

/-- WS-ZA ZA6.32: **the interrupt entry's committed state keeps the records**,
from the reachable state the step runs from: the trap-frame save writes one
thread's registers and the core's, which the reachable state does not read. -/
theorem interruptEntryState_recordsStage (coreId intId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState)
    (hR : ipcReachable (Concurrency.saveCapturedTrapFrameAt st coreId frame)) :
    RecordsStage st (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (interruptEntryStep (Concurrency.saveCapturedTrapFrameAt st coreId frame) coreId intId)
        coreId) coreId))) :=
  ((RecordsStage.of_frameK fun h => RecordsFrame.saveCapturedTrapFrameAt st coreId frame h).trans
    (RecordsStage.interruptEntryStep _ coreId intId hR)).trans (RecordsStage.entryTail _ coreId)

/-! ### The fault entries -/

/-- Every core's current thread is `.ready` in IPC. -/
def CurrentReady (st : SystemState) : Prop :=
  ∀ c t, st.scheduler.currentOnCore c = some t → CallerReady st t

/-- A TCB write that keeps the IPC state keeps a thread `.ready`. -/
theorem CallerReady.updateTcb {st : SystemState} {t u : SeLe4n.ThreadId} {f : TCB → TCB}
    (hInv : st.objects.invExt) (hf : ∀ x, (f x).ipcState = x.ipcState) (h : CallerReady st t) :
    CallerReady (st.updateTcb u f) t := by
  obtain ⟨tcb, hT, hR⟩ := h
  by_cases hEq : u.toObjId = t.toObjId
  · have hId := SeLe4n.ThreadId.toObjId_injective _ _ hEq
    subst hId
    have := SystemState.updateTcb_getTcb?_self st u f hInv
    rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr hT, Option.map_some] at this
    exact ⟨f tcb, (SystemState.getTcb?_eq_some_iff _ _ _).mp this, by rw [hf]; exact hR⟩
  · exact ⟨tcb, by rw [SystemState.updateTcb_objects_ne st u f t.toObjId hEq hInv]; exact hT, hR⟩

/-- **The register spill, then the flow-checked delivery, keep the records**, for
any faulting thread and any fault context: the spill writes its
registers alone.  The fault entries and the syscall's capability fault each
deliver this way. -/
theorem RecordsStage.faultDeliverAfterSpill (lctx : LabelingContext) (st : SystemState) (f : Fault)
    (w : FaultRegisterWindow) (fctx : FaultContext) (c : CoreId)
    (tid : SeLe4n.ThreadId) (hQ : queueHeadBlockedConsistent st) :
    RecordsStage st (faultDeliverOnCoreChecked lctx (writeFaultRegistersToTcb st tid w) tid f
      fctx c).1 := fun hK => by
  have hI := KernelRecords.objects_invExt hK
  have S1 := RecordsStep.writeFaultRegistersToTcb st tid w hI
  have hQ1 : queueHeadBlockedConsistent (writeFaultRegistersToTcb st tid w) :=
    queueHeadBlockedConsistent_updateTcb_of_ipcState_eq _ _ _ hI (fun _ => rfl) hQ
  exact RecordsStage.of_step (S1.trans (RecordsStep.faultDeliverOnCoreChecked (ctx := lctx)
    (t := tid) (f := f) (c := c) S1.invExt hQ1)) hK

/-- The fault entries' delivery: the spill, then the delivery with the context
read off the spilled registers. -/
theorem RecordsStage.faultDeliveredState (lctx : LabelingContext) (st : SystemState) (f : Fault)
    (ectx : Architecture.ExceptionContext) (w : FaultRegisterWindow) (c : CoreId)
    (tid : SeLe4n.ThreadId) (hQ : queueHeadBlockedConsistent st) :
    RecordsStage st (_root_.SeLe4n.Kernel.faultDeliveredState lctx st f ectx w c tid) :=
  faultDeliverAfterSpill lctx st f w _ c tid hQ

/-- The fault delivery both fault entries share: a vacated core's dispatch, or
the delivery and the core's own scheduling point. -/
theorem RecordsStage.faultEntryDeliver (lctx : LabelingContext) (st : SystemState) (f : Fault)
    (ectx : Architecture.ExceptionContext) (w : FaultRegisterWindow) (c : CoreId)
    (hQ : queueHeadBlockedConsistent st) :
    RecordsStage st (_root_.SeLe4n.Kernel.faultEntryDeliver lctx st f ectx w c).2 := by
  unfold _root_.SeLe4n.Kernel.faultEntryDeliver
  split
  · exact of_coreFrameK fun h => RecordsCoreFrame.dispatchVacatedCore st c h
  · rename_i tid hTid
    dsimp only
    split
    · exact refl _
    · exact (faultDeliveredState lctx st f ectx w c tid hQ).trans
        (of_coreFrameK fun h => RecordsCoreFrame.scheduleLocalSuccessorFrom _ _ c h)

theorem RecordsStage.faultEntryStep (lctx : LabelingContext) (st : SystemState)
    (ectx : Architecture.ExceptionContext) (w : FaultRegisterWindow) (coreId : UInt64)
    (hQ : queueHeadBlockedConsistent st) :
    RecordsStage st (_root_.SeLe4n.Kernel.faultEntryStep lctx st ectx w coreId).2 := by
  unfold _root_.SeLe4n.Kernel.faultEntryStep
  split
  · split
    · split
      · exact refl _
      · exact faultEntryDeliver lctx st _ ectx w _ hQ
    · exact refl _
  · exact refl _

theorem RecordsStage.unknownSyscallEntryStep (lctx : LabelingContext) (st : SystemState)
    (ectx : Architecture.ExceptionContext) (w : FaultRegisterWindow) (coreId : UInt64)
    (hQ : queueHeadBlockedConsistent st) :
    RecordsStage st (_root_.SeLe4n.Kernel.unknownSyscallEntryStep lctx st ectx w coreId).2 := by
  unfold _root_.SeLe4n.Kernel.unknownSyscallEntryStep
  split
  · split
    · exact faultEntryDeliver lctx st _ (unknownSyscallContext ectx) w _ hQ
    · exact refl _
  · exact refl _

/-- **The fault entry's committed state keeps the records**, from the queue
heads of the state the step runs from. -/
theorem faultEntryState_recordsStage (lctx : LabelingContext) (coreId : UInt64)
    (frame : Architecture.InFlightContext) (ectx : Architecture.ExceptionContext)
    (w : FaultRegisterWindow) (st : SystemState)
    (hQ : queueHeadBlockedConsistent (Concurrency.saveCapturedTrapFrameAt st coreId (some frame))) :
    RecordsStage st (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (faultEntryStep lctx (Concurrency.saveCapturedTrapFrameAt st coreId (some frame)) ectx w
          coreId).2 coreId) coreId))) :=
  ((RecordsStage.of_frameK fun h =>
    RecordsFrame.saveCapturedTrapFrameAt st coreId (some frame) h).trans
    (RecordsStage.faultEntryStep lctx _ ectx w coreId hQ)).trans (RecordsStage.entryTail _ coreId)

/-- **The unknown-syscall entry's committed state keeps the records.** -/
theorem unknownSyscallEntryState_recordsStage (lctx : LabelingContext) (coreId : UInt64)
    (frame : Architecture.InFlightContext) (ectx : Architecture.ExceptionContext)
    (w : FaultRegisterWindow) (st : SystemState)
    (hQ : queueHeadBlockedConsistent (Concurrency.saveCapturedSyscallFrameAt st coreId (some frame))) :
    RecordsStage st (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (unknownSyscallEntryStep lctx
        (Concurrency.saveCapturedSyscallFrameAt st coreId (some frame)) ectx w coreId).2
        coreId) coreId))) :=
  ((RecordsStage.of_frameK fun h =>
    RecordsFrame.saveCapturedSyscallFrameAt st coreId (some frame) h).trans
    (RecordsStage.unknownSyscallEntryStep lctx _ ectx w coreId hQ)).trans
    (RecordsStage.entryTail _ coreId)

end SeLe4n.Kernel
