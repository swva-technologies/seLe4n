-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Entry
import SeLe4n.Kernel.IPC.CrossCore.TimeoutChargeFrame
import SeLe4n.Kernel.TimeoutTickBracket

/-!
# WS-SX SX69.1 — the timer entry with the timeout fault keeps the run queues

The timer entry runs the tick with seL4-MCS's timeout fault
(`timerTickTimeoutBracket`).  Its fault arm is the charge and the context's
placement (`timeoutChargeState`, the budget spend's first two writes), the
fault Call that lends nothing, the drain and the core's successor.  Each is a
run-queue stage, so the entry is a kernel entry, as the plain tick's is.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Model.SystemState (RunQueueStage)
open SeLe4n.Kernel.Concurrency (CoreId SgiKind numCores)

/-- The charged context agrees with the context off its refills. -/
theorem timeoutChargedContext_refillsErased (now : UInt64) (sc : SchedContext) :
    (timeoutChargedContext now sc).refillsErased = sc.refillsErased := by
  unfold timeoutChargedContext
  rw [SchedContext.updateConsumed_refillsErased, SchedContext.chargeBudget_refillsErased]

/-- The charged context keeps its release-queue fields. -/
theorem timeoutChargedContext_release (now : UInt64) (sc : SchedContext) :
    (timeoutChargedContext now sc).releaseNextCode = sc.releaseNextCode ∧
      (timeoutChargedContext now sc).releaseCoreCode = sc.releaseCoreCode ∧
      (timeoutChargedContext now sc).releaseAt = sc.releaseAt ∧
      (timeoutChargedContext now sc).releasePrevCode = sc.releasePrevCode := by
  obtain ⟨-, -, -, -, -, -, -, -, hR⟩ :=
    SchedContext.fields_of_refillsErased (timeoutChargedContext_refillsErased now sc)
  exact hR

theorem timeoutChargedContext_boundThread (now : UInt64) (sc : SchedContext) :
    (timeoutChargedContext now sc).boundThread = sc.boundThread := by
  unfold SchedContext.boundThread
  rw [(SchedContext.fields_of_refillsErased (timeoutChargedContext_refillsErased now sc)).2.2.2.2.2.2.1]

theorem timeoutChargedContext_refillView (now : UInt64) (sc : SchedContext) :
    (timeoutChargedContext now sc).refillView =
      (sc.chargeBudget (timeSub now 1) 1 now).refillView := rfl

theorem timeoutChargedContext_wellFormed (now : UInt64) {sc : SchedContext}
    (h : schedContextWellFormed sc) : schedContextWellFormed (timeoutChargedContext now sc) := by
  rw [← schedContextWellFormed_refillView, timeoutChargedContext_refillView,
    schedContextWellFormed_refillView]
  exact chargeBudget_preserves_schedContextWellFormed _ _ _ _ h

/-- **The charge and the placement are a run-queue stage**, as the budget
spend's are: the used-up context rewritten and placed by its refills on core
`c`, whose queue holds it or none does. -/
theorem timeoutChargeState_runQueueStage {st : SystemState} {c : CoreId} {scId : SchedContextId}
    {sc : SchedContext} (hSc : st.getSchedContext? scId = some sc)
    (hB : sc.boundThread.isSome = true) (hF : st.releaseFreeFor c scId = true) :
    RunQueueStage st (timeoutChargeState st c scId) := by
  rw [timeoutChargeState_of_some hSc]
  obtain ⟨h1, h2, h3, h4⟩ := timeoutChargedContext_release st.machine.timer sc
  exact SystemState.RunQueueFrameStage.closePlace
    (SystemState.RunQueueFrameStage.rewriteObject_schedContext hSc
      (SystemState.rewriteAdmissible_schedContext hSc _)
      (fun _ => by simp only [SchedContext.releaseLinkOn, h1, h2, h3, h4])
      (by rw [(SchedContext.fields_of_refillsErased
        (timeoutChargedContext_refillsErased st.machine.timer sc)).2.2.2.2.2.1])
      (SchedContext.notificationCode_of_refillsErased
        (timeoutChargedContext_refillsErased st.machine.timer sc)))
    (fun S hs hI _ _ hS _ => SystemState.closePlace_facts_bound
      (SystemState.rewriteObject_schedContext_getSchedContext?_self st scId _ _ hI)
      (timeoutChargedContext_wellFormed _ (hS.1 scId sc hs hSc))
      (by rw [timeoutChargedContext_boundThread]; exact hB)
      (by
        unfold SystemState.releaseFreeFor
        rw [SystemState.releaseCoreOf_rewriteObject_schedContext _ _ _ _ hSc hI h2]
        exact hF))

/-- Every endpoint head stays wakeable across a write that keeps every endpoint,
thread and current slot. -/
theorem endpointHeadsWakeable_of_agreeOffSchedContexts {st st' : SystemState}
    (h : endpointHeadsWakeable st) (hA : objectsAgreeOffSchedContexts st' st)
    (hC : ∀ d, st'.scheduler.currentOnCore d = st.scheduler.currentOnCore d) :
    endpointHeadsWakeable st' := by
  intro epId ep hEp r hr
  rw [hA.getEndpoint?] at hEp
  obtain ⟨hN, hB⟩ := h epId ep hEp r hr
  exact ⟨fun d => by rw [hC d]; exact hN d, fun tcb hT => hB tcb (by rw [← hA.getTcb?]; exact hT)⟩

/-- The wait rings read threads, endpoints and notifications alone. -/
theorem waitRingsConsistent_of_agreeOffSchedContexts {st st' : SystemState}
    (h : waitRingsConsistent st) (hA : objectsAgreeOffSchedContexts st' st) :
    waitRingsConsistent st' := by
  have hNot : ∀ o : KernelObject, o.isRingHolder → ∀ sc, o ≠ .schedContext sc := by
    intro o ho sc e; subst e; exact ho
  refine waitRingsConsistent_of_tcbLinkFrame h ?_ ?_ ?_ ?_
  · intro k o hk hH; exact (hA k o (hNot o hH)).mp hk
  · intro k o hk hH; exact (hA k o (hNot o hH)).mpr hk
  · intro k ty hk
    exact ⟨ty, (hA k _ (fun _ e => KernelObject.noConfusion e)).mpr hk, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  · intro k tx hk
    exact ⟨tx, (hA k _ (fun _ e => KernelObject.noConfusion e)).mp hk, rfl, rfl, rfl, rfl⟩

/-- The context a delivered timeout fault charges is found. -/
theorem timeoutTickDelivered?_schedContext {st st2 : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} {scId : SchedContextId}
    (h : timeoutTickDelivered? st c tid scId = some st2) :
    ∃ sc, st.getSchedContext? scId = some sc := by
  unfold timeoutTickDelivered? at h
  split at h
  · cases h
  · exact ⟨_, ‹_›⟩

/-- **The fault arm is a kernel entry**: the charge and placement, the fault
Call that lends nothing, the woken handler's frame staged and the fault
recorded.  The thread is core `c`'s current one, no idle thread, and the
context its binding names. -/
theorem timeoutTickDelivered?_runQueueEntryStage {st st2 : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} {scId : SchedContextId} {tcb : TCB}
    (h : timeoutTickDelivered? st c tid scId = some st2) (E : EntryPremises st)
    (hCur : st.scheduler.currentOnCore c = some tid) (hNI : isIdleThreadId tid = false)
    (hT : st.getTcb? tid = some tcb) (hB : tcb.schedContextBinding.scId? = some scId) :
    SystemState.RunQueueEntryStage st st2 := by
  obtain ⟨sc, hSc⟩ := timeoutTickDelivered?_schedContext h
  obtain ⟨f, fctx, tgt, st', summary, sgi?, -, hC, rfl⟩ := timeoutTickDelivered?_some h
  have hP := E.placeable c tid tcb scId sc hCur hT hB hSc
  have s1 := timeoutChargeState_runQueueStage hSc (by rw [hP.1]; rfl) hP.2
  have hA := timeoutChargeState_agreeOffSchedContexts st c scId E.objInv
  have hCX := fun d => timeoutChargeState_currentOnCore st c d scId
  have s2 := endpointCallWithCapsOnCore_runQueueEntryStage tgt.endpoint tid
    (SendPayload.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c (timeoutChargeState st c scId)
    (endpointHeadsWakeable_of_agreeOffSchedContexts (endpointHeadsWakeable_of E.dequeued E.queueHeads)
      hA hCX)
    (waitRingsConsistent_of_agreeOffSchedContexts E.rings hA)
    (fun x hx => E.dequeued.unqueued hCur ((hA _ _ (fun _ e => KernelObject.noConfusion e)).mp hx))
    (by rw [hCX]; exact hCur) hNI
  rw [hC] at s2
  exact (s1.entry.trans s2).trans ((stageWokenDelivery_runQueueStage _ _ _).trans
    (recordPendingFault_runQueueStage _ _ _)).entry

end SeLe4n.Kernel

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Model.SystemState (RunQueueStage)
open SeLe4n.Kernel.Concurrency (CoreId SgiKind numCores)

/-- **Core `c`'s tick with the timeout fault is a kernel entry**: the plain tick,
or the fault arm, the drain and the core's successor. -/
theorem timerTickTimeoutOnCore_runQueueEntryStage (ctx : LabelingContext) (st : SystemState)
    (c : CoreId) (E : EntryPremises st) (hRef : st.releaseQueueRefined)
    (hBi : schedContextBindingBidirectional st)
    (hAff : ∀ d, replenishQueueAffinityConsistentOnCore st d) :
    SystemState.RunQueueEntryStage st (timerTickTimeoutOnCore ctx st c) := by
  rcases timerTickTimeoutOnCore_cases ctx st c with h | ⟨tid, scId, st2, hD, hT, h⟩ <;> rw [h]
  · exact timerTickOnCore_runQueueEntryStage st c
      (timerTickOnCorePrepared_currentContextPlaceableOnCore st c E.objInv hRef E.dequeued hBi hAff)
  · obtain ⟨hCur, hNI, tcb, -, hTcb, hB, -⟩ := timeoutFaultDueOnCore_some hD
    exact ((timeoutTickDelivered?_runQueueEntryStage hT E hCur hNI hTcb hB).trans
      (processReplenishmentsDueOnCore_runQueueStage st2 c st2.machine.timer).entry).trans
      (scheduleLocalSuccessorFrom_runQueueEntryStage _ _ c)

/-- The clock's advance keeps the entry premises. -/
theorem EntryPremises.clocked {st : SystemState} (E : EntryPremises st) (c : CoreId) :
    EntryPremises (tickClockedState st c) :=
  E.of_ipcFrame
    (by unfold tickClockedState; split
        · exact RunQueueStage.of_frame rfl rfl rfl
        · exact RunQueueStage.refl _)
    (IpcFrame.of_frame (tickClockedState_objects st c)
      (fun _ => by rw [tickClockedState_scheduler]))

/-- **The per-core timer step with the timeout fault is a kernel entry**: the
boot core's clock, the tick, the domain accounting. -/
theorem perCoreTimerTickTimeoutStep_runQueueEntryStage (ctx : LabelingContext) (st : SystemState)
    (coreId : UInt64) (E : EntryPremises st) (hRef : st.releaseQueueRefined)
    (hBi : schedContextBindingBidirectional st)
    (hAff : ∀ d, replenishQueueAffinityConsistentOnCore st d) :
    SystemState.RunQueueEntryStage st (perCoreTimerTickTimeoutStep ctx st coreId).1 := by
  by_cases hc : coreId.toNat < numCores
  · rw [perCoreTimerTickTimeoutStep_state ctx st coreId hc]
    have hClk : RunQueueStage st (tickClockedState st ⟨coreId.toNat, hc⟩) := by
      unfold tickClockedState; split
      · exact RunQueueStage.of_frame rfl rfl rfl
      · exact RunQueueStage.refl _
    have hCRef : (tickClockedState st ⟨coreId.toNat, hc⟩).releaseQueueRefined := by
      unfold tickClockedState; split <;> exact hRef
    have hCBi : schedContextBindingBidirectional (tickClockedState st ⟨coreId.toNat, hc⟩) := by
      unfold tickClockedState; split <;> exact hBi
    have hCAff : ∀ d, replenishQueueAffinityConsistentOnCore
        (tickClockedState st ⟨coreId.toNat, hc⟩) d := by
      unfold tickClockedState; split <;> exact hAff
    exact (hClk.entry.trans (timerTickTimeoutOnCore_runQueueEntryStage ctx _ _
      (E.clocked _) hCRef hCBi hCAff)).trans
      (scheduleDomainOnCore_runQueueEntryStage (scheduleDomainOnCore_eq_state _ _))
  · rw [perCoreTimerTickTimeoutStep_invalid_core ctx st coreId hc]
    exact (RunQueueStage.refl _).entry

/-- **The timer entry's committed state keeps the agreement**: the trap-frame
save, the tick with the timeout fault, the residency settlement and the ledger
drains.  The tick reads the placement invariants at the state it runs from, the
saved one. -/
theorem perCoreTimerTickEntryState_runQueueEntryStage (lctx : LabelingContext) (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState)
    (E : EntryPremises st)
    (hRef : (Concurrency.saveCapturedTrapFrameAt st coreId frame).releaseQueueRefined)
    (hBi : schedContextBindingBidirectional (Concurrency.saveCapturedTrapFrameAt st coreId frame))
    (hAff : ∀ d, replenishQueueAffinityConsistentOnCore
      (Concurrency.saveCapturedTrapFrameAt st coreId frame) d) :
    SystemState.RunQueueEntryStage st (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        ((timerTickTimeoutBracket lctx coreId).run
          (Concurrency.saveCapturedTrapFrameAt st coreId frame)).2 coreId) coreId))) :=
  have hS := saveCapturedTrapFrameAt_runQueueStage st coreId frame
  ((hS.entry.trans (perCoreTimerTickTimeoutStep_runQueueEntryStage lctx _ coreId
    (E.of_ipcFrame hS (saveCapturedTrapFrameAt_ipcFrame st coreId frame)) hRef hBi hAff)).trans
    ((settleThenActivateAt_runQueueEntryStage _ coreId).trans (clearLedgers_runQueueStage _).entry))

/-- The timer entry's committed state, written once for the claims below. -/
noncomputable abbrev timerEntryState (lctx : LabelingContext) (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState) : SystemState :=
  Architecture.clearIcacheMaintenance
    (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
      ((timerTickTimeoutBracket lctx coreId).run
        (Concurrency.saveCapturedTrapFrameAt st coreId frame)).2 coreId) coreId))

/-- **The timer entry keeps the refill state sound** — the drain's refills and
re-placements, the charge with its postpone, and the timeout fault's charge and
placement. -/
theorem perCoreTimerTickEntryState_preserves_refillsSound (lctx : LabelingContext) (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState)
    (E : EntryPremises st) (hRel : st.releaseQueueRefined) (hS : st.refillsSound)
    (hRef' : (Concurrency.saveCapturedTrapFrameAt st coreId frame).releaseQueueRefined)
    (hBi' : schedContextBindingBidirectional (Concurrency.saveCapturedTrapFrameAt st coreId frame))
    (hAff' : ∀ d, replenishQueueAffinityConsistentOnCore
      (Concurrency.saveCapturedTrapFrameAt st coreId frame) d) :
    (timerEntryState lctx coreId frame st).refillsSound :=
  (perCoreTimerTickEntryState_runQueueEntryStage lctx coreId frame st E hRef' hBi' hAff').refillsSound
    E.objInv E.refined hRel hS

/-- **The timer entry keeps the yield link in agreement.** -/
theorem perCoreTimerTickEntryState_preserves_yieldLinksAgree (lctx : LabelingContext)
    (coreId : UInt64) (frame : Option Architecture.InFlightContext) (st : SystemState)
    (E : EntryPremises st) (hY : st.yieldLinksAgree)
    (hRef' : (Concurrency.saveCapturedTrapFrameAt st coreId frame).releaseQueueRefined)
    (hBi' : schedContextBindingBidirectional (Concurrency.saveCapturedTrapFrameAt st coreId frame))
    (hAff' : ∀ d, replenishQueueAffinityConsistentOnCore
      (Concurrency.saveCapturedTrapFrameAt st coreId frame) d) :
    (timerEntryState lctx coreId frame st).yieldLinksAgree :=
  (perCoreTimerTickEntryState_runQueueEntryStage lctx coreId frame st E hRef' hBi' hAff'
    ).yieldLinksAgree E.objInv E.refined hY

/-- **The timer entry keeps the notification link in agreement.** -/
theorem perCoreTimerTickEntryState_preserves_notificationLinksAgree (lctx : LabelingContext)
    (coreId : UInt64) (frame : Option Architecture.InFlightContext) (st : SystemState)
    (E : EntryPremises st) (hY : notificationLinksAgree st)
    (hRef' : (Concurrency.saveCapturedTrapFrameAt st coreId frame).releaseQueueRefined)
    (hBi' : schedContextBindingBidirectional (Concurrency.saveCapturedTrapFrameAt st coreId frame))
    (hAff' : ∀ d, replenishQueueAffinityConsistentOnCore
      (Concurrency.saveCapturedTrapFrameAt st coreId frame) d) :
    notificationLinksAgree (timerEntryState lctx coreId frame st) :=
  (perCoreTimerTickEntryState_runQueueEntryStage lctx coreId frame st E hRef' hBi' hAff'
    ).notificationLinksAgree E.objInv E.refined hY

end SeLe4n.Kernel
