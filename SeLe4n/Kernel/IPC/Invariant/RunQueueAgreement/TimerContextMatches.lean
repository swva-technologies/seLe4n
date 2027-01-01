/-
Copyright (c) 2026 seLe4n contributors. All rights reserved.
Released under GPL-3.0-or-later license as described in the file LICENSE.
-/
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.OffCoreContextMatches

/-!
# Every other core's bank matches its current thread after the timer entry

WS-ZA ZA6.28.  The timer entry's tick writes the saved registers of no thread
current on another core: the clock advance writes no object, the replenishment
drain writes scheduling contexts, release links and run-queue links, the charge
rewrites the ticking core's current thread with its registers; the scheduling
point and the domain step save only the ticking core's outgoing thread.  With
the banks' cross-core frame (`stepCovers`), every other core's bank keeps
matching its current thread (`perCoreTimerTickEntryState_preserves_contextMatchesCurrentOffCore`).
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)
open SeLe4n.Kernel.CoreDispatch
open SeLe4n.Model.SystemState (RunQueueStage)

/-! ## The drain -/

/-- One due replenishment writes no saved register: the refill rewrites a
scheduling context, the wake writes run-queue links, and the key hook writes
flags. -/
theorem processOneReplenishmentOnCore_savedRegs (st : SystemState) (c : CoreId)
    (scId : SeLe4n.SchedContextId) (now : UInt64) (hInv : st.objects.invExt) (t : SeLe4n.ThreadId) :
    (processOneReplenishmentOnCore st c scId now).savedRegs t = st.savedRegs t := by
  have hR : (refillSchedContext st scId now).savedRegs t = st.savedRegs t := by
    unfold SystemState.savedRegs; rw [refillSchedContext_getTcb?_eq st scId now hInv]
  have hRI := refillSchedContext_preserves_objects_invExt st scId now hInv
  unfold processOneReplenishmentOnCore
  rw [show (markRefillKeyChange st (refillWakeOnCore st c scId now) scId).savedRegs t =
      (refillWakeOnCore st c scId now).savedRegs t by
    unfold SystemState.savedRegs SystemState.getTcb?; rw [markRefillKeyChange_objects]]
  unfold refillWakeOnCore
  dsimp only
  split
  · rename_i w _
    split
    · exact hR
    · have hW := (savedRegsUnwritten.of_wakeThread (refillSchedContext st scId now) w c hRI).savedRegs_eq t
      exact (show _ = (wakeThread (refillSchedContext st scId now) w c).1.savedRegs t from rfl).trans
        (hW.trans hR)
  · exact hR

/-- **The drain writes no saved register.** -/
theorem processReplenishmentsDueOnCore_savedRegs (st : SystemState) (c : CoreId) (now : UInt64)
    (hInv : st.objects.invExt) (t : SeLe4n.ThreadId) :
    (processReplenishmentsDueOnCore st c now).savedRegs t = st.savedRegs t := by
  simp only [processReplenishmentsDueOnCore]
  refine (drainDueOnCore_induction
    (fun s => s.objects.invExt ∧ s.savedRegs t = st.savedRegs t) c now
    (fun s scId h => ⟨processOneReplenishmentOnCore_preserves_objects_invExt s c scId now h.1,
      (processOneReplenishmentOnCore_savedRegs s c scId now h.1 t).trans h.2⟩)
    (fun s scId h => ⟨SystemState.releasePlace_objects_invExt s c scId h.1, by
      refine Eq.trans ?_ h.2
      unfold SystemState.savedRegs
      rw [(SystemState.releasePlace_agree s c scId).getTcb? t]⟩)
    _ st ⟨hInv, rfl⟩).2

/-- The prepared tick state writes no saved register. -/
theorem timerTickOnCorePrepared_savedRegs (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) (t : SeLe4n.ThreadId) :
    (timerTickOnCorePrepared st c).savedRegs t = st.savedRegs t := by
  unfold timerTickOnCorePrepared
  exact processReplenishmentsDueOnCore_savedRegs st c _ hInv t

/-! ## The charge -/

/-- The spend writes no saved register: a scheduling context, its release
place and the run queue's links. -/
theorem spendBudgetOnCore_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop} (st : SystemState)
    (c : CoreId) (tid : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (sc : SchedContext)
    (hSc : st.getSchedContext? scId = some sc) (start ticks : UInt64) (hInv : st.objects.invExt) :
    savedRegsKeptExcept W st (spendBudgetOnCore st c tid scId sc hSc start ticks) := by
  unfold spendBudgetOnCore
  dsimp only
  refine savedRegsKeptExcept.trans ?_
    (.of_runLinks (SystemState.runEnqueueOnCore_objectsAgreeOffRunLinks _ _ _ _))
  refine savedRegsKeptExcept.trans ?_ (replenishOnCore_savedRegsKeptExcept _ _ _)
  exact savedRegsKeptExcept.rewriteObject_notTcb _ hInv (fun x hx => by
    rw [(SystemState.getSchedContext?_eq_some_iff st _ sc).mp hSc] at hx; cases hx)
    (fun x hx => by cases hx)

/-- **The exhausting charge writes no saved register**: the spend writes none,
and the key-change mark writes the scheduler alone. -/
theorem budgetExhaustOnCore_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop} (st : SystemState)
    (c : CoreId) (tid : SeLe4n.ThreadId) (preKey : SeLe4n.Priority × SeLe4n.DomainId)
    (scId : SchedContextId) (sc : SchedContext) (hSc : st.getSchedContext? scId = some sc)
    (ticks : UInt64) (hInv : st.objects.invExt) :
    savedRegsKeptExcept W st (budgetExhaustOnCore st c tid preKey scId sc hSc ticks) :=
  (spendBudgetOnCore_savedRegsKeptExcept st c tid scId sc hSc
    (timeSub st.machine.timer ticks) ticks hInv).trans
    (.of_objects_eq (markKeyChangeFor_objects _ tid preKey))

/-- **The charge writes the charged thread alone**: the unbound arms rewrite
its time slice, the bound arm that leaves budget rewrites its context, and the
exhausting arm writes no saved register (`budgetExhaustOnCore_savedRegsKeptExcept`). -/
theorem timerTickBudgetOnCore_savedRegsKeptExcept (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (hTcb : st.getTcb? tid = some tcb)
    (hInv : st.objects.invExt) :
    savedRegsKeptExcept (· = tid) st (timerTickBudgetOnCore st c tid tcb hTcb).1 := by
  have hO := (SystemState.getTcb?_eq_some_iff st tid tcb).mp hTcb
  unfold timerTickBudgetOnCore
  split
  · split
    · unfold sliceExpireOnCore
      dsimp only
      refine savedRegsKeptExcept.trans ?_
        (.of_runLinks (SystemState.runEnqueueOnCore_objectsAgreeOffRunLinks _ _ _ _))
      exact savedRegsKeptExcept.rewriteObject_tcb (SystemState.rewriteAdmissible_tcb hTcb _) hInv hO rfl
    · exact .rewriteObject_tcb (SystemState.rewriteAdmissible_tcb hTcb _) hInv hO rfl
  all_goals
    split
    · rename_i sc hSc _
      dsimp only
      split
      · exact budgetExhaustOnCore_savedRegsKeptExcept st c tid _ _ sc hSc 1 hInv
      · exact .rewriteObject_notTcb (SystemState.rewriteAdmissible_schedContext hSc _) hInv
          (fun x hx => by
            rw [(SystemState.getSchedContext?_eq_some_iff st _ sc).mp hSc] at hx; cases hx)
          (fun x hx => by cases hx)
    · exact .refl _

/-- **The charge moves no core's current thread.** -/
theorem timerTickBudgetOnCore_currentOnCore (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (hTcb : st.getTcb? tid = some tcb) (d : CoreId) :
    (timerTickBudgetOnCore st c tid tcb hTcb).1.scheduler.currentOnCore d =
      st.scheduler.currentOnCore d := by
  unfold timerTickBudgetOnCore
  split
  · split
    · simp [sliceExpireOnCore, SystemState.rewriteObject_scheduler]
    · simp [SystemState.rewriteObject_scheduler]
  all_goals
    split
    · dsimp only
      split
      · unfold budgetExhaustOnCore
        simp only [markKeyChangeFor_currentOnCore]
        simp [spendBudgetOnCore, replenishOnCore_currentOnCore, SystemState.rewriteObject_scheduler]
      · simp [SystemState.rewriteObject_scheduler]
    · rfl

/-! ## The tick, the domain step and the entry -/

/-- A scheduling point on a state whose current thread on `c` is the tick's. -/
private theorem rescheduleIfPendingOnCore_savedRegsKeptExcept {st s : SystemState} {c : CoreId}
    (hK : savedRegsKeptExcept (fun t => st.scheduler.currentOnCore c = some t) st s)
    (hs : s.objects.invExt) (hcur : s.scheduler.currentOnCore c = st.scheduler.currentOnCore c) :
    savedRegsKeptExcept (fun t => st.scheduler.currentOnCore c = some t) st
      (rescheduleIfPendingOnCore s c) := by
  unfold rescheduleIfPendingOnCore
  split
  · exact hK.trans ((handleRescheduleOnCoreState_savedRegsKeptExcept s c hs).mono
      fun t h => by rw [← hcur]; exact h)
  · exact hK

/-- **The tick writes the ticking core's current thread alone**: the drain
writes no saved register, the charge writes the charged thread, current on the
ticking core, and the scheduling point saves that same thread. -/
theorem timerTickOnCore_savedRegsKeptExcept (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) :
    savedRegsKeptExcept (fun t => st.scheduler.currentOnCore c = some t) st (timerTickOnCore st c) := by
  have hP := timerTickOnCorePrepared_savedRegs st c hInv
  have hPInv := timerTickOnCorePrepared_objects_invExt st c hInv
  have hPcur : (timerTickOnCorePrepared st c).scheduler.currentOnCore c =
      st.scheduler.currentOnCore c := by
    unfold timerTickOnCorePrepared
    rw [processReplenishmentsDueOnCore_currentOnCore_eq]
  have hPK : savedRegsKeptExcept (fun t => st.scheduler.currentOnCore c = some t) st
      (timerTickOnCorePrepared st c) := .of_eq hP
  have hCharge : ∀ tid tcb (hTcb : (timerTickOnCorePrepared st c).getTcb? tid = some tcb) st3 b,
      (timerTickOnCorePrepared st c).scheduler.currentOnCore c = some tid →
      timerTickBudgetOnCore (timerTickOnCorePrepared st c) c tid tcb hTcb = (st3, b) →
      savedRegsKeptExcept (fun t => st.scheduler.currentOnCore c = some t) st st3 ∧
        st3.objects.invExt ∧ st3.scheduler.currentOnCore c = st.scheduler.currentOnCore c := by
    intro tid tcb hTcb st3 b hCur hb
    have hK := timerTickBudgetOnCore_savedRegsKeptExcept _ c tid tcb hTcb hPInv
    have hC := timerTickBudgetOnCore_currentOnCore _ c tid tcb hTcb c
    rw [hb] at hK hC
    refine ⟨hPK.trans (hK.mono fun t (ht : t = tid) => by rw [← hPcur, ht]; exact hCur),
      timerTickBudgetOnCore_preserves_objects_invExt _ c tid tcb st3 b hPInv hb, hC.trans hPcur⟩
  rcases timerTickOnCore_cases st c with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨tid, tcb, hTcb, st3, hCur, _, hb, h⟩ |
      ⟨tid, tcb, hTcb, st3, hCur, _, hb, h⟩ <;> rw [h]
  · exact rescheduleIfPendingOnCore_savedRegsKeptExcept hPK hPInv hPcur
  · exact rescheduleIfPendingOnCore_savedRegsKeptExcept hPK hPInv hPcur
  · obtain ⟨hK, hI, hC⟩ := hCharge tid tcb hTcb st3 true hCur hb
    exact hK.trans ((scheduleEffectiveOnCore_savedRegsKeptExcept hI
      (scheduleEffectiveOnCore_eq_state st3 c)).mono fun t ht => by rw [← hC]; exact ht)
  · obtain ⟨hK, hI, hC⟩ := hCharge tid tcb hTcb st3 false hCur hb
    exact rescheduleIfPendingOnCore_savedRegsKeptExcept hK hI hC

/-- **The domain switch writes the outgoing thread alone** and leaves the core
idle or as it was. -/
theorem switchDomainOnCoreState_savedRegsKeptExcept (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) :
    savedRegsKeptExcept (fun t => st.scheduler.currentOnCore c = some t) st
        (switchDomainOnCoreState st c) ∧
      ∀ t, (switchDomainOnCoreState st c).scheduler.currentOnCore c = some t →
        st.scheduler.currentOnCore c = some t := by
  cases hcase : st.scheduler.domainSchedule.toList with
  | nil => rw [switchDomainOnCoreState_nil st c hcase]; exact ⟨.refl _, fun _ h => h⟩
  | cons hd tl =>
    rw [switchDomainOnCoreState_cons st c hd tl hcase]
    refine ⟨((saveOutgoingContextOnCore_savedRegsKeptExcept st c hInv).trans
      (.of_runLinks (requeueOutgoingOnCore_objectsAgreeOffRunLinks st c))).trans
      (.of_objects_eq rfl), fun t h => ?_⟩
    simp at h

/-- **The domain step writes the outgoing thread alone**: the boundary's switch
saves it, and the scheduling point after it saves the thread current then,
the same one or none. -/
theorem scheduleDomainOnCoreState_savedRegsKeptExcept (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) :
    savedRegsKeptExcept (fun t => st.scheduler.currentOnCore c = some t) st
      (scheduleDomainOnCoreState st c) := by
  unfold scheduleDomainOnCoreState
  split
  · exact .refl _
  · split
    · obtain ⟨hK, hC⟩ := switchDomainOnCoreState_savedRegsKeptExcept st c hInv
      exact hK.trans ((scheduleEffectiveOnCore_savedRegsKeptExcept
        (switchDomainOnCore_preserves_objects_invExt st c _ hInv (switchDomainOnCore_eq_state st c))
        (scheduleEffectiveOnCore_eq_state _ c)).mono hC)
    · exact .of_objects_eq rfl

/-- **The timeout fault's delivery writes only the woken handler**: the charge
writes a scheduling context and its release place, the fault Call writes no
saved register (a fault sender keeps its context, `SendPayload.rewindsCaller`),
the handler's frame is the endpoint's receive head, which `hHead` gives free at
`base`, and the fault record writes a pending fault. -/
theorem timeoutTickDelivered?_savedRegsWrittenFree {e : CoreId} {base st st2 : SystemState}
    {c : CoreId} {tid : SeLe4n.ThreadId} {scId : SchedContextId}
    (h : timeoutTickDelivered? st c tid scId = some st2) (hInv : st.objects.invExt)
    (hHead : ∀ ep t, (st.getEndpoint? ep).bind (·.recvHead) = some t → offCoreFree e base t) :
    savedRegsWrittenFree e base st st2 := by
  obtain ⟨f, fctx, tgt, st', summary, sgi?, -, hC, rfl⟩ := timeoutTickDelivered?_some h
  have hA := timeoutChargeState_agreeOffSchedContexts st c scId hInv
  have hI0 := timeoutChargeState_objects_invExt st c scId hInv
  have k0 : savedRegsKeptExcept (fun _ => False) st (timeoutChargeState st c scId) :=
    .of_eq fun t => by unfold SystemState.savedRegs; rw [hA.getTcb?]
  obtain ⟨k1, i1⟩ := endpointCallWithCapsOnCore_savedRegsKept tgt.endpoint tid
    (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c hI0
  rw [hC] at k1 i1
  have u1 : savedRegsUnwritten (timeoutChargeState st c scId) st' :=
    ⟨k1.mono fun _ h => absurd h.2 (by simp [SendPayload.rewindsCaller]), i1⟩
  obtain ⟨w, i⟩ := stageWokenDelivery_savedRegsWrittenFree (e := e) (base := base)
    (w := ((timeoutChargeState st c scId).getEndpoint? tgt.endpoint).bind (·.recvHead))
    summary.capInfo i1 (fun t ht => hHead tgt.endpoint t (by rwa [hA.getEndpoint?] at ht))
  exact (((savedRegsWrittenFree.of_kept k0 fun _ h => h.elim).trans u1.writtenFree).trans w).trans
    (.of_kept (recordPendingFault_savedRegsKeptExcept _ tid _ i) fun _ h => h.elim)

/-- **The tick with the timeout fault writes the saved registers of no thread
current on another core**: the plain tick writes the ticking core's current
thread alone; the fault arm writes the woken handler, blocked at the tick's
start and so free of every core, the drain writes none, and the successor saves
none, the delivery having vacated the core. -/
theorem timerTickTimeoutOnCore_currentSavedRegsKeptOffCore (ctx : LabelingContext)
    (st : SystemState) (c : CoreId) (E : EntryPremises st) (hRT : st.residentsHaveTcbs)
    (hBNR : st.blockedNotResident) (hBi : schedContextBindingBidirectional st) :
    currentSavedRegsKeptOffCore c st (timerTickTimeoutOnCore ctx st c) := by
  have hInv := E.objInv
  rcases timerTickTimeoutOnCore_cases ctx st c with hE | ⟨tid, scId, st2, hDue, hT, hE⟩ <;>
    rw [hE]
  · exact currentSavedRegsKeptOffCore_of_current (timerTickOnCore_savedRegsKeptExcept _ c hInv)
      (currentsUnique_of_dequeuedUnique E.dequeued)
      (timerTickOnCore_stepCovers st c hInv hBi E.dequeued).currentKept
  · obtain ⟨hCur, -, tcb, -, hTcb, hB, -⟩ := timeoutFaultDueOnCore_some hDue
    obtain ⟨h2, hI2, hB2⟩ := timeoutTickDelivered?_stepCovers hT hTcb hB hInv hBi
      (fun c' _ _ => E.dequeued.not_queued hCur c')
    have hD1 : savedRegsKeptOffCore c st st2 :=
      (timeoutTickDelivered?_savedRegsWrittenFree hT hInv fun _ _ ht =>
        offCoreFree_of_receiveHead E.dequeued E.queueHeads hRT hBNR ht).census
        h2.currentKept h2.residentKept
    obtain ⟨hP, -⟩ := timerTickOnCorePrepared_stepCovers st2 c hI2 hB2
    have hPI := timerTickOnCorePrepared_objects_invExt st2 c hI2
    have hSucc := scheduleLocalSuccessorFrom_stepCovers c (some tid) _ hPI
    have hV : (timerTickOnCorePrepared st2 c).scheduler.currentOnCore c = none := by
      unfold timerTickOnCorePrepared
      rw [processReplenishmentsDueOnCore_currentOnCore_eq]
      exact timeoutTickDelivered?_vacates hT hInv hCur
    refine currentSavedRegsKeptOffCore_trans (currentSavedRegsKeptOffCore_trans
      (currentSavedRegsKeptOffCore_of_savedRegsKeptOffCore hD1)
      (currentSavedRegsKeptOffCore_of_eq (timerTickOnCorePrepared_savedRegs st2 c hI2))
      hP.currentKept) ?_ hSucc.currentKept
    refine currentSavedRegsKeptOffCore_of_eq fun t => ?_
    generalize timerTickOnCorePrepared st2 c = D at hPI hV ⊢
    unfold CoreDispatch.scheduleLocalSuccessorFrom
    split
    · split
      · rename_i st'' hR
        rw [handleRescheduleSgiOnCore_eq_state] at hR
        cases hR
        exact handleRescheduleOnCoreState_savedRegsKeptExcept D c hPI t (by rw [hV]; simp)
      · rfl
    · rfl

/-- **The timer step with the timeout fault writes the saved registers of no
thread current on another core**: the clock advance writes none, the tick
(`timerTickTimeoutOnCore_currentSavedRegsKeptOffCore`) and the domain step
each write the ticking core's current thread at their start, or a thread free
of every core. -/
theorem perCoreTimerTickTimeoutPost_currentSavedRegsKeptOffCore (ctx : LabelingContext)
    (S : SystemState) (c : CoreId) (E : EntryPremises S) (hRT : S.residentsHaveTcbs)
    (hBNR : S.blockedNotResident) (hRef : S.releaseQueueRefined)
    (hBi : schedContextBindingBidirectional S)
    (hAff : ∀ d, replenishQueueAffinityConsistentOnCore S d) :
    currentSavedRegsKeptOffCore c S
      (scheduleDomainOnCoreState (timerTickTimeoutOnCore ctx (tickClockedState S c) c) c) := by
  have hInv := E.objInv
  have hClk : RunQueueStage S (tickClockedState S c) := by
    unfold tickClockedState; split
    · exact RunQueueStage.of_frame rfl rfl rfl
    · exact RunQueueStage.refl _
  have hKInv : (tickClockedState S c).objects.invExt := by rw [tickClockedState_objects]; exact hInv
  have hKRef : (tickClockedState S c).releaseQueueRefined := by
    unfold tickClockedState; split <;> exact hRef
  have hKBi : schedContextBindingBidirectional (tickClockedState S c) := by
    unfold tickClockedState; split <;> exact hBi
  have hKAff : ∀ d, replenishQueueAffinityConsistentOnCore (tickClockedState S c) d := by
    unfold tickClockedState; split <;> exact hAff
  have EK := E.clocked c
  have hKRT : (tickClockedState S c).residentsHaveTcbs :=
    ResidentsHaveTcbs.of_kept hRT (tickClockedState_residentCode S c)
      (fun t ht => by unfold SystemState.getTcb? at ht ⊢; rw [tickClockedState_objects]; exact ht)
  have hKBNR : (tickClockedState S c).blockedNotResident :=
    BlockedNotResident.of_frame hBNR
      (fun d tid hR => by
        simp only [MachineState.residentOnCore, tickClockedState_residentCode] at hR ⊢; exact hR)
      (fun tid t' hT' => ⟨t', by
        unfold SystemState.getTcb? at hT' ⊢
        rw [tickClockedState_objects] at hT'
        exact hT', rfl⟩)
  obtain ⟨hCovT, hTInv⟩ := timerTickTimeoutOnCore_stepCovers ctx _ c hKInv hKBi EK.dequeued
  have hCovD := scheduleDomainOnCoreState_stepCovers c _ hTInv
  have Stg := hClk.entry.trans (timerTickTimeoutOnCore_runQueueEntryStage ctx _ c EK hKRef hKBi
    hKAff)
  have hUT := currentsUnique_of_dequeuedUnique
    (Stg.2 hInv E.refined (Stg.1.links hInv E.refined).2 E.dequeued)
  have h0 : currentSavedRegsKeptOffCore c S (tickClockedState S c) :=
    currentSavedRegsKeptOffCore_of_eq fun t => by
      unfold SystemState.savedRegs SystemState.getTcb?; rw [tickClockedState_objects]
  have h1 := timerTickTimeoutOnCore_currentSavedRegsKeptOffCore ctx _ c EK hKRT hKBNR hKBi
  have h2 := currentSavedRegsKeptOffCore_of_current
    (scheduleDomainOnCoreState_savedRegsKeptExcept _ c hTInv) hUT hCovD.currentKept
  exact currentSavedRegsKeptOffCore_trans (currentSavedRegsKeptOffCore_trans h0 h1 hCovT.currentKept)
    h2 hCovD.currentKept

section
attribute [local irreducible] contextMatchesCurrentOnCore

/-- WS-ZA ZA6.28, WS-SX SX69.1: **the timer entry keeps every other core's bank
match**: the save, the timer step with its timeout fault
(`perCoreTimerTickTimeoutStep_stepCovers`,
`perCoreTimerTickTimeoutPost_currentSavedRegsKeptOffCore`), the settle and the
activation.  The tick reads the placement invariants at the saved state, as its
run-queue agreement does (`perCoreTimerTickEntryState_runQueueEntryStage`). -/
theorem perCoreTimerTickEntryState_preserves_contextMatchesCurrentOffCore (lctx : LabelingContext)
    (coreId : UInt64) (c : CoreId) (hc : Concurrency.coreIdOfUInt64? coreId = some c)
    (frame : Option Architecture.InFlightContext) (st : SystemState) (E : EntryPremises st)
    (hRT : st.residentsHaveTcbs) (hBNR : st.blockedNotResident)
    (hN : st.currentNotResidentElsewhere)
    (hRef : (Concurrency.saveCapturedTrapFrameAt st coreId frame).releaseQueueRefined)
    (hBi : schedContextBindingBidirectional (Concurrency.saveCapturedTrapFrameAt st coreId frame))
    (hAff : ∀ d, replenishQueueAffinityConsistentOnCore
      (Concurrency.saveCapturedTrapFrameAt st coreId frame) d)
    (d : CoreId) (hd : d ≠ c) (h : contextMatchesCurrentOnCore st d) :
    contextMatchesCurrentOnCore (timerEntryState lctx coreId frame st) d := by
  obtain ⟨hlt, rfl⟩ := coreIdOfUInt64?_some hc
  have hAt : Concurrency.saveCapturedTrapFrameAt st coreId frame =
      Architecture.saveCapturedTrapFrame st ⟨coreId.toNat, hlt⟩ frame := by
    simp [Concurrency.saveCapturedTrapFrameAt, hc]
  have hSc := saveCapturedTrapFrame_contextMatchesCurrentOffCore st _ frame E.objInv
    (currentsUnique_of_dequeuedUnique E.dequeued) hN d hd h
  obtain ⟨ES, hSRT, hSBNR, -⟩ := saveCapturedTrapFrame_carriesPremises st ⟨coreId.toNat, hlt⟩
    frame E hRT hBNR hN
  have StAll := perCoreTimerTickEntryState_runQueueEntryStage lctx coreId frame st E hRef hBi hAff
  have hUf := currentsUnique_of_dequeuedUnique
    (StAll.2 E.objInv E.refined (StAll.1.links E.objInv E.refined).2 E.dequeued)
  rw [hAt] at hRef hBi hAff
  simp only [timerEntryState, activateThreadAt, CoreDispatch.settleResidencyAt,
    Concurrency.saveCapturedTrapFrameAt, hc] at hUf ⊢
  generalize Architecture.saveCapturedTrapFrame st ⟨coreId.toNat, hlt⟩ frame = S
    at hSc ES hSRT hSBNR hRef hBi hAff hUf
  have hP : ((timerTickTimeoutBracket lctx coreId).run S).2 =
      scheduleDomainOnCoreState (timerTickTimeoutOnCore lctx (tickClockedState S ⟨coreId.toNat, hlt⟩)
        ⟨coreId.toNat, hlt⟩) ⟨coreId.toNat, hlt⟩ :=
    perCoreTimerTickTimeoutStep_state lctx S coreId hlt
  rw [hP] at hUf ⊢
  have hCov := perCoreTimerTickTimeoutStep_stepCovers lctx S coreId hlt ES.objInv hBi ES.dequeued
  rw [perCoreTimerTickTimeoutStep_state lctx S coreId hlt] at hCov
  have hS := perCoreTimerTickTimeoutPost_currentSavedRegsKeptOffCore lctx S ⟨coreId.toNat, hlt⟩ ES
    hSRT hSBNR hRef hBi hAff
  have hI : (scheduleDomainOnCoreState (timerTickTimeoutOnCore lctx
      (tickClockedState S ⟨coreId.toNat, hlt⟩) ⟨coreId.toNat, hlt⟩) ⟨coreId.toNat, hlt⟩).objects.invExt :=
    scheduleDomainOnCore_preserves_objects_invExt _ ⟨coreId.toNat, hlt⟩ _
      (timerTickTimeoutOnCore_objects_invExt lctx (tickClockedState S ⟨coreId.toNat, hlt⟩) _
        (by rw [tickClockedState_objects]; exact ES.objInv))
      (scheduleDomainOnCore_eq_state _ _)
  exact contextMatchesCurrentOnCore_clearLedgers
    (settleThenActivateOnCore_contextMatchesCurrentOffCore hCov hS hI
      (hUf.of_scheduler (by simp [Architecture.clearIcacheMaintenance,
        Architecture.clearPhysicalWrites])) d hd hSc)

end

end SeLe4n.Kernel
