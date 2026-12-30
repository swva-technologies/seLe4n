/-
Copyright (c) 2026 seLe4n contributors. All rights reserved.
Released under GPL-3.0-or-later license as described in the file LICENSE.
-/
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.CurrentNotResidentElsewhere
import SeLe4n.Kernel.Architecture.TrapFrameSaveInvariant
import SeLe4n.Kernel.ContextLenders.Entry

/-!
# The executing core's bank is its current thread's context after the settle

WS-ZA ZA6.10.  The residency settle (`CoreDispatch.settleResidencyOnCore`)
can now switch the executing core to its idle thread, when its chosen thread is
still resident on another core, and raise another core's reschedule flag.  This
module proves the settle keeps `contextMatchesCurrentOnCore` on the executing
core — the switch establishes the match, the vacating fallback leaves no
current thread, and the record and the poke touch neither the bank nor the
store — and composes it with the save, the step and the activation into the
entry-level theorems for the timer, reschedule and FP/SIMD entries.

WS-ZA ZA6.12 adds the fault and unknown-syscall entries.  Their shared delivery
writes saved registers (the faulting thread's spilled window, the woken
handler's return frame), but it vacates the executing core and makes no thread
current on any core (`faultDeliveredState_vacates`), so the successor's switch
establishes the match whatever those writes held.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)
open SeLe4n.Kernel.CoreDispatch

/-- The vacated core's dispatch keeps the core's match. -/
theorem dispatchVacatedCore_preserves_contextMatchesCurrentOnCore (st : SystemState)
    (c : CoreId) (hInv : st.objects.invExt) (h : contextMatchesCurrentOnCore st c) :
    contextMatchesCurrentOnCore (dispatchVacatedCore st c) c := by
  unfold dispatchVacatedCore
  split
  · exact h
  · split
    · rename_i st' hR
      exact handleRescheduleSgiOnCore_preserves_contextMatchesCurrentOnCore st c st' hInv h hR
    · exact h

/-- The deferral keeps the core's match: the reload makes the bank the
deferred thread's context, a switch to the idle thread then establishes the
match, and the vacating fallback leaves the core no current thread. -/
theorem deferResidentElsewhere_preserves_contextMatchesCurrentOnCore (st : SystemState)
    (c : CoreId) (hInv : st.objects.invExt) (h : contextMatchesCurrentOnCore st c) :
    contextMatchesCurrentOnCore (deferResidentElsewhere st c) c := by
  unfold deferResidentElsewhere
  split
  · rename_i tid hC
    split
    · dsimp only
      have hI : (restoreIncomingContextOnCore st c tid).objects.invExt := by
        rw [restoreIncomingContextOnCore_objects]; exact hInv
      split
      · rename_i st' hS
        refine switchToThreadOnCore_establishes_contextMatchesCurrentOnCore _ c _ st' hI ?_ hS
        unfold contextMatchesCurrentOnCore
        rw [restoreIncomingContextOnCore_scheduler, hC]
        dsimp only
        rw [restoreIncomingContextOnCore_getTcb?]
        cases hT : st.getTcb? tid with
        | none => trivial
        | some tcb =>
          dsimp only
          rw [restoreIncomingContextOnCore_regsOnCore_self st c tid tcb hT]
          exact SeLe4n.RegisterFile.beq_self _
      · exact dropCurrentOnCore_contextMatchesCurrentOnCore _ c
    · exact h
  · exact h

/-- **The settle keeps the executing core's bank its current thread's
context.** -/
theorem settleResidencyOnCore_preserves_contextMatchesCurrentOnCore (st : SystemState)
    (c : CoreId) (hInv : st.objects.invExt) (h : contextMatchesCurrentOnCore st c) :
    contextMatchesCurrentOnCore (settleResidencyOnCore st c) c := by
  have hY := deferResidentElsewhere_preserves_contextMatchesCurrentOnCore _ c
    (dispatchVacatedCore_preserves_objects_invExt c st hInv)
    (dispatchVacatedCore_preserves_contextMatchesCurrentOnCore st c hInv h)
  have key : ∀ (Y : SystemState) (o n : UInt64), contextMatchesCurrentOnCore Y c →
      contextMatchesCurrentOnCore
        (pokeReleasedResident (writeResidentCode Y c n) c o n) c := by
    intro Y o n hY'
    refine (contextMatchesCurrentOnCore_frame ?_ ?_ ?_).mpr hY'
    · rw [pokeReleasedResident_scheduler]; rfl
    · rw [pokeReleasedResident_machine]; rfl
    · rw [pokeReleasedResident_objects]; rfl
  rw [settleResidencyOnCore_eq_impl]
  unfold settleResidencyOnCoreImpl
  generalize deferResidentElsewhere (dispatchVacatedCore st c) c = Y at hY ⊢
  exact key Y _ _ hY

-- The link-word tests (`if k = 0` on `UInt64`) make `whnf` of a stated
-- post-state evaluate the settle and the activation over an opaque state
-- (`UInt64.decEq` through `BitVec`), so the entry theorems below keep both
-- folded; their proofs go through the step lemmas above.
attribute [local irreducible] settleResidencyOnCore activateThreadOnCore

/-- A core with no current thread matches vacuously. -/
theorem contextMatchesCurrentOnCore_of_none {st : SystemState} {c : CoreId}
    (h : st.scheduler.currentOnCore c = none) : contextMatchesCurrentOnCore st c := by
  unfold contextMatchesCurrentOnCore; rw [h]; trivial

/-- The vacated save writes the store's table invariant through. -/
theorem saveVacatedFrameOnCore_preserves_objects_invExt (st : SystemState) (c : CoreId)
    (rf saved : SeLe4n.RegisterFile) (hInv : st.objects.invExt) :
    (Architecture.saveVacatedFrameOnCore st c rf saved).objects.invExt := by
  unfold Architecture.saveVacatedFrameOnCore
  split
  · split
    · split
      · exact SystemState.updateTcb_preserves_objects_invExt _ _ _ hInv
      · exact hInv
    · exact hInv
  · exact hInv

/-- The vacated save keeps the core's match: it writes a TCB only when the core
has no current thread. -/
theorem saveVacatedFrameOnCore_preserves_contextMatchesCurrentOnCore (st : SystemState)
    (c : CoreId) (rf saved : SeLe4n.RegisterFile) (h : contextMatchesCurrentOnCore st c) :
    contextMatchesCurrentOnCore (Architecture.saveVacatedFrameOnCore st c rf saved) c := by
  cases hC : st.scheduler.currentOnCore c with
  | some tid => rw [Architecture.saveVacatedFrameOnCore_of_current st c rf saved tid hC]; exact h
  | none =>
    exact contextMatchesCurrentOnCore_of_none
      (by rw [Architecture.saveVacatedFrameOnCore_scheduler]; exact hC)

/-- The entry's save keeps the store's table invariant. -/
theorem saveCapturedTrapFrame_preserves_objects_invExt (st : SystemState) (c : CoreId)
    (frame : Option Architecture.InFlightContext) (hInv : st.objects.invExt) :
    (Architecture.saveCapturedTrapFrame st c frame).objects.invExt := by
  cases frame with
  | none => exact hInv
  | some ic =>
    exact saveVacatedFrameOnCore_preserves_objects_invExt _ c _ _
      (Architecture.saveTrapFrameOnCore_preserves_objects_invExt st c _ hInv)

/-- **The entry's save establishes the executing core's match** (or keeps it,
when it saves nothing). -/
theorem saveCapturedTrapFrame_preserves_contextMatchesCurrentOnCore (st : SystemState)
    (c : CoreId) (frame : Option Architecture.InFlightContext) (hInv : st.objects.invExt)
    (h : contextMatchesCurrentOnCore st c) :
    contextMatchesCurrentOnCore (Architecture.saveCapturedTrapFrame st c frame) c := by
  cases frame with
  | none => exact h
  | some ic =>
    exact saveVacatedFrameOnCore_preserves_contextMatchesCurrentOnCore _ c _ _
      (Architecture.saveTrapFrameOnCore_contextMatchesCurrentOnCore st c _ hInv h)

/-- The settle then the activation keep the executing core's match, and the
entry's two ledger clears write neither the bank nor the store. -/
theorem settleThenActivateOnCore_preserves_contextMatchesCurrentOnCore (M : SystemState)
    (c : CoreId) (hInv : M.objects.invExt) (h : contextMatchesCurrentOnCore M c) :
    contextMatchesCurrentOnCore (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadOnCore (settleResidencyOnCore M c) c))) c := by
  have h1 := settleResidencyOnCore_preserves_objects_invExt c M hInv
  have h2 := settleResidencyOnCore_preserves_contextMatchesCurrentOnCore M c hInv h
  generalize settleResidencyOnCore M c = S at h1 h2 ⊢
  have hA := activateThreadOnCore_preserves_contextMatchesCurrentOnCore S c h1 h2
  generalize activateThreadOnCore S c = X at hA ⊢
  obtain ⟨hO, -, hS, hM, -⟩ := Architecture.clearIcacheMaintenance_frame
    (Architecture.clearPhysicalWrites X)
  exact (contextMatchesCurrentOnCore_frame (by rw [hS]; rfl) (by rw [hM]; rfl)
    (by rw [hO]; rfl)).mpr hA

/-- **The reschedule entry keeps the executing core's bank its current thread's
context** (the secondary core's first entry is this one). -/
theorem perCoreRescheduleEntryState_preserves_contextMatchesCurrentOnCore (coreId : UInt64)
    (c : CoreId) (hc : Concurrency.coreIdOfUInt64? coreId = some c)
    (frame : Option Architecture.InFlightContext) (st : SystemState)
    (hInv : st.objects.invExt) (h : contextMatchesCurrentOnCore st c) :
    contextMatchesCurrentOnCore (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        ((rescheduleBracket coreId).run
          (Concurrency.saveCapturedTrapFrameAt st coreId frame)).2 coreId) coreId))) c := by
  obtain ⟨hlt, rfl⟩ := coreIdOfUInt64?_some hc
  simp only [activateThreadAt, CoreDispatch.settleResidencyAt,
    Concurrency.saveCapturedTrapFrameAt, hc]
  have hSv := saveCapturedTrapFrame_preserves_objects_invExt st ⟨coreId.toNat, hlt⟩ frame hInv
  have hSc := saveCapturedTrapFrame_preserves_contextMatchesCurrentOnCore st ⟨coreId.toNat, hlt⟩
    frame hInv h
  refine settleThenActivateOnCore_preserves_contextMatchesCurrentOnCore _ _ ?_ ?_
  · show (perCoreRescheduleStep _ coreId).objects.invExt
    unfold perCoreRescheduleStep
    rw [dite_eq_left hlt]
    split
    · rename_i st' hR
      exact handleRescheduleSgiOnCore_preserves_objects_invExt _ _ st' hSv hR
    · exact hSv
  · show contextMatchesCurrentOnCore (perCoreRescheduleStep _ coreId) _
    unfold perCoreRescheduleStep
    rw [dite_eq_left hlt]
    split
    · rename_i st' hR
      exact handleRescheduleSgiOnCore_preserves_contextMatchesCurrentOnCore _ _ st' hSv hSc hR
    · exact hSc

/-- The per-core domain tick keeps the core's match: a domain switch's dispatch
establishes it, and the countdown writes neither the bank nor the store. -/
theorem scheduleDomainOnCoreState_preserves_contextMatchesCurrentOnCore (st : SystemState)
    (c : CoreId) (hInv : st.objects.invExt) (h : contextMatchesCurrentOnCore st c) :
    contextMatchesCurrentOnCore (scheduleDomainOnCoreState st c) c := by
  unfold scheduleDomainOnCoreState
  split
  · exact h
  · split
    · exact scheduleEffectiveOnCore_establishes_contextMatchesCurrentOnCore _ c _
        (switchDomainOnCore_preserves_objects_invExt st c _ hInv (switchDomainOnCore_eq_state st c))
        (scheduleEffectiveOnCore_eq_state _ c)
    · exact (contextMatchesCurrentOnCore_frame rfl rfl rfl).mpr h

/-- The clock advance keeps every core's match: it writes only the timer. -/
theorem tickClockedState_preserves_contextMatchesCurrentOnCore (st : SystemState)
    (c : CoreId) (h : contextMatchesCurrentOnCore st c) :
    contextMatchesCurrentOnCore (tickClockedState st c) c := by
  unfold tickClockedState
  split
  · exact (contextMatchesCurrentOnCore_frame rfl rfl rfl).mpr h
  · exact h

/-- Every core has another: the model has more than one. -/
theorem exists_core_ne : ∀ d : CoreId, ∃ e : CoreId, e ≠ d := by decide

/-- The timeout fault's delivery keeps the store's table invariant: the charge,
the Call, the woken handler's frame and the fault record. -/
theorem timeoutTickDelivered?_objects_invExt {st st2 : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} {scId : SchedContextId}
    (h : timeoutTickDelivered? st c tid scId = some st2) (hInv : st.objects.invExt) :
    st2.objects.invExt := by
  obtain ⟨f, fctx, tgt, st', summary, sgi?, -, hC, rfl⟩ := timeoutTickDelivered?_some h
  obtain ⟨-, hI1⟩ := endpointCallWithCapsOnCore_stepCovers c (endpointId := tgt.endpoint)
    (caller := tid) (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply)
    (executingCore := c) (timeoutChargeState_objects_invExt st c scId hInv)
  rw [hC] at hI1
  exact (recordPendingFault_keyFrame _ tid _
    (stageWokenDelivery_keyFrame st' _ summary.capInfo hI1).2.2).2.2

/-- **The timeout fault's delivery vacates the core**: the Call takes the
faulting thread off it and makes no thread current there; the charge, the
frame staging and the record write no current slot. -/
theorem timeoutTickDelivered?_vacates {st st2 : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} {scId : SchedContextId}
    (h : timeoutTickDelivered? st c tid scId = some st2) (hInv : st.objects.invExt)
    (hCur : st.scheduler.currentOnCore c = some tid) :
    st2.scheduler.currentOnCore c = none := by
  obtain ⟨f, fctx, tgt, st', summary, sgi?, -, hC, rfl⟩ := timeoutTickDelivered?_some h
  simp only [recordPendingFault_scheduler_eq, Architecture.stageWokenDelivery_scheduler_eq]
  have hN := (endpointCallWithCapsOnCore_caller_not_runnable _ _ _ _ _ _ _ _ hC).2
  cases hP : st'.scheduler.currentOnCore c with
  | none => rfl
  | some t =>
    obtain ⟨e, he⟩ := exists_core_ne c
    obtain ⟨h1, -⟩ := endpointCallWithCapsOnCore_stepCovers e (endpointId := tgt.endpoint)
      (caller := tid) (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply)
      (executingCore := c) (timeoutChargeState_objects_invExt st c scId hInv)
    rw [hC] at h1
    have hT := h1.currentKept c (Ne.symm he) t hP
    rw [timeoutChargeState_currentOnCore, hCur] at hT
    cases hT
    exact absurd hP hN

/-- The tick with the timeout fault keeps the store's table invariant. -/
theorem timerTickTimeoutOnCore_objects_invExt (ctx : LabelingContext) (st : SystemState)
    (c : CoreId) (hInv : st.objects.invExt) : (timerTickTimeoutOnCore ctx st c).objects.invExt := by
  rcases timerTickTimeoutOnCore_cases ctx st c with h | ⟨tid, scId, st2, -, hT, h⟩ <;> rw [h]
  · exact timerTickOnCore_preserves_objects_invExt st c hInv
  · exact scheduleLocalSuccessorFrom_preserves_objects_invExt c (some tid) _
      (timerTickOnCorePrepared_objects_invExt _ c (timeoutTickDelivered?_objects_invExt hT hInv))

/-- **The tick with the timeout fault keeps the core's bank its current
thread's context**: the plain tick does; the fault arm vacates the core, the
drain makes no thread current, and the successor's switch establishes the
match or leaves the core with none. -/
theorem timerTickTimeoutOnCore_preserves_contextMatchesCurrentOnCore (ctx : LabelingContext)
    (st : SystemState) (c : CoreId) (hInv : st.objects.invExt)
    (h : contextMatchesCurrentOnCore st c) :
    contextMatchesCurrentOnCore (timerTickTimeoutOnCore ctx st c) c := by
  rcases timerTickTimeoutOnCore_cases ctx st c with hE | ⟨tid, scId, st2, hDue, hT, hE⟩ <;>
    rw [hE]
  · exact timerTickOnCore_preserves_contextMatchesCurrentOnCore _ _
      (timerTickOnCorePrepared_objects_invExt _ _ hInv)
      (timerTickOnCorePrepared_preserves_contextMatchesCurrentOnCore _ _ hInv h)
  · obtain ⟨hCur, -⟩ := timeoutFaultDueOnCore_some hDue
    have hDI := timerTickOnCorePrepared_objects_invExt _ c (timeoutTickDelivered?_objects_invExt hT hInv)
    have hV : (timerTickOnCorePrepared st2 c).scheduler.currentOnCore c = none := by
      unfold timerTickOnCorePrepared
      rw [processReplenishmentsDueOnCore_currentOnCore_eq]
      exact timeoutTickDelivered?_vacates hT hInv hCur
    generalize timerTickOnCorePrepared st2 c = D at hDI hV
    unfold CoreDispatch.scheduleLocalSuccessorFrom
    split
    · split
      · rename_i st' hR
        exact handleRescheduleSgiOnCore_preserves_contextMatchesCurrentOnCore D c st' hDI
          (contextMatchesCurrentOnCore_of_none hV) hR
      · exact contextMatchesCurrentOnCore_of_none hV
    · exact contextMatchesCurrentOnCore_of_none hV

/-- **The tick with the timeout fault keeps core `c`'s current thread a
thread**: the plain tick does, from the drained state's (`hPrep`); the fault arm
vacates the core, the drain makes no thread current, and the successor's
reschedule keeps the property. -/
theorem timerTickTimeoutOnCore_preserves_currentThreadValidOnCore (ctx : LabelingContext)
    (st : SystemState) (c : CoreId) (hInv : st.objects.invExt)
    (hPrep : currentThreadValidOnCore (timerTickOnCorePrepared st c) c) :
    currentThreadValidOnCore (timerTickTimeoutOnCore ctx st c) c := by
  rcases timerTickTimeoutOnCore_cases ctx st c with hE | ⟨tid, scId, st2, hDue, hT, hE⟩ <;>
    rw [hE]
  · exact timerTickOnCore_preserves_currentThreadValidOnCore st c hInv hPrep
  · obtain ⟨hCur, -⟩ := timeoutFaultDueOnCore_some hDue
    have hDI := timerTickOnCorePrepared_objects_invExt _ c (timeoutTickDelivered?_objects_invExt hT hInv)
    have hV : (timerTickOnCorePrepared st2 c).scheduler.currentOnCore c = none := by
      rw [timerTickOnCorePrepared_currentOnCore_eq]
      exact timeoutTickDelivered?_vacates hT hInv hCur
    have hValid : currentThreadValidOnCore (timerTickOnCorePrepared st2 c) c := by
      unfold currentThreadValidOnCore; rw [hV]; trivial
    generalize timerTickOnCorePrepared st2 c = D at hDI hValid
    unfold CoreDispatch.scheduleLocalSuccessorFrom
    split
    · split
      · rename_i st' hR
        exact handleRescheduleSgiOnCore_preserves_currentThreadValidOnCore D c st' hDI hValid hR
      · exact hValid
    · exact hValid

/-- The timer step with the timeout fault keeps the store's table invariant. -/
theorem perCoreTimerTickTimeoutStep_preserves_objects_invExt (ctx : LabelingContext)
    (st : SystemState) (coreId : UInt64) (hInv : st.objects.invExt) :
    (perCoreTimerTickTimeoutStep ctx st coreId).1.objects.invExt := by
  by_cases h : coreId.toNat < Concurrency.numCores
  · rw [perCoreTimerTickTimeoutStep_state ctx st coreId h]
    exact scheduleDomainOnCore_preserves_objects_invExt _ _ _
      (timerTickTimeoutOnCore_objects_invExt ctx _ _ (by rw [tickClockedState_objects]; exact hInv))
      (scheduleDomainOnCore_eq_state _ _)
  · rw [perCoreTimerTickTimeoutStep_invalid_core ctx st coreId h]; exact hInv

/-- **The timer step with the timeout fault keeps the ticking core's current
thread a thread**, from the drained clocked state's (`hPrep`), through the
tick and the domain accounting. -/
theorem perCoreTimerTickTimeoutStep_currentThreadValidOnCore (ctx : LabelingContext)
    (st : SystemState) (coreId : UInt64) (h : coreId.toNat < Concurrency.numCores)
    (hInv : st.objects.invExt)
    (hPrep : currentThreadValidOnCore
      (timerTickOnCorePrepared (tickClockedState st ⟨coreId.toNat, h⟩) ⟨coreId.toNat, h⟩)
      ⟨coreId.toNat, h⟩) :
    currentThreadValidOnCore (perCoreTimerTickTimeoutStep ctx st coreId).1 ⟨coreId.toNat, h⟩ := by
  rw [perCoreTimerTickTimeoutStep_state ctx st coreId h]
  have hInvC : (tickClockedState st ⟨coreId.toNat, h⟩).objects.invExt := by
    rw [tickClockedState_objects]; exact hInv
  exact scheduleDomainOnCore_preserves_currentThreadValidOnCore _ _ _
    (timerTickTimeoutOnCore_objects_invExt ctx _ _ hInvC)
    (timerTickTimeoutOnCore_preserves_currentThreadValidOnCore ctx _ _ hInvC hPrep)
    (scheduleDomainOnCore_eq_state _ _)

-- The current word's decode (`ofLinkCode`, an `if` on the word) is kept
-- folded here: unfolded, elaborating the closing lemma's statement evaluates the
-- word through every step of the entry chain.
attribute [local irreducible] SeLe4n.ThreadId.ofLinkCode in
/-- **The timer entry keeps the executing core's bank its current thread's
context.** -/
theorem perCoreTimerTickEntryState_preserves_contextMatchesCurrentOnCore (lctx : LabelingContext)
    (coreId : UInt64) (c : CoreId) (hc : Concurrency.coreIdOfUInt64? coreId = some c)
    (frame : Option Architecture.InFlightContext) (st : SystemState)
    (hInv : st.objects.invExt) (h : contextMatchesCurrentOnCore st c) :
    contextMatchesCurrentOnCore (timerEntryState lctx coreId frame st) c := by
  obtain ⟨hlt, rfl⟩ := coreIdOfUInt64?_some hc
  simp only [timerEntryState, activateThreadAt, CoreDispatch.settleResidencyAt,
    Concurrency.saveCapturedTrapFrameAt, hc]
  have hSv := saveCapturedTrapFrame_preserves_objects_invExt st ⟨coreId.toNat, hlt⟩ frame hInv
  have hSc := saveCapturedTrapFrame_preserves_contextMatchesCurrentOnCore st ⟨coreId.toNat, hlt⟩
    frame hInv h
  generalize Architecture.saveCapturedTrapFrame st ⟨coreId.toNat, hlt⟩ frame = S at hSv hSc
  have hP : ((timerTickTimeoutBracket lctx coreId).run S).2 =
      scheduleDomainOnCoreState (timerTickTimeoutOnCore lctx (tickClockedState S ⟨coreId.toNat, hlt⟩)
        ⟨coreId.toNat, hlt⟩) ⟨coreId.toNat, hlt⟩ :=
    perCoreTimerTickTimeoutStep_state lctx S coreId hlt
  rw [hP]
  have hK := tickClockedState_preserves_contextMatchesCurrentOnCore S ⟨coreId.toNat, hlt⟩ hSc
  have hKI : (tickClockedState S ⟨coreId.toNat, hlt⟩).objects.invExt := by
    rw [tickClockedState_objects]; exact hSv
  have hT := timerTickTimeoutOnCore_preserves_contextMatchesCurrentOnCore lctx _ _ hKI hK
  have hTI := timerTickTimeoutOnCore_objects_invExt lctx _ ⟨coreId.toNat, hlt⟩ hKI
  have hDI := scheduleDomainOnCore_preserves_objects_invExt _ ⟨coreId.toNat, hlt⟩ _ hTI
      (scheduleDomainOnCore_eq_state _ _)
  have hD := scheduleDomainOnCoreState_preserves_contextMatchesCurrentOnCore _ ⟨coreId.toNat, hlt⟩
    hTI hT
  generalize scheduleDomainOnCoreState (timerTickTimeoutOnCore lctx
    (tickClockedState S ⟨coreId.toNat, hlt⟩) ⟨coreId.toNat, hlt⟩) ⟨coreId.toNat, hlt⟩ = M at hDI hD
  exact settleThenActivateOnCore_preserves_contextMatchesCurrentOnCore M _ hDI hD

/-- A step that keeps the core's current slot and bank, and reads every thread
it holds back to one with the same saved registers, keeps the core's match. -/
theorem contextMatchesCurrentOnCore_of_regContext {st st' : SystemState} {c : CoreId}
    (hCur : st'.scheduler.currentOnCore c = st.scheduler.currentOnCore c)
    (hRegs : st'.machine.regsOnCore c = st.machine.regsOnCore c)
    (hRC : ∀ tid tcb', st'.getTcb? tid = some tcb' →
      ∃ tcb, st.getTcb? tid = some tcb ∧ tcb'.registerContext = tcb.registerContext)
    (h : contextMatchesCurrentOnCore st c) : contextMatchesCurrentOnCore st' c := by
  unfold contextMatchesCurrentOnCore at h ⊢
  rw [hCur, hRegs]
  cases hC : st.scheduler.currentOnCore c with
  | none => trivial
  | some tid =>
    simp only [hC] at h
    dsimp only
    cases hT' : st'.getTcb? tid with
    | none => trivial
    | some tcb' =>
      obtain ⟨tcb, hT, hR⟩ := hRC tid tcb' hT'
      simp only [hT] at h
      dsimp only
      rw [hR]; exact h

/-- **The FP/SIMD switch keeps the core's match**: it writes the core's FP owner,
never a saved register or a bank. -/
theorem fpAccessOnCore_preserves_contextMatchesCurrentOnCore (st : SystemState) (c : CoreId)
    (h : contextMatchesCurrentOnCore st c) :
    contextMatchesCurrentOnCore (Architecture.fpAccessOnCore st c).2 c := by
  unfold Architecture.fpAccessOnCore
  repeat' split
  all_goals first
    | exact h
    | exact contextMatchesCurrentOnCore_of_regContext (st := st) rfl rfl
        (fun _ _ ht => ⟨_, ht, rfl⟩) h

/-- **The FP/SIMD entry keeps the executing core's bank its current thread's
context.** -/
theorem fpAccessEntryState_preserves_contextMatchesCurrentOnCore (coreId : UInt64)
    (c : CoreId) (hc : Concurrency.coreIdOfUInt64? coreId = some c)
    (frame : Option Architecture.InFlightContext) (st : SystemState)
    (hInv : st.objects.invExt) (h : contextMatchesCurrentOnCore st c) :
    contextMatchesCurrentOnCore (activateThreadAt (CoreDispatch.settleResidencyAt
      (fpAccessEntryStep (Concurrency.saveCapturedTrapFrameAt st coreId frame) coreId).2
        coreId) coreId) c := by
  simp only [activateThreadAt, CoreDispatch.settleResidencyAt, fpAccessEntryStep,
    Concurrency.saveCapturedTrapFrameAt, hc]
  have hSv := saveCapturedTrapFrame_preserves_objects_invExt st c frame hInv
  have hSc := saveCapturedTrapFrame_preserves_contextMatchesCurrentOnCore st c frame hInv h
  generalize Architecture.saveCapturedTrapFrame st c frame = S at hSv hSc
  have hFI := fpAccessOnCore_invExt S c hSv
  have hF := fpAccessOnCore_preserves_contextMatchesCurrentOnCore S c hSc
  generalize (Architecture.fpAccessOnCore S c).2 = F at hFI hF
  have hDI := dispatchVacatedCore_preserves_objects_invExt c F hFI
  have hD := dispatchVacatedCore_preserves_contextMatchesCurrentOnCore F c hFI hF
  generalize dispatchVacatedCore F c = M at hDI hD
  exact activateThreadOnCore_preserves_contextMatchesCurrentOnCore _ c
    (settleResidencyOnCore_preserves_objects_invExt c M hDI)
    (settleResidencyOnCore_preserves_contextMatchesCurrentOnCore M c hDI hD)

/-! ## The fault and unknown-syscall entries

WS-ZA ZA6.12.  The delivery the two entries share (`faultEntryDeliver`) spills
the trap's register window into the faulting thread and, through the Call it
composes, writes the woken handler's return frame.  Neither write can break the
executing core's match: the delivery takes the faulting thread off the core and
makes no thread current anywhere (only a scheduling point does), so the core
comes out of it with no current thread, and the successor's switch establishes
the match. -/

/-- **The fault delivery makes no thread current on any core.**  Its coverage
holds whichever core is named the executing one (`faultDeliveredState_stepCovers`),
so its cross-core frame of the current slots holds at every core: name a core
other than `d`. -/
theorem faultDeliveredState_currentKept (lctx : LabelingContext) (st : SystemState) (f : Fault)
    (ectx : Architecture.ExceptionContext) (w : FaultRegisterWindow) (c d : CoreId)
    (tid t : SeLe4n.ThreadId) (hInv : st.objects.invExt)
    (h : (faultDeliveredState lctx st f ectx w c tid).scheduler.currentOnCore d = some t) :
    st.scheduler.currentOnCore d = some t := by
  obtain ⟨e, he⟩ := exists_core_ne d
  exact (faultDeliveredState_stepCovers e (lctx := lctx) (f := f) (ectx := ectx) (w := w)
    (c := c) (tid := tid) hInv).1.currentKept d (Ne.symm he) t h

/-- **The fault delivery vacates the faulting core**: it makes no thread current
there, and it takes the faulting thread off it, blocked on its handler or
suspended (`faultDeliverOnCoreChecked_leaves_thread_not_runnable`). -/
theorem faultDeliveredState_vacates (lctx : LabelingContext) (st : SystemState) (f : Fault)
    (ectx : Architecture.ExceptionContext) (w : FaultRegisterWindow) (c : CoreId)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt)
    (hCur : st.scheduler.currentOnCore c = some tid) :
    (faultDeliveredState lctx st f ectx w c tid).scheduler.currentOnCore c = none := by
  cases hP : (faultDeliveredState lctx st f ectx w c tid).scheduler.currentOnCore c with
  | none => rfl
  | some t =>
    have hT := faultDeliveredState_currentKept lctx st f ectx w c c tid t hInv hP
    rw [hCur] at hT
    cases hT
    exact absurd hP (faultDeliverOnCoreChecked_leaves_thread_not_runnable lctx _ tid f _ c).2

/-- The shared fault delivery keeps the store's table invariant. -/
theorem faultEntryDeliver_preserves_objects_invExt (lctx : LabelingContext) (st : SystemState)
    (f : Fault) (ectx : Architecture.ExceptionContext) (w : FaultRegisterWindow) (c : CoreId)
    (hInv : st.objects.invExt) : (faultEntryDeliver lctx st f ectx w c).2.objects.invExt := by
  unfold faultEntryDeliver
  split
  · exact dispatchVacatedCore_preserves_objects_invExt c st hInv
  · rename_i tid _
    split
    · exact hInv
    · exact scheduleLocalSuccessorFrom_preserves_objects_invExt c (some tid) _
        (faultDeliveredState_stepCovers c (lctx := lctx) (f := f) (ectx := ectx) (w := w)
          (c := c) (tid := tid) hInv).2

/-- **The shared fault delivery keeps the executing core's bank its current
thread's context**: a vacated core's dispatch keeps the match, an idle thread's
trap commits nothing, and a delivery vacates the core (whatever it wrote into
the faulting thread and the handler), so the successor's switch establishes the
match, or the core is left with no current thread. -/
theorem faultEntryDeliver_preserves_contextMatchesCurrentOnCore (lctx : LabelingContext)
    (st : SystemState) (f : Fault) (ectx : Architecture.ExceptionContext)
    (w : FaultRegisterWindow) (c : CoreId) (hInv : st.objects.invExt)
    (h : contextMatchesCurrentOnCore st c) :
    contextMatchesCurrentOnCore (faultEntryDeliver lctx st f ectx w c).2 c := by
  unfold faultEntryDeliver
  split
  · exact dispatchVacatedCore_preserves_contextMatchesCurrentOnCore st c hInv h
  · rename_i tid hCur
    split
    · exact h
    · have hDI := (faultDeliveredState_stepCovers c (lctx := lctx) (f := f) (ectx := ectx)
        (w := w) (c := c) (tid := tid) hInv).2
      have hV := faultDeliveredState_vacates lctx st f ectx w c tid hInv hCur
      generalize faultDeliveredState lctx st f ectx w c tid = D at hDI hV
      dsimp only
      unfold CoreDispatch.scheduleLocalSuccessorFrom
      split
      · split
        · rename_i st' hR
          exact handleRescheduleSgiOnCore_preserves_contextMatchesCurrentOnCore D c st' hDI
            (contextMatchesCurrentOnCore_of_none hV) hR
        · exact contextMatchesCurrentOnCore_of_none hV
      · exact contextMatchesCurrentOnCore_of_none hV

/-- The syscall entry's save keeps the store's table invariant. -/
theorem saveCapturedSyscallFrame_preserves_objects_invExt (st : SystemState) (c : CoreId)
    (frame : Option Architecture.InFlightContext) (hInv : st.objects.invExt) :
    (Architecture.saveCapturedSyscallFrame st c frame).objects.invExt := by
  cases frame with
  | none => exact hInv
  | some ic =>
    exact saveVacatedFrameOnCore_preserves_objects_invExt _ c _ _
      (Architecture.saveTrapFrameOnCore_preserves_objects_invExt st c _ hInv)

/-- **The syscall entry's save establishes the executing core's match** (or
keeps it): the vacated core's rewound frame goes to its resident thread, never
to its bank or its current thread. -/
theorem saveCapturedSyscallFrame_preserves_contextMatchesCurrentOnCore (st : SystemState)
    (c : CoreId) (frame : Option Architecture.InFlightContext) (hInv : st.objects.invExt)
    (h : contextMatchesCurrentOnCore st c) :
    contextMatchesCurrentOnCore (Architecture.saveCapturedSyscallFrame st c frame) c := by
  cases frame with
  | none => exact h
  | some ic =>
    exact saveVacatedFrameOnCore_preserves_contextMatchesCurrentOnCore _ c _ _
      (Architecture.saveTrapFrameOnCore_contextMatchesCurrentOnCore st c _ hInv h)

/-- **The fault entry keeps the executing core's bank its current thread's
context.** -/
theorem faultEntryState_preserves_contextMatchesCurrentOnCore (lctx : LabelingContext)
    (coreId : UInt64) (c : CoreId) (hc : Concurrency.coreIdOfUInt64? coreId = some c)
    (frame : Option Architecture.InFlightContext) (ectx : Architecture.ExceptionContext)
    (w : FaultRegisterWindow) (st : SystemState) (hInv : st.objects.invExt)
    (h : contextMatchesCurrentOnCore st c) :
    contextMatchesCurrentOnCore (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (faultEntryStep lctx (Concurrency.saveCapturedTrapFrameAt st coreId frame) ectx w
          coreId).2 coreId) coreId))) c := by
  obtain ⟨hlt, rfl⟩ := coreIdOfUInt64?_some hc
  simp only [activateThreadAt, CoreDispatch.settleResidencyAt,
    Concurrency.saveCapturedTrapFrameAt, hc]
  have hSv := saveCapturedTrapFrame_preserves_objects_invExt st ⟨coreId.toNat, hlt⟩ frame hInv
  have hSc := saveCapturedTrapFrame_preserves_contextMatchesCurrentOnCore st ⟨coreId.toNat, hlt⟩
    frame hInv h
  generalize Architecture.saveCapturedTrapFrame st ⟨coreId.toNat, hlt⟩ frame = S at hSv hSc
  refine settleThenActivateOnCore_preserves_contextMatchesCurrentOnCore _ _ ?_ ?_
  · unfold faultEntryStep
    rw [dite_eq_left hlt]
    split
    · split
      · exact hSv
      · exact faultEntryDeliver_preserves_objects_invExt lctx S _ ectx w _ hSv
    · exact hSv
  · unfold faultEntryStep
    rw [dite_eq_left hlt]
    split
    · split
      · exact hSc
      · exact faultEntryDeliver_preserves_contextMatchesCurrentOnCore lctx S _ ectx w _ hSv hSc
    · exact hSc

/-- **The unknown-syscall entry keeps the executing core's bank its current
thread's context.** -/
theorem unknownSyscallEntryState_preserves_contextMatchesCurrentOnCore (lctx : LabelingContext)
    (coreId : UInt64) (c : CoreId) (hc : Concurrency.coreIdOfUInt64? coreId = some c)
    (frame : Option Architecture.InFlightContext) (ectx : Architecture.ExceptionContext)
    (w : FaultRegisterWindow) (st : SystemState) (hInv : st.objects.invExt)
    (h : contextMatchesCurrentOnCore st c) :
    contextMatchesCurrentOnCore (Architecture.clearIcacheMaintenance
      (Architecture.clearPhysicalWrites (activateThreadAt (CoreDispatch.settleResidencyAt
        (unknownSyscallEntryStep lctx (Concurrency.saveCapturedSyscallFrameAt st coreId frame)
          ectx w coreId).2 coreId) coreId))) c := by
  obtain ⟨hlt, rfl⟩ := coreIdOfUInt64?_some hc
  simp only [activateThreadAt, CoreDispatch.settleResidencyAt,
    Concurrency.saveCapturedSyscallFrameAt, hc]
  have hSv := saveCapturedSyscallFrame_preserves_objects_invExt st ⟨coreId.toNat, hlt⟩ frame hInv
  have hSc := saveCapturedSyscallFrame_preserves_contextMatchesCurrentOnCore st
    ⟨coreId.toNat, hlt⟩ frame hInv h
  generalize Architecture.saveCapturedSyscallFrame st ⟨coreId.toNat, hlt⟩ frame = S at hSv hSc
  refine settleThenActivateOnCore_preserves_contextMatchesCurrentOnCore _ _ ?_ ?_
  · unfold unknownSyscallEntryStep
    rw [dite_eq_left hlt]
    split
    · exact faultEntryDeliver_preserves_objects_invExt lctx S _ (unknownSyscallContext ectx) w _ hSv
    · exact hSv
  · unfold unknownSyscallEntryStep
    rw [dite_eq_left hlt]
    split
    · exact faultEntryDeliver_preserves_contextMatchesCurrentOnCore lctx S _ (unknownSyscallContext ectx) w _ hSv hSc
    · exact hSc

end SeLe4n.Kernel
