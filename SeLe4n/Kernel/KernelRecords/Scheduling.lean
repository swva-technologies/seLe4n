-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.KernelRecords.Frame
import SeLe4n.Kernel.Scheduler.Invariant.ReschedulePendingSchedulingPoints
import SeLe4n.Kernel.IPC.DualQueue.Core
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Entry

/-!
# The scheduling points keep the records' reads

WS-ZA ZA6.37.  A scheduling point moves threads between a core's run queue and
its `current` slot, saves and restores register contexts, and records the
core's resident: it writes run-queue links, register files, the scheduler record
and the machine, none of which a record view reads (`RecordsFrame`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)
open SeLe4n.Kernel.CoreDispatch (scheduleLocalSuccessorFrom dispatchVacatedCore
  deferResidentElsewhere settleResidencyOnCore pokeReleasedResident_objects)

namespace RecordsFrame

/-- The record update of one state's objects and scheduler over another. -/
theorem asid_of_onlyObjectsScheduler {st st' : SystemState}
    (h : SystemState.onlyObjectsSchedulerDiffer st' st) : st'.asidPools = st.asidPools := by
  rw [h.eq]

theorem width_of_onlyObjectsScheduler {st st' : SystemState}
    (h : SystemState.onlyObjectsSchedulerDiffer st' st) :
    st'.machine.physicalAddressWidth = st.machine.physicalAddressWidth := by
  rw [h.eq]

/-- A step that writes run-queue links (and the scheduler), as a run write
(`objectsRunStep`): it writes no pair a wait ring holds. -/
theorem of_runLinkStep {st st' : SystemState} (h : st'.objectsAgreeOffRunLinks st)
    (hS : st'.objectsRunStep st) (hD : SystemState.onlyObjectsSchedulerDiffer st' st)
    (hInv : st'.objects.invExt) : RecordsFrame st st' :=
  of_agreeOffRunLinks h hS (asid_of_onlyObjectsScheduler hD) hInv
    (width_of_onlyObjectsScheduler hD)

/-- WS-WQ WQ3.3: an enqueue of a thread queued or ready, onto a core whose
queue agrees with its links. -/
theorem runEnqueueOnCore (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (hR : st.runQueueRefinedOnCore c)
    (hT : ∀ x, st.objects[t.toObjId]? = some (.tcb x) →
      x.runCoreCode < SeLe4n.Kernel.Concurrency.numCores ∨ x.ipcState = .ready)
    (hInv : st.objects.invExt) :
    RecordsFrame st (st.runEnqueueOnCore c t p) :=
  of_runLinkStep (SystemState.runEnqueueOnCore_objectsAgreeOffRunLinks st c t p)
    (SystemState.runEnqueueOnCore_objectsRunStep p hR hT)
    (SystemState.runEnqueueOnCore_onlyObjectsSchedulerDiffer st c t p)
    (SystemState.runEnqueueOnCore_objects_invExt st c t p hInv)

theorem runRemoveOnCore (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (hR : st.runQueueRefinedOnCore c) (hInv : st.objects.invExt) :
    RecordsFrame st (st.runRemoveOnCore c t) :=
  of_runLinkStep (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks st c t)
    (SystemState.runRemoveOnCore_objectsRunStep t hR)
    (SystemState.runRemoveOnCore_onlyObjectsSchedulerDiffer st c t)
    (SystemState.runRemoveOnCore_objects_invExt st c t hInv)

/-- A write of the scheduler record alone. -/
theorem withScheduler (st : SystemState) (s : SchedulerState) (hInv : st.objects.invExt) :
    RecordsFrame st { st with scheduler := s } := of_objects_eq hInv rfl rfl

/-- A write of the machine alone that keeps its physical-address width. -/
theorem withMachine (st : SystemState) (m : MachineState) (hInv : st.objects.invExt)
    (hW : m.physicalAddressWidth = st.machine.physicalAddressWidth := by
      first | rfl | assumption) :
    RecordsFrame st { st with machine := m } := of_objects_eq hInv rfl rfl hW

/-- WS-WQ WQ3.3: **the thread core `c` runs, if any, is ready** — what a
preemption reads before it puts that thread back on `c`'s run queue, through the
link pair a wait ring would otherwise hold. -/
def _root_.SeLe4n.Kernel.currentReadyOn (st : SystemState) (c : CoreId) : Prop :=
  ∀ t x, st.scheduler.currentOnCore c = some t → st.objects[t.toObjId]? = some (.tcb x) →
    x.ipcState = .ready

theorem _root_.SeLe4n.Kernel.currentReadyOn_of_none {st : SystemState} {c : CoreId}
    (h : st.scheduler.currentOnCore c = none) : currentReadyOn st c :=
  fun _ _ ht => by rw [h] at ht; cases ht

/-- Between scheduling points every current thread is runnable. -/
theorem _root_.SeLe4n.Kernel.currentReadyOn_of_dequeued {st : SystemState}
    (h : st.currentDequeuedUnique) (c : CoreId) : currentReadyOn st c := fun _ x ht hx => by
  obtain ⟨y, hy, hr⟩ := h.runnable ht
  rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp hy] at hx; cases hx; exact hr.1

/-- The preemption keeps the queues agreeing with the links. -/
theorem _root_.SeLe4n.Kernel.preemptCurrentOnCore_runQueueRefined (st : SystemState) (c : CoreId)
    (incoming : SeLe4n.ThreadId) (hInv : st.objects.invExt) (hR : st.runQueueRefined) :
    (_root_.SeLe4n.Kernel.preemptCurrentOnCore st c incoming).runQueueRefined :=
  ((preemptCurrentOnCore_runQueueLinkStage st c incoming).links hInv hR).2

theorem preemptCurrentOnCore (st : SystemState) (c : CoreId) (incoming : SeLe4n.ThreadId)
    (hR : st.runQueueRefined) (hC : currentReadyOn st c)
    (hInv : st.objects.invExt) : RecordsFrame st (preemptCurrentOnCore st c incoming) := by
  unfold _root_.SeLe4n.Kernel.preemptCurrentOnCore
  split
  · exact refl hInv
  · rename_i prev hCur
    split
    · exact refl hInv
    · split
      · rename_i prevTcb h _
        have hO := (SystemState.getTcb?_eq_some_iff _ _ _).mp h
        have h1 := rewriteObject (o := .tcb { prevTcb with registerContext := st.machine.regsOnCore c })
          (SystemState.rewriteAdmissible_tcb h _) hInv (by rw [hO]; rfl)
        have hR1 := SystemState.rewriteObject_tcb_runQueueRefined
          (t' := { prevTcb with registerContext := st.machine.regsOnCore c })
          (SystemState.rewriteAdmissible_tcb h _) hInv h (fun _ => rfl) hR
        refine h1.trans (runEnqueueOnCore _ c _ _ (hR1 c) (fun x hx => .inr ?_) h1.invExt)
        rw [SystemState.rewriteObject_objects_self _ _ _ _ hInv] at hx
        cases hx; exact hC prev prevTcb hCur hO
      · exact refl hInv

theorem _root_.SeLe4n.Kernel.dropCurrentOnCore_runQueueRefined (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) :
    (_root_.SeLe4n.Kernel.dropCurrentOnCore st c).runQueueRefined :=
  SystemState.runQueueRefined_of_frame (fun _ _ => rfl) rfl rfl
    (preemptCurrentOnCore_runQueueRefined st c _ hInv hR)

theorem dropCurrentOnCore (st : SystemState) (c : CoreId) (hR : st.runQueueRefined)
    (hC : currentReadyOn st c) (hInv : st.objects.invExt) :
    RecordsFrame st (dropCurrentOnCore st c) := by
  have h := preemptCurrentOnCore st c (idleThreadId c) hR hC hInv
  exact h.trans (withScheduler _ _ h.invExt)

theorem restoreIncomingContextOnCore (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) : RecordsFrame st (restoreIncomingContextOnCore st c tid) := by
  unfold _root_.SeLe4n.Kernel.restoreIncomingContextOnCore
  split
  · exact withMachine _ _ hInv
  · exact refl hInv

/-- The restore writes the machine alone. -/
theorem _root_.SeLe4n.Kernel.restoreIncomingContextOnCore_objects_scheduler (st : SystemState)
    (c : CoreId) (tid : SeLe4n.ThreadId) :
    (_root_.SeLe4n.Kernel.restoreIncomingContextOnCore st c tid).objects = st.objects ∧
      (_root_.SeLe4n.Kernel.restoreIncomingContextOnCore st c tid).scheduler = st.scheduler := by
  unfold _root_.SeLe4n.Kernel.restoreIncomingContextOnCore
  split <;> exact ⟨rfl, rfl⟩

theorem switchToThreadOnCore {st st' : SystemState} {c : CoreId} {tid : SeLe4n.ThreadId}
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hC : currentReadyOn st c)
    (h : switchToThreadOnCore st c tid = .ok st') :
    RecordsFrame st st' := by
  unfold _root_.SeLe4n.Kernel.switchToThreadOnCore at h
  split at h
  · split at h
    · cases h
      have h1 := preemptCurrentOnCore st c tid hR hC hInv
      have h2 := h1.trans (runRemoveOnCore _ c tid
        (preemptCurrentOnCore_runQueueRefined st c tid hInv hR c) h1.invExt)
      have h3 : RecordsFrame st (restoreIncomingContextOnCoreUnlessCurrent
          ((_root_.SeLe4n.Kernel.preemptCurrentOnCore st c tid).runRemoveOnCore c tid) c tid) := by
        unfold restoreIncomingContextOnCoreUnlessCurrent
        split
        · exact h2
        · exact h2.trans (restoreIncomingContextOnCore _ c tid h2.invExt)
      exact h3.congr rfl rfl
    · cases h
  · cases h

theorem clearReschedulePendingOnCore (st : SystemState) (c : CoreId) (hInv : st.objects.invExt) :
    RecordsFrame st (st.clearReschedulePendingOnCore c) := withScheduler _ _ hInv

theorem markReschedulePendingOnCore (st : SystemState) (c : CoreId) (hInv : st.objects.invExt) :
    RecordsFrame st (st.markReschedulePendingOnCore c) := withScheduler _ _ hInv

theorem parkUnfundedHeadOnCore (st : SystemState) (c : CoreId) (hR : st.runQueueRefined)
    (hInv : st.objects.invExt) : RecordsFrame st (parkUnfundedHeadOnCore st c) :=
  parkUnfundedHeadOnCore_ind (P := fun s => RecordsFrame st s)
    (clearReschedulePendingOnCore st c hInv) fun t =>
      have h := runRemoveOnCore st c t (hR c) hInv
      h.trans (markReschedulePendingOnCore _ c h.invExt)

theorem handleRescheduleSgiOnCore {st st' : SystemState} {c : CoreId}
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hC : currentReadyOn st c)
    (h : handleRescheduleSgiOnCore st c = .ok st') :
    RecordsFrame st st' := by
  have hPark : RecordsFrame st
      (_root_.SeLe4n.Kernel.parkUnfundedHeadOnCore (_root_.SeLe4n.Kernel.dropCurrentOnCore st c) c) :=
    have h1 := dropCurrentOnCore st c hR hC hInv
    h1.trans (parkUnfundedHeadOnCore _ c (dropCurrentOnCore_runQueueRefined st c hInv hR) h1.invExt)
  unfold _root_.SeLe4n.Kernel.handleRescheduleSgiOnCore at h
  split at h
  · cases h
  · split at h
    · cases h; exact hPark
    · cases h; exact parkUnfundedHeadOnCore st c hR hInv
  · split at h
    · split at h
      · cases h
        rename_i st₁ hSw
        have h1 := switchToThreadOnCore hInv hR hC hSw
        exact h1.trans (clearReschedulePendingOnCore _ c h1.invExt)
      · split at h
        · cases h; exact hPark
        · cases h; exact parkUnfundedHeadOnCore st c hR hInv
    · cases h; exact clearReschedulePendingOnCore st c hInv

theorem dispatchVacatedCore (st : SystemState) (c : CoreId) (hR : st.runQueueRefined)
    (hInv : st.objects.invExt) : RecordsFrame st (dispatchVacatedCore st c) := by
  unfold CoreDispatch.dispatchVacatedCore
  split
  · exact refl hInv
  · rename_i hNone
    split
    · rename_i st' h; exact handleRescheduleSgiOnCore hInv hR (currentReadyOn_of_none hNone) h
    · exact refl hInv

theorem scheduleLocalSuccessorFrom (caller? : Option SeLe4n.ThreadId) (st : SystemState)
    (c : CoreId) (hR : st.runQueueRefined) (hInv : st.objects.invExt) :
    RecordsFrame st (scheduleLocalSuccessorFrom caller? st c) := by
  unfold CoreDispatch.scheduleLocalSuccessorFrom
  split
  · rename_i hNeed
    have hNone : st.scheduler.currentOnCore c = none := by
      unfold CoreDispatch.localSuccessorNeededFrom at hNeed
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hNeed
      exact hNeed.2
    split
    · rename_i st' h; exact handleRescheduleSgiOnCore hInv hR (currentReadyOn_of_none hNone) h
    · exact refl hInv
  · exact refl hInv

theorem deferResidentElsewhere (st : SystemState) (c : CoreId) (hR : st.runQueueRefined)
    (hC : currentReadyOn st c) (hInv : st.objects.invExt) :
    RecordsFrame st (deferResidentElsewhere st c) := by
  unfold CoreDispatch.deferResidentElsewhere
  dsimp only
  split
  · split
    · rename_i tid _ _
      have h0 := restoreIncomingContextOnCore st c tid hInv
      obtain ⟨hO, hS⟩ := restoreIncomingContextOnCore_objects_scheduler st c tid
      have hR0 : (_root_.SeLe4n.Kernel.restoreIncomingContextOnCore st c tid).runQueueRefined :=
        SystemState.runQueueRefined_of_frame
          (fun c t => by unfold SystemState.runLinkOn SystemState.getTcb?; rw [hO]) (by rw [hS]) (by rw [hS]) hR
      have hC0 : currentReadyOn (_root_.SeLe4n.Kernel.restoreIncomingContextOnCore st c tid) c :=
        fun t x ht hx => hC t x (by rw [← hS]; exact ht) (by rw [← hO]; exact hx)
      split
      · rename_i st' h; exact h0.trans (switchToThreadOnCore h0.invExt hR0 hC0 h)
      · exact h0.trans (dropCurrentOnCore _ c hR0 hC0 h0.invExt)
    · exact refl hInv
  · exact refl hInv

theorem pokeReleasedResident (st : SystemState) (c : CoreId) (o n : UInt64)
    (hInv : st.objects.invExt) :
    RecordsFrame st (CoreDispatch.pokeReleasedResident st c o n) := by
  rcases CoreDispatch.pokeReleasedResident_cases st c o n with h | ⟨q, -, h⟩
  · rw [h]; exact refl hInv
  · rw [h]; exact markReschedulePendingOnCore st q hInv

theorem settleResidencyOnCore (st : SystemState) (c : CoreId) (hR : st.runQueueRefined)
    (hD : st.currentDequeuedUnique) (hInv : st.objects.invExt) :
    RecordsFrame st (settleResidencyOnCore st c) := by
  unfold CoreDispatch.settleResidencyOnCore
  have S := dispatchVacatedCore_runQueueEntryStage st c
  have h1 := dispatchVacatedCore st c hR hInv
  have hL := S.1.links hInv hR
  have hD1 := S.2 hInv hR hL.2 hD
  have h2 := h1.trans (deferResidentElsewhere _ c hL.2 (currentReadyOn_of_dequeued hD1 c) h1.invExt)
  refine RecordsFrame.trans ?_ (pokeReleasedResident _ c _ _ ?_)
  · exact h2.trans (withMachine _ _ h2.invExt)
  · exact h2.invExt

theorem saveOutgoingContextOnCore (st : SystemState) (c : CoreId) (hInv : st.objects.invExt) :
    RecordsFrame st (saveOutgoingContextOnCore st c) := by
  unfold _root_.SeLe4n.Kernel.saveOutgoingContextOnCore
  split
  · exact refl hInv
  · exact updateTcb st _ hInv fun _ => rfl

end RecordsFrame

/-! ### The scheduling points' core frames

What kernel records read of a thread holds no link (`recordCoreViewOf`), so a
run write keeps every core view with no fact about the queues; the frames
above, which keep the link views too, read the queues' agreement and the
readiness of each thread a write enqueues. -/

namespace RecordsCoreFrame

theorem of_frame {st st' : SystemState} (F : RecordsFrame st st') : RecordsCoreFrame st st' :=
  F.core

theorem refl {st : SystemState} (hInv : st.objects.invExt) : RecordsCoreFrame st st :=
  (RecordsFrame.refl hInv).core

theorem of_eq {st st' : SystemState} (hInv : st.objects.invExt) (h : st' = st) :
    RecordsCoreFrame st st' := (RecordsFrame.of_eq hInv h).core

/-- A step `F` followed by a step whose frame needs only the store's invariant. -/
theorem andThen {a b c : SystemState} (F : RecordsCoreFrame a b)
    (G : b.objects.invExt → RecordsCoreFrame b c) : RecordsCoreFrame a c :=
  F.trans (G F.invExt)

/-- Two frames that need only the store's invariant, chained. -/
theorem chain {a b c : SystemState} (F : a.objects.invExt → RecordsCoreFrame a b)
    (G : b.objects.invExt → RecordsCoreFrame b c) : a.objects.invExt → RecordsCoreFrame a c :=
  fun h => (F h).andThen G

/-- A write of run links and the scheduler alone. -/
theorem of_runLinkWrite {st st' : SystemState} (h : st'.objectsAgreeOffRunLinks st)
    (hD : SystemState.onlyObjectsSchedulerDiffer st' st) (hInv : st'.objects.invExt) :
    RecordsCoreFrame st st' :=
  of_agreeOffRunLinks h (RecordsFrame.asid_of_onlyObjectsScheduler hD) hInv
    (RecordsFrame.width_of_onlyObjectsScheduler hD)

theorem runEnqueueOnCore (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (st.runEnqueueOnCore c t p) :=
  of_runLinkWrite (SystemState.runEnqueueOnCore_objectsAgreeOffRunLinks st c t p)
    (SystemState.runEnqueueOnCore_onlyObjectsSchedulerDiffer st c t p)
    (SystemState.runEnqueueOnCore_objects_invExt st c t p hInv)

theorem runRemoveOnCore (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) : RecordsCoreFrame st (st.runRemoveOnCore c t) :=
  of_runLinkWrite (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks st c t)
    (SystemState.runRemoveOnCore_onlyObjectsSchedulerDiffer st c t)
    (SystemState.runRemoveOnCore_objects_invExt st c t hInv)

theorem withScheduler (st : SystemState) (s : SchedulerState) (hInv : st.objects.invExt) :
    RecordsCoreFrame st { st with scheduler := s } := (RecordsFrame.withScheduler st s hInv).core

theorem preemptCurrentOnCore (st : SystemState) (c : CoreId) (incoming : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) : RecordsCoreFrame st (preemptCurrentOnCore st c incoming) := by
  unfold _root_.SeLe4n.Kernel.preemptCurrentOnCore
  split
  · exact refl hInv
  · split
    · exact refl hInv
    · split
      · rename_i prevTcb h _
        have hO := (SystemState.getTcb?_eq_some_iff _ _ _).mp h
        have h1 := (RecordsFrame.rewriteObject
          (o := .tcb { prevTcb with registerContext := st.machine.regsOnCore c })
          (SystemState.rewriteAdmissible_tcb h _) hInv (by rw [hO]; rfl)).core
        exact h1.trans (runEnqueueOnCore _ c _ _ h1.invExt)
      · exact refl hInv

theorem dropCurrentOnCore (st : SystemState) (c : CoreId) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (dropCurrentOnCore st c) :=
  have h := preemptCurrentOnCore st c (idleThreadId c) hInv
  h.trans (withScheduler _ _ h.invExt)

theorem switchToThreadOnCore {st st' : SystemState} {c : CoreId} {tid : SeLe4n.ThreadId}
    (hInv : st.objects.invExt) (h : switchToThreadOnCore st c tid = .ok st') :
    RecordsCoreFrame st st' := by
  unfold _root_.SeLe4n.Kernel.switchToThreadOnCore at h
  split at h
  · split at h
    · cases h
      have h2 := (preemptCurrentOnCore st c tid hInv).trans (runRemoveOnCore _ c tid
        (preemptCurrentOnCore st c tid hInv).invExt)
      have h3 : RecordsCoreFrame st (restoreIncomingContextOnCoreUnlessCurrent
          ((_root_.SeLe4n.Kernel.preemptCurrentOnCore st c tid).runRemoveOnCore c tid) c tid) := by
        unfold restoreIncomingContextOnCoreUnlessCurrent
        split
        · exact h2
        · exact h2.trans (RecordsFrame.restoreIncomingContextOnCore _ c tid h2.invExt).core
      exact ⟨h3.views, h3.asid, h3.invExt, h3.width⟩
    · cases h
  · cases h

theorem parkUnfundedHeadOnCore (st : SystemState) (c : CoreId) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (parkUnfundedHeadOnCore st c) :=
  parkUnfundedHeadOnCore_ind (P := fun s => RecordsCoreFrame st s)
    (RecordsFrame.clearReschedulePendingOnCore st c hInv).core fun t =>
      have h := runRemoveOnCore st c t hInv
      h.trans (RecordsFrame.markReschedulePendingOnCore _ c h.invExt).core

theorem handleRescheduleSgiOnCore {st st' : SystemState} {c : CoreId}
    (hInv : st.objects.invExt) (h : handleRescheduleSgiOnCore st c = .ok st') :
    RecordsCoreFrame st st' := by
  have hPark : RecordsCoreFrame st
      (_root_.SeLe4n.Kernel.parkUnfundedHeadOnCore (_root_.SeLe4n.Kernel.dropCurrentOnCore st c) c) :=
    have h1 := dropCurrentOnCore st c hInv
    h1.trans (parkUnfundedHeadOnCore _ c h1.invExt)
  unfold _root_.SeLe4n.Kernel.handleRescheduleSgiOnCore at h
  split at h
  · cases h
  · split at h
    · cases h; exact hPark
    · cases h; exact parkUnfundedHeadOnCore st c hInv
  · split at h
    · split at h
      · cases h
        rename_i st₁ hSw
        have h1 := switchToThreadOnCore hInv hSw
        exact h1.trans (RecordsFrame.clearReschedulePendingOnCore _ c h1.invExt).core
      · split at h
        · cases h; exact hPark
        · cases h; exact parkUnfundedHeadOnCore st c hInv
    · cases h; exact (RecordsFrame.clearReschedulePendingOnCore st c hInv).core

theorem dispatchVacatedCore (st : SystemState) (c : CoreId) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (dispatchVacatedCore st c) := by
  unfold CoreDispatch.dispatchVacatedCore
  split
  · exact refl hInv
  · split
    · rename_i st' h; exact handleRescheduleSgiOnCore hInv h
    · exact refl hInv

theorem scheduleLocalSuccessorFrom (caller? : Option SeLe4n.ThreadId) (st : SystemState)
    (c : CoreId) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (scheduleLocalSuccessorFrom caller? st c) := by
  unfold CoreDispatch.scheduleLocalSuccessorFrom
  split
  · split
    · rename_i st' h; exact handleRescheduleSgiOnCore hInv h
    · exact refl hInv
  · exact refl hInv

theorem deferResidentElsewhere (st : SystemState) (c : CoreId) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (deferResidentElsewhere st c) := by
  unfold CoreDispatch.deferResidentElsewhere
  dsimp only
  split
  · split
    · rename_i tid _ _
      have h0 := (RecordsFrame.restoreIncomingContextOnCore st c tid hInv).core
      split
      · rename_i st' h; exact h0.trans (switchToThreadOnCore h0.invExt h)
      · exact h0.trans (dropCurrentOnCore _ c h0.invExt)
    · exact refl hInv
  · exact refl hInv

theorem settleResidencyOnCore (st : SystemState) (c : CoreId) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (settleResidencyOnCore st c) := by
  unfold CoreDispatch.settleResidencyOnCore
  have h1 := dispatchVacatedCore st c hInv
  have h2 := h1.trans (deferResidentElsewhere _ c h1.invExt)
  refine RecordsCoreFrame.trans ?_ (RecordsFrame.pokeReleasedResident _ c _ _ ?_).core
  · exact h2.trans (RecordsFrame.withMachine _ _ h2.invExt).core
  · exact h2.invExt

end RecordsCoreFrame

end SeLe4n.Kernel
