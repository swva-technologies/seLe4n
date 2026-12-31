-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.TimeoutTick
import SeLe4n.Kernel.Scheduler.Operations.PerCoreTickCbsPreservation

/-! # WS-SX SX69.1 — the timer step with the timeout fault drains its own core

The drain guarantee for the timer step with seL4-MCS's timeout fault: after a
core's committed step no refill on its own release queue is due.  The fault
arm queues the used-up context on that queue (`timeoutChargeState`), then runs
the same drain the plain tick does, at the same clock, so the drain's own
guarantee (`drainDueOnCore_establishes`) closes it; the core's successor and
the domain step leave the queue and the clock alone.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId numCores)

/-- A delivered timeout fault keeps its own core's release queue sorted and
size-consistent: the charge's placement does, and nothing after it writes the
queue. -/
theorem timeoutTickDelivered?_replenishQueueValidOnCore {st st2 : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} {scId : SchedContextId}
    (h : timeoutTickDelivered? st c tid scId = some st2)
    (hV : replenishQueueValidOnCore st c) : replenishQueueValidOnCore st2 c := by
  unfold timeoutTickDelivered? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
      rw [replenishQueueValidOnCore_frame (timeoutFaultDeliverOnCore_replenishQueueOnCore _ _ _ _ _ _)]
      unfold timeoutChargeState
      split
      · exact hV
      · exact replenishOnCore_preserves_replenishQueueValidOnCore _ c scId
          ((replenishQueueValidOnCore_frame rfl).mpr hV)
    · cases h

/-- The core's successor leaves every release queue and the clock alone. -/
theorem scheduleLocalSuccessorFrom_preserves_replenishmentPipelineOrderOnCore
    (caller? : Option SeLe4n.ThreadId) (post : SystemState) (e d : CoreId)
    (h : replenishmentPipelineOrderOnCore post d) :
    replenishmentPipelineOrderOnCore (CoreDispatch.scheduleLocalSuccessorFrom caller? post e) d := by
  refine (replenishmentPipelineOrderOnCore_frame
    (scheduleLocalSuccessorFrom_replenishQueueOnCore caller? post e d) ?_).mpr h
  unfold CoreDispatch.scheduleLocalSuccessorFrom
  split
  · split
    · rename_i st' hH
      exact handleRescheduleSgiOnCore_machine_timer post e st' hH
    · rfl
  · rfl

/-- **Core `c`'s tick with the timeout fault establishes strict pipeline order
on its own queue**: the plain tick's guarantee, or the fault arm's drain at the
clock it runs at. -/
theorem timerTickTimeoutOnCore_establishes_replenishmentPipelineOrderOnCore_self
    (ctx : LabelingContext) (st : SystemState) (c : CoreId) (E : EntryPremises st)
    (hRef : st.releaseQueueRefined) (hValid : replenishQueueValidOnCore st c) :
    replenishmentPipelineOrderOnCore (timerTickTimeoutOnCore ctx st c) c := by
  rcases timerTickTimeoutOnCore_cases ctx st c with hE | ⟨tid, scId, st2, hD, hT, hE⟩ <;> rw [hE]
  · exact timerTickOnCore_establishes_replenishmentPipelineOrderOnCore_self st c hRef E.objInv hValid
  · obtain ⟨hCur, hNI, tcb, -, hTcb, hB, -⟩ := timeoutFaultDueOnCore_some hD
    have S := timeoutTickDelivered?_runQueueEntryStage hT E hCur hNI hTcb hB
    have hR2 := S.1.release E.objInv E.refined hRef
    have hI2 := (S.1.links E.objInv E.refined).1
    have hV2 := timeoutTickDelivered?_replenishQueueValidOnCore hT hValid
    refine scheduleLocalSuccessorFrom_preserves_replenishmentPipelineOrderOnCore _ _ c c ?_
    intro pair hMem
    rw [timerTickOnCorePrepared_machine_eq]
    refine drainDueOnCore_establishes c st2.machine.timer _ st2 hR2 hI2 hV2 ?_ pair hMem
    rw [(hR2 c).count]
    exact List.length_filter_le _ _

/-- WS-SM (PR #880 round 4, the drain guarantee), for the timer step with the
timeout fault: a core's **committed timer step** re-establishes strict
pipeline order on its own queue — the release queues travel across the clock
advance, the tick drains the due refills at the advanced clock, and the domain
tick preserves the result. -/
theorem perCoreTimerTickTimeoutStep_establishes_replenishmentPipelineOrderOnCore_self
    (ctx : LabelingContext) (st : SystemState) (coreId : UInt64) (h : coreId.toNat < numCores)
    (E : EntryPremises st) (hRef : st.releaseQueueRefined)
    (hValid : replenishQueueValidOnCore st ⟨coreId.toNat, h⟩) :
    replenishmentPipelineOrderOnCore (perCoreTimerTickTimeoutStep ctx st coreId).1
      ⟨coreId.toNat, h⟩ := by
  rw [perCoreTimerTickTimeoutStep_state ctx st coreId h]
  have hA : SystemState.releaseStateAgree (tickClockedState st ⟨coreId.toNat, h⟩) st :=
    .of_objects_eq (tickClockedState_objects _ _) (by rw [tickClockedState_scheduler])
  have hValid' : replenishQueueValidOnCore (tickClockedState st ⟨coreId.toNat, h⟩)
      ⟨coreId.toNat, h⟩ := by
    unfold replenishQueueValidOnCore; rw [hA.replenishQueueOnCore]; exact hValid
  have hSelf := timerTickTimeoutOnCore_establishes_replenishmentPipelineOrderOnCore_self ctx
    (tickClockedState st ⟨coreId.toNat, h⟩) ⟨coreId.toNat, h⟩ (E.clocked _) (hA.refined hRef)
    hValid'
  exact scheduleDomainOnCore_preserves_replenishmentPipelineOrderOnCore _
    ⟨coreId.toNat, h⟩ _ ⟨coreId.toNat, h⟩ hSelf (scheduleDomainOnCore_eq_state _ _)

end SeLe4n.Kernel
