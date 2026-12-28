-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.MappingRecordStage.Thread

/-! # The run-queue writes and the scheduling point keep the mappings recorded

A run-queue write rewrites the threads' run-queue links alone
(`objectsAgreeOffRunLinks`), a context save or restore rewrites one thread's
register file or the machine, and a flag or current-slot write touches the
scheduler alone, so each is a `MappingStage`; so is the scheduling point a
reschedule runs (`handleRescheduleSgiOnCore`), built of them.
-/

namespace SeLe4n.Kernel

variable {H : Prop}

open SeLe4n.Model
open SeLe4n.Model.SystemState (MappingStage)
open SeLe4n.Kernel.Concurrency (CoreId)

theorem runEnqueueOnCore_mappingStage (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : MappingStage H st (st.runEnqueueOnCore c t p) :=
  MappingStage.of_objectsAgreeOffRunLinks (SystemState.runEnqueueOnCore_objects_invExt st c t p)
    (SystemState.runEnqueueOnCore_objectsAgreeOffRunLinks st c t p)
    (SystemState.runEnqueueOnCore_onlyObjectsSchedulerDiffer st c t p).ghostsKept

theorem runEnqueueAdmitted_mappingStage (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : MappingStage H st (st.runEnqueueAdmitted c t p) :=
  MappingStage.of_objectsAgreeOffRunLinks (SystemState.runEnqueueAdmitted_objects_invExt st c t p)
    (SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks st c t p)
    (SystemState.runEnqueueAdmitted_onlyObjectsSchedulerDiffer st c t p).ghostsKept

theorem runRemoveOnCore_mappingStage (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId) :
    MappingStage H st (st.runRemoveOnCore c t) :=
  MappingStage.of_objectsAgreeOffRunLinks (SystemState.runRemoveOnCore_objects_invExt st c t)
    (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks st c t)
    (SystemState.runRemoveOnCore_onlyObjectsSchedulerDiffer st c t).ghostsKept

theorem runDescheduleOnCore_mappingStage (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId) :
    MappingStage H st (st.runDescheduleOnCore c t) :=
  MappingStage.of_objectsAgreeOffRunLinks (SystemState.runDescheduleOnCore_objects_invExt st c t)
    (SystemState.runDescheduleOnCore_objectsAgreeOffRunLinks st c t)
    (SystemState.runDescheduleOnCore_onlyObjectsSchedulerDiffer st c t).ghostsKept

theorem runRequeueOnCore_mappingStage (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : MappingStage H st (st.runRequeueOnCore c t p) :=
  MappingStage.of_objectsAgreeOffRunLinks (SystemState.runRequeueOnCore_objects_invExt st c t p)
    (SystemState.runRequeueOnCore_objectsAgreeOffRunLinks st c t p)
    (SystemState.runRequeueOnCore_onlyObjectsSchedulerDiffer st c t p).ghostsKept

theorem removeRunnableOnCore_mappingStage (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId) :
    MappingStage H st (removeRunnableOnCore st tid c) :=
  MappingStage.of_objectsAgreeOffRunLinks (removeRunnableOnCore_objects_invExt st tid c)
    (removeRunnableOnCore_objectsAgreeOffRunLinks st tid c)
    ((removeRunnableOnCore_onlyObjectsSchedulerDiffer st tid c).ghostsKept
      (by rw [removeRunnableOnCore_objects_capacity]; exact Nat.le_refl _))

theorem enqueueRunnableOnCore_mappingStage (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId) :
    MappingStage H st (enqueueRunnableOnCore st c tid) :=
  MappingStage.of_kindPreservingWrite (enqueueRunnableOnCore_preserves_objects_invExt st c tid)
    (enqueueRunnableOnCore_kindPreservingWrite st c tid)

theorem markKeyChangeFor_mappingStage (st : SystemState) (tid : SeLe4n.ThreadId)
    (k : SeLe4n.Priority × SeLe4n.DomainId) :
    MappingStage H st (markKeyChangeFor st tid k) :=
  MappingStage.of_objects_eq (markKeyChangeFor_objects st tid k)
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, .of_objects_eq (markKeyChangeFor_objects st tid k)⟩ <;> ghost_field_kept)

/-- The candidacy hook writes reschedule flags only. -/
theorem markCandidacyGainFor_mappingStage (st : SystemState) (tid : SeLe4n.ThreadId) (b : Bool) :
    MappingStage H st (markCandidacyGainFor st tid b) :=
  MappingStage.of_objects_eq (markCandidacyGainFor_objects st tid b)
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, .of_objects_eq (markCandidacyGainFor_objects st tid b)⟩ <;> ghost_field_kept)

theorem markKeyChangeFrom_mappingStage (pre st : SystemState) (tid : SeLe4n.ThreadId) :
    MappingStage H st (markKeyChangeFrom pre st tid) :=
  MappingStage.of_objects_eq (markKeyChangeFrom_objects pre st tid)
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, .of_objects_eq (markKeyChangeFrom_objects pre st tid)⟩ <;> ghost_field_kept)

theorem saveOutgoingContextOnCore_mappingStage (st : SystemState) (c : CoreId) :
    MappingStage H st (saveOutgoingContextOnCore st c) := by
  unfold saveOutgoingContextOnCore
  split
  · exact MappingStage.refl _
  · exact updateTcb_mappingStage _ _ _

/-- The context restore writes registers alone. -/
theorem restoreIncomingContextOnCore_ghostsKept (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : SystemState.ghostsKept (restoreIncomingContextOnCore st c tid) st := by
  unfold restoreIncomingContextOnCore; split <;> exact ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩

/-- The switch, after its preempt, dequeues, restores and sets the current
thread: none of it moves a ghost. -/
theorem switchToThreadOnCore_ghostsKept {st st' : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} (h : switchToThreadOnCore st c tid = .ok st') :
    SystemState.ghostsKept st' (preemptCurrentOnCore st c tid) := by
  unfold switchToThreadOnCore at h
  split at h
  · split at h
    · rw [← Except.ok.inj h]
      refine (?_ : SystemState.ghostsKept _
        (restoreIncomingContextOnCoreUnlessCurrent
          ((preemptCurrentOnCore st c tid).runRemoveOnCore c tid) c tid)).trans
        ((?_ : SystemState.ghostsKept _ ((preemptCurrentOnCore st c tid).runRemoveOnCore c tid)).trans
          (SystemState.runRemoveOnCore_onlyObjectsSchedulerDiffer _ _ _).ghostsKept)
      · exact ⟨rfl, rfl, rfl, Nat.le_refl _, ⟨rfl, rfl⟩, rfl, fun h => ⟨h, fun _ => rfl⟩⟩
      · unfold restoreIncomingContextOnCoreUnlessCurrent
        split
        · exact .refl _
        · exact restoreIncomingContextOnCore_ghostsKept _ _ _
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem restoreIncomingContextOnCore_mappingStage (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : MappingStage H st (restoreIncomingContextOnCore st c tid) :=
  MappingStage.of_objects_eq (restoreIncomingContextOnCore_objects st c tid)
    (restoreIncomingContextOnCore_ghostsKept st c tid)

theorem preemptCurrentOnCore_mappingStage (st : SystemState) (c : CoreId)
    (incoming : SeLe4n.ThreadId) : MappingStage H st (preemptCurrentOnCore st c incoming) := by
  unfold preemptCurrentOnCore
  split
  · exact MappingStage.refl _
  · split
    · exact MappingStage.refl _
    · split
      · rename_i prevTcb h _
        exact (MappingStage.rewriteObject_tcb h _).trans (runEnqueueOnCore_mappingStage _ _ _ _)
      · exact MappingStage.refl _

theorem switchToThreadOnCore_mappingStage {st st' : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} (h : switchToThreadOnCore st c tid = .ok st') : MappingStage H st st' :=
  (preemptCurrentOnCore_mappingStage st c tid).trans
    (MappingStage.of_objectsAgreeOffRunLinks
      (fun hI => by
        have := switchToThreadOnCore_ok_objects st st' c tid h
        rw [this]; exact SystemState.runRemoveOnCore_objects_invExt _ _ _ hI)
      (switchToThreadOnCore_objectsAgreeOffRunLinks_preempt st c tid st' h)
      (switchToThreadOnCore_ghostsKept h)
      (by
        rw [SeLe4n.Kernel.LedgerKept.preemptCurrentOnCore_pending]
        exact SeLe4n.Kernel.LedgerKept.pending_of_fields
          (by unfold switchToThreadOnCore at h; ledger_ok h)
          (by unfold switchToThreadOnCore at h; ledger_ok h)))

theorem dropCurrentOnCore_mappingStage (st : SystemState) (c : CoreId) :
    MappingStage H st (dropCurrentOnCore st c) :=
  (preemptCurrentOnCore_mappingStage st c (idleThreadId c)).trans
    (MappingStage.of_objects_eq (dropCurrentOnCore_objects st c))

theorem clearReschedulePendingOnCore_mappingStage (st : SystemState) (c : CoreId) :
    MappingStage H st (st.clearReschedulePendingOnCore c) :=
  MappingStage.of_objects_eq (SystemState.clearReschedulePendingOnCore_objects st c)

theorem parkUnfundedHeadOnCore_mappingStage (st : SystemState) (c : CoreId) :
    MappingStage H st (parkUnfundedHeadOnCore st c) :=
  MappingStage.of_objectsAgreeOffRunLinks (parkUnfundedHeadOnCore_objects_invExt st c)
    (parkUnfundedHeadOnCore_objectsAgreeOffRunLinks st c)
    (parkUnfundedHeadOnCore_onlyObjectsSchedulerDiffer st c).ghostsKept

/-- **The scheduling point keeps the mappings recorded**: the switch, the drop
of an out-of-domain incumbent, and the flag clear. -/
theorem handleRescheduleSgiOnCore_mappingStage {st st' : SystemState} {c : CoreId}
    (h : handleRescheduleSgiOnCore st c = .ok st') : MappingStage H st st' := by
  unfold handleRescheduleSgiOnCore at h
  split at h
  · cases h
  · split at h <;> cases h
    · exact (dropCurrentOnCore_mappingStage st c).trans (parkUnfundedHeadOnCore_mappingStage _ c)
    · exact parkUnfundedHeadOnCore_mappingStage st c
  · split at h
    · split at h
      · rename_i st1 hS
        cases h
        exact (switchToThreadOnCore_mappingStage hS).trans (clearReschedulePendingOnCore_mappingStage _ c)
      · split at h <;> cases h
        · exact (dropCurrentOnCore_mappingStage st c).trans
            (parkUnfundedHeadOnCore_mappingStage _ c)
        · exact parkUnfundedHeadOnCore_mappingStage st c
    · cases h; exact clearReschedulePendingOnCore_mappingStage st c

end SeLe4n.Kernel
