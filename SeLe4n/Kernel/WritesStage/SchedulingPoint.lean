-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.Basic
import SeLe4n.Kernel.Architecture.SyscallReturn
import SeLe4n.Kernel.IPC.Invariant.CancelAllFrame
import SeLe4n.Kernel.MappingRecordPreservation
import SeLe4n.Kernel.SchedContext.SchedControl
import SeLe4n.Kernel.Capability.Invariant.Preservation.Bookkeeping

/-! # The scheduling point appends no physical write

The run-queue writes, the context save and restore, the switch and the
scheduling point itself write the object store, the scheduler and the register
banks: none of them records a physical write. -/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency (CoreId)

/-! ### The owed writes through the steps that record nothing

Each step below keeps the owed list (`pendingPhysicalWrites`); the lemmas are
simp lemmas, so a composite of them closes by `ledger_pending`. -/

/-- Closes a goal that a step keeps a ledger field, by cases on its branches
and the ledger-field simp set. -/
macro "ledger_field" : tactic => `(tactic| ((repeat' split) <;> first | rfl | simp))

namespace LedgerKept

variable (st : SystemState)

/-- Two states with the same ledger and drained flag owe the same writes. -/
theorem pending_of_fields {s s' : SystemState} (hL : s'.physicalWrites = s.physicalWrites)
    (hD : s'.physicalWritesDrained = s.physicalWritesDrained) :
    s'.pendingPhysicalWrites = s.pendingPhysicalWrites := by
  unfold SystemState.pendingPhysicalWrites; rw [hL, hD]

@[simp] theorem rewriteObject_physicalWrites (id : SeLe4n.ObjId) (o : KernelObject) (h) :
    (st.rewriteObject id o h).physicalWrites = st.physicalWrites := rfl

@[simp] theorem rewriteObject_physicalWritesDrained (id : SeLe4n.ObjId) (o : KernelObject) (h) :
    (st.rewriteObject id o h).physicalWritesDrained = st.physicalWritesDrained := rfl

@[simp] theorem runEnqueueAdmitted_physicalWrites (c : CoreId) (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    (st.runEnqueueAdmitted c t p).physicalWrites = st.physicalWrites := by
  rw [(SystemState.runEnqueueAdmitted_onlyObjectsSchedulerDiffer st c t p).eq]

@[simp] theorem runEnqueueAdmitted_physicalWritesDrained (c : CoreId) (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    (st.runEnqueueAdmitted c t p).physicalWritesDrained = st.physicalWritesDrained := by
  rw [(SystemState.runEnqueueAdmitted_onlyObjectsSchedulerDiffer st c t p).eq]

@[simp] theorem runEnqueueOnCore_physicalWrites (c : CoreId) (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    (st.runEnqueueOnCore c t p).physicalWrites = st.physicalWrites := by
  rw [(SystemState.runEnqueueOnCore_onlyObjectsSchedulerDiffer st c t p).eq]

@[simp] theorem runEnqueueOnCore_physicalWritesDrained (c : CoreId) (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    (st.runEnqueueOnCore c t p).physicalWritesDrained = st.physicalWritesDrained := by
  rw [(SystemState.runEnqueueOnCore_onlyObjectsSchedulerDiffer st c t p).eq]

@[simp] theorem runRemoveOnCore_physicalWrites (c : CoreId) (t : SeLe4n.ThreadId) :
    (st.runRemoveOnCore c t).physicalWrites = st.physicalWrites := by
  rw [(SystemState.runRemoveOnCore_onlyObjectsSchedulerDiffer st c t).eq]

@[simp] theorem runRemoveOnCore_physicalWritesDrained (c : CoreId) (t : SeLe4n.ThreadId) :
    (st.runRemoveOnCore c t).physicalWritesDrained = st.physicalWritesDrained := by
  rw [(SystemState.runRemoveOnCore_onlyObjectsSchedulerDiffer st c t).eq]

@[simp] theorem runDescheduleOnCore_physicalWrites (c : CoreId) (t : SeLe4n.ThreadId) :
    (st.runDescheduleOnCore c t).physicalWrites = st.physicalWrites := by
  rw [(SystemState.runDescheduleOnCore_onlyObjectsSchedulerDiffer st c t).eq]

@[simp] theorem runDescheduleOnCore_physicalWritesDrained (c : CoreId) (t : SeLe4n.ThreadId) :
    (st.runDescheduleOnCore c t).physicalWritesDrained = st.physicalWritesDrained := by
  rw [(SystemState.runDescheduleOnCore_onlyObjectsSchedulerDiffer st c t).eq]

@[simp] theorem runRequeueOnCore_physicalWrites (c : CoreId) (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    (st.runRequeueOnCore c t p).physicalWrites = st.physicalWrites := by
  rw [(SystemState.runRequeueOnCore_onlyObjectsSchedulerDiffer st c t p).eq]

@[simp] theorem runRequeueOnCore_physicalWritesDrained (c : CoreId) (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    (st.runRequeueOnCore c t p).physicalWritesDrained = st.physicalWritesDrained := by
  rw [(SystemState.runRequeueOnCore_onlyObjectsSchedulerDiffer st c t p).eq]

@[simp] theorem removeRunnableOnCore_physicalWrites (tid : SeLe4n.ThreadId) (c : CoreId) :
    (Kernel.removeRunnableOnCore st tid c).physicalWrites = st.physicalWrites := by
  rw [(removeRunnableOnCore_onlyObjectsSchedulerDiffer st tid c).eq]

@[simp] theorem removeRunnableOnCore_physicalWritesDrained (tid : SeLe4n.ThreadId) (c : CoreId) :
    (Kernel.removeRunnableOnCore st tid c).physicalWritesDrained = st.physicalWritesDrained := by
  rw [(removeRunnableOnCore_onlyObjectsSchedulerDiffer st tid c).eq]

@[simp] theorem parkUnfundedHeadOnCore_physicalWrites (c : CoreId) :
    (Kernel.parkUnfundedHeadOnCore st c).physicalWrites = st.physicalWrites := by
  rw [(parkUnfundedHeadOnCore_onlyObjectsSchedulerDiffer st c).eq]

@[simp] theorem parkUnfundedHeadOnCore_physicalWritesDrained (c : CoreId) :
    (Kernel.parkUnfundedHeadOnCore st c).physicalWritesDrained = st.physicalWritesDrained := by
  rw [(parkUnfundedHeadOnCore_onlyObjectsSchedulerDiffer st c).eq]

@[simp] theorem updateTcb_physicalWrites (tid : SeLe4n.ThreadId) (f : TCB → TCB) :
    (st.updateTcb tid f).physicalWrites = st.physicalWrites := by
  rw [(SystemState.onlyObjectsSchedulerDiffer.updateTcb st tid f).eq]

@[simp] theorem updateTcb_physicalWritesDrained (tid : SeLe4n.ThreadId) (f : TCB → TCB) :
    (st.updateTcb tid f).physicalWritesDrained = st.physicalWritesDrained := by
  rw [(SystemState.onlyObjectsSchedulerDiffer.updateTcb st tid f).eq]

@[simp] theorem saveOutgoingContextOnCore_physicalWrites (c : CoreId) :
    (Kernel.saveOutgoingContextOnCore st c).physicalWrites = st.physicalWrites := by
  unfold Kernel.saveOutgoingContextOnCore; ledger_field

@[simp] theorem saveOutgoingContextOnCore_physicalWritesDrained (c : CoreId) :
    (Kernel.saveOutgoingContextOnCore st c).physicalWritesDrained = st.physicalWritesDrained := by
  unfold Kernel.saveOutgoingContextOnCore; ledger_field

@[simp] theorem restoreIncomingContextOnCore_physicalWrites (c : CoreId) (tid : SeLe4n.ThreadId) :
    (Kernel.restoreIncomingContextOnCore st c tid).physicalWrites = st.physicalWrites := by
  unfold Kernel.restoreIncomingContextOnCore; ledger_field

@[simp] theorem restoreIncomingContextOnCore_physicalWritesDrained (c : CoreId) (tid : SeLe4n.ThreadId) :
    (Kernel.restoreIncomingContextOnCore st c tid).physicalWritesDrained = st.physicalWritesDrained := by
  unfold Kernel.restoreIncomingContextOnCore; ledger_field

@[simp] theorem restoreIncomingContextOnCoreUnlessCurrent_physicalWrites (c : CoreId) (tid : SeLe4n.ThreadId) :
    (Kernel.restoreIncomingContextOnCoreUnlessCurrent st c tid).physicalWrites = st.physicalWrites := by
  unfold Kernel.restoreIncomingContextOnCoreUnlessCurrent; ledger_field

@[simp] theorem restoreIncomingContextOnCoreUnlessCurrent_physicalWritesDrained (c : CoreId) (tid : SeLe4n.ThreadId) :
    (Kernel.restoreIncomingContextOnCoreUnlessCurrent st c tid).physicalWritesDrained = st.physicalWritesDrained := by
  unfold Kernel.restoreIncomingContextOnCoreUnlessCurrent; ledger_field

@[simp] theorem enqueueRunnableOnCore_physicalWrites (c : CoreId) (tid : SeLe4n.ThreadId) :
    (Kernel.enqueueRunnableOnCore st c tid).physicalWrites = st.physicalWrites := by
  unfold Kernel.enqueueRunnableOnCore; ledger_field

@[simp] theorem enqueueRunnableOnCore_physicalWritesDrained (c : CoreId) (tid : SeLe4n.ThreadId) :
    (Kernel.enqueueRunnableOnCore st c tid).physicalWritesDrained = st.physicalWritesDrained := by
  unfold Kernel.enqueueRunnableOnCore; ledger_field

@[simp] theorem clearReschedulePendingOnCore_physicalWrites (c : CoreId) :
    (st.clearReschedulePendingOnCore c).physicalWrites = st.physicalWrites := by
  unfold SystemState.clearReschedulePendingOnCore; ledger_field

@[simp] theorem clearReschedulePendingOnCore_physicalWritesDrained (c : CoreId) :
    (st.clearReschedulePendingOnCore c).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SystemState.clearReschedulePendingOnCore; ledger_field

@[simp] theorem preemptCurrentOnCore_physicalWrites (c : CoreId) (incoming : SeLe4n.ThreadId) :
    (Kernel.preemptCurrentOnCore st c incoming).physicalWrites = st.physicalWrites := by
  unfold Kernel.preemptCurrentOnCore; ledger_field

@[simp] theorem preemptCurrentOnCore_physicalWritesDrained (c : CoreId) (incoming : SeLe4n.ThreadId) :
    (Kernel.preemptCurrentOnCore st c incoming).physicalWritesDrained = st.physicalWritesDrained := by
  unfold Kernel.preemptCurrentOnCore; ledger_field

@[simp] theorem preemptCurrentOnCore_pending (c : CoreId) (incoming : SeLe4n.ThreadId) :
    (Kernel.preemptCurrentOnCore st c incoming).pendingPhysicalWrites = st.pendingPhysicalWrites :=
  pending_of_fields (by simp) (by simp)

@[simp] theorem dropCurrentOnCore_physicalWrites (c : CoreId) :
    (Kernel.dropCurrentOnCore st c).physicalWrites = st.physicalWrites := by
  unfold Kernel.dropCurrentOnCore; ledger_field

@[simp] theorem dropCurrentOnCore_physicalWritesDrained (c : CoreId) :
    (Kernel.dropCurrentOnCore st c).physicalWritesDrained = st.physicalWritesDrained := by
  unfold Kernel.dropCurrentOnCore; ledger_field

end LedgerKept

namespace WritesStage

variable {P : PhysicalWrite → Prop} {k : Nat}

/-- Closes a stage goal over a step that keeps the owed list. -/
macro "ledger_kept" : tactic => `(tactic| first | (apply WritesStage.of_pending_eq; simp; done) | (apply WritesStage.of_ledger_eq <;> simp))

end WritesStage

end SeLe4n.Kernel
