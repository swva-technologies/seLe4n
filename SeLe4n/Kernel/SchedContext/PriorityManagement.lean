-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Scheduler.Operations

/-! # D2: Priority Management Operations

The building blocks of the priority-control operations `setPriorityOnCore` and
`setMCPriorityOnCore` (`SchedContext/PriorityManagementPerCore.lean`): the authority
check, the priority write and the run-queue bucket migration. As in seL4-MCS, the
priority belongs to the thread (`TCB.priority`), not to its scheduling context.

## MCP Authority Model

The Maximum Controlled Priority (MCP) ceiling prevents privilege escalation:
a thread can only set another thread's priority up to its own MCP. This
ensures the authority hierarchy is monotonically non-increasing.

## Priority Update Path

The target's own `TCB.priority` is written, whatever scheduling context it runs on.

## Run Queue Migration

When priority changes for a thread currently in the run queue, the thread
is removed and re-inserted at the new priority bucket to maintain correct
scheduling order.
-/

namespace SeLe4n.Kernel.SchedContext.PriorityManagement

open SeLe4n
open SeLe4n.Kernel.Concurrency (bootCoreId)
open SeLe4n.Model
open SeLe4n.Kernel

-- ============================================================================
-- D2-D: validatePriorityAuthority
-- ============================================================================

/-- D2-D: Validate that the caller has sufficient MCP authority to assign
the given priority. Returns `illegalAuthority` if `targetPriority > caller.mcp`.
This is the MCP ceiling check — the primary defense against priority escalation.
A priority is a byte (`Priority`), so every value fits the hardware's 8-bit
priority registers and no further bound is tested. -/
def validatePriorityAuthority (callerTcb : TCB) (targetPriority : SeLe4n.Priority)
    : Except KernelError Unit :=
  if targetPriority.val ≤ callerTcb.maxControlledPriority.val then .ok ()
  else .error .illegalAuthority

/-- Helper: write a thread's new base priority into its own TCB, the priority's
one home, and return the updated state.

**WS-OD (v0.35.3) — a donee's priority is its own.**  `.tcbSetPriority` /
`.tcbSetMCPriority` are authorised by a TCB write capability on the **target**
plus the caller's MCP headroom, which says nothing about a donor; writing the
donor's reservation was an authority crossing (registered in
`docs/REGISTERED_DEBT.md` §C and closed at `v0.35.3`).

**WS-SX SX6.4**: a scheduling context carries no priority at all (seL4-MCS's
`sched_context_t` holds budget, period and refills), so there is no reservation
to write at any binding and no mirror to keep in step.  The record handed in is
no longer read; the write rewrites the record the store holds
(`SystemState.updateTcb`), so a caller that resolved the thread at an earlier
state cannot write a stale copy back. -/
@[inline] def updatePrioritySource (st : SystemState) (tid : SeLe4n.ThreadId)
    (_tcb : TCB) (newPriority : SeLe4n.Priority) : SystemState :=
  -- WS-SX SX6.4: the thread's own TCB at every binding, its priority's only
  -- home: a scheduling context carries no priority (seL4-MCS's
  -- `setPriority` writes `tcb->tcbPriority` alone).
  st.updateTcb tid fun t => { t with priority := newPriority }

/-- **The frame belongs to the write** (`v0.35.98`).  `updatePrioritySource`
moves objects and nothing else, at either binding — stated once here rather than
re-derived per field, because the `.bound` arm became a *pair* of writes in this
cut and six consumers were each running their own two-branch case analysis over
its shape.  Every `_scheduler_eq` / `_lifecycle_eq` / … transport lemma in
`SchedContext/Invariant/PriorityPreservation.lean` is now one application of
this, so a third write added to either arm costs them nothing. -/
theorem updatePrioritySource_only_modifies_objects
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (newPriority : SeLe4n.Priority) :
    ∃ objects', updatePrioritySource st tid tcb newPriority
      = { st with objects := objects' } := by
  unfold updatePrioritySource
  rw [SystemState.updateTcb_eq_objects_update]
  exact ⟨_, rfl⟩

/-- The priority write keeps the object store well-formed — a typed
read-modify-write at each binding. -/
theorem updatePrioritySource_preserves_objects_invExt
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (newPriority : SeLe4n.Priority) (hInv : st.objects.invExt) :
    (updatePrioritySource st tid tcb newPriority).objects.invExt := by
  unfold updatePrioritySource
  exact SystemState.updateTcb_preserves_objects_invExt _ _ _ hInv

/-- WS-OD (v0.35.3): the payoff — a priority update on a **donated** thread
writes that thread's own TCB and nothing else, so the donor's reservation is
untouched.  Stated as an exact equation on the resulting state rather than as
an inequality about the SchedContext, because "does not write object `X`" is
satisfied by an operation that writes object `Y` instead and this says *which*
object is written. -/
theorem updatePrioritySource_donated (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (newPriority : SeLe4n.Priority)
    (hTcb : st.getTcb? tid = some tcb) :
    updatePrioritySource st tid tcb newPriority =
      { st with objects :=
          st.objects.insert tid.toObjId (.tcb { tcb with priority := newPriority }) } := by
  unfold updatePrioritySource
  exact SystemState.updateTcb_eq_of_some hTcb _

/-- WS-OD (v0.35.3): the security statement, in the form the finding was
reported in — a priority update on a donee leaves the **donor's** scheduling
context byte-for-byte unchanged.  Requires only `invExt` on the object store
(`v0.35.71`): the typed rewrite fires only at a key holding a TCB, so it can
reach no SchedContext at any key — the key-distinctness hypothesis the raw
insert needed (`tid.toObjId ≠ scId.toObjId`, which `objectIndexBounded` gave on
a reachable state) is gone, and with it the one way this statement could have
been vacuous. -/
theorem updatePrioritySource_donated_preserves_donor_schedContext
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (newPriority : SeLe4n.Priority)
    {scId : SeLe4n.SchedContextId}
    (hExt : st.objects.invExt) :
    (updatePrioritySource st tid tcb newPriority).getSchedContext? scId =
      st.getSchedContext? scId := by
  unfold updatePrioritySource
  exact SystemState.updateTcb_getSchedContext? st tid _ hExt scId

/-- Helper: if a thread is in the run queue, remove it and re-insert at
its new priority, which keeps the thread in the bucket its priority names. -/
def migrateRunQueueBucketOnCore (st : SystemState) (tid : SeLe4n.ThreadId)
    (newPriority : SeLe4n.Priority) (homeCore : Concurrency.CoreId) : SystemState :=
  if st.queuedOn homeCore tid then
    -- The thread leaves its bucket and joins the tail of the new one through
    -- its TCB run-queue links (WS-ZA ZA4.5).
    st.runRequeueOnCore homeCore tid newPriority
  else
    st

/-- **`v0.35.167` (WS-RR RR8.12 Cut C3b-i): the bucket migration moves no
replenish entry.**

It writes one run queue and nothing else, so a priority change's scheduler
footprint declares **no** replenish-queue member — and a footprint that declares
one it does not write is wider than its operation, which costs the arm the lock
contention SM8.D's CC-5 measures.  The exactness half of that declaration: the
`_replenishQueueOnCore` frames the `.call` / `.reply` / `.receive` arms carry for
the same reason. -/
@[simp] theorem migrateRunQueueBucketOnCore_replenishQueueOnCore (st : SystemState)
    (tid : SeLe4n.ThreadId) (newPriority : SeLe4n.Priority) (homeCore c : Concurrency.CoreId) :
    (migrateRunQueueBucketOnCore st tid newPriority homeCore).scheduler.replenishQueueOnCore c
      = st.scheduler.replenishQueueOnCore c := by
  unfold migrateRunQueueBucketOnCore
  split
  · simp
  · rfl

/-- WS-ZA ZA4.5: the bucket migration touches the object store only in run-queue
links. -/
theorem migrateRunQueueBucketOnCore_objectsAgreeOffRunLinks (st : SystemState)
    (tid : SeLe4n.ThreadId) (newPriority : SeLe4n.Priority) (homeCore : Concurrency.CoreId) :
    (migrateRunQueueBucketOnCore st tid newPriority homeCore).objectsAgreeOffRunLinks st := by
  unfold migrateRunQueueBucketOnCore
  split
  · exact SystemState.runRequeueOnCore_objectsAgreeOffRunLinks _ _ _ _
  · exact .refl _

/-- WS-ZA ZA4.5: the bucket migration rewrites only the object store and the
scheduler. -/
theorem migrateRunQueueBucketOnCore_onlyObjectsSchedulerDiffer (st : SystemState)
    (tid : SeLe4n.ThreadId) (newPriority : SeLe4n.Priority) (homeCore : Concurrency.CoreId) :
    SystemState.onlyObjectsSchedulerDiffer (migrateRunQueueBucketOnCore st tid newPriority homeCore) st := by
  unfold migrateRunQueueBucketOnCore
  split
  · exact SystemState.runRequeueOnCore_onlyObjectsSchedulerDiffer _ _ _ _
  · exact .refl _

/-- WS-UC UC3: the bucket migration keeps the store's capacity. -/
@[simp] theorem migrateRunQueueBucketOnCore_objects_capacity (st : SystemState)
    (tid : SeLe4n.ThreadId) (newPriority : SeLe4n.Priority) (homeCore : Concurrency.CoreId) :
    (migrateRunQueueBucketOnCore st tid newPriority homeCore).objects.capacity =
      st.objects.capacity := by
  unfold migrateRunQueueBucketOnCore
  split <;> simp

theorem migrateRunQueueBucketOnCore_objects_invExt (st : SystemState)
    (tid : SeLe4n.ThreadId) (newPriority : SeLe4n.Priority) (homeCore : Concurrency.CoreId)
    (hInv : st.objects.invExt) :
    (migrateRunQueueBucketOnCore st tid newPriority homeCore).objects.invExt := by
  unfold migrateRunQueueBucketOnCore
  split
  · exact SystemState.runRequeueOnCore_objects_invExt _ _ _ _ hInv
  · exact hInv

/-- WS-ZA ZA4.5: the priority write keeps the run queues in agreement with the
links — it writes the thread's `priority`, no link. -/
theorem updatePrioritySource_runQueueStage (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (newPriority : SeLe4n.Priority) :
    SystemState.RunQueueStage st (updatePrioritySource st tid tcb newPriority) := by
  unfold updatePrioritySource
  exact SystemState.RunQueueStage.updateTcb _ tid (fun _ _ => rfl)

/-- WS-ZA ZA4.5: the priority write keeps every thread's core code. -/
theorem updatePrioritySource_runCoreCode (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (newPriority : SeLe4n.Priority) (hInv : st.objects.invExt)
    (y : SeLe4n.ThreadId) :
    ((updatePrioritySource st tid tcb newPriority).getTcb? y).map TCB.runCoreCode =
      (st.getTcb? y).map TCB.runCoreCode := by
  unfold updatePrioritySource
  exact SystemState.updateTcb_runCoreCode _ _ (fun t => { t with priority := newPriority })
    (fun _ => rfl) hInv y

/-- WS-ZA ZA4.5: the bucket migration keeps the agreement — it re-keys a thread
its home queue holds, which under the agreement that core's links queue. -/
theorem migrateRunQueueBucketOnCore_runQueueStage (st : SystemState)
    (tid : SeLe4n.ThreadId) (newPriority : SeLe4n.Priority) (homeCore : Concurrency.CoreId) :
    SystemState.RunQueueStage st (migrateRunQueueBucketOnCore st tid newPriority homeCore) := by
  unfold migrateRunQueueBucketOnCore
  split
  · rename_i hMem
    have hq : (st.runLinkOn homeCore tid).queued = true := by
      rw [← SystemState.queuedOn_eq_runLinkOn]; exact hMem
    exact SystemState.RunQueueStage.runRequeueOnCore _ _ _ _ hq
  · exact .refl _

end SeLe4n.Kernel.SchedContext.PriorityManagement
