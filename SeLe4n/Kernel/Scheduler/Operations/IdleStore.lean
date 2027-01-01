-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.State
import SeLe4n.Model.IntermediateState
import SeLe4n.Kernel.Scheduler.IdleThread
import SeLe4n.Kernel.Scheduler.RunQueueLinkFrame
import SeLe4n.Kernel.SchedContext.InitialContext

/-!
# The per-core idle store — one body for the kernel model and the boot

`storeIdleThreadOnCore` stores core `c`'s ready idle TCB at
`(idleThreadId c).toObjId` and writes nothing else: **an idle thread is never
queued**.  As in seL4, the idle thread runs only when its core's run queue holds
nothing to dispatch — the scheduling point's `idleFallbackOnCore` makes it
current then — and a preemption never puts it back on a queue
(`runEnqueueAdmits` refuses it).  So the queue a core selects from holds user
threads alone, and no scheduler proof has an idle member to step around
(`currentDequeuedUnique.idleOff`).

It is also **what the production boot runs**: `Platform.Boot.storeIdleThread
ist c` is this operation on `ist.state`, with the intermediate state's four
structural witnesses carried by the theorems in §3 below.  The definition lives
here, in a production module upstream of the boot, so the boot and the kernel
model share one body; `PerCoreIdle` keeps the per-core scheduler-invariant
surface and consumes this.

What is stated here is exactly what is stated over `Model` vocabulary: the
definitional frames (§1), the object-store frames and the run-queue agreement
(§2), and the four `IntermediateState` witnesses plus the index bound the boot's
capacity theorem reads (§3).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

-- ============================================================================
-- §1  `storeIdleThreadOnCore` and its definitional frames
-- ============================================================================

/-- **WS-SX SX60.2**: core `c`'s idle context, as seL4-MCS's boot configures
`ksIdleThreadSC` (`create_idle_thread` calls `configure_sched_context` with the
boot time slice): round robin, the whole budget in one refill released at time
0, bound to core `c`'s idle thread.  The tick never charges it
(`timerTickBudgetOnCore`, seL4's `chargeBudget` leaving `ksIdleSC` alone), so it
never changes. -/
def idleContextOf (c : CoreId) : SchedContext :=
  initialContextOf (default : SchedulerState).configDefaultTimeSlice 0 (idleThreadId c)
    (SchedContext.empty (idleSchedContextId c))

/-- **WS-SX SX60.2**: store core `c`'s idle context at its reserved id. -/
noncomputable def storeIdleContextOnCore (st : SystemState) (c : CoreId) : SystemState :=
  st.withObjectStored (idleSchedContextId c).toObjId (KernelObject.schedContext (idleContextOf c))

/-- Store core `c`'s idle context (WS-SX SX60.2), then its ready idle TCB, bound
to that context.  Through the pure store `SystemState.withObjectStored`, because
a key may hold nothing and a store is what registers a new object in
`objectIndex`, `objectIndexSet` and the kind table.  The TCB claims no run-queue
place (`readyIdleThread` carries no run links), and no queue is written.

Footprint: WRITES the object-store slots `(idleSchedContextId c).toObjId` and
`(idleThreadId c).toObjId` alone, guarded by the table-level `objStore` lock
(`storeIdleThreadOnCoreLockSet`, `PerCoreIdle`). -/
noncomputable def storeIdleThreadOnCore (st : SystemState) (c : CoreId) : SystemState :=
  (storeIdleContextOnCore st c).withObjectStored (idleThreadId c).toObjId
    (KernelObject.tcb (readyIdleThread c))

/-- WS-ZA ZA6.2: the compiled store.  The idle TCB and the idle context are
built from the defaults' constants, which the compiled kernel holds as shared
values, so the first entry that wrote one (the first tick on a core running its
idle thread saved a frame into the TCB) copied it.  The store gives each its own
cells (`KernelObject.unshare`, the identity), as the boot does every initial
object (`createBootObject`).  Proven equal (`storeIdleThreadOnCore_eq_impl`). -/
def storeIdleThreadOnCoreImpl (st : SystemState) (c : CoreId) : SystemState :=
  (st.withObjectStored (idleSchedContextId c).toObjId
      (KernelObject.schedContext (idleContextOf c)).unshare).withObjectStored
    (idleThreadId c).toObjId (KernelObject.tcb (readyIdleThread c)).unshare

@[csimp] theorem storeIdleThreadOnCore_eq_impl :
    @storeIdleThreadOnCore = @storeIdleThreadOnCoreImpl := rfl

/-- The store writes no scheduler field. -/
theorem storeIdleThreadOnCore_scheduler (st : SystemState) (c : CoreId) :
    (storeIdleThreadOnCore st c).scheduler = st.scheduler :=
  (SystemState.withObjectStored_scheduler _ _ _).trans (SystemState.withObjectStored_scheduler _ _ _)

/-- The store frames the machine state. -/
theorem storeIdleThreadOnCore_machine (st : SystemState) (c : CoreId) :
    (storeIdleThreadOnCore st c).machine = st.machine :=
  (storeObject_machine_eq _ _ _ _ (SystemState.storeObject_eq_withObjectStored _ _ _)).trans
    (storeObject_machine_eq _ _ _ _ (SystemState.storeObject_eq_withObjectStored _ _ _))

/-- The store's object table is the two inserts. -/
theorem storeIdleThreadOnCore_objects (st : SystemState) (c : CoreId) :
    (storeIdleThreadOnCore st c).objects =
      (st.objects.insert (idleSchedContextId c).toObjId
        (KernelObject.schedContext (idleContextOf c))).insert
        (idleThreadId c).toObjId (KernelObject.tcb (readyIdleThread c)) := by
  unfold storeIdleThreadOnCore storeIdleContextOnCore
  rw [SystemState.withObjectStored_objects, SystemState.withObjectStored_objects]

/-- The context store keeps the object-store invariant. -/
theorem storeIdleContextOnCore_preserves_objects_invExt (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) : (storeIdleContextOnCore st c).objects.invExt :=
  SystemState.withObjectStored_preserves_objects_invExt _ _ _ hInv

/-- No core's run queue changes: the idle thread is placed on none. -/
theorem storeIdleThreadOnCore_runQueueOnCore (st : SystemState) (c c' : CoreId) :
    (storeIdleThreadOnCore st c).scheduler.runQueueOnCore c' =
      st.scheduler.runQueueOnCore c' := by
  rw [storeIdleThreadOnCore_scheduler]

/-- The store does not touch any core's active domain. -/
theorem storeIdleThreadOnCore_activeDomainOnCore (st : SystemState) (c c' : CoreId) :
    (storeIdleThreadOnCore st c).scheduler.activeDomainOnCore c' =
      st.scheduler.activeDomainOnCore c' := by
  rw [storeIdleThreadOnCore_scheduler]

/-- The store does not touch any core's current slot. -/
theorem storeIdleThreadOnCore_currentOnCore (st : SystemState) (c c' : CoreId) :
    (storeIdleThreadOnCore st c).scheduler.currentOnCore c' =
      st.scheduler.currentOnCore c' := by
  rw [storeIdleThreadOnCore_scheduler]

-- ============================================================================
-- §2  The object-store frames and the run-queue agreement
-- ============================================================================

/-- After the store, core `c`'s idle slot holds the ready idle TCB. -/
theorem storeIdleThreadOnCore_objects_self (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) :
    (storeIdleThreadOnCore st c).objects[(idleThreadId c).toObjId]? =
      some (KernelObject.tcb (readyIdleThread c)) :=
  SystemState.withObjectStored_objects_self _ _ _
    (storeIdleContextOnCore_preserves_objects_invExt st c hInv)

/-- **WS-SX SX60.2**: after the store, core `c`'s idle context slot holds the
idle context. -/
theorem storeIdleThreadOnCore_objects_context (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) :
    (storeIdleThreadOnCore st c).objects[(idleSchedContextId c).toObjId]? =
      some (KernelObject.schedContext (idleContextOf c)) := by
  rw [storeIdleThreadOnCore_objects,
    ObjectStore.getElem?_insert_ne _ _ (idleSchedContextId_toObjId_ne_idleThreadId c c)
      (ObjectStore.invExt_insert _ _ _ hInv)]
  exact ObjectStore.getElem?_insert_self _ _ _ hInv

/-- The store frames the object-store slot of any `ObjId` other than core `c`'s
two idle slots. -/
theorem storeIdleThreadOnCore_objects_ne (st : SystemState) (c : CoreId) (oid : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (h : (idleThreadId c).toObjId ≠ oid)
    (hS : (idleSchedContextId c).toObjId ≠ oid) :
    (storeIdleThreadOnCore st c).objects[oid]? = st.objects[oid]? := by
  rw [storeIdleThreadOnCore_objects,
    ObjectStore.getElem?_insert_ne _ _ (Ne.symm h) (ObjectStore.invExt_insert _ _ _ hInv)]
  exact ObjectStore.getElem?_insert_ne st.objects _ (Ne.symm hS) hInv

/-- The store frames every slot outside the idle objects' range. -/
theorem storeIdleThreadOnCore_objects_ne_of_not_idle (st : SystemState) (c : CoreId)
    (oid : SeLe4n.ObjId) (hInv : st.objects.invExt) (h : isIdleObjId oid = false) :
    (storeIdleThreadOnCore st c).objects[oid]? = st.objects[oid]? :=
  storeIdleThreadOnCore_objects_ne st c oid hInv
    (fun e => by rw [← e, isIdleObjId_idleThreadId_toObjId] at h; exact Bool.noConfusion h)
    (fun e => by rw [← e, isIdleObjId_idleSchedContextId_toObjId] at h; exact Bool.noConfusion h)

/-- After the store, core `c`'s idle thread resolves to the ready idle TCB. -/
theorem storeIdleThreadOnCore_getTcb?_self (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) :
    (storeIdleThreadOnCore st c).getTcb? (idleThreadId c) = some (readyIdleThread c) :=
  (SystemState.getTcb?_eq_some_iff _ _ _).mpr (storeIdleThreadOnCore_objects_self st c hInv)

/-- Every other thread resolves as before. -/
theorem storeIdleThreadOnCore_getTcb?_ne (st : SystemState) (c : CoreId)
    (other : SeLe4n.ThreadId) (hInv : st.objects.invExt) (hNe : other ≠ idleThreadId c)
    (hS : (idleSchedContextId c).toObjId ≠ other.toObjId) :
    (storeIdleThreadOnCore st c).getTcb? other = st.getTcb? other := by
  have hNeO : (idleThreadId c).toObjId ≠ other.toObjId := fun he =>
    hNe (ThreadId.toObjId_injective _ _ he).symm
  unfold SystemState.getTcb?
  rw [storeIdleThreadOnCore_objects_ne st c _ hInv hNeO hS]

/-- **WS-SX SX60.2**: core `c`'s idle context slot holds no thread — what a
state the store is applied to must give for the store to keep every other
thread resolving: the store puts the idle context there. -/
def idleContextSlotThreadFree (st : SystemState) (c : CoreId) : Prop :=
  ∀ tcb, st.objects[(idleSchedContextId c).toObjId]? ≠ some (.tcb tcb)

/-- A thread that resolves sits outside an idle context slot that holds no
thread. -/
theorem idleSchedContextId_toObjId_ne_of_getTcb? {st : SystemState} {c : CoreId}
    (hNo : idleContextSlotThreadFree st c) {other : SeLe4n.ThreadId} {tcb : TCB}
    (h : st.getTcb? other = some tcb) : (idleSchedContextId c).toObjId ≠ other.toObjId := by
  intro e
  exact hNo tcb (e ▸ (SystemState.getTcb?_eq_some_iff _ _ _).mp h)

/-- A thread other than core `c`'s idle thread that resolves after the store
resolved to the same TCB before it: the store's other write is a context. -/
theorem storeIdleThreadOnCore_getTcb?_of_after (st : SystemState) (c : CoreId)
    (other : SeLe4n.ThreadId) (hInv : st.objects.invExt) (hNe : other ≠ idleThreadId c)
    {tcb : TCB} (h : (storeIdleThreadOnCore st c).getTcb? other = some tcb) :
    st.getTcb? other = some tcb := by
  by_cases hS : (idleSchedContextId c).toObjId = other.toObjId
  · have hO := (SystemState.getTcb?_eq_some_iff _ _ _).mp h
    rw [← hS, storeIdleThreadOnCore_objects_context st c hInv] at hO
    cases hO
  · rwa [storeIdleThreadOnCore_getTcb?_ne st c other hInv hNe hS] at h

/-- The store keeps every run queue in agreement with the threads' links,
provided no queue holds core `c`'s idle thread: the stored TCB claims no place
and no queue is written. -/
theorem storeIdleThreadOnCore_runQueueRefined (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) (hR : st.runQueueRefined)
    (hNone : ∀ c', (st.scheduler.runQueueOnCore c').contains (idleThreadId c) = false)
    (hNoneS : ∀ c', (st.scheduler.runQueueOnCore c').contains
      ⟨(idleSchedContextId c).toObjId.word⟩ = false) :
    (storeIdleThreadOnCore st c).runQueueRefined :=
  have hR1 : (storeIdleContextOnCore st c).runQueueRefined :=
    SystemState.withObjectStored_schedContext_runQueueRefined hInv
      (fun c' => by rw [(hR c').contains]; exact hNoneS c') hR
  SystemState.withObjectStored_tcb_runQueueRefined (t := readyIdleThread c)
    (storeIdleContextOnCore_preserves_objects_invExt st c hInv) rfl
    (fun c' => by
      rw [(hR1 c').contains, show (storeIdleContextOnCore st c).scheduler = st.scheduler from
        SystemState.withObjectStored_scheduler _ _ _]; exact hNone c') hR1

/-- The store preserves the object-store RobinHood invariant. -/
theorem storeIdleThreadOnCore_preserves_objects_invExt (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) : (storeIdleThreadOnCore st c).objects.invExt :=
  SystemState.withObjectStored_preserves_objects_invExt _ _ _
    (storeIdleContextOnCore_preserves_objects_invExt st c hInv)

-- ============================================================================
-- §3  The boot's structural witnesses
-- ============================================================================

/-- The store adds at most two index entries. -/
theorem storeIdleThreadOnCore_objectIndex_length_le (st : SystemState) (c : CoreId) :
    (storeIdleThreadOnCore st c).objectIndex.length ≤ st.objectIndex.length + 2 :=
  Nat.le_trans (SystemState.withObjectStored_objectIndex_length_le _ _ _)
    (Nat.add_le_add_right (SystemState.withObjectStored_objectIndex_length_le _ _ _) 1)

/-- The store preserves `allTablesInvExtK`. -/
theorem storeIdleThreadOnCore_preserves_allTablesInvExtK (st : SystemState) (c : CoreId)
    (hAll : st.allTablesInvExtK) : (storeIdleThreadOnCore st c).allTablesInvExtK :=
  SystemState.withObjectStored_preserves_allTablesInvExtK _ _ _
    (SystemState.withObjectStored_preserves_allTablesInvExtK _ _ _ hAll)

/-- The store preserves the per-object slot invariant, which every slot store
satisfies by construction (`perObjectSlotsInvariant_holds`). -/
theorem storeIdleThreadOnCore_preserves_perObjectSlotsInvariant (st : SystemState)
    (c : CoreId) (_hInv : st.objects.invExt) (_hSlots : perObjectSlotsInvariant st) :
    perObjectSlotsInvariant (storeIdleThreadOnCore st c) :=
  perObjectSlotsInvariant_holds _

/-- The store preserves the lifecycle metadata's consistency with the object
store — the store's own theorem. -/
theorem storeIdleThreadOnCore_preserves_objectTypeMetadataConsistent (st : SystemState)
    (c : CoreId) (hAll : st.allTablesInvExtK)
    (hC : SystemState.objectTypeMetadataConsistent st) :
    SystemState.objectTypeMetadataConsistent (storeIdleThreadOnCore st c) :=
  SystemState.withObjectStored_preserves_objectTypeMetadataConsistent _ _ _
    (SystemState.withObjectStored_preserves_allTablesInvExtK _ _ _ hAll).objects.1
    (SystemState.withObjectStored_preserves_objectTypeMetadataConsistent _ _ _
      hAll.objects.1 hC)

/-- WS-UC UC2: the store keeps the bookkeeping in agreement. -/
theorem storeIdleThreadOnCore_preserves_bookkeepingAgreesUnbounded (st : SystemState) (c : CoreId)
    (hAll : st.allTablesInvExtK) (h : st.bookkeepingAgreesUnbounded) :
    (storeIdleThreadOnCore st c).bookkeepingAgreesUnbounded :=
  SystemState.withObjectStored_preserves_bookkeepingAgreesUnbounded _ _ _
    (SystemState.withObjectStored_preserves_allTablesInvExtK _ _ _ hAll)
    (SystemState.withObjectStored_preserves_bookkeepingAgreesUnbounded _ _ _ hAll h)

end SeLe4n.Kernel
