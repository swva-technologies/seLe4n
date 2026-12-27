-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.SchedContext.PriorityManagementPerCore
import SeLe4n.Kernel.Scheduler.Operations.PerCoreWake
import SeLe4n.Kernel.Scheduler.SchedFootprint

/-!
# The `.tcbSetPriority` and `.tcbSetMCPriority` arms' scheduler footprint

`priorityControlWriteSet` and `schedLockSet_priorityControlOnCore`, beside the
transitions they are about (`setPriorityOnCore`, `setMCPriorityOnCore`,
`SchedContext/PriorityManagementPerCore.lean`), with the exactness frames and
the per-member coverage theorems.  Moved here from
`SyscallSchedFootprint.lean` at WS-LS LS2.5, unchanged.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId
  LockKey LockSet)

-- ============================================================================
-- §2  The `.tcbSetPriority` and `.tcbSetMCPriority` arms
-- ============================================================================

open SeLe4n.Kernel.SchedContext.PriorityManagement in
/-- **The cores the live `.tcbSetPriority` / `.tcbSetMCPriority` may write** — the
target's home core, where its run-queue bucket migrates, and the executing core,
which runs the demotion's preemption point inline.  A remote preemption is posted
as an SGI, so the set over-approximates by one core there.

SM8.B.2's write set, moved here from the staged
`InformationFlow/NonInterferenceCrossCore.lean` at `v0.35.167`. -/
noncomputable def priorityControlWriteSet (st : SystemState) (tid : SeLe4n.ThreadId)
    (executingCore : CoreId) : List CoreId :=
  [determineTargetCore st tid, executingCore]

/-- `v0.35.167`: the model-level preemption seam writes no replenish queue — it
either returns its input or runs the reschedule handler, which writes run queues
and current slots. -/
theorem priorityRescheduleOnCore_replenishQueueOnCore (st st' : SystemState)
    (running? : Option CoreId) (executingCore : CoreId) (shouldPreempt : Bool)
    (sgi : Option (CoreId × Concurrency.SgiKind)) (c : CoreId)
    (h : SchedContext.PriorityManagement.priorityRescheduleOnCore st running? executingCore
      shouldPreempt = .ok (st', sgi)) :
    st'.scheduler.replenishQueueOnCore c = st.scheduler.replenishQueueOnCore c := by
  unfold SchedContext.PriorityManagement.priorityRescheduleOnCore at h
  split at h
  · split at h
    · split at h
      · cases hR : handleRescheduleSgiOnCore st executingCore with
        | error e => rw [hR] at h; exact absurd h (by simp)
        | ok stR =>
          rw [hR] at h
          rw [Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          exact handleRescheduleSgiOnCore_replenishQueueOnCore st executingCore stR c hR
      · rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
    · rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
  · rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]

/-- `v0.35.167`: the whole priority change — the source store (which writes
objects only, a waiter's ring re-sort included), the bucket migration (one run queue) and the preemption seam. -/
theorem applyPriorityChangeOnCore_replenishQueueOnCore (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (newPriority : SeLe4n.Priority)
    (executingCore : CoreId) (shouldPreempt : Bool)
    (sgi : Option (CoreId × Concurrency.SgiKind)) (c : CoreId)
    (h : SchedContext.PriorityManagement.applyPriorityChangeOnCore st tid tcb newPriority
      executingCore shouldPreempt = .ok (st', sgi)) :
    st'.scheduler.replenishQueueOnCore c = st.scheduler.replenishQueueOnCore c := by
  unfold SchedContext.PriorityManagement.applyPriorityChangeOnCore at h
  rw [priorityRescheduleOnCore_replenishQueueOnCore _ st' _ executingCore shouldPreempt
      sgi c h,
    markKeyChangeFor_replenishQueueOnCore,
    SchedContext.PriorityManagement.migrateRunQueueBucketOnCore_replenishQueueOnCore]
  obtain ⟨objs, hEq⟩ :=
    SchedContext.PriorityManagement.reprioritiseThread_eq_objects st tid tcb newPriority
  rw [hEq]

/-- **`v0.35.167`: the live `.tcbSetPriority` arm moves no reservation.** -/
theorem setPriorityOnCore_replenishQueueOnCore (st st' : SystemState)
    (vCallerTid vTargetTid : SeLe4n.ValidThreadId) (newPriority : SeLe4n.Priority)
    (executingCore : CoreId) (sgi : Option (CoreId × Concurrency.SgiKind)) (c : CoreId)
    (h : SchedContext.PriorityManagement.setPriorityOnCore st vCallerTid vTargetTid newPriority
      executingCore = .ok (st', sgi)) :
    st'.scheduler.replenishQueueOnCore c = st.scheduler.replenishQueueOnCore c := by
  unfold SchedContext.PriorityManagement.setPriorityOnCore at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · split at h
      · dsimp only at h
        exact applyPriorityChangeOnCore_replenishQueueOnCore _ st' _ _ newPriority
          executingCore _ sgi c h
      · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- **`v0.35.167`: and the live `.tcbSetMCPriority` arm**, whose ceiling write is
a typed object rewrite and so leaves the scheduler alone on the non-biting
path. -/
theorem setMCPriorityOnCore_replenishQueueOnCore (st st' : SystemState)
    (vCallerTid vTargetTid : SeLe4n.ValidThreadId) (newMCP : SeLe4n.Priority)
    (executingCore : CoreId) (sgi : Option (CoreId × Concurrency.SgiKind)) (c : CoreId)
    (h : SchedContext.PriorityManagement.setMCPriorityOnCore st vCallerTid vTargetTid newMCP
      executingCore = .ok (st', sgi)) :
    st'.scheduler.replenishQueueOnCore c = st.scheduler.replenishQueueOnCore c := by
  unfold SchedContext.PriorityManagement.setMCPriorityOnCore at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · split at h
      · rename_i targetTcb hTarget _
        dsimp only at h
        split at h
        · rw [applyPriorityChangeOnCore_replenishQueueOnCore _ st' _ _ newMCP executingCore _
            sgi c h]
          rw [SystemState.rewriteObject_scheduler]
        · rw [Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          rw [SystemState.rewriteObject_scheduler]
      · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- **`v0.35.167`: the live `.tcbSetPriority` / `.tcbSetMCPriority` arms'
scheduler-domain footprint.**

`schedFootprintOfCores` of the arms' shared SM8.B write set, with an **empty**
replenish segment: a priority change re-buckets a run queue and may take a
scheduling point, and moves no scheduling context. -/
noncomputable def schedLockSet_priorityControlOnCore (st : SystemState) (tid : SeLe4n.ThreadId)
    (executingCore : CoreId) : List (LockKey × Concurrency.AccessMode) :=
  schedFootprintOfCores (priorityControlWriteSet st tid executingCore) []

/-- `v0.35.167`: the footprint holds the target's home core's run-queue write
lock — the bucket migration's own. -/
theorem schedLockSet_priorityControlOnCore_contains_home_runQueue_write (st : SystemState)
    (tid : SeLe4n.ThreadId) (executingCore : CoreId) :
    (LockKey.runQueue (determineTargetCore st tid), Concurrency.AccessMode.write)
      ∈ schedLockSet_priorityControlOnCore st tid executingCore :=
  (mem_schedFootprintOfCores_runQueue_iff _ _ _).mpr (by simp [priorityControlWriteSet])

/-- `v0.35.167`: ...and the executing core's, which the demotion's local
preemption point writes. -/
theorem schedLockSet_priorityControlOnCore_contains_executing_runQueue_write (st : SystemState)
    (tid : SeLe4n.ThreadId) (executingCore : CoreId) :
    (LockKey.runQueue executingCore, Concurrency.AccessMode.write)
      ∈ schedLockSet_priorityControlOnCore st tid executingCore :=
  (mem_schedFootprintOfCores_runQueue_iff _ _ _).mpr (by simp [priorityControlWriteSet])

/-- `v0.35.167`: and **no** replenish-queue lock, on any core. -/
theorem schedLockSet_priorityControlOnCore_no_replenishQueue (st : SystemState)
    (tid : SeLe4n.ThreadId) (executingCore c : CoreId) :
    (LockKey.replenishQueue c, Concurrency.AccessMode.write)
      ∉ schedLockSet_priorityControlOnCore st tid executingCore := by
  intro hMem
  exact absurd ((mem_schedFootprintOfCores_replenishQueue_iff _ _ _).mp hMem) (by simp)

-- ============================================================================
-- §3  WS-WQ: the ring neighbours a waiter's re-sort relinks
-- ============================================================================

open SeLe4n.Kernel.SchedContext.PriorityManagement in
/-- WS-WQ: **the ring neighbours a priority write relinks**: for a thread
blocked on a notification or an endpoint, first the four its own record names
(the removal relinks them), then the ones it joins beside once its new
priority is written (`notificationWaitRing` / `endpointJoinNeighbours` at that
state, the insertion's walk).  Both are empty for any other thread.  These are
the TCB locks `lockSet_tcbSetPriority` and `lockSet_tcbSetMCPriority` take as
`leaving` and `joining`. -/
noncomputable def reprioritiseRings (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (p : SeLe4n.Priority) : RingNeighbours × RingNeighbours :=
  match st.getTcb? tid with
  | some t =>
      match t.ipcState with
      | .blockedOnNotification n =>
          (t.ringNeighbours, notificationWaitRing
            (updatePrioritySource (removeFromNotificationWaitQueue st tid) tid tcb p) n tid)
      | .blockedOnSend e | .blockedOnReceive e | .blockedOnCall e =>
          (t.ringNeighbours, endpointJoinNeighbours
            (updatePrioritySource (removeFromBlockingEndpoint st tid e) tid tcb p) e tid)
      | _ => ({}, {})
  | none => ({}, {})

open SeLe4n.Kernel.SchedContext.PriorityManagement in
/-- WS-WQ: the endpoint re-join writes the endpoint, the joining thread and the
neighbours it joins beside (`endpointJoinNeighbours`), and no other slot. -/
theorem requeueEpWaiter_objects_off (S : SystemState) (tid : SeLe4n.ThreadId)
    (e k : SeLe4n.ObjId) (hInv : S.objects.invExt) (hkT : tid.toObjId ≠ k) (hkE : e ≠ k)
    (hR : ∀ u, (endpointJoinNeighbours S e tid).Names u → u.toObjId ≠ k) :
    (requeueEpWaiter S tid e).objects[k]? = S.objects[k]? := by
  unfold requeueEpWaiter
  split
  · next ep hE _ =>
    dsimp only
    have hO := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
    have hA := ringFieldsAgree_insert_endpoint
      (ep' := { ep with waitHeadCode := WaitRing.headAfterInsert S.objects ep.waitHeadCode tid.word })
      hO hInv
    have hL := linkNtfnWaiter_objects_off_ring (o := S.objects) (h := ep.waitHeadCode)
      (stP := SystemState.rewriteObject S e _ (SystemState.rewriteAdmissible_endpoint hE _))
      hA.leads (.of_prev fun x => tcbWordAt_insert_notTcb hO (fun _ h => KernelObject.noConfusion h)
        (fun _ h => KernelObject.noConfusion h) hInv _ x)
      k hkT (fun u hu => hR u (by unfold endpointJoinNeighbours; rw [hE]; exact hu))
    rw [hL]
    exact SystemState.rewriteObject_objects_ne _ _ _ _ _ hkE hInv
  · rfl

open SeLe4n.Kernel.SchedContext.PriorityManagement in
/-- WS-WQ: **the write set of the priority write**, a waiter's re-sort
included: the thread itself, the notification or endpoint it waits on, and the
ring neighbours `reprioritiseRings` names; every other nonzero key holds what
it held. -/
theorem reprioritiseThread_objects_off (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (p : SeLe4n.Priority) (hInv : st.objects.invExt) (k : SeLe4n.ObjId)
    (hk0 : k.word ≠ 0) (hkT : tid.toObjId ≠ k)
    (hkN : ∀ t n, st.getTcb? tid = some t → t.ipcState.ringWait? = some n → n ≠ k)
    (hR : ∀ t, ((reprioritiseRings st tid tcb p).1.Names t ∨
      (reprioritiseRings st tid tcb p).2.Names t) → t.toObjId ≠ k) :
    (reprioritiseThread st tid tcb p).objects[k]? = st.objects[k]? := by
  have hW : ∀ (t : TCB), (∀ u, t.ringNeighbours.Names u → u.toObjId ≠ k) →
      ∀ w ∈ [t.waitPrevCode, t.waitNextCode, t.runLeadPrevCode, t.runLeadNextCode],
        (⟨w⟩ : SeLe4n.ObjId) ≠ k := by
    intro t hN w hw
    have hW1 : ∀ w, (∀ u, SeLe4n.ThreadId.ofLinkCode w = some u → t.ringNeighbours.Names u) →
        (⟨w⟩ : SeLe4n.ObjId) ≠ k := fun w hw e => by
      by_cases hw0 : w = 0
      · exact hk0 (by rw [← e]; exact hw0)
      · exact hN ⟨w⟩ (hw ⟨w⟩ (by simp [SeLe4n.ThreadId.ofLinkCode, hw0])) (by rw [← e]; rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hW1 _ fun u h => Or.inl h
    · exact hW1 _ fun u h => Or.inr (Or.inl h)
    · exact hW1 _ fun u h => Or.inr (Or.inr (Or.inl h))
    · exact hW1 _ fun u h => Or.inr (Or.inr (Or.inr h))
  have epArm : ∀ (t : TCB) (e : SeLe4n.ObjId), st.getTcb? tid = some t →
      t.ipcState.ringWait? = some e →
      (∀ u, (t.ringNeighbours.Names u ∨ (endpointJoinNeighbours
        (updatePrioritySource (removeFromBlockingEndpoint st tid e) tid tcb p) e tid).Names u) →
        u.toObjId ≠ k) →
      (requeueEpWaiter (updatePrioritySource (removeFromBlockingEndpoint st tid e) tid tcb p)
        tid e).objects[k]? = st.objects[k]? := by
    intro t e hT hB hR'
    have hI1 := removeFromBlockingEndpoint_preserves_objects_invExt st tid e hInv
    have hI2 := updatePrioritySource_preserves_objects_invExt _ tid tcb p hI1
    rw [requeueEpWaiter_objects_off _ tid e k hI2 hkT (hkN t e hT hB) (fun u hu => hR' u (.inr hu))]
    unfold updatePrioritySource
    rw [SystemState.updateTcb_objects_ne _ tid _ k hkT hI1]
    exact removeFromBlockingEndpoint_objects_off st tid e hInv t hT k (hkN t e hT hB) hkT
      (hW t fun u hu => hR' u (.inl hu))
  unfold reprioritiseThread
  split
  · next t hT =>
    split
    · next n hB =>
      have hR' : ∀ u, (t.ringNeighbours.Names u ∨ (notificationWaitRing
          (updatePrioritySource (removeFromNotificationWaitQueue st tid) tid tcb p) n tid).Names u) →
          u.toObjId ≠ k := by
        intro u hu; apply hR u; unfold reprioritiseRings; rw [hT]; dsimp only; rw [hB]; exact hu
      have hI1 := removeFromNotificationWaitQueue_preserves_objects_invExt st tid hInv
      have hI2 := updatePrioritySource_preserves_objects_invExt _ tid tcb p hI1
      have e3 : (requeueNtfnWaiter (updatePrioritySource (removeFromNotificationWaitQueue st tid)
          tid tcb p) tid n).objects[k]? =
          (updatePrioritySource (removeFromNotificationWaitQueue st tid) tid tcb p).objects[k]? := by
        unfold requeueNtfnWaiter
        split
        · next notif hNt _ =>
          split
          · rfl
          · next hPB =>
            dsimp only
            have hO := (SystemState.getNotification?_eq_some_iff _ _ _).mp hNt
            have hPB' : notif.pendingBadge = none := by
              unfold Notification.pendingBadge; rw [ite_eq_right (by simpa using hPB)]
            have hA := ringFieldsAgree_insert_notification (notif' := notificationRejoined notif
              (WaitRing.headAfterInsert
                (updatePrioritySource (removeFromNotificationWaitQueue st tid) tid tcb p).objects
                notif.waitHeadCode tid.word)) hO hI2
            have hL := linkNtfnWaiter_objects_off_ring
              (h := notificationWaitHeadCode
                (updatePrioritySource (removeFromNotificationWaitQueue st tid) tid tcb p) n)
              (stP := SystemState.rewriteObject _ n _ (SystemState.rewriteAdmissible_notification hNt _))
              hA.leads (.of_prev fun x => tcbWordAt_insert_notTcb hO (fun _ h => KernelObject.noConfusion h)
                (fun _ h => KernelObject.noConfusion h) hI2 _ x)
              k hkT (fun u hu => hR' u (.inr hu))
            rw [notificationWaitHeadCode_of_objects hO hPB'] at hL
            rw [hL]
            exact SystemState.rewriteObject_objects_ne _ _ _ _ _ (hkN t n hT (by rw [hB]; rfl)) hI2
        · rfl
      rw [e3]
      unfold updatePrioritySource
      rw [SystemState.updateTcb_objects_ne _ tid _ k hkT hI1]
      exact removeFromNotificationWaitQueue_objects_off st tid hInv t hT k
        (fun oid h => by rw [hB] at h; cases h; exact hkN t n hT (by rw [hB]; rfl)) hkT
        (hW t fun u hu => hR' u (.inl hu))
    · next e hB =>
      exact epArm t e hT (by rw [hB]; rfl)
        (fun u hu => hR u (by unfold reprioritiseRings; rw [hT]; dsimp only; rw [hB]; exact hu))
    · next e hB =>
      exact epArm t e hT (by rw [hB]; rfl)
        (fun u hu => hR u (by unfold reprioritiseRings; rw [hT]; dsimp only; rw [hB]; exact hu))
    · next e hB =>
      exact epArm t e hT (by rw [hB]; rfl)
        (fun u hu => hR u (by unfold reprioritiseRings; rw [hT]; dsimp only; rw [hB]; exact hu))
    · unfold updatePrioritySource
      exact SystemState.updateTcb_objects_ne _ tid _ k hkT hInv
  · unfold updatePrioritySource
    exact SystemState.updateTcb_objects_ne _ tid _ k hkT hInv

end SeLe4n.Kernel
