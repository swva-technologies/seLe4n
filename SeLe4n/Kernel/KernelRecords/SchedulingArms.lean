-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.KernelRecords.Capability
import SeLe4n.Kernel.SchedContext.SchedControl

/-!
# The priority and scheduling-context arms keep the records' reads

WS-ZA ZA6.37.  A priority write rewrites a thread's priority and its bound
context's band in place, re-buckets the run queues and re-walks the inheritance
chain; a scheduling-context write rewrites contexts and the threads' binding and
yield fields in place.  None of them writes a thread's reply view, IPC state,
thread state or fault record, a root or the ASID table, so each is a
`RecordsFrame`.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

namespace RecordsFrame

/-! ### The remaining scheduling points -/

theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.runEnqueueAdmitted (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (st.runEnqueueAdmitted c t p) :=
  RecordsCoreFrame.of_runLinkWrite (SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks st c t p)
    (SystemState.runEnqueueAdmitted_onlyObjectsSchedulerDiffer st c t p)
    (SystemState.runEnqueueAdmitted_objects_invExt st c t p hInv)

/-- WS-WQ WQ3.3: a requeue of a ready thread, over queues that agree with the
links. -/
theorem runRequeueOnCore (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (hR : st.runQueueRefined)
    (hT : ∀ x, st.objects[t.toObjId]? = some (.tcb x) → x.ipcState = .ready)
    (hInv : st.objects.invExt) :
    RecordsFrame st (st.runRequeueOnCore c t p) :=
  of_runLinkStep (SystemState.runRequeueOnCore_objectsAgreeOffRunLinks st c t p)
    (SystemState.runRequeueOnCore_objectsRunStep p hR hT)
    (SystemState.runRequeueOnCore_onlyObjectsSchedulerDiffer st c t p)
    (SystemState.runRequeueOnCore_objects_invExt st c t p hInv)

theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.runRequeueOnCore (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (st.runRequeueOnCore c t p) :=
  RecordsCoreFrame.of_runLinkWrite (SystemState.runRequeueOnCore_objectsAgreeOffRunLinks st c t p)
    (SystemState.runRequeueOnCore_onlyObjectsSchedulerDiffer st c t p)
    (SystemState.runRequeueOnCore_objects_invExt st c t p hInv)

theorem markKeyChangeFor (st : SystemState) (t : SeLe4n.ThreadId)
    (k : SeLe4n.Priority × SeLe4n.DomainId) (hInv : st.objects.invExt) :
    RecordsFrame st (_root_.SeLe4n.Kernel.markKeyChangeFor st t k) :=
  of_objects_eq hInv (markKeyChangeFor_objects st t k) (markKeyChangeFor_extract_frame SystemState.asidPools st t k fun _ _ => rfl)
    (markKeyChangeFor_extract_frame (fun x : SystemState => x.machine.physicalAddressWidth) st t k
      fun _ _ => rfl)

theorem markCandidacyGainFor (st : SystemState) (t : SeLe4n.ThreadId) (b : Bool)
    (hInv : st.objects.invExt) :
    RecordsFrame st (_root_.SeLe4n.Kernel.markCandidacyGainFor st t b) :=
  of_objects_eq hInv (markCandidacyGainFor_objects st t b) (markCandidacyGainFor_extract_frame SystemState.asidPools st t b fun _ _ => rfl)
    (markCandidacyGainFor_extract_frame (fun x : SystemState => x.machine.physicalAddressWidth) st t b
      fun _ _ => rfl)

/-! ### Priorities -/

/-- The priority's source write: the thread's priority, in place. -/
theorem updatePrioritySource (st : SystemState) (t : SeLe4n.ThreadId) (tcb : TCB)
    (p : SeLe4n.Priority) (hInv : st.objects.invExt) :
    RecordsFrame st (SchedContext.PriorityManagement.updatePrioritySource st t tcb p) := by
  unfold SchedContext.PriorityManagement.updatePrioritySource
  exact updateTcb _ t hInv fun _ => rfl

/-- A step that moves ring links and ring holders' queue words alone
(`ringRewriteReach`) keeps every core view: only the queue label facts read
those. -/
theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.of_ringRewriteReach {st s : SystemState}
    (R : ringRewriteReach st s) (hA : s.asidPools = st.asidPools)
    (hW : s.machine.physicalAddressWidth = st.machine.physicalAddressWidth) :
    RecordsCoreFrame st s := by
  refine ⟨fun k => ?_, hA, R.1, hW⟩
  rcases R.2 k with e | ⟨n, n', h0, h1, -⟩ | ⟨ep, c, h0, h1⟩ |
    ⟨x, x', h0, h1, ⟨np, nn, lp, ln, rfl⟩⟩
  · rw [e]
  · rw [h0, h1]; rfl
  · rw [h0, h1]; rfl
  · rw [h0, h1]; rfl

/-- WS-WQ: the re-queue of a notification waiter keeps every core view. -/
theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.requeueNtfnWaiter (st : SystemState)
    (t : SeLe4n.ThreadId) (n : SeLe4n.ObjId) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (SchedContext.PriorityManagement.requeueNtfnWaiter st t n) := by
  obtain ⟨objs, hE⟩ := SchedContext.PriorityManagement.requeueNtfnWaiter_eq_objects st t n
  exact RecordsCoreFrame.of_ringRewriteReach
    (SchedContext.PriorityManagement.requeueNtfnWaiter_reach st t n hInv).toRing (by rw [hE])
    (by rw [hE])

/-- WS-WQ: a priority write that re-sorts a notification waiter on its ring:
the waiters' ring links move, which only the queue label facts read, so the
step keeps every core view. -/
theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.reprioritiseThread (st : SystemState)
    (t : SeLe4n.ThreadId) (tcb : TCB) (p : SeLe4n.Priority) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (SchedContext.PriorityManagement.reprioritiseThread st t tcb p) := by
  obtain ⟨objs, hE⟩ := SchedContext.PriorityManagement.reprioritiseThread_eq_objects st t tcb p
  obtain ⟨objs', hE'⟩ :=
    SchedContext.PriorityManagement.updatePrioritySource_only_modifies_objects st t tcb p
  exact (updatePrioritySource st t tcb p hInv).core.trans
    (RecordsCoreFrame.of_ringRewriteReach
      (SchedContext.PriorityManagement.reprioritiseThread_reach st t tcb p hInv)
      (by rw [hE, hE']) (by rw [hE, hE']))

/-- The re-bucket of a ready thread, over queues that agree with the links. -/
theorem migrateRunQueueBucketOnCore (st : SystemState) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (home : CoreId) (hR : st.runQueueRefined)
    (hT : ∀ x, st.objects[t.toObjId]? = some (.tcb x) → x.ipcState = .ready)
    (hInv : st.objects.invExt) :
    RecordsFrame st (SchedContext.PriorityManagement.migrateRunQueueBucketOnCore st t p home) := by
  unfold SchedContext.PriorityManagement.migrateRunQueueBucketOnCore
  split
  · exact runRequeueOnCore _ _ _ _ hR hT hInv
  · exact refl hInv

theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.migrateRunQueueBucketOnCore (st : SystemState)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) (home : CoreId) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (SchedContext.PriorityManagement.migrateRunQueueBucketOnCore st t p home) := by
  unfold SchedContext.PriorityManagement.migrateRunQueueBucketOnCore
  split
  · exact RecordsCoreFrame.runRequeueOnCore _ _ _ _ hInv
  · exact RecordsCoreFrame.refl hInv

/-- The priority ops' preemption seam: the reschedule on the executing core or
nothing. -/
theorem priorityRescheduleOnCore {st st' : SystemState} {running? : Option CoreId} {ec : CoreId}
    {sp : Bool} {sgi? : Option (CoreId × Concurrency.SgiKind)} (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) (hC : currentReadyOn st ec)
    (h : SchedContext.PriorityManagement.priorityRescheduleOnCore st running? ec sp =
      .ok (st', sgi?)) : RecordsFrame st st' := by
  rcases SchedContext.PriorityManagement.priorityRescheduleOnCore_state_cases _ _ _ _ _ _ h
    with hEq | hH
  · exact of_eq hInv hEq
  · exact handleRescheduleSgiOnCore hInv hR hC hH

theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.priorityRescheduleOnCore {st st' : SystemState}
    {running? : Option CoreId} {ec : CoreId}
    {sp : Bool} {sgi? : Option (CoreId × Concurrency.SgiKind)} (hInv : st.objects.invExt)
    (h : SchedContext.PriorityManagement.priorityRescheduleOnCore st running? ec sp =
      .ok (st', sgi?)) : RecordsCoreFrame st st' := by
  rcases SchedContext.PriorityManagement.priorityRescheduleOnCore_state_cases _ _ _ _ _ _ h
    with hEq | hH
  · exact RecordsCoreFrame.of_eq hInv hEq
  · exact RecordsCoreFrame.handleRescheduleSgiOnCore hInv hH

/-- The priority ops' shared effect: the source write, the re-bucket, the key
hook and the preemption seam. -/
theorem applyPriorityChangeOnCore {st st' : SystemState} {t : SeLe4n.ThreadId} {tcb : TCB}
    {p : SeLe4n.Priority} {ec : CoreId} {b : Bool} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt)
    (h : SchedContext.PriorityManagement.applyPriorityChangeOnCore st t tcb p ec b =
      .ok (st', sgi?)) : RecordsCoreFrame st st' := by
  unfold SchedContext.PriorityManagement.applyPriorityChangeOnCore at h
  have F1 := RecordsCoreFrame.reprioritiseThread st t tcb p hInv
  have F2 := F1.trans (RecordsCoreFrame.migrateRunQueueBucketOnCore _ t p (determineTargetCore st t)
    F1.invExt)
  have F3 := F2.trans (markKeyChangeFor _ t tcb.schedKey F2.invExt).core
  exact F3.trans (RecordsCoreFrame.priorityRescheduleOnCore F3.invExt h)

theorem setPriorityOnCore {st st' : SystemState} {vCaller vTarget : SeLe4n.ValidThreadId}
    {p : SeLe4n.Priority} {ec : CoreId} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt)
    (h : SchedContext.PriorityManagement.setPriorityOnCore st vCaller vTarget p ec =
      .ok (st', sgi?)) : RecordsCoreFrame st st' := by
  unfold SchedContext.PriorityManagement.setPriorityOnCore at h
  split at h
  · split at h
    · cases h
    · split at h
      · exact applyPriorityChangeOnCore hInv h
      · cases h
  · cases h

theorem setMCPriorityOnCore {st st' : SystemState} {vCaller vTarget : SeLe4n.ValidThreadId}
    {p : SeLe4n.Priority} {ec : CoreId} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt)
    (h : SchedContext.PriorityManagement.setMCPriorityOnCore st vCaller vTarget p ec =
      .ok (st', sgi?)) : RecordsCoreFrame st st' := by
  unfold SchedContext.PriorityManagement.setMCPriorityOnCore at h
  split at h
  · split at h
    · cases h
    · split at h
      · rename_i targetTcb hTarget _
        dsimp only at h
        have hS := rewriteObject (o := .tcb { targetTcb with maxControlledPriority := p })
          (SystemState.rewriteAdmissible_tcb hTarget _) hInv
          (by rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp hTarget]; rfl)
        split at h
        · exact hS.core.trans (applyPriorityChangeOnCore hS.invExt h)
        · rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hS.core
      · cases h
  · cases h

/-! ### Scheduling contexts -/

/-- A step `F` followed by a step whose frame needs only the store's invariant. -/
theorem andThen {a b c : SystemState} (F : RecordsFrame a b)
    (G : b.objects.invExt → RecordsFrame b c) : RecordsFrame a c :=
  F.trans (G F.invExt)

/-- Two frames that need only the store's invariant, chained. -/
theorem chain {a b c : SystemState} (F : a.objects.invExt → RecordsFrame a b)
    (G : b.objects.invExt → RecordsFrame b c) : a.objects.invExt → RecordsFrame a c :=
  fun h => (F h).andThen G

theorem releasePlace (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (hInv : st.objects.invExt) : RecordsFrame st (st.releasePlace c s) :=
  of_agreeOffReleaseLinks (SystemState.releasePlace_agree st c s)
    (by have h := congrArg SystemState.asidPools (SystemState.releasePlace_releaseOnlyWrite st c s).1; exact h)
    (SystemState.releasePlace_objects_invExt st c s hInv)
    (by
      have h := congrArg (fun x : SystemState => x.machine.physicalAddressWidth)
        (SystemState.releasePlace_releaseOnlyWrite st c s).1
      exact h)

theorem purgeReplenishment (st : SystemState) (s : SeLe4n.SchedContextId)
    (hInv : st.objects.invExt) : RecordsFrame st (SchedContextOps.purgeReplenishment st s) :=
  of_agreeOffReleaseLinks (SchedContextOps.purgeReplenishment_agree st s)
    (by have h := congrArg SystemState.asidPools (SchedContextOps.purgeReplenishment_releaseOnlyWrite st s).1; exact h)
    (SchedContextOps.purgeReplenishment_objects_invExt st s hInv)
    (by
      have h := congrArg (fun x : SystemState => x.machine.physicalAddressWidth)
        (SchedContextOps.purgeReplenishment_releaseOnlyWrite st s).1
      exact h)

/-- `setConsumed` rewrites a context and a thread's three return registers in
place. -/
theorem setConsumed (st : SystemState) (s : SeLe4n.SchedContextId) (t : SeLe4n.ThreadId) {callOnly : Bool}
    (hInv : st.objects.invExt) : RecordsFrame st (_root_.SeLe4n.Kernel.setConsumed st s t callOnly) := by
  unfold _root_.SeLe4n.Kernel.setConsumed
  split
  · exact (updateSchedContext st s _ hInv).andThen fun h => updateTcb _ t h fun _ => rfl
  · exact refl hInv

theorem schedContextConsumedOnCore {s : SeLe4n.SchedContextId} {c : CoreId}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : schedContextConsumedOnCore s c st = .ok st') : RecordsFrame st st' := by
  obtain ⟨caller, -, rfl⟩ := schedContextConsumedOnCore_ok h
  exact setConsumed st s caller hInv

/-- A head enqueue writes run-queue links alone. -/
theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.runEnqueueHeadOnCore (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (st.runEnqueueHeadOnCore c t p) :=
  RecordsCoreFrame.of_runLinkWrite (SystemState.runEnqueueHeadOnCore_objectsAgreeOffRunLinks st c t p)
    (SystemState.runEnqueueHeadOnCore_onlyObjectsSchedulerDiffer st c t p)
    (SystemState.runEnqueueHeadOnCore_objects_invExt st c t p hInv)

theorem setYieldLink (st : SystemState) (s : SeLe4n.SchedContextId) (caller : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) : RecordsFrame st (_root_.SeLe4n.Kernel.setYieldLink st s caller) :=
  (updateSchedContext st s _ hInv).andThen fun h => updateTcb _ caller h fun _ => rfl

theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.yieldToRequeue (st : SystemState) (home : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (SchedContextOps.yieldToRequeue st home t p) := by
  unfold SchedContextOps.yieldToRequeue
  split
  · exact RecordsCoreFrame.refl hInv
  · exact ((RecordsCoreFrame.runRemoveOnCore st home t hInv).andThen fun h =>
      RecordsCoreFrame.runEnqueueHeadOnCore _ home t p h).andThen
      fun h => (RecordsFrame.markReschedulePendingOnCore _ home h).core

theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.yieldToLink (st : SystemState) (c : CoreId)
    (s : SeLe4n.SchedContextId) (caller t : SeLe4n.ThreadId) (pC pT : SeLe4n.Priority)
    (hInv : st.objects.invExt) :
    RecordsCoreFrame st (SchedContextOps.yieldToLink st c s caller t pC pT) := by
  unfold SchedContextOps.yieldToLink SchedContextOps.yieldToLinkPrefix
  refine (((((RecordsFrame.setYieldLink st s caller hInv).core.andThen fun h =>
    RecordsCoreFrame.runRemoveOnCore _ c t h).andThen
    fun h => RecordsCoreFrame.runDescheduleOnCore _ c caller h).andThen fun h =>
      RecordsCoreFrame.runEnqueueHeadOnCore _ c caller pC h).andThen
    fun h => RecordsCoreFrame.runEnqueueHeadOnCore _ c t pT h).andThen fun h => ?_
  exact RecordsCoreFrame.handleRescheduleSgiOnCore h (handleRescheduleSgiOnCore_eq_state _ c)

theorem cancelYieldFrom (st : SystemState) (s : SeLe4n.SchedContextId) (hInv : st.objects.invExt) :
    RecordsFrame st (_root_.SeLe4n.Kernel.cancelYieldFrom st s) := by
  unfold _root_.SeLe4n.Kernel.cancelYieldFrom
  split
  · split
    · exact refl hInv
    · exact (updateSchedContext st s _ hInv).andThen fun h => updateTcb _ _ h fun _ => rfl
  · exact refl hInv

theorem completeYieldFrom (st : SystemState) (s : SeLe4n.SchedContextId)
    (hInv : st.objects.invExt) : RecordsFrame st (_root_.SeLe4n.Kernel.completeYieldFrom st s) := by
  unfold _root_.SeLe4n.Kernel.completeYieldFrom
  split
  · split
    · exact refl hInv
    · exact (setConsumed st s _ hInv).andThen fun h => cancelYieldFrom _ s h
  · exact refl hInv

/-- **The yieldTo invocation keeps the records' reads**: the completion, the
resume's placement, `setConsumed`, the requeue and the linked branch. -/
theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.schedContextYieldToOnCore {s : SeLe4n.SchedContextId}
    {c : CoreId} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : SchedContextOps.schedContextYieldToOnCore s c st = .ok st') : RecordsCoreFrame st st' := by
  obtain ⟨caller, -, t, -, -, -, -, -, -, -, -, -, -, rfl⟩ :=
    SchedContextOps.schedContextYieldToOnCore_ok h
  unfold SchedContextOps.yieldToBound
  dsimp only
  have F := (RecordsFrame.completeYieldFrom st s hInv).andThen fun h =>
    RecordsFrame.releasePlace _ (determineTargetCore (_root_.SeLe4n.Kernel.completeYieldFrom st s) t) s h
  refine F.core.andThen fun hI => ?_
  generalize (_root_.SeLe4n.Kernel.completeYieldFrom st s).releasePlace
    (determineTargetCore (_root_.SeLe4n.Kernel.completeYieldFrom st s) t) s = st2 at hI ⊢
  split
  · exact (RecordsFrame.setConsumed _ _ _ hI).core
  · split
    · exact (RecordsFrame.setConsumed _ _ _ hI).core
    · split
      · exact (RecordsFrame.setConsumed _ _ _ hI).core
      · split
        · split
          · exact (RecordsCoreFrame.yieldToRequeue _ _ _ _ hI).andThen fun h =>
              (RecordsFrame.setConsumed _ _ _ h).core
          · exact RecordsCoreFrame.yieldToLink _ _ _ _ _ _ _ hI
        · exact (RecordsFrame.setConsumed _ _ _ hI).core

/-- A scheduling context rewritten through its witnessed lookup. -/
theorem rewriteObject_schedContext {st : SystemState} {scId : SeLe4n.SchedContextId}
    {sc : SchedContext} (h : st.getSchedContext? scId = some sc) (sc' : SchedContext)
    (hA : st.rewriteAdmissible scId.toObjId (.schedContext sc')) (hInv : st.objects.invExt) :
    RecordsFrame st (st.rewriteObject scId.toObjId (.schedContext sc') hA) :=
  rewriteObject hA hInv (by rw [(SystemState.getSchedContext?_eq_some_iff st scId sc).mp h]; rfl)

/-- A thread rewritten through its witnessed lookup, keeping its record view. -/
theorem rewriteObject_tcb {st : SystemState} {t : SeLe4n.ThreadId} {x : TCB}
    (h : st.getTcb? t = some x) (x' : TCB) (hV : x'.recordView = x.recordView)
    (hA : st.rewriteAdmissible t.toObjId (.tcb x')) (hInv : st.objects.invExt) :
    RecordsFrame st (st.rewriteObject t.toObjId (.tcb x') hA) :=
  rewriteObject hA hInv (by rw [(SystemState.getTcb?_eq_some_iff st t x).mp h]; simp [hV])

/-- The bind's writes: the context's bound thread and the thread's binding in
place, a parked thread placed, then the context's placement.  The placed thread
is runnable, so its enqueue moves no pair a wait ring holds. -/
theorem schedContextBindPerform (st : SystemState) (vScId : SeLe4n.ValidObjId)
    (vTid : SeLe4n.ValidThreadId) (hInv : st.objects.invExt) (hR : st.runQueueRefined) :
    RecordsFrame st (SchedContextOps.schedContextBindPerform st vScId vTid) := by
  unfold SchedContextOps.schedContextBindPerform
  split
  · exact refl hInv
  rename_i sc hSc _
  split
  · exact refl hInv
  rename_i tcb hT
  refine chain ?_ (releasePlace _ _ _) hInv
  split
  · rename_i hP
    obtain ⟨hR2, -⟩ := SchedContextOps.bindWrites_runQueueRefined st _
      { sc.releaseReadyHead st.machine.timer with
        boundThreadCode := SeLe4n.ThreadId.linkCode (some vTid.val) }
      (SystemState.rewriteAdmissible_schedContext hSc _) vTid.val
      (fun t => { t with
        scBindingScCode := SchedContextBinding.scCode (.bound ⟨vScId.val.word⟩),
        scBindingOwnerCode := 0 })
      (fun _ _ => rfl) hInv hR (by rw [hT]; rfl)
    refine chain (chain ?_ fun h => runEnqueueOnCore _ _ _ _ (hR2 _) (fun x hx => .inr ?_) h)
      (markReschedulePendingOnCore _ _)
    · exact chain (rewriteObject_schedContext hSc _ _) fun h => updateTcb _ _ h fun _ => rfl
    have hx' := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hx
    rw [SystemState.updateTcb_getTcb?_self _ _ _
      (SystemState.rewriteObject_preserves_objects_invExt _ _ _ _ hInv),
      SystemState.rewriteObject_schedContext_getTcb? _ _ _ _ hInv, hT] at hx'
    cases hx'
    unfold SchedContextOps.bindPlacesParkedThread at hP
    simp only [Bool.and_eq_true] at hP
    exact (TCB.runnable_of_isRunnable hP.1.2).1
  · exact chain (rewriteObject_schedContext hSc _ _) fun h => updateTcb _ _ h fun _ => rfl

theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.schedContextBindPerform (st : SystemState)
    (vScId : SeLe4n.ValidObjId) (vTid : SeLe4n.ValidThreadId) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (SchedContextOps.schedContextBindPerform st vScId vTid) := by
  unfold SchedContextOps.schedContextBindPerform
  split
  · exact RecordsCoreFrame.refl hInv
  rename_i sc hSc _
  split
  · exact RecordsCoreFrame.refl hInv
  refine RecordsCoreFrame.chain ?_ (fun h => (releasePlace _ _ _ h).core) hInv
  split
  · refine RecordsCoreFrame.chain (RecordsCoreFrame.chain ?_ (RecordsCoreFrame.runEnqueueOnCore _ _ _ _))
      (fun h => (markReschedulePendingOnCore _ _ h).core)
    intro h; apply RecordsCoreFrame.of_frame
    exact chain (rewriteObject_schedContext hSc _ _) (fun h => updateTcb _ _ h fun _ => rfl) h
  · intro h; apply RecordsCoreFrame.of_frame
    exact chain (rewriteObject_schedContext hSc _ _) (fun h => updateTcb _ _ h fun _ => rfl) h

/-- The bind is its writes (`schedContextBind_ok_donate`). -/
theorem schedContextBind {vScId : SeLe4n.ValidObjId} {vTid : SeLe4n.ValidThreadId}
    {st st' : SystemState} (hInv : st.objects.invExt) (hR : st.runQueueRefined)
    (h : SchedContextOps.schedContextBind vScId vTid st = .ok ((), st')) : RecordsFrame st st' := by
  rw [(SchedContextOps.schedContextBind_ok_donate h).2]
  exact schedContextBindPerform st vScId vTid hInv hR

theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.schedContextBind {vScId : SeLe4n.ValidObjId}
    {vTid : SeLe4n.ValidThreadId} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : SchedContextOps.schedContextBind vScId vTid st = .ok ((), st')) :
    RecordsCoreFrame st st' := by
  rw [(SchedContextOps.schedContextBind_ok_donate h).2]
  exact RecordsCoreFrame.schedContextBindPerform st vScId vTid hInv

/-- The configure's resume tail writes run-queue links and the scheduler alone. -/
theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.configureResumeBound (st : SystemState) (t : SeLe4n.ThreadId) (sc : SchedContext)
    (hInv : st.objects.invExt) :
    RecordsCoreFrame st (SchedContextOps.configureResumeBound st t sc) := by
  unfold SchedContextOps.configureResumeBound
  dsimp only
  split
  · split
    · exact RecordsCoreFrame.refl hInv
    · exact RecordsCoreFrame.runRemoveOnCore _ _ _ hInv
  · split
    · split
      · exact (RecordsCoreFrame.runEnqueueOnCore _ _ _ _ hInv).andThen fun h =>
          (markReschedulePendingOnCore _ _ h).core
      · split
        · exact (markReschedulePendingOnCore _ _ hInv).core
        · exact RecordsCoreFrame.refl hInv
    · exact RecordsCoreFrame.refl hInv

/-- The configure purges the context's replenishment, stores the reconfigured
context over the old one, and runs the placement, the candidacy hook and the
resume tail. -/
theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.schedContextConfigure {vScId : SeLe4n.ValidObjId}
    {budget period : UInt64} {extraRefills badge flags : UInt64} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : SchedContextOps.schedContextConfigure vScId budget period extraRefills badge flags st =
      .ok ((), st')) : RecordsCoreFrame st st' := by
  cases hSc : st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vScId.val) with
  | none =>
    unfold SchedContextOps.schedContextConfigure at h
    split at h
    · exact absurd h (by simp)
    · rw [hSc] at h; exact absurd h (by simp)
  | some sc =>
    have hScRaw := (SystemState.getSchedContext?_eq_some_iff st
      (SchedContextId.ofObjId vScId.val) sc).mp hSc
    unfold SchedContextOps.schedContextConfigure at h
    split at h
    · exact absurd h (by simp)
    · rw [hSc] at h
      dsimp only at h
      split at h
      · exact absurd h (by simp)
      · rename_i stStored hStore
        have Fp := purgeReplenishment st ⟨vScId.val.word⟩ hInv
        have F1 : RecordsFrame st stStored := Fp.trans (storeObject Fp.invExt hStore
          (by rw [Fp.views]; exact (congrArg recordViewOf hScRaw).symm))
        split at h
        · rw [Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]; exact F1.core
        · split at h
          · rw [Except.ok.injEq, Prod.mk.injEq] at h
            rw [← h.2]
            exact ((F1.andThen fun h => releasePlace _ _ _ h).andThen fun h =>
              markCandidacyGainFor _ _ _ h).core.andThen fun h =>
                RecordsCoreFrame.configureResumeBound _ _ _ h
          · rw [Except.ok.injEq, Prod.mk.injEq] at h
            rw [← h.2]; exact (F1.andThen fun h => releasePlace _ _ _ h).core

/-- The unbind's run-queue stage: a requeue, an enqueue and its flag, or
nothing. -/
theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.schedContextUnbindQueueStage (st : SystemState) (home : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) (w : Bool) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (SchedContextOps.schedContextUnbindQueueStage st home t p w) := by
  unfold SchedContextOps.schedContextUnbindQueueStage
  split
  · exact RecordsCoreFrame.runRequeueOnCore _ _ _ _ hInv
  · split
    · exact (RecordsCoreFrame.runEnqueueOnCore _ _ _ _ hInv).andThen fun h =>
        (markReschedulePendingOnCore _ _ h).core
    · exact RecordsCoreFrame.refl hInv

/-- The unbind clears the context's bound thread and the thread's binding in
place, re-buckets the thread, purges the replenishment and runs the key hooks. -/
theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.schedContextUnbind {vScId : SeLe4n.ValidObjId} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (hStep : SchedContextOps.schedContextUnbind vScId st = .ok ((), st')) :
    RecordsCoreFrame st st' := by
  unfold SchedContextOps.schedContextUnbind at hStep
  split at hStep
  · rename_i sc hSc _
    split at hStep
    · contradiction
    · split at hStep
      · dsimp only [] at hStep
        cases hStep
        refine RecordsCoreFrame.chain ?_ (fun h => (markKeyChangeFor _ _ _ h).core) hInv
        refine RecordsCoreFrame.chain ?_ (fun h => (markCandidacyGainFor _ _ _ h).core)
        refine RecordsCoreFrame.chain ?_ (fun h => (purgeReplenishment _ _ h).core)
        refine RecordsCoreFrame.chain ?_ (RecordsCoreFrame.schedContextUnbindQueueStage _ _ _ _ _)
        intro h; apply RecordsCoreFrame.of_frame
        refine chain (chain (withScheduler _ _) fun h => rewriteObject _ h ?_) (fun h =>
          updateTcb _ _ h fun _ => rfl) h
        refine Eq.trans ?_ (congrArg recordViewOf
          ((SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc)).symm
        rfl
      · cases hStep
        refine (chain ?_ (purgeReplenishment _ _) hInv).core
        exact rewriteObject_schedContext hSc _ _
  · cases hStep

/-- The per-core context unbind: the single-core unbind's state
(`schedContextUnbindOnCore_ok`). -/
theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.schedContextUnbindOnCore {vScId : SeLe4n.ValidObjId} {ec : CoreId}
    {st st' : SystemState} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt)
    (h : SchedContextOps.schedContextUnbindOnCore vScId ec st = .ok (st', sgi?)) :
    RecordsCoreFrame st st' :=
  RecordsCoreFrame.schedContextUnbind hInv (SchedContextOps.schedContextUnbindOnCore_ok h).2.1

/-! ### Affinity -/

theorem vacateForAffinityChange (st : SystemState) (t : SeLe4n.ThreadId) (o n : CoreId)
    (hInv : st.objects.invExt) : RecordsFrame st (vacateForAffinityChange st t o n) := by
  unfold _root_.SeLe4n.Kernel.vacateForAffinityChange
  split
  · exact withScheduler _ _ hInv
  · exact refl hInv

theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.migrateRunQueueOnAffinityChange (st : SystemState) (t : SeLe4n.ThreadId)
    (o n : CoreId) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (migrateRunQueueOnAffinityChange st t o n) := by
  unfold _root_.SeLe4n.Kernel.migrateRunQueueOnAffinityChange
  split
  · exact RecordsCoreFrame.refl hInv
  · split
    · exact RecordsCoreFrame.refl hInv
    · split
      · exact ((RecordsCoreFrame.runRemoveOnCore st o t hInv).andThen fun h =>
          RecordsCoreFrame.runEnqueueAdmitted _ n t _ h).andThen
          fun h => (withScheduler _ _ h).core
      · exact RecordsCoreFrame.refl hInv

theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.requeueVacatedOnNewHome (st : SystemState) (t : SeLe4n.ThreadId) (n : CoreId)
    (v : Bool) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (requeueVacatedOnNewHome st t n v) := by
  unfold _root_.SeLe4n.Kernel.requeueVacatedOnNewHome
  split
  · split
    · exact (RecordsCoreFrame.runEnqueueOnCore st n t _ hInv).andThen fun h =>
        (withScheduler _ _ h).core
    · exact RecordsCoreFrame.refl hInv
  · exact RecordsCoreFrame.refl hInv

/-- The affinity op: the vacate, the affinity field written in place, the
replenishment move, the run-queue migration and the requeue. -/
theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.setThreadCpuAffinityWithMigration {st st' : SystemState} {t : SeLe4n.ThreadId}
    {affinity : Option CoreId} {ec : CoreId} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.setThreadCpuAffinityWithMigration st t affinity ec = .ok (st', sgi?)) :
    RecordsCoreFrame st st' := by
  obtain ⟨tcb, stSet, -, -, -, -, hSet, rfl, -⟩ := setThreadCpuAffinityWithMigration_ok_shape h
  have F0 := vacateForAffinityChange st t (determineTargetCore st t)
    (affinity.getD Concurrency.bootCoreId) hInv
  have F1 : RecordsFrame st stSet := by
    unfold setThreadCpuAffinity at hSet
    split at hSet
    · rename_i x hT _
      rw [Except.ok.injEq] at hSet; subst hSet
      refine F0.andThen fun h => rewriteObject_tcb hT _ ?_ _ h
      rfl
    · cases hSet
  refine RecordsCoreFrame.chain (RecordsCoreFrame.chain (fun _ => ?_)
    (RecordsCoreFrame.migrateRunQueueOnAffinityChange _ _ _ _))
    (RecordsCoreFrame.requeueVacatedOnNewHome _ _ _ _) hInv
  split
  · exact (F1.andThen fun h => migrateSchedContextReplenishment _ _ _ _ h).core
  · exact F1.core

theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.setThreadCpuAffinityOnCore {st st' : SystemState} {vTarget : SeLe4n.ValidThreadId}
    {affinity : Option CoreId} {ec : CoreId} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.setThreadCpuAffinityOnCore st vTarget affinity ec = .ok (st', sgi?)) :
    RecordsCoreFrame st st' :=
  RecordsCoreFrame.setThreadCpuAffinityWithMigration hInv h

/-- The SchedControl configure moves the bound thread through the affinity
change and then configures on the moved state. -/
theorem _root_.SeLe4n.Kernel.RecordsCoreFrame.schedControlConfigure {core : CoreId} {vScId : SeLe4n.ValidObjId}
    {budget period : UInt64} {extraRefills badge flags : UInt64} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : SchedContextOps.schedControlConfigure core vScId budget period extraRefills badge flags
      st = .ok ((), st')) : RecordsCoreFrame st st' := by
  rcases SchedContextOps.schedControlConfigure_ok_cases h with h | ⟨_, _, _, _, -, -, -, hM, h⟩
  · exact RecordsCoreFrame.schedContextConfigure hInv h
  · exact (RecordsCoreFrame.setThreadCpuAffinityWithMigration hInv hM).andThen fun h' =>
      RecordsCoreFrame.schedContextConfigure h' h

end RecordsFrame

end SeLe4n.Kernel
