/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Scheduler.RunQueueLinkFrame

/-!
# The run queue's head enqueue (WS-ZA ZA6.29)

seL4 has two run-queue inserts: `tcbSchedAppend` puts a thread at the back of
its priority band and `tcbSchedEnqueue` at the front.  `runEnqueueOnCore` is
the first; this module adds the second, `runEnqueueHeadOnCore`, which
`seL4_SchedContext_YieldTo` uses to put the context's thread (and, when it
yields, the caller behind it) ahead of the band.

The thread joins ahead of the first thread of its core's ready queue for its
domain and priority: each queue is a ring, so its links are those of a join at
the back (`runAppendLinks`) and only the table's first word differs
(`RunQueueEnds.prepend`), and the queue the scheduler carries is
`RunQueue.insertHead`.  The admission guard is the append's
(`runEnqueueAdmits`): a thread on another core's queue, an idle thread and a
non-thread are not queued, and a thread already queued here is left where it
is, as seL4's `tcbSchedEnqueue` leaves a thread whose `tcbQueued` bit is set.
-/

namespace SeLe4n.Model.SystemState
open SeLe4n.Kernel
open SeLe4n.Kernel.LinkedQueue
open SeLe4n.Kernel.Concurrency (CoreId)

/-- Thread `t` joins the front of core `c`'s queue at priority `p`, as the
threads and the core hold it.  Each queue being a ring, the threads' links are
those of a join at the back (`runAppendLinks`): only the table's first word
differs (`RunQueueEnds.prepend`). -/
noncomputable def runPrependOnCore (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : SystemState :=
  let d := st.runDomainOf t
  let st3 := st.runAppendLinks c t p
  let e' := (st3.scheduler.runQueueEndsOnCore c).prepend d p t
  { st3 with scheduler := st3.scheduler.setRunQueueEndsOnCore c e' }

/-- The compiled `runPrependOnCore`: the core's ends rewritten in their slot. -/
def runPrependOnCoreImpl (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : SystemState :=
  let d := st.runDomainOf t
  let st3 := st.runAppendLinks c t p
  { st3 with scheduler := st3.scheduler.modifyRunQueueEndsOnCore c (·.prepend d p t) }

@[csimp] theorem runPrependOnCore_eq_impl : @runPrependOnCore = @runPrependOnCoreImpl := by
  funext st c t p
  simp only [runPrependOnCore, runPrependOnCoreImpl, SchedulerState.modifyRunQueueEndsOnCore_eq]

/-- The head enqueue of an admitted thread — `RunQueue.insertHead` on the
core's queue, written through the threads; a thread already queued there is
left where it is. -/
noncomputable def runEnqueueHeadAdmitted (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : SystemState :=
  let st' := if (st.runLinkOn c t).queued then st else st.runPrependOnCore c t p
  { st' with
    scheduler := st'.scheduler.setRunQueueOnCore c ((st'.scheduler.runQueueOnCore c).insertHead t p) }

/-- The compiled `runEnqueueHeadAdmitted`: membership read as the run-core
field (`queuedOn`), with no link record built. -/
def runEnqueueHeadAdmittedImpl (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : SystemState :=
  let st' := if st.queuedOn c t then st else st.runPrependOnCore c t p
  { st' with
    scheduler := st'.scheduler.setRunQueueOnCore c ((st'.scheduler.runQueueOnCore c).insertHead t p) }

@[csimp] theorem runEnqueueHeadAdmitted_eq_impl :
    @runEnqueueHeadAdmitted = @runEnqueueHeadAdmittedImpl := by
  funext st c t p
  simp only [runEnqueueHeadAdmitted, runEnqueueHeadAdmittedImpl, queuedOn_eq_runLinkOn]

/-- **seL4's `tcbSchedEnqueue`** (WS-ZA ZA6.29): enqueue `t` at the front of its
band on core `c` at priority `p`.  Admission is the append's
(`runEnqueueAdmits`): a thread queued on another core stays there, a
non-thread and an idle thread are not queued, and a thread already queued here
keeps its place. -/
def runEnqueueHeadOnCore (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : SystemState :=
  if st.runEnqueueAdmits c t then st.runEnqueueHeadAdmitted c t p else st

theorem runEnqueueHeadOnCore_of_admits {st : SystemState} {c : CoreId} {t : SeLe4n.ThreadId}
    (p : SeLe4n.Priority) (h : st.runEnqueueAdmits c t = true) :
    st.runEnqueueHeadOnCore c t p = st.runEnqueueHeadAdmitted c t p := by
  unfold runEnqueueHeadOnCore; rw [ite_eq_left h]

theorem runEnqueueHeadOnCore_of_not_admits {st : SystemState} {c : CoreId} {t : SeLe4n.ThreadId}
    (p : SeLe4n.Priority) (h : st.runEnqueueAdmits c t = false) :
    st.runEnqueueHeadOnCore c t p = st := by
  unfold runEnqueueHeadOnCore; rw [ite_eq_right (by simp [h])]


-- ============================================================================
-- Frames
-- ============================================================================

theorem runEnqueueHeadAdmitted_objects (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) :
    (st.runEnqueueHeadAdmitted c t p).objects =
      if (st.runLinkOn c t).queued then st.objects else (st.runAppendLinks c t p).objects := by
  unfold runEnqueueHeadAdmitted runPrependOnCore; dsimp only; split <;> rfl

theorem runEnqueueHeadAdmitted_objectsAgreeOffRunLinks (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    objectsAgreeOffRunLinks (st.runEnqueueHeadAdmitted c t p) st := by
  have h := runEnqueueHeadAdmitted_objects st c t p
  split at h
  · exact .of_objects_eq h
  · exact .congr h rfl (runAppendLinks_objectsAgreeOffRunLinks st c t p)

theorem runEnqueueHeadOnCore_objectsAgreeOffRunLinks (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    objectsAgreeOffRunLinks (st.runEnqueueHeadOnCore c t p) st := by
  unfold runEnqueueHeadOnCore; split
  · exact runEnqueueHeadAdmitted_objectsAgreeOffRunLinks st c t p
  · exact .of_objects_eq rfl

/-- WS-WQ WQ3.3: a head enqueue of a thread queued or ready is a run step. -/
theorem runEnqueueHeadAdmitted_objectsRunStep {st : SystemState} {c : CoreId}
    {t : SeLe4n.ThreadId} (p : SeLe4n.Priority) (hR : st.runQueueRefinedOnCore c)
    (hT : ∀ x, st.objects[t.toObjId]? = some (.tcb x) →
      x.runCoreCode < SeLe4n.Kernel.Concurrency.numCores ∨ x.ipcState = .ready) :
    objectsRunStep (st.runEnqueueHeadAdmitted c t p) st := by
  have h := runEnqueueHeadAdmitted_objects st c t p
  split at h
  · exact .of_objects_eq h
  · exact .congr h rfl (runAppendLinks_objectsRunStep p hR hT)

theorem runEnqueueHeadOnCore_objectsRunStep {st : SystemState} {c : CoreId}
    {t : SeLe4n.ThreadId} (p : SeLe4n.Priority) (hR : st.runQueueRefinedOnCore c)
    (hT : ∀ x, st.objects[t.toObjId]? = some (.tcb x) →
      x.runCoreCode < SeLe4n.Kernel.Concurrency.numCores ∨ x.ipcState = .ready) :
    objectsRunStep (st.runEnqueueHeadOnCore c t p) st := by
  unfold runEnqueueHeadOnCore; split
  · exact runEnqueueHeadAdmitted_objectsRunStep p hR hT
  · exact .refl _

theorem runEnqueueHeadOnCore_objects_invExt (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (hInv : st.objects.invExt) :
    (st.runEnqueueHeadOnCore c t p).objects.invExt := by
  unfold runEnqueueHeadOnCore; split
  · rw [runEnqueueHeadAdmitted_objects]; split
    · exact hInv
    · exact runAppendLinks_objects_invExt _ _ _ _ hInv
  · exact hInv

theorem runEnqueueHeadOnCore_objects_invExtK (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (hK : st.objects.invExtK) :
    (st.runEnqueueHeadOnCore c t p).objects.invExtK := by
  unfold runEnqueueHeadOnCore; split
  · rw [runEnqueueHeadAdmitted_objects]; split
    · exact hK
    · exact runAppendLinks_objects_invExtK _ _ _ _ hK
  · exact hK

theorem runEnqueueHeadAdmitted_onlyObjectsSchedulerDiffer (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    onlyObjectsSchedulerDiffer (st.runEnqueueHeadAdmitted c t p) st := by
  unfold runEnqueueHeadAdmitted runPrependOnCore; dsimp only; split
  · exact .withScheduler (.refl _) _
  · exact .withScheduler (.withScheduler (runAppendLinks_onlyObjectsSchedulerDiffer _ _ _ _) _) _

theorem runEnqueueHeadOnCore_onlyObjectsSchedulerDiffer (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    onlyObjectsSchedulerDiffer (st.runEnqueueHeadOnCore c t p) st := by
  unfold runEnqueueHeadOnCore; split
  · exact runEnqueueHeadAdmitted_onlyObjectsSchedulerDiffer st c t p
  · exact .refl _

/-- WS-UC UC3: the head enqueue keeps the store's capacity. -/
@[simp] theorem runEnqueueHeadOnCore_objects_capacity (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    (st.runEnqueueHeadOnCore c t p).objects.capacity = st.objects.capacity := by
  unfold runEnqueueHeadOnCore; split
  · rw [runEnqueueHeadAdmitted_objects]; split
    · rfl
    · simp [runAppendLinks, runSpliceLinks]
  · rfl

@[simp] theorem runEnqueueHeadOnCore_machine (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : (st.runEnqueueHeadOnCore c t p).machine = st.machine := by
  have h := runEnqueueHeadOnCore_onlyObjectsSchedulerDiffer st c t p
  replace h := h.eq; rw [h]

/-- Core `c`'s ends once `t` is head-enqueued there at `p`. -/
noncomputable def runEnqueueHeadEnds (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : RunQueueEnds :=
  if (st.runLinkOn c t).queued then st.scheduler.runQueueEndsOnCore c
  else (st.scheduler.runQueueEndsOnCore c).prepend (st.runDomainOf t) p t

theorem runEnqueueHeadAdmitted_scheduler (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) :
    (st.runEnqueueHeadAdmitted c t p).scheduler =
      (st.scheduler.setRunQueueEndsOnCore c (st.runEnqueueHeadEnds c t p)).setRunQueueOnCore c
        ((st.scheduler.runQueueOnCore c).insertHead t p) := by
  unfold runEnqueueHeadAdmitted runEnqueueHeadEnds runPrependOnCore
  by_cases hq : (st.runLinkOn c t).queued = true
  · simp only [hq, ite_true, SchedulerState.setRunQueueEndsOnCore_runQueueEndsOnCore_get]
  · simp only [hq, ite_false, Bool.false_eq_true, runAppendLinks_scheduler,
      SchedulerState.setRunQueueEndsOnCore_runQueueOnCore]

theorem runEnqueueHeadOnCore_scheduler (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) :
    (st.runEnqueueHeadOnCore c t p).scheduler =
      if st.runEnqueueAdmits c t then
        (st.scheduler.setRunQueueEndsOnCore c (st.runEnqueueHeadEnds c t p)).setRunQueueOnCore c
          ((st.scheduler.runQueueOnCore c).insertHead t p)
      else st.scheduler := by
  unfold runEnqueueHeadOnCore; split
  · exact runEnqueueHeadAdmitted_scheduler st c t p
  · rfl

theorem runEnqueueHeadOnCore_current (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) :
    (st.runEnqueueHeadOnCore c t p).scheduler.currentCode = st.scheduler.currentCode := by
  rw [runEnqueueHeadOnCore_scheduler]
  split <;> simp [SchedulerState.setRunQueueOnCore, SchedulerState.setRunQueueEndsOnCore]

theorem runEnqueueHeadOnCore_currentOnCore (st : SystemState) (c c' : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    (st.runEnqueueHeadOnCore c t p).scheduler.currentOnCore c' = st.scheduler.currentOnCore c' := by
  unfold SchedulerState.currentOnCore; rw [runEnqueueHeadOnCore_current]

-- ============================================================================
-- Agreement with the queue
-- ============================================================================

theorem runPrependOnCore_runQueueOnCore (st : SystemState) (c c' : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) :
    (st.runPrependOnCore c t p).scheduler.runQueueOnCore c' = st.scheduler.runQueueOnCore c' := by
  unfold runPrependOnCore
  rw [SchedulerState.setRunQueueEndsOnCore_runQueueOnCore, runAppendLinks_scheduler]

theorem runPrependOnCore_runQueueEndsOnCore (st : SystemState) (c c' : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    (st.runPrependOnCore c t p).scheduler.runQueueEndsOnCore c' =
      if c' = c then (st.scheduler.runQueueEndsOnCore c).prepend (st.runDomainOf t) p t
      else st.scheduler.runQueueEndsOnCore c' := by
  unfold runPrependOnCore
  by_cases h : c' = c
  · subst h; rw [ite_eq_left rfl, SchedulerState.setRunQueueEndsOnCore_runQueueEndsOnCore_self,
      runAppendLinks_scheduler]
  · rw [ite_eq_right h, SchedulerState.setRunQueueEndsOnCore_runQueueEndsOnCore_ne _ _ _ _ (Ne.symm h),
      runAppendLinks_scheduler]

/-- Head-enqueueing a TCB that is on no other core's queue keeps every core's
queue in agreement with the threads. -/
theorem runEnqueueHeadAdmitted_refined {st : SystemState} {c : CoreId} {t : SeLe4n.ThreadId}
    {p : SeLe4n.Priority} (hR : st.runQueueRefined)
    (hT : (st.getTcb? t).isSome) (ht0 : t.val ≠ 0) (hFit : t.word.toNat < 2 ^ 32)
    (hOther : ∀ c', c' ≠ c → (st.scheduler.runQueueOnCore c').contains t = false) :
    (st.runEnqueueHeadAdmitted c t p).runQueueRefined := by
  unfold runEnqueueHeadAdmitted
  by_cases hq : (st.runLinkOn c t).queued = true
  · have hc : (st.scheduler.runQueueOnCore c).contains t = true := by
      rw [← (hR c).contains]; exact hq
    simp only [hq, ite_true]
    rw [RunQueue.insertHead_of_mem _ _ _ hc, SchedulerState.setRunQueueOnCore_runQueueOnCore]
    exact hR
  · simp only [hq, ite_false, Bool.false_eq_true]
    have hc : (st.scheduler.runQueueOnCore c).contains t = false := by
      rw [← (hR c).contains]; simpa using hq
    obtain ⟨tcb, hTcb⟩ := Option.isSome_iff_exists.mp hT
    intro c'
    unfold runQueueRefinedOnCore
    rw [SchedulerState.setRunQueueOnCore_runQueueEndsOnCore, runPrependOnCore_runQueueEndsOnCore]
    by_cases h : c' = c
    · subst h
      rw [ite_eq_left rfl, SchedulerState.setRunQueueOnCore_runQueueOnCore_self,
        runPrependOnCore_runQueueOnCore]
      exact (hR c').prepend hc ⟨ht0, hFit⟩ (runAppendLinks_spliceLinks hR hTcb ht0 hFit hc)
    · rw [ite_eq_right h, SchedulerState.setRunQueueOnCore_runQueueOnCore_ne _ _ _ _ (Ne.symm h),
        runPrependOnCore_runQueueOnCore st c c' t p]
      exact (hR c').congr (runAppendLinks_runLinkOn_ne hR ht0 hFit h (hOther c' h))

/-- Every head enqueue keeps every core's queue in agreement with the threads. -/
theorem runEnqueueHeadOnCore_refined {st : SystemState} {c : CoreId} {t : SeLe4n.ThreadId}
    {p : SeLe4n.Priority} (hR : st.runQueueRefined) :
    (st.runEnqueueHeadOnCore c t p).runQueueRefined := by
  unfold runEnqueueHeadOnCore
  split
  · next h =>
    exact runEnqueueHeadAdmitted_refined hR (runEnqueueAdmits_isSome h) (runEnqueueAdmits_ne_zero h)
      (runEnqueueAdmits_fits h) (runEnqueueAdmits_not_contains hR h)
  · exact hR

-- ============================================================================
-- Membership
-- ============================================================================

/-- An admitted head enqueue of `t` moves no other thread's core code. -/
theorem runEnqueueHeadAdmitted_runCoreCode_ne (st : SystemState) (c : CoreId)
    (t y : SeLe4n.ThreadId) (p : SeLe4n.Priority) (hy : y ≠ t) :
    ((st.runEnqueueHeadAdmitted c t p).getTcb? y).map TCB.runCoreCode =
      (st.getTcb? y).map TCB.runCoreCode := by
  unfold runEnqueueHeadAdmitted; dsimp only
  split
  · rfl
  · show ((st.runAppendLinks c t p).getTcb? y).map TCB.runCoreCode = _
    unfold runAppendLinks; dsimp only
    refine (runSpliceLinks_runCoreCode _ _ _ _ _ _ y).trans ?_
    exact mapTcbInPlace_runCoreCode _ _ _ _ (fun _ => Or.inr (Ne.symm hy))

/-- After the admitted head enqueue of `t` on core `c`, `t` — when it is a
thread — is queued on `c` and on no other core, and no other thread moves on
or off a queue. -/
theorem runEnqueueHeadAdmitted_queuedOn (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (c' : CoreId) (y : SeLe4n.ThreadId) :
    (st.runEnqueueHeadAdmitted c t p).queuedOn c' y =
      if y = t then ((st.getTcb? t).isSome && decide (c' = c)) else st.queuedOn c' y := by
  by_cases hy : y = t
  · subst hy
    rw [ite_eq_left rfl]
    have hcode : ∀ tcb : TCB, tcb.runCoreCode = c.val →
        (tcb.runCoreCode == c'.val) = decide (c' = c) := by
      intro tcb hC
      rw [hC]
      by_cases hc : c' = c
      · subst hc; simp
      · simp only [hc, decide_false, beq_eq_false_iff_ne]
        intro h; exact hc (Fin.ext (by omega))
    unfold runEnqueueHeadAdmitted; dsimp only
    split
    · next hq =>
      show st.queuedOn c' y = _
      obtain ⟨tcb, hT, hC⟩ := (runLinkOn_queued_iff st c y).mp hq
      unfold queuedOn; rw [hT]
      simp only [Option.isSome_some, Bool.true_and]
      exact hcode tcb hC
    · show (st.runAppendLinks c y p).queuedOn c' y = _
      have h := runAppendLinks_runCoresAgree_self st c y p
      unfold queuedOn
      cases h1 : (st.runAppendLinks c y p).getTcb? y <;> cases h2 : st.getTcb? y <;>
        rw [h1, h2] at h <;>
        simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h
      · rfl
      · simp only [Option.isSome_some, Bool.true_and]; exact hcode _ h
  · rw [ite_eq_right hy]
    have h := runEnqueueHeadAdmitted_runCoreCode_ne st c t y p hy
    unfold queuedOn
    cases h1 : (st.runEnqueueHeadAdmitted c t p).getTcb? y <;> cases h2 : st.getTcb? y <;>
      rw [h1, h2] at h <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h <;>
      simp only [h]

theorem runEnqueueHeadOnCore_queuedOn (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (c' : CoreId) (y : SeLe4n.ThreadId) :
    (st.runEnqueueHeadOnCore c t p).queuedOn c' y =
      if y = t ∧ st.runEnqueueAdmits c t = true then decide (c' = c)
      else st.queuedOn c' y := by
  unfold runEnqueueHeadOnCore
  split
  · next hA =>
    rw [runEnqueueHeadAdmitted_queuedOn]
    by_cases hy : y = t
    · subst hy
      rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hA⟩, runEnqueueAdmits_isSome hA, Bool.true_and]
    · rw [ite_eq_right hy, ite_eq_right (fun h => hy h.1)]
  · next hA =>
    rw [ite_eq_right (fun h => hA h.2)]

/-- A head enqueue of `t` moves no other thread's core code. -/
theorem runEnqueueHeadOnCore_runCoreCode_ne (st : SystemState) (c : CoreId) (t y : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (hy : y ≠ t) :
    ((st.runEnqueueHeadOnCore c t p).getTcb? y).map TCB.runCoreCode =
      (st.getTcb? y).map TCB.runCoreCode := by
  unfold runEnqueueHeadOnCore; split
  · exact runEnqueueHeadAdmitted_runCoreCode_ne st c t y p hy
  · rfl

theorem runEnqueueHeadAdmitted_runQueueOnCore_self (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    (st.runEnqueueHeadAdmitted c t p).scheduler.runQueueOnCore c =
      (st.scheduler.runQueueOnCore c).insertHead t p := by
  unfold runEnqueueHeadAdmitted
  dsimp only
  rw [SchedulerState.setRunQueueOnCore_runQueueOnCore_self]
  split
  · rfl
  · rw [runPrependOnCore_runQueueOnCore]

theorem runEnqueueHeadOnCore_runQueueOnCore_ne (st : SystemState) (c c' : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) (h : c ≠ c') :
    (st.runEnqueueHeadOnCore c t p).scheduler.runQueueOnCore c' = st.scheduler.runQueueOnCore c' := by
  unfold runEnqueueHeadOnCore runEnqueueHeadAdmitted
  split
  · dsimp only
    rw [SchedulerState.setRunQueueOnCore_runQueueOnCore_ne _ _ _ _ h]
    split
    · rfl
    · rw [runPrependOnCore_runQueueOnCore]
  · rfl

-- ============================================================================
-- Stages
-- ============================================================================

/-- The guarded head enqueue keeps the link agreement whichever thread it places. -/
theorem RunQueueLinkStage.runEnqueueHeadOnCore (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    RunQueueLinkStage st (st.runEnqueueHeadOnCore c t p) :=
  .of_frames (fun h r =>
      ⟨runEnqueueHeadOnCore_objects_invExt st c t p h, runEnqueueHeadOnCore_refined r⟩)
    (fun _ => .of_agreeOffRunLinks (runEnqueueHeadOnCore_objectsAgreeOffRunLinks st c t p)
      (by rw [runEnqueueHeadOnCore_scheduler]; split <;> rfl))
    (fun _ => .of_agreeOffRunLinks (runEnqueueHeadOnCore_objectsAgreeOffRunLinks st c t p))
    (fun _ => .of_agreeOffRunLinks (runEnqueueHeadOnCore_objectsAgreeOffRunLinks st c t p))
    fun _ => .of_agreeOffRunLinks (runEnqueueHeadOnCore_objectsAgreeOffRunLinks st c t p)

/-- The guarded head enqueue of a runnable thread current on no core, on its
home core, is a stage. -/
theorem RunQueueStage.runEnqueueHeadOnCore (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) (hNC : ∀ c', st.scheduler.currentOnCore c' ≠ some t)
    (hRun : st.runnable t) (hHome : st.homedOn t c) :
    RunQueueStage st (st.runEnqueueHeadOnCore c t p) :=
  RunQueueStage.of_link' (RunQueueLinkStage.runEnqueueHeadOnCore st c t p)
    (fun c' y h' => by rwa [runEnqueueHeadOnCore_currentOnCore] at h')
    (fun c' y hy c'' h' => by
      rw [runEnqueueHeadOnCore_queuedOn, ite_eq_right (fun h => hNC _ (h.1 ▸ hy))] at h'
      exact h')
    (fun y hy c'' h' => by
      rw [runEnqueueHeadOnCore_queuedOn] at h'
      split at h'
      · rename_i h; obtain ⟨rfl, hA⟩ := h
        rw [runEnqueueAdmits_not_idle hA] at hy; cases hy
      · exact h')
    (fun c' y h' => by
      rw [runEnqueueHeadOnCore_queuedOn] at h'
      split at h'
      · rename_i h; obtain ⟨rfl, -⟩ := h
        exact .inr ⟨(StateMono.of_agreeOffRunLinks
          (runEnqueueHeadOnCore_objectsAgreeOffRunLinks st c y p) y).1 hRun,
          (of_decide_eq_true h') ▸
            (StateMono.of_agreeOffRunLinks
              (runEnqueueHeadOnCore_objectsAgreeOffRunLinks st c y p)).homedOn hRun.activeAt hHome⟩
      · exact .inl h')
    (StateMono.of_agreeOffRunLinks (runEnqueueHeadOnCore_objectsAgreeOffRunLinks st c t p))

/-- A stage, then the head enqueue of a thread runnable before it and current
nowhere after it, on its home core. -/
theorem RunQueueStage.then_enqueueHead {st s : SystemState} {c : CoreId} {t : SeLe4n.ThreadId}
    {p : SeLe4n.Priority} (h1 : RunQueueStage st s)
    (hNC : ∀ c', s.scheduler.currentOnCore c' ≠ some t) (hRun : st.runnable t)
    (hHome : s.homedOn t c) :
    RunQueueStage st (s.runEnqueueHeadOnCore c t p) :=
  ⟨h1.1.trans (RunQueueLinkStage.runEnqueueHeadOnCore s c t p), fun e h r r'' d =>
    let ⟨h', r'⟩ := h1.1 h r
    (RunQueueStage.runEnqueueHeadOnCore s c t p hNC ((h1.2.2 h r).runnable hRun)
      hHome).2.1 e h' r' r''
      (h1.2.1 e h r r' d),
    fun h r =>
      let ⟨h', r'⟩ := h1.1 h r
      (h1.2.2 h r).trans
        ((RunQueueStage.runEnqueueHeadOnCore s c t p hNC ((h1.2.2 h r).runnable hRun)
          hHome).2.2 h' r')⟩

end SeLe4n.Model.SystemState
