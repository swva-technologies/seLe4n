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
domain and priority (`runPrependLinks`), the core's ends move
(`RunQueueEnds.prepend`), and the queue the scheduler carries is
`RunQueue.insertHead`.  The admission guard is the append's
(`runEnqueueAdmits`): a thread on another core's queue, an idle thread and a
non-thread are not queued, and a thread already queued here is left where it
is, as seL4's `tcbSchedEnqueue` leaves a thread whose `tcbQueued` bit is set.
-/

namespace SeLe4n.Model.SystemState
open SeLe4n.Kernel
open SeLe4n.Kernel.RobinHood
open SeLe4n.Kernel.LinkedQueue
open SeLe4n.Kernel.Concurrency (CoreId)

/-- Thread `t` joins the front of core `c`'s ready queue for its domain and
priority `p`, as the threads hold it: `t`'s TCB takes the core, the priority
and its links (ahead of the queue's first thread), and that thread points back
at `t`.  For a thread on no queue; `runEnqueueHeadOnCore` is the guarded form. -/
noncomputable def runPrependLinks (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : SystemState :=
  let first := (st.scheduler.runQueueEndsOnCore c).first (st.runDomainOf t) p
  let st1 := st.mapTcbInPlace t (fun x => { x with
    runCoreCode := c.val, runPrio := p, runPrevCode := 0, runNextCode := first })
  st1.updateTcbAtCode first (fun x => { x with runPrevCode := code t })

/-- `runPrependLinks`'s two TCB writes, on the object table alone, given the
queue's first code. -/
def prependLinkObjects (o : SeLe4n.Model.ObjectStore) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (first : UInt64) : SeLe4n.Model.ObjectStore :=
  let o1 := o.mapValueAt t.toObjId (KernelObject.mapTcb fun x => { x with
    runCoreCode := c.val, runPrio := p, runPrevCode := 0, runNextCode := first })
  mapTcbAtCodeObjects o1 first (fun x => { x with runPrevCode := code t })

/-- The first thread of the queue `t` joins on core `c` at priority `p`, 0 when
none is.  Out of line, as `appendLast` is. -/
@[noinline] def prependFirst (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : UInt64 :=
  (st.scheduler.runQueueEndsOnCore c).first (st.runDomainOf t) p

/-- The compiled `runPrependLinks`: the first code is read first, then the
state record is rebuilt once around the table writes, so an exclusive state is
rewritten in place (the append's `runAppendLinksImpl` shape). -/
def runPrependLinksImpl (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : SystemState :=
  let first := st.prependFirst c t p
  { st with objects := prependLinkObjects st.objects c t p first }

@[csimp] theorem runPrependLinks_eq_impl : @runPrependLinks = @runPrependLinksImpl := by
  funext st c t p
  unfold runPrependLinks runPrependLinksImpl prependFirst prependLinkObjects mapTcbAtCodeObjects
    updateTcbAtCode mapTcbInPlace
  dsimp only
  split <;> rfl

/-- A core's ready table once `t` joins the front of queue `(d, p)`. -/
def _root_.SeLe4n.Kernel.RunQueueEnds.prepend (e : RunQueueEnds) (d : SeLe4n.DomainId)
    (p : SeLe4n.Priority) (t : SeLe4n.ThreadId) : RunQueueEnds :=
  let last := if e.first d p = 0 then code t else e.last d p
  e.setQueue d p (code t) last

/-- Thread `t` joins the front of core `c`'s queue at priority `p`, as the
threads and the core hold it. -/
noncomputable def runPrependOnCore (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : SystemState :=
  let d := st.runDomainOf t
  let st3 := st.runPrependLinks c t p
  let e' := (st3.scheduler.runQueueEndsOnCore c).prepend d p t
  { st3 with scheduler := st3.scheduler.setRunQueueEndsOnCore c e' }

/-- The compiled `runPrependOnCore`: the core's ends rewritten in their slot. -/
def runPrependOnCoreImpl (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : SystemState :=
  let d := st.runDomainOf t
  let st3 := st.runPrependLinks c t p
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

theorem runPrependLinks_scheduler (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : (st.runPrependLinks c t p).scheduler = st.scheduler := by
  simp only [runPrependLinks, updateTcbAtCode_scheduler, mapTcbInPlace_scheduler]

theorem runPrependLinks_machine (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : (st.runPrependLinks c t p).machine = st.machine := by
  unfold runPrependLinks updateTcbAtCode mapTcbInPlace; dsimp only; split <;> rfl

theorem runPrependLinks_objects_invExt (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (hInv : st.objects.invExt) :
    (st.runPrependLinks c t p).objects.invExt :=
  updateTcbAtCode_objects_invExt _ _ _ (mapTcbInPlace_objects_invExt _ _ _ hInv)

theorem runPrependLinks_objects_invExtK (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (hK : st.objects.invExtK) :
    (st.runPrependLinks c t p).objects.invExtK :=
  updateTcbAtCode_objects_invExtK _ _ _ (mapTcbInPlace_objects_invExtK _ _ _ hK)

theorem runPrependLinks_objectsAgreeOffRunLinks (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    objectsAgreeOffRunLinks (st.runPrependLinks c t p) st := by
  unfold runPrependLinks
  exact .trans (updateTcbAtCode_objectsAgreeOffRunLinks _ _ (fun _ => rfl))
    (mapTcbInPlace_objectsAgreeOffRunLinks _ _ (fun _ => rfl))

theorem runPrependLinks_onlyObjectsSchedulerDiffer (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    onlyObjectsSchedulerDiffer (st.runPrependLinks c t p) st := by
  unfold runPrependLinks
  exact .trans (.updateTcbAtCode _ _ _) (.mapTcbInPlace _ _ _)

theorem runEnqueueHeadAdmitted_objects (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) :
    (st.runEnqueueHeadAdmitted c t p).objects =
      if (st.runLinkOn c t).queued then st.objects else (st.runPrependLinks c t p).objects := by
  unfold runEnqueueHeadAdmitted runPrependOnCore; dsimp only; split <;> rfl

theorem runEnqueueHeadAdmitted_objectsAgreeOffRunLinks (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    objectsAgreeOffRunLinks (st.runEnqueueHeadAdmitted c t p) st := by
  have h := runEnqueueHeadAdmitted_objects st c t p
  split at h
  · exact .of_objects_eq h
  · exact .congr h rfl (runPrependLinks_objectsAgreeOffRunLinks st c t p)

theorem runEnqueueHeadOnCore_objectsAgreeOffRunLinks (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    objectsAgreeOffRunLinks (st.runEnqueueHeadOnCore c t p) st := by
  unfold runEnqueueHeadOnCore; split
  · exact runEnqueueHeadAdmitted_objectsAgreeOffRunLinks st c t p
  · exact .of_objects_eq rfl

theorem runEnqueueHeadOnCore_objects_invExt (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (hInv : st.objects.invExt) :
    (st.runEnqueueHeadOnCore c t p).objects.invExt := by
  unfold runEnqueueHeadOnCore; split
  · rw [runEnqueueHeadAdmitted_objects]; split
    · exact hInv
    · exact runPrependLinks_objects_invExt _ _ _ _ hInv
  · exact hInv

theorem runEnqueueHeadOnCore_objects_invExtK (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (hK : st.objects.invExtK) :
    (st.runEnqueueHeadOnCore c t p).objects.invExtK := by
  unfold runEnqueueHeadOnCore; split
  · rw [runEnqueueHeadAdmitted_objects]; split
    · exact hK
    · exact runPrependLinks_objects_invExtK _ _ _ _ hK
  · exact hK

theorem runEnqueueHeadAdmitted_onlyObjectsSchedulerDiffer (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    onlyObjectsSchedulerDiffer (st.runEnqueueHeadAdmitted c t p) st := by
  unfold runEnqueueHeadAdmitted runPrependOnCore; dsimp only; split
  · exact .withScheduler (.refl _) _
  · exact .withScheduler (.withScheduler (runPrependLinks_onlyObjectsSchedulerDiffer _ _ _ _) _) _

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
    · simp [runPrependLinks]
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
  · simp only [hq, ite_false, Bool.false_eq_true, runPrependLinks_scheduler,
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
  rw [SchedulerState.setRunQueueEndsOnCore_runQueueOnCore, runPrependLinks_scheduler]

theorem runPrependOnCore_runQueueEndsOnCore (st : SystemState) (c c' : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    (st.runPrependOnCore c t p).scheduler.runQueueEndsOnCore c' =
      if c' = c then (st.scheduler.runQueueEndsOnCore c).prepend (st.runDomainOf t) p t
      else st.scheduler.runQueueEndsOnCore c' := by
  unfold runPrependOnCore
  by_cases h : c' = c
  · subst h; rw [ite_eq_left rfl, SchedulerState.setRunQueueEndsOnCore_runQueueEndsOnCore_self,
      runPrependLinks_scheduler]
  · rw [ite_eq_right h, SchedulerState.setRunQueueEndsOnCore_runQueueEndsOnCore_ne _ _ _ _ (Ne.symm h),
      runPrependLinks_scheduler]

/-- The entry every core's queue reads for every thread after the prepend: the
joining thread's TCB entry, then the backward link of its queue's old first
thread. -/
theorem runPrependLinks_runLinkOn (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (c' : CoreId) (ht0 : t.val ≠ 0)
    (hZ : st.runLinkOn c' ⟨0⟩ = RunQueueLink.none) (x : SeLe4n.ThreadId) :
    (st.runPrependLinks c t p).runLinkOn c' x =
      let first := (st.scheduler.runQueueEndsOnCore c).first (st.runDomainOf t) p
      let L1 := if x = t then
          (match st.getTcb? t with
           | some tcb => ({ tcb with
              runCoreCode := c.val, runPrio := p, runPrevCode := 0, runNextCode := first } : TCB).runLinkOn c'
           | none => RunQueueLink.none)
        else st.runLinkOn c' x
      if code x = first then RunQueueLink.withPrevIfQueued (code t) L1 else L1 := by
  unfold runPrependLinks; dsimp only
  rw [runLinkOn_updateTcbAtCode_map _ _ _ c' _ (fun tcb => TCB.runLinkOn_setPrev tcb _ c')
      (RunQueueLink.withPrevIfQueued_none _)
      (by rw [runLinkOn_mapTcbInPlace_ne _ _ _ _ (fun e => ht0 (congrArg SeLe4n.ThreadId.val e).symm)]
          exact hZ)]
  by_cases hx : x = t
  · subst hx; rw [runLinkOn_mapTcbInPlace_self _ _ _]; simp only [ite_true]
    cases st.getTcb? x <;> rfl
  · rw [runLinkOn_mapTcbInPlace_ne _ _ _ _ hx]; simp only [hx, ite_false]

/-- Head-enqueueing a TCB that is on no other core's queue keeps every core's
queue in agreement with the threads. -/
theorem runEnqueueHeadAdmitted_refined {st : SystemState} {c : CoreId} {t : SeLe4n.ThreadId}
    {p : SeLe4n.Priority} (hR : st.runQueueRefined)
    (hT : (st.getTcb? t).isSome) (ht0 : t.val ≠ 0)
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
    have hD : st.runDomainOf t = tcb.domain := by unfold runDomainOf; rw [hTcb]
    intro c'
    have hL := runPrependLinks_runLinkOn st c t p c' ht0 (hR c').reserved
    dsimp only at hL
    unfold runQueueRefinedOnCore
    rw [SchedulerState.setRunQueueOnCore_runQueueEndsOnCore, runPrependOnCore_runQueueEndsOnCore]
    by_cases h : c' = c
    · subst h
      rw [ite_eq_left rfl, SchedulerState.setRunQueueOnCore_runQueueOnCore_self,
        runPrependOnCore_runQueueOnCore]
      refine (hR c').prepend (d := st.runDomainOf t) hc ht0 ?_ fun y hy => ?_
      · show (st.runPrependLinks c' t p).runLinkOn c' t = _
        have hne : code t ≠ (st.scheduler.runQueueEndsOnCore c').first (st.runDomainOf t) p :=
          ((hR c').code_ne_ends (st.runDomainOf t).val_lt p.val_lt hc ht0).1
        rw [hL t, ite_eq_right hne,
          ite_eq_left rfl, hTcb, hD]
        simp only [TCB.runLinkOn, ite_true, TCB.runLink]
      · show (st.runPrependLinks c' t p).runLinkOn c' y = _
        rw [hL y, ite_eq_right hy]
        by_cases hy0 : y.val = 0
        · rw [LinkedQueue.eq_reserved hy0, (hR c').reserved]; simp [RunQueueLink.withPrevIfQueued_none]
        · by_cases e1 : code y = (st.scheduler.runQueueEndsOnCore c').first (st.runDomainOf t) p
          · have hq1 : (st.runLinkOn c' y).queued = true := by
              rw [(hR c').contains]
              exact ((hR c').contains_of_end (st.runDomainOf t).val_lt p.val_lt hy0 (.inl e1)).1
            rw [ite_eq_left e1, ite_eq_left ⟨e1, hy0⟩, RunQueueLink.withPrevIfQueued, ite_eq_left hq1]
          · rw [ite_eq_right e1, ite_eq_right fun e => e1 e.1]
    · rw [ite_eq_right h, SchedulerState.setRunQueueOnCore_runQueueOnCore_ne _ _ _ _ (Ne.symm h),
        runPrependOnCore_runQueueOnCore st c c' t p]
      refine (hR c').congr fun x => ?_
      show (st.runPrependLinks c t p).runLinkOn c' x = _
      rw [hL x, hTcb]
      have hL1 : (if x = t then (({ tcb with
            runCoreCode := c.val, runPrio := p,
            runPrevCode := 0,
            runNextCode := (st.scheduler.runQueueEndsOnCore c).first (st.runDomainOf t) p } : TCB).runLinkOn c') else st.runLinkOn c' x) = st.runLinkOn c' x := by
        by_cases hx : x = t
        · subst hx
          rw [ite_eq_left rfl, (hR c').link x (hOther c' h)]
          unfold TCB.runLinkOn
          rw [ite_eq_right (fun e => h (Fin.ext (by simp at e; omega)))]
        · rw [ite_eq_right hx]
      dsimp only
      rw [hL1]
      split
      · next e1 => rw [hR.link_other_core h (.inl e1)]; rfl
      · rfl

/-- Every head enqueue keeps every core's queue in agreement with the threads. -/
theorem runEnqueueHeadOnCore_refined {st : SystemState} {c : CoreId} {t : SeLe4n.ThreadId}
    {p : SeLe4n.Priority} (hR : st.runQueueRefined) :
    (st.runEnqueueHeadOnCore c t p).runQueueRefined := by
  unfold runEnqueueHeadOnCore
  split
  · next h =>
    exact runEnqueueHeadAdmitted_refined hR (runEnqueueAdmits_isSome h) (runEnqueueAdmits_ne_zero h)
      (runEnqueueAdmits_not_contains hR h)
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
  · show ((st.runPrependLinks c t p).getTcb? y).map TCB.runCoreCode = _
    unfold runPrependLinks; dsimp only
    refine (updateTcbAtCode_runCoreCode _ _ (fun x => { x with runPrevCode := code t })
      (fun _ => rfl) y).trans ?_
    exact mapTcbInPlace_runCoreCode _ _ _ _ (fun _ => Or.inr (Ne.symm hy))

/-- The prepend's TCB writes give `t` core `c`'s code. -/
theorem runPrependLinks_runCoresAgree_self (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) :
    ((st.runPrependLinks c t p).getTcb? t).map TCB.runCoreCode =
      (st.getTcb? t).map (fun _ => c.val) := by
  unfold runPrependLinks; dsimp only
  rw [updateTcbAtCode_runCoreCode _ _ (fun x => { x with runPrevCode := code t }) (fun _ => rfl) t,
    mapTcbInPlace_getTcb?_self, Option.map_map]
  rfl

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
    · show (st.runPrependLinks c y p).queuedOn c' y = _
      have h := runPrependLinks_runCoresAgree_self st c y p
      unfold queuedOn
      cases h1 : (st.runPrependLinks c y p).getTcb? y <;> cases h2 : st.getTcb? y <;>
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
