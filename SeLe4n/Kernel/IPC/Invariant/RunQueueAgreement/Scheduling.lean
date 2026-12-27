/-
Copyright (c) 2026 seLe4n contributors. All rights reserved.
Released under GPL-3.0-or-later license as described in the file LICENSE.
-/
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Ipc
import SeLe4n.Kernel.IPC.Invariant.CancellationBundle
import SeLe4n.Kernel.Scheduler.CoreDispatch
import SeLe4n.Kernel.Lifecycle.ResumeOnCore
import SeLe4n.Kernel.Scheduler.Operations.Selection
import SeLe4n.Kernel.Scheduler.RunQueueLinkFrame
import SeLe4n.Kernel.Scheduler.Operations.ReschedulePending
import SeLe4n.Kernel.SchedContext.Invariant.Preservation

/-!
# Scheduling-context, thread-control and retype arms keep the run-queue link agreement

WS-ZA ZA4.5 part 2.  The scheduling-context configure and bind, the thread
suspend, resume, priority, maximum-controlled-priority and affinity writes, the
yield and the retype are `RunQueueStage`s: every run-queue write they make goes
through the link-writing enqueue, removal and re-bucket, and every other object
write keeps each thread's run-queue entry.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Model.SystemState (RunQueueStage)
open SeLe4n.Kernel.Lifecycle.Suspend

/-- A thread the bind places is placed nowhere, so no core runs it. -/
theorem bindPlacesParkedThread_not_current {st : SystemState} {tid : SeLe4n.ThreadId}
    {tcb : TCB} {sc : SchedContext}
    (h : SchedContextOps.bindPlacesParkedThread st tid tcb sc = true) :
    ∀ c, st.scheduler.currentOnCore c ≠ some tid := by
  unfold SchedContextOps.bindPlacesParkedThread at h
  simp only [Bool.and_eq_true] at h
  exact fun c => ((placedCoreOf?_none_iff st tid).mp
    (Option.isNone_iff_eq_none.mp h.1.1.2) c).2

/-- A thread the bind places is runnable: the bind tests it. -/
theorem bindPlacesParkedThread_runnable {s st : SystemState} {tid : SeLe4n.ThreadId}
    {tcb : TCB} {sc : SchedContext}
    (h : SchedContextOps.bindPlacesParkedThread s tid tcb sc = true)
    (hT : st.getTcb? tid = some tcb) : st.runnable tid := by
  unfold SchedContextOps.bindPlacesParkedThread at h
  simp only [Bool.and_eq_true] at h
  exact ⟨tcb, hT, TCB.runnable_of_isRunnable h.1.2⟩

/-- A re-bucket of a thread its core's links queue (the guard the re-bucketing
operations test, WS-ZA ZA4.5). -/
theorem _root_.SeLe4n.Model.SystemState.RunQueueStage.runRequeueOnCore_of_queuedOn
    (st : SystemState) (c : Concurrency.CoreId) (t : SeLe4n.ThreadId) (p : SeLe4n.Priority)
    (h : st.queuedOn c t = true) : RunQueueStage st (st.runRequeueOnCore c t p) :=
  SystemState.RunQueueStage.runRequeueOnCore _ _ _ _
    ((SystemState.queuedOn_eq_runLinkOn _ _ _).symm.trans h)

/-- WS-ZA ZA6.4: **a write to context `s` closed by its placement**: a frame
stage off `s` up to `X`, in which `s` is free for core `c`, well formed, bound
while it has a place and bound wherever it is queued, is a stage up to `s`
placed on `c` — the bind's and the configure's shape. -/
theorem _root_.SeLe4n.Model.SystemState.RunQueueFrameStage.closePlace {st X : SystemState}
    {c : Concurrency.CoreId} {s : SeLe4n.SchedContextId}
    (hF : SystemState.RunQueueFrameStage (· = s) st X)
    (hX : ∀ S : SeLe4n.SchedContextId → Prop, ¬ S s → st.objects.invExt → st.runQueueRefined →
      st.releaseQueueRefined → st.refillsSoundExcept S → X.releaseQueueRefined →
      X.releaseFreeFor c s = true ∧
      (∀ a, X.getSchedContext? s = some a → schedContextWellFormed a) ∧
      (∀ sc, X.getSchedContext? s = some sc → sc.releaseKey? ≠ none →
        sc.boundThread.isSome = true) ∧
      (∀ c e, e ∈ (X.scheduler.replenishQueueOnCore c).entries → e.1 = s →
        ∃ a, X.getSchedContext? e.1 = some a ∧ a.boundThread.isSome = true)) :
    RunQueueStage st (X.releasePlace c s) :=
  have hT := hF.trans (SchedContextOps.releasePlace_runQueueFrameStage' X c s)
  ⟨⟨hT.1.links, hT.1.release, fun S hI hR hQ hS => by
    by_cases hs : S s
    · exact hT.1.refills S (fun x hx => hx ▸ hs) hI hR hQ hS
    · have hXR := hF.1.release hI hR hQ
      obtain ⟨hFree, hWF, hB, hQB⟩ := hX S hs hI hR hQ hS hXR
      exact SystemState.releasePlace_close hXR c s hFree hWF hB hQB
        (hF.1.refills _ (fun x hx => Or.inr hx) hI hR hQ (hS.mono fun x hx => Or.inl hx)),
    hT.1.yield, hT.1.notificationLinks,
      hT.1.live⟩, hT.2⟩

/-- The bind writes the context's bound thread, the thread's binding and
priority, re-buckets or places the thread through the link-writing queue
operations, and then the thread index and reschedule flags. -/
theorem schedContextBindPerform_runQueueStage (st : SystemState) (vScId : SeLe4n.ValidObjId)
    (vTid : SeLe4n.ValidThreadId)
    (hA : SchedContextOps.schedContextDonateAdmitted st vScId vTid = true) :
    RunQueueStage st (SchedContextOps.schedContextBindPerform st vScId vTid) := by
  obtain ⟨sc, hSc, tcb, hUnb, hTcb, -, hEq⟩ :=
    SchedContextOps.schedContextBindPerform_of_donateAdmitted st vScId vTid hA
  rw [hEq]
  try dsimp only []
  have hScRaw := (SystemState.getSchedContext?_eq_some_iff st
    (SchedContextId.ofObjId vScId.val) sc).mp hSc
  obtain ⟨-, -, -, -, -, -, -, -, hRel1, hRel2, hRel3⟩ :=
    SchedContext.fields_of_refillsErased (sc.releaseReadyHead_refillsErased st.machine.timer)
  -- The context written bound (a frame off it: its refills may be
  -- pending off every queue until the placement closes the write).
  have hIns : SystemState.RunQueueFrameStage (· = SchedContextId.ofObjId vScId.val) st
      (st.rewriteObject vScId.val (.schedContext { sc.releaseReadyHead st.machine.timer with boundThreadCode := SeLe4n.ThreadId.linkCode (some vTid.val) })
        (SystemState.rewriteAdmissible_schedContext hSc _)) :=
    SystemState.RunQueueFrameStage.insert rfl rfl rfl
      (fun c => by rw [show st.objects[vScId.val]? = _ from hScRaw]; rfl)
      (SystemState.objStateMono_nonTcb
        (by rw [show st.objects[vScId.val]? = _ from hScRaw]; rfl) rfl)
      (hY := by rw [show st.objects[vScId.val]? = _ from hScRaw]; simp [objYieldCodes])
      (hN := by rw [show st.objects[vScId.val]? = _ from hScRaw]; simp [Kernel.objNotificationLinkCodes])
      (hR := fun _ => by
        rw [show st.objects[vScId.val]? = _ from hScRaw]
        simp only [SystemState.objReleaseLinkOn, SchedContext.releaseLinkOn, hRel1,
          hRel2, hRel3])
  refine SystemState.RunQueueFrameStage.closePlace ?_ (fun S hs hI _ _ hS => ?_)
  · split
    · rename_i hPlace
      refine SystemState.RunQueueFrameStage.trans ?_ (SystemState.RunQueueStage.toFrame
        (SystemState.RunQueueStage.markReschedulePendingOnCore _ _) _)
      exact SystemState.RunQueueFrameStage.then_enqueue (hIns.trans
        (by exact (SystemState.RunQueueStage.toFrame (RunQueueStage.updateTcb _ _ (by intro _ _; rfl)) _)))
        (bindPlacesParkedThread_not_current hPlace) (bindPlacesParkedThread_runnable hPlace hTcb)
        (homedOn_determineTargetCore _ _)
    · exact hIns.trans (by exact (SystemState.RunQueueStage.toFrame
        (RunQueueStage.updateTcb _ _ (by intro _ _; rfl)) _))
  · -- The placement's facts: the context was unbound, so no entry
    -- named it, and it is written well formed and bound.
    have hN : ∀ c e, e ∈ (st.scheduler.replenishQueueOnCore c).entries →
        e.1 ≠ ⟨vScId.val.word⟩ := by
      intro c e he hes
      obtain ⟨a, ha, hb⟩ := hS.2.2 c e (by rw [hes]; exact hs) he
      rw [hes] at ha
      have : a = sc := Option.some.inj (ha.symm.trans hSc)
      subst this
      exact hUnb hb
    have hYs : (st.rewriteObject vScId.val (.schedContext { sc.releaseReadyHead st.machine.timer with boundThreadCode := SeLe4n.ThreadId.linkCode (some vTid.val) }) (SystemState.rewriteAdmissible_schedContext hSc _)).getSchedContext? ⟨vScId.val.word⟩ = some { sc.releaseReadyHead st.machine.timer with boundThreadCode := SeLe4n.ThreadId.linkCode (some vTid.val) } :=
      SystemState.rewriteObject_schedContext_getSchedContext?_self st
        (SchedContextId.ofObjId vScId.val) _ (SystemState.rewriteAdmissible_schedContext hSc _) hI
    have hWF : schedContextWellFormed { sc.releaseReadyHead st.machine.timer with boundThreadCode := SeLe4n.ThreadId.linkCode (some vTid.val) } :=
      releaseReadyHead_preserves_schedContextWellFormed sc _ (hS.1 _ sc hs hSc)
    have hBs : ({ sc.releaseReadyHead st.machine.timer with boundThreadCode := SeLe4n.ThreadId.linkCode (some vTid.val) } : SchedContext).boundThread.isSome = true := by
      show (SeLe4n.ThreadId.ofLinkCode (SeLe4n.ThreadId.linkCode (some vTid.val))).isSome = true
      rw [SeLe4n.ThreadId.ofLinkCode_linkCode _ fun e => vTid.property (Option.some.inj e)]; rfl
    split
    · intro hXR
      exact SystemState.closePlace_facts hYs hN hWF hBs
        ((SystemState.RefillsKeptOff.markReschedulePendingOnCore _ _ _).trans
          ((SystemState.RefillsKeptOff.runEnqueueOnCore _ _ _ _ _).trans (SystemState.RefillsKeptOff.updateTcb _ _ _ _ (SystemState.rewriteObject_preserves_objects_invExt _ _ _ _ hI)))) hXR _
    · intro hXR
      exact SystemState.closePlace_facts hYs hN hWF hBs
        (SystemState.RefillsKeptOff.updateTcb _ _ _ _ (SystemState.rewriteObject_preserves_objects_invExt _ _ _ _ hI)) hXR _

/-- The bind is its writes under seL4's donation guard
(`schedContextBind_ok_donate`). -/
theorem schedContextBind_runQueueStage {vScId : SeLe4n.ValidObjId} {vTid : SeLe4n.ValidThreadId}
    {st st' : SystemState} (h : SchedContextOps.schedContextBind vScId vTid st = .ok ((), st')) :
    RunQueueStage st st' := by
  obtain ⟨hA, rfl⟩ := SchedContextOps.schedContextBind_ok_donate h
  exact schedContextBindPerform_runQueueStage st vScId vTid hA

/-- A TCB rewritten through the witnessed lookup, keeping its run-queue fields. -/
theorem _root_.SeLe4n.Model.SystemState.RunQueueStage.rewriteObject_tcb {st : SystemState}
    {tid : SeLe4n.ThreadId} {t t' : TCB} (h : st.getTcb? tid = some t)
    (hL : ∀ c, t'.runLinkOn c = t.runLinkOn c) (hA : st.rewriteAdmissible tid.toObjId (.tcb t'))
    (hm : TCB.StepMono t t' := by exact ⟨id, id, by first | rfl | simp_all⟩)
    (hY : t'.yieldToCode = t.yieldToCode := by first | rfl | simp_all)
    (hTS : t'.threadState = t.threadState := by first | rfl | simp_all) :
    RunQueueStage st (st.rewriteObject tid.toObjId (.tcb t') hA) :=
  RunQueueStage.insert (st' := st.rewriteObject tid.toObjId (.tcb t') hA) rfl rfl rfl
    (fun c => by rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp h]; exact hL c)
    (by rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp h]; exact SystemState.objStateMono_tcb hm)
    (hV := by
      rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp h]
      simp only [objRefillView, tcbRefillView, hTS])
    (hY := by rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp h]; simp only [objYieldCodes, hY])

/-- WS-ZA ZA6.4: the configure's resume tail: a removal of a queued thread the
context can no longer run, the guarded placement of a parked one (the bind's
guard), a reschedule flag, or nothing. -/
theorem configureResumeBound_runQueueStage (st : SystemState) (t : SeLe4n.ThreadId)
    (sc : SchedContext) : RunQueueStage st (SchedContextOps.configureResumeBound st t sc) := by
  unfold SchedContextOps.configureResumeBound
  dsimp only
  split
  · split
    · exact RunQueueStage.refl _
    · exact RunQueueStage.runRemoveOnCore _ _ _
  · split
    · rename_i tcb hTcb
      split
      · rename_i hPlace
        refine RunQueueStage.trans ?_ (SystemState.RunQueueStage.markReschedulePendingOnCore _ _)
        exact RunQueueStage.then_enqueue (RunQueueStage.refl _)
          (bindPlacesParkedThread_not_current hPlace) (bindPlacesParkedThread_runnable hPlace hTcb)
          (homedOn_determineTargetCore _ _)
      · split
        · exact SystemState.RunQueueStage.markReschedulePendingOnCore _ _
        · exact RunQueueStage.refl _
    · exact RunQueueStage.refl _

/-- **The configure's writes before its resume tail**: the purge and the store
of the reconfigured context are a stage once the context is closed — by its
being unbound and on no release queue, or by its placement on its bound
thread's home core. -/
theorem schedContextConfigure_storeStage {vScId : SeLe4n.ValidObjId}
    {budget period : UInt64} {extraRefills badge flags : UInt64} {st stStored : SystemState}
    {sc : SchedContext}
    (hSc : st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vScId.val) = some sc)
    (hValid : SchedContextOps.validateSchedContextParams budget period = .ok ())
    (hStore : storeObject vScId.val (KernelObject.schedContext
      (SchedContextOps.configuredSchedContext budget period extraRefills badge flags
        st.machine.timer (SchedContextOps.configureKeepsHead st sc budget period) sc))
      (SchedContextOps.purgeReplenishment st ⟨vScId.val.word⟩) = .ok ((), stStored)) :
    (sc.boundThread = none → RunQueueStage st stStored) ∧
    (∀ boundTid, sc.boundThread = some boundTid →
      RunQueueStage st (stStored.releasePlace (determineTargetCore st boundTid)
        ⟨vScId.val.word⟩)) := by
  have hScRaw := (SystemState.getSchedContext?_eq_some_iff st
    (SchedContextId.ofObjId vScId.val) sc).mp hSc
  obtain ⟨scP, hScP, hScPw⟩ := (SystemState.objectsAgreeOffSchedulerLinks.of_releaseLinks
    (SchedContextOps.purgeReplenishment_agree st ⟨vScId.val.word⟩)).get_sc
    (show st.objects[vScId.val]? = _ from hScRaw)
  have hScPy : scP.yieldFromCode = sc.yieldFromCode := by
    have e := congrArg SchedContext.yieldFromCode hScPw
    exact e
  have hScPn : scP.notificationCode = sc.notificationCode := by
    have e := congrArg SchedContext.notificationCode hScPw
    exact e
  -- The purge, then the store: a frame off the context, closed below by
  -- its placement (bound) or by its being unbound and on no queue.
  have hW : SystemState.RunQueueFrameStage (· = ⟨vScId.val.word⟩) st stStored :=
    (SchedContextOps.purgeReplenishment_runQueueFrameStage st ⟨vScId.val.word⟩).trans
      (SystemState.RunQueueFrameStage.storeObject hStore (fun c => by rw [hScP]; rfl)
        (by rw [hScP]; exact SystemState.objStateMono_nonTcb rfl rfl)
        (hY := by rw [hScP]; simp [objYieldCodes, hScPy])
        (hN := by rw [hScP]; simp [Kernel.objNotificationLinkCodes, hScPn]) (hR := fun c => by
          change _ = SystemState.objReleaseLinkOn (SchedContextOps.purgeReplenishment st
            ⟨vScId.val.word⟩).objects[vScId.val]? c
          have hN := (SystemState.releaseQueuedAnywhere_eq_false_iff _ _).mp
            (SystemState.releaseRemoveAnywhere_not_queued st ⟨vScId.val.word⟩) c
          rw [SystemState.releaseLinkOn_eq_obj] at hN
          change SystemState.objReleaseLinkOn (SchedContextOps.purgeReplenishment st
            ⟨vScId.val.word⟩).objects[vScId.val]? c = none at hN
          rw [hScP] at hN
          rw [hScP, hN]; simp [SystemState.objReleaseLinkOn, SchedContext.releaseLinkOn,
            SchedContextOps.configuredSchedContext_releaseCoreCode]))
  -- What the store leaves: the configured context, on no queue.
  have hN : ∀ hI : st.objects.invExt, st.releaseQueueRefined → ∀ c e,
      e ∈ (stStored.scheduler.replenishQueueOnCore c).entries →
      e.1 ≠ ⟨vScId.val.word⟩ := fun hI hR c e he => by
    rw [storeObject_scheduler_eq _ _ _ _ hStore] at he
    exact SystemState.not_mem_entries_of_not_queued
      (SchedContextOps.purgeReplenishment_refined hR _)
      (SystemState.releaseRemoveAnywhere_not_queued st ⟨vScId.val.word⟩) c e he
  have hYs : ∀ hI : st.objects.invExt, stStored.getSchedContext? ⟨vScId.val.word⟩ =
      some (SchedContextOps.configuredSchedContext budget period extraRefills badge flags
        st.machine.timer (SchedContextOps.configureKeepsHead st sc budget period) sc) := fun hI =>
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr
      (storeObject_objects_eq _ _ _ _ (SchedContextOps.purgeReplenishment_objects_invExt st _ hI) hStore)
  have hWF : ∀ S : SeLe4n.SchedContextId → Prop, ¬ S ⟨vScId.val.word⟩ →
      st.refillsSoundExcept S → schedContextWellFormed
        (SchedContextOps.configuredSchedContext budget period extraRefills badge flags
          st.machine.timer (SchedContextOps.configureKeepsHead st sc budget period) sc) :=
    fun S hs hS => SchedContextOps.configuredSchedContext_schedContextWellFormed _ _ _ _ _ _ _
      hValid sc (schedContextWellFormed_refillsPositive (hS.1 _ sc hs hSc))
  refine ⟨fun hUnb => ?_, fun boundTid hBnd => ?_⟩
  · exact hW.withRefills fun S hs hI hRq hRel _ _ h0 h4 =>
      SystemState.refillsSoundExcept_close_unbound h4
        (fun a ha => by rw [hYs hI] at ha; cases ha; rfl)
        (by rw [SchedContextOps.configuredSchedContext_boundThread, hUnb]; rfl)
        (hWF S hs h0) (hN hI hRel)
  · exact SystemState.RunQueueFrameStage.closePlace hW fun S hs hI _ hRel hS hXR =>
      SystemState.closePlace_facts (hYs hI) (hN hI hRel) (hWF S hs hS)
        (by rw [SchedContextOps.configuredSchedContext_boundThread, hBnd]; rfl)
        (.refl _ _) hXR _

/-- The configure purges the context's replenishment (a replenish-queue write),
stores the reconfigured context over the old one, places it on its release
queue, and runs the candidacy mark and the resume tail. -/
theorem schedContextConfigure_runQueueStage {vScId : SeLe4n.ValidObjId}
    {budget period : UInt64} {extraRefills badge flags : UInt64} {st st' : SystemState}
    (h : SchedContextOps.schedContextConfigure vScId budget period extraRefills badge flags st =
      .ok ((), st')) : RunQueueStage st st' := by
  cases hSc : st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vScId.val) with
  | none =>
    unfold SchedContextOps.schedContextConfigure at h
    split at h
    · exact absurd h (by simp)
    · rw [hSc] at h; exact absurd h (by simp)
  | some sc =>
    unfold SchedContextOps.schedContextConfigure at h
    split at h
    · exact absurd h (by simp)
    · rename_i hValid
      rw [hSc] at h
      dsimp only at h
      split at h
      · exact absurd h (by simp)
      · rename_i stStored hStore
        have K := schedContextConfigure_storeStage hSc hValid hStore
        split at h
        · rename_i hUnb
          rw [Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]
          exact K.1 hUnb
        · rename_i boundTid hBnd
          have hP := K.2 boundTid hBnd
          split at h
          · rw [Except.ok.injEq, Prod.mk.injEq] at h
            rw [← h.2]
            exact hP.trans ((markCandidacyGainFor_runQueueStage _ _ _).trans
              (configureResumeBound_runQueueStage _ _ _))
          · rw [Except.ok.injEq, Prod.mk.injEq] at h
            rw [← h.2]; exact hP

/-- The preemption saves the outgoing thread's registers (a TCB rewrite keeping
its run-queue fields) and puts it back through the guarded enqueue.  It keeps
the link agreement; it is not a stage of its own, because it queues a thread
that stays current until the dispatch that follows it. -/
theorem preemptCurrentOnCore_runQueueLinkStage (st : SystemState) (c : Concurrency.CoreId)
    (incoming : SeLe4n.ThreadId) :
    SystemState.RunQueueLinkStage st (preemptCurrentOnCore st c incoming) := by
  unfold preemptCurrentOnCore
  split
  · exact SystemState.RunQueueLinkStage.refl _
  · split
    · exact SystemState.RunQueueLinkStage.refl _
    · split
      · rename_i prevTcb h _
        exact (SystemState.RunQueueLinkStage.of_stage
          (RunQueueStage.rewriteObject_tcb h (fun _ => by rfl) _)).trans
          (SystemState.RunQueueLinkStage.runEnqueueOnCore _ _ _ _)
      · exact SystemState.RunQueueLinkStage.refl _

/-- A thread the preemption leaves queued was queued before, or is the core's
outgoing thread (never the incoming one, never an idle thread), now queued on
that core. -/
theorem preemptCurrentOnCore_queuedOn_imp {st : SystemState} {c : Concurrency.CoreId}
    {incoming : SeLe4n.ThreadId} (hInv : st.objects.invExt) {c' : Concurrency.CoreId}
    {x : SeLe4n.ThreadId} (h : (preemptCurrentOnCore st c incoming).queuedOn c' x = true) :
    st.queuedOn c' x = true ∨ (st.scheduler.currentOnCore c = some x ∧ c' = c ∧
      x ≠ incoming ∧ Kernel.isIdleThreadId x = false) := by
  unfold preemptCurrentOnCore at h
  split at h
  · exact .inl h
  · rename_i prev hCur
    split at h
    · exact .inl h
    · rename_i hNe
      split at h
      · rename_i prevTcb hT _
        rw [SystemState.runEnqueueOnCore_queuedOn] at h
        split at h
        · rename_i hx
          obtain ⟨rfl, hA⟩ := hx
          unfold SystemState.runEnqueueAdmits at hA
          exact .inr ⟨hCur, of_decide_eq_true h, fun e => hNe (by rw [e]; exact beq_self_eq_true _),
            by simpa using ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hA).1).2⟩
        · left
          rw [SystemState.queuedOn_eq_runLinkOn,
            SystemState.runLinkOn_rewriteObject_tcb
              (t' := { prevTcb with registerContext := st.machine.regsOnCore c }) _ hInv hT
              (fun _ => rfl)] at h
          rwa [SystemState.queuedOn_eq_runLinkOn]
      · exact .inl h

/-- The preemption's register save keeps the outgoing thread's state fields and
its requeue writes run-queue links alone. -/
theorem preemptCurrentOnCore_stateMono (st : SystemState) (c : Concurrency.CoreId)
    (incoming : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    SystemState.StateMono st (preemptCurrentOnCore st c incoming) := by
  unfold preemptCurrentOnCore
  split
  · exact SystemState.StateMono.refl _
  · split
    · exact SystemState.StateMono.refl _
    · split
      · rename_i prevTcb h _
        exact (SystemState.StateMono.insert hInv rfl (by
          rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp h]
          exact SystemState.objStateMono_tcb ⟨id, id, rfl⟩)).trans
          (SystemState.StateMono.of_agreeOffRunLinks
            (SystemState.runEnqueueOnCore_objectsAgreeOffRunLinks _ _ _ _))
      · exact SystemState.StateMono.refl _

/-- **The preemption opens core `c`'s preemption point**: it puts `c`'s outgoing
thread back on `c`'s queue while that thread stays current. -/
theorem preemptCurrentOnCore_runQueueWindowStage (st : SystemState) (c : Concurrency.CoreId)
    (incoming : SeLe4n.ThreadId) :
    SystemState.RunQueueWindowStage (.preempt c) st (preemptCurrentOnCore st c incoming) := by
  unfold preemptCurrentOnCore
  split
  · exact SystemState.RunQueueWindowStage.refl _ _
  · rename_i prev hCur
    split
    · exact SystemState.RunQueueWindowStage.refl _ _
    · split
      · rename_i prevTcb h _
        exact ((RunQueueStage.rewriteObject_tcb h (fun _ => by rfl) _).window _).trans
          (SystemState.RunQueueWindowStage.requeueCurrent _ c prev _ hCur)
      · exact SystemState.RunQueueWindowStage.refl _ _

/-- Clearing a core's reschedule flag writes neither objects nor run queues. -/
theorem _root_.SeLe4n.Model.SystemState.RunQueueStage.clearReschedulePendingOnCore
    (st : SystemState) (c : Concurrency.CoreId) :
    RunQueueStage st (st.clearReschedulePendingOnCore c) :=
  RunQueueStage.of_frame rfl rfl rfl

/-- The end of an empty scheduling point takes at most one thread off a queue. -/
theorem _root_.SeLe4n.Model.SystemState.RunQueueStage.parkUnfundedHeadOnCore
    (st : SystemState) (c : Concurrency.CoreId) :
    RunQueueStage st (parkUnfundedHeadOnCore st c) :=
  parkUnfundedHeadOnCore_ind (P := fun s => RunQueueStage st s)
    (RunQueueStage.clearReschedulePendingOnCore st c) fun t =>
      (RunQueueStage.runRemoveOnCore st c t).trans (RunQueueStage.of_frame rfl rfl rfl)

/-- The conditional register restore writes only the machine. -/
theorem restoreIncomingContextOnCoreUnlessCurrent_objects_scheduler (st : SystemState)
    (c : Concurrency.CoreId) (tid : SeLe4n.ThreadId) :
    (restoreIncomingContextOnCoreUnlessCurrent st c tid).objects = st.objects ∧
      (restoreIncomingContextOnCoreUnlessCurrent st c tid).scheduler = st.scheduler := by
  unfold restoreIncomingContextOnCoreUnlessCurrent restoreIncomingContextOnCore
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-- The switch preempts, dequeues the incoming thread, restores its registers
and sets the current slot: a switch on core `c`.  The incoming thread is one
core `c`'s links queue, `c`'s own current thread (the self-switch) or `c`'s idle
thread; each ends queued nowhere and current on `c` alone, and the outgoing
thread it queues is runnable, `c`'s point being no block. -/
theorem switchToThreadOnCore_runQueueSwitchStage {st st' : SystemState} {c : Concurrency.CoreId}
    {tid : SeLe4n.ThreadId} (h : switchToThreadOnCore st c tid = .ok st')
    (hSel : st.runQueueRefined → st.queuedOn c tid = true ∨
      st.scheduler.currentOnCore c = some tid ∨ tid = Kernel.idleThreadId c) :
    SystemState.RunQueueSwitchStage c st st' := by
  unfold switchToThreadOnCore at h
  split at h
  · split at h
    · rw [Except.ok.injEq] at h
      have hR := restoreIncomingContextOnCoreUnlessCurrent_objects_scheduler
        ((preemptCurrentOnCore st c tid).runRemoveOnCore c tid) c tid
      have hO : st'.objects = ((preemptCurrentOnCore st c tid).runRemoveOnCore c tid).objects := by
        rw [← h]; exact hR.1
      have hS : st'.scheduler = ((preemptCurrentOnCore st c tid).runRemoveOnCore c
          tid).scheduler.setCurrentOnCore c (some tid) := by
        rw [← h]; exact congrArg (·.setCurrentOnCore c (some tid)) hR.2
      have hM : st.objects.invExt → SystemState.StateMono st st' := fun hInv =>
        ((preemptCurrentOnCore_stateMono st c tid hInv).trans
          (SystemState.StateMono.of_agreeOffRunLinks
            (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks _ c tid))).trans
          (SystemState.StateMono.of_objects hO)
      refine ⟨((preemptCurrentOnCore_runQueueLinkStage st c tid).trans
        (SystemState.RunQueueLinkStage.of_stage
          (RunQueueStage.runRemoveOnCore (preemptCurrentOnCore st c tid) c tid))).trans
        (SystemState.RunQueueLinkStage.of_frame hO (by rw [hS]; rfl) (by rw [hS]; rfl)
          (by rw [hS]; rfl)
          (by rw [← h]; exact restoreIncomingContextOnCoreUnlessCurrent_residentCode _ _ _)), ?_,
        fun hInv _ => hM hInv⟩
      intro e e' he hb hInv hRf _ hD
      have hRunCur : ∀ x, st.scheduler.currentOnCore c = some x → st.runnable x := fun x hx =>
        (hD.current c x hx).2.2.resolve_left hb
      have hQ' : ∀ c' x, st'.queuedOn c' x =
          if x = tid ∧ c' = c then false else (preemptCurrentOnCore st c tid).queuedOn c' x :=
        fun c' x => by
          rw [SystemState.queuedOn_eq_runLinkOn, SystemState.runLinkOn_of_objects hO,
            ← SystemState.queuedOn_eq_runLinkOn, SystemState.runRemoveOnCore_queuedOn]
      have hNotElse : ∀ c', c' ≠ c → st.scheduler.currentOnCore c' ≠ some tid := by
        intro c' hne hc'
        rcases hSel hRf with hq | hc | hI
        · exact hne ((hD.current c' tid hc').1 c hq).2.symm
        · exact hne ((hD.current c tid hc).2.1 c' hc')
        · subst hI; exact hne (hD.idleHome c c' hc')
      have hTid0 : tid ≠ ⟨0⟩ := by
        rcases hSel hRf with hq | hc | hI
        · exact RunQueue.ne_reserved_of_mem
            (RunQueue.mem_iff_contains.mpr (by rw [← (hRf c).queuedOn]; exact hq))
        · intro h; subst h; unfold SchedulerState.currentOnCore at hc
          exact SeLe4n.ThreadId.ofLinkCode_ne_reserved _ hc
        · subst hI; exact Kernel.idleThreadId_ne_reserved c
      refine SystemState.currentDequeuedUniqueExcept_of_dispatch (c := c) (new := some tid) hD he
        (fun c' => ?_) (fun t ht => ?_) (fun c0 h0 => ?_) (fun c' x hq => ?_) (hM hInv)
      · rw [hS]
        by_cases hc : c' = c
        · subst hc; simp [SeLe4n.ThreadId.linkNorm_some _ hTid0]
        · rw [ite_eq_right hc, SchedulerState.setCurrentOnCore_currentOnCore_ne _ _ _ _ (Ne.symm hc)]
          unfold SchedulerState.currentOnCore
          rw [SystemState.runRemoveOnCore_current]
          exact preemptCurrentOnCore_currentOnCore st c tid c'
      · cases ht
        have hRun0 : st.runnable tid := by
          rcases hSel hRf with hq | hc | hI
          · exact hD.queuedRunnable c tid hq
          · exact hRunCur tid hc
          · subst hI; exact hD.idleRunnable c
        refine ⟨fun c' => ?_, hNotElse, (hM hInv).runnable hRun0, (hM hInv).homedOn hRun0.activeAt ?_⟩
        rotate_left
        · rcases hSel hRf with hq | hc | hI
          · exact hD.queuedHome c tid hq
          · exact hD.currentHome c tid hc
          · subst hI; exact hD.idleHomed c
        · rw [hQ']
          by_cases hc : c' = c
          · simp [hc]
          · rw [ite_eq_right (fun e => hc e.2)]
            cases hq : (preemptCurrentOnCore st c tid).queuedOn c' tid
            · rfl
            · rcases preemptCurrentOnCore_queuedOn_imp hInv hq with hq0 | ⟨_, _, hne, _⟩
              · rcases hSel hRf with hq1 | hc1 | hI
                · exact absurd (SystemState.queuedOn_core_unique hq0 hq1) hc
                · exact absurd ((hD.current c tid hc1).1 c' hq0).2 hc
                · subst hI
                  rw [hD.idleOff _ (Kernel.isIdleThreadId_idleThreadId c) c'] at hq0; cases hq0
              · exact absurd rfl hne
      · cases h0
        rcases hSel hRf with hq | hc | hI
        · rw [hD.idleOff _ (Kernel.isIdleThreadId_idleThreadId c0) c] at hq; cases hq
        · exact (hD.idleHome c0 c hc).symm
        · exact Kernel.idleThreadId_injective hI
      · rw [hQ'] at hq
        split at hq
        · cases hq
        · rcases preemptCurrentOnCore_queuedOn_imp hInv hq with hq0 | ⟨hc0, hcc, _, hI⟩
          · exact .inl hq0
          · exact .inr ⟨hc0, hI, (hM hInv).runnable (hRunCur _ hc0), hcc⟩
    · cases h
  · cases h

/-- The drop of an out-of-domain incumbent: a preemption and a current-slot
write that empties `c`'s slot, so the thread it queues runs nowhere — a switch
on `c` with nothing incoming. -/
theorem dropCurrentOnCore_runQueueSwitchStage (st : SystemState) (c : Concurrency.CoreId) :
    SystemState.RunQueueSwitchStage c st (dropCurrentOnCore st c) := by
  have hM : st.objects.invExt → SystemState.StateMono st (dropCurrentOnCore st c) := fun hInv =>
    (preemptCurrentOnCore_stateMono st c _ hInv).trans (SystemState.StateMono.of_objects rfl)
  refine ⟨(preemptCurrentOnCore_runQueueLinkStage st c _).trans
    (SystemState.RunQueueLinkStage.of_frame rfl rfl rfl), ?_, fun hInv _ => hM hInv⟩
  intro e e' he hb hInv _ _ hD
  refine SystemState.currentDequeuedUniqueExcept_of_dispatch (c := c) (new := none) hD he
    (fun c' => ?_) (fun t ht => by cases ht) (fun _ h0 => by cases h0) (fun c' x hq => ?_)
    (hM hInv)
  · show (SchedulerState.setCurrentOnCore _ c none).currentOnCore c' = _
    by_cases hc : c' = c
    · subst hc; simp
    · rw [ite_eq_right hc, SchedulerState.setCurrentOnCore_currentOnCore_ne _ _ _ _ (Ne.symm hc)]
      exact preemptCurrentOnCore_currentOnCore st c _ c'
  · rcases preemptCurrentOnCore_queuedOn_imp hInv hq with hq0 | ⟨hc0, hcc, _, hI⟩
    · exact .inl hq0
    · exact .inr ⟨hc0, hI, (hM hInv).runnable ((hD.current c x hc0).2.2.resolve_left hb), hcc⟩

/-- The reschedule handler: a switch, a drop or nothing, then the flag clear — a
kernel entry's scheduling point. -/
theorem handleRescheduleSgiOnCore_runQueueEntryStage {st st' : SystemState}
    {c : Concurrency.CoreId} (h : handleRescheduleSgiOnCore st c = .ok st') :
    SystemState.RunQueueEntryStage st st' := by
  unfold handleRescheduleSgiOnCore at h
  split at h
  · cases h
  · split at h
    · rw [Except.ok.injEq] at h; subst h
      exact ((dropCurrentOnCore_runQueueSwitchStage st c).trans_stage
        (RunQueueStage.parkUnfundedHeadOnCore _ _)).entry
    · rw [Except.ok.injEq] at h; subst h
      exact (RunQueueStage.parkUnfundedHeadOnCore _ _).entry
  · rename_i tid hChoose
    split at h
    · split at h
      · rename_i hSw
        rw [Except.ok.injEq] at h; subst h
        exact ((switchToThreadOnCore_runQueueSwitchStage hSw (fun hRf => .inl
          (SystemState.queuedOn_of_mem_runQueueOnCore hRf
            ((RunQueue.mem_toList_iff_mem _ _).mp
              (chooseThreadEffectiveOnCore_some_mem_runQueueOnCore st c tid (hRf c)
                hChoose))))).trans_stage
          (RunQueueStage.clearReschedulePendingOnCore _ _)).entry
      · split at h
        · rw [Except.ok.injEq] at h; subst h
          exact ((dropCurrentOnCore_runQueueSwitchStage st c).trans_stage
            (RunQueueStage.parkUnfundedHeadOnCore _ _)).entry
        · rw [Except.ok.injEq] at h; subst h
          exact (RunQueueStage.parkUnfundedHeadOnCore _ _).entry
    · rw [Except.ok.injEq] at h; subst h
      exact (RunQueueStage.clearReschedulePendingOnCore _ _).entry

/-- The suspend's scheduling point: a reschedule on the executing core or nothing. -/
theorem suspendRescheduleOnCore_runQueueEntryStage {st st' : SystemState}
    {runningCore executingCore : Concurrency.CoreId} {wasCurrent : Bool}
    {sgi? : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (h : suspendRescheduleOnCore st runningCore executingCore wasCurrent =
      .ok (st', sgi?)) : SystemState.RunQueueEntryStage st st' := by
  unfold suspendRescheduleOnCore at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rename_i hH; rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1];
        exact handleRescheduleSgiOnCore_runQueueEntryStage hH)
    | (rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact (RunQueueStage.refl _).entry)

/-- A valid thread id is not the reserved sentinel. -/
theorem ValidThreadId.isReserved_false (v : SeLe4n.ValidThreadId) : v.val.isReserved = false := by
  rcases v with ⟨⟨n⟩, hv⟩
  simp only [SeLe4n.ThreadId.isReserved]
  rw [beq_eq_false_iff_ne]; intro h; subst h; exact hv rfl

/-- WS-ZA ZA6.33: the head cut writes no current slot. -/
theorem cutCancelledCallerHead_currentOnCore (st : SystemState) (tcb : TCB)
    (c : Concurrency.CoreId) :
    (cutCancelledCallerHead st tcb).scheduler.currentOnCore c = st.scheduler.currentOnCore c :=
  cutCancelledCallerHead_closed
    (fun s => s.scheduler.currentOnCore c = st.scheduler.currentOnCore c)
    (fun s s1 _ _ _ h _ _ hS => by
      show (SystemState.updateSchedContext s1 _ _).scheduler.currentOnCore c = _
      rw [SystemState.updateSchedContext_scheduler, storeObject_scheduler_eq s s1 _ _ hS]
      exact h)
    (fun s _ _ _ _ h _ _ _ => by
      dsimp -failIfUnchanged only
      rw [markKeyChangeFrom_currentOnCore, SystemState.updateTcb_scheduler]; exact h)
    st tcb rfl

/-- WS-WQ WQ3.3: a store at one key that holds, before and after, neither a
thread nor a ring holder keeps the rings. -/
theorem waitRingsConsistent_of_plainStore {st st' : SystemState} (hC : waitRingsConsistent st)
    {key : SeLe4n.ObjId} (hOff : ∀ k, k ≠ key → st'.objects[k]? = st.objects[k]?)
    (hOld : ∀ o, st.objects[key]? = some o → (∀ x, o ≠ .tcb x) ∧ ¬ o.isRingHolder)
    (hNew : ∀ o, st'.objects[key]? = some o → (∀ x, o ≠ .tcb x) ∧ ¬ o.isRingHolder) :
    waitRingsConsistent st' := by
  refine waitRingsConsistent_of_tcbLinkFrame hC ?_ ?_ ?_ ?_
  · intro k obj hk hH
    by_cases e : k = key
    · subst e; exact absurd hH (hNew obj hk).2
    · rwa [hOff k e] at hk
  · intro k obj hk hH
    by_cases e : k = key
    · subst e; exact absurd hH (hOld obj hk).2
    · rwa [hOff k e]
  · intro k ty hk
    by_cases e : k = key
    · subst e; exact absurd rfl ((hOld _ hk).1 ty)
    · exact ⟨ty, by rw [hOff k e]; exact hk, rfl, WaitRing.SameRingFields.refl ty⟩
  · intro k tx hk
    by_cases e : k = key
    · subst e; exact absurd rfl ((hNew _ hk).1 tx)
    · exact ⟨tx, by rw [← hOff k e]; exact hk, rfl, rfl, rfl, rfl⟩

/-- WS-WQ WQ3.3: the suspend's head cut keeps the rings: a reply store, a
context's head, and a thread's binding owner, none of which a ring reads. -/
theorem cutCancelledCallerHead_waitRingsConsistent (st : SystemState) (tcb : TCB)
    (hObjInv : st.objects.invExt) (hC : waitRingsConsistent st) :
    waitRingsConsistent (cutCancelledCallerHead st tcb) :=
  (cutCancelledCallerHead_closed (fun s => waitRingsConsistent s ∧ s.objects.invExt)
    (fun s s1 rid r scId ⟨hR, hO⟩ _ hRp hS => by
      have hO1 := storeObject_preserves_objects_invExt s _ _ _ hO hS
      have hRp' := (SystemState.getReply?_eq_some_iff _ _ _).mp hRp
      have hR1 : waitRingsConsistent s1 := waitRingsConsistent_of_plainStore hR
        (fun k hk => storeObject_objects_ne s s1 _ k _ hk hO hS)
        (fun o h => by
          rw [hRp'] at h; cases h
          exact ⟨fun _ e => (by cases e), by simp [KernelObject.isRingHolder]⟩)
        (fun o h => by
          rw [storeObject_objects_eq s s1 _ _ hO hS] at h; cases h
          exact ⟨fun _ e => (by cases e), by simp [KernelObject.isRingHolder]⟩)
      refine ⟨?_, SystemState.updateSchedContext_preserves_objects_invExt _ scId _ hO1⟩
      cases hSc : s1.getSchedContext? scId with
      | none => rw [SystemState.updateSchedContext_eq_self_of_none hSc]; exact hR1
      | some sc =>
        have hSc' := (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
        refine waitRingsConsistent_of_plainStore hR1
          (fun k hk => SystemState.updateSchedContext_objects_ne _ _ _ k (Ne.symm hk) hO1)
          (fun o h => by
            rw [hSc'] at h; cases h
            exact ⟨fun _ e => (by cases e), by simp [KernelObject.isRingHolder]⟩)
          (fun o h => by
            rw [SystemState.updateSchedContext_eq_of_some hSc] at h
            rw [ObjectStore.getElem?_insert_self _ _ _ hO1] at h; cases h
            exact ⟨fun _ e => (by cases e), by simp [KernelObject.isRingHolder]⟩))
    (fun s _ holder _ _ ⟨hR, hO⟩ _ _ _ =>
      ⟨waitRingsConsistent_of_objects_eq (markKeyChangeFrom_objects _ _ _)
          (waitRingsConsistent_updateTcb_keeping (t := holder) hO hR
            fun _ => ⟨rfl, WaitRing.SameRingFields.refl _, rfl⟩),
        by rw [markKeyChangeFrom_objects]; exact SystemState.updateTcb_preserves_objects_invExt _ _ _ hO⟩)
    st tcb ⟨hC, hObjInv⟩).1

/-- WS-WQ WQ3.3: the head cut writes no thread's IPC state, so a victim
waiting on a ring before still waits on it after; a victim blocked on a reply,
the only one the cut writes around, waits on no ring. -/
theorem cancelVictimWaits_cutCancelledCallerHead {st : SystemState} {tid : SeLe4n.ThreadId}
    {tcb : TCB} (hW : cancelVictimWaits st tid tcb) :
    cancelVictimWaits (cutCancelledCallerHead st tcb) tid tcb := by
  unfold cutCancelledCallerHead
  split
  · next r hS => intro e h; rw [hS] at h; cases h
  · exact hW

/-- WS-ZA ZA6.33: **the suspend's IPC cancel is a run-queue stage**: the head
cut, then the teardown, which hands nothing back once the head is cut. -/
theorem cancelIpcKeepingContexts_runQueueStage (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (hRings : waitRingsConsistent st) (hW : cancelVictimWaits st tid tcb) :
    RunQueueStage st (cancelIpcKeepingContexts st tid tcb) :=
  RunQueueStage.of_invExt fun hInv =>
    (cutCancelledCallerHead_runQueueStage st tcb).trans
      (cancelIpcBlocking_runQueueStage _ tid tcb
        (cutCancelledCallerHead_waitRingsConsistent st tcb hInv hRings)
        (cancelVictimWaits_cutCancelledCallerHead hW)
        (cancelledCallerDonation?_cutCancelledCallerHead st tid tcb hInv))

/-- WS-ZA ZA6.33: the suspend's IPC cancel places every thread where it was. -/
theorem cancelIpcKeepingContexts_placedCoreOf? (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (hInv : st.objects.invExt) (x : SeLe4n.ThreadId) :
    placedCoreOf? (cancelIpcKeepingContexts st tid tcb) x = placedCoreOf? st x := by
  have hI1 := cutCancelledCallerHead_preserves_objects_invExt st tcb hInv
  unfold cancelIpcKeepingContexts
  apply placedCoreOf?_congr_of_runCores_current_eq
  · exact SystemState.RunCoresAgree.trans
      (cancelIpcBlocking_runCoresAgree _ tid tcb hI1)
      (fun y => cutCancelledCallerHead_getTcb?_map st tcb TCB.runCoreCode (fun _ => rfl) hInv y)
  · intro c
    rw [Lifecycle.Suspend.cancelIpcBlocking_scheduler_eq]
    exact cutCancelledCallerHead_currentOnCore st tcb c

/-- WS-ZA ZA6.33: **the suspend's IPC cancel leaves an active victim runnable**:
the head cut keeps its IPC and thread state, the teardown makes it `.ready`,
and neither suspends a thread. -/
theorem cancelIpcKeepingContexts_victim_runnable (st : SystemState) (v : SeLe4n.ThreadId)
    (tcbV : TCB) (hInv : st.objects.invExt) (hNR : v.isReserved = false)
    (hT : st.getTcb? v = some tcbV) (hA : tcbV.threadState ≠ .Inactive) :
    (cancelIpcKeepingContexts st v tcbV).runnable v := by
  have hI1 := cutCancelledCallerHead_preserves_objects_invExt st tcbV hInv
  have hIp := cutCancelledCallerHead_getTcb?_map st tcbV TCB.ipcState (fun _ => rfl) hInv v
  have hTS := cutCancelledCallerHead_getTcb?_map st tcbV TCB.threadState (fun _ => rfl) hInv v
  rw [hT] at hIp hTS
  obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIp
  rw [hx] at hTS
  have hxA : x.threadState ≠ .Inactive := by
    have := Option.some.inj hTS; rw [this]; exact hA
  unfold cancelIpcKeepingContexts
  obtain ⟨z, hz, hzA⟩ := (cancelIpcBlocking_stateMono _ v tcbV hI1).activeAt ⟨x, hx, hxA⟩
  have hzR := cancelIpcBlocking_victim_ready_of_ipcState _ v tcbV x hI1
    ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx) (by simp [hNR]) hxI z
    ((SystemState.getTcb?_eq_some_iff _ _ _).mp hz)
  exact ⟨z, hz, hzR, hzA⟩

/-- WS-ZA ZA6.33: **`tcbReleaseRemove` of a suspended thread is a run-queue
stage**: the entry it purges is bound to the thread, which is `.Inactive`, so
the context has no held place and nothing is stranded. -/
theorem releaseRemoveThread_runQueueStage (st : SystemState) (tid : SeLe4n.ThreadId)
    (hI : ∀ t, st.getTcb? tid = some t → t.threadState = .Inactive) :
    RunQueueStage st (releaseRemoveThread st tid) := by
  rcases releaseRemoveThread_cases st tid with e | ⟨s, hs, e⟩ <;> rw [e]
  · exact RunQueueStage.refl _
  · obtain ⟨sc, hsc, hb⟩ := releaseEntryOf?_some hs
    refine SchedContextOps.purgeReplenishment_runQueueStageHeld st s ?_
    rw [hsc]
    show st.heldReleaseKey? sc = none
    have hNA : st.holderActive sc = false := by
      unfold SystemState.holderActive
      rw [hb]
      dsimp only
      cases ht : st.getTcb? tid with
      | none => rfl
      | some t => simp [hI t ht]
    unfold SystemState.heldReleaseKey?
    simp [hNA]

/-- WS-ZA ZA6.33: `tcbReleaseRemove` is a frame stage off every context: a
purge or nothing. -/
theorem releaseRemoveThread_runQueueFrameStage (st : SystemState) (tid : SeLe4n.ThreadId) :
    SystemState.RunQueueFrameStage (fun _ => True) st (releaseRemoveThread st tid) := by
  rcases releaseRemoveThread_cases st tid with e | ⟨s, _, e⟩ <;> rw [e]
  · exact (RunQueueStage.refl _).toFrame _
  · exact (SchedContextOps.purgeReplenishment_runQueueFrameStage st s).mono fun _ _ => trivial

/-- A kernel entry followed by one that holds from a start whose store keeps
its invariant and whose queues agree with the links is a kernel entry. -/
theorem runQueueEntryStage_trans_of_invExt {a b c : SystemState}
    (h1 : SystemState.RunQueueEntryStage a b)
    (h2 : a.objects.invExt → a.runQueueRefined → SystemState.RunQueueEntryStage b c) :
    SystemState.RunQueueEntryStage a c :=
  ⟨⟨fun h r => (h1.1 h r).elim (h2 h r).1.links,
    fun h r q => let ⟨h', r'⟩ := h1.1 h r; (h2 h r).1.release h' r' (h1.1.release h r q),
    fun S h r q x => let ⟨h', r'⟩ := h1.1 h r
      (h2 h r).1.refills S h' r' (h1.1.release h r q) (h1.1.refills S h r q x),
    fun h r y => let ⟨h', r'⟩ := h1.1 h r; (h2 h r).1.yield h' r' (h1.1.yield h r y),
    fun h r n => let ⟨h', r'⟩ := h1.1 h r; (h2 h r).1.notificationLinks h' r' (h1.1.notificationLinks h r n),
    fun h r => let ⟨h', r'⟩ := h1.1 h r; ((h2 h r).1.live h' r').trans (h1.1.live h r)⟩,
   fun h r r'' d => let ⟨h', r'⟩ := h1.1 h r; (h2 h r).2 h' r' r'' (h1.2 h r r' d)⟩

/-- The thread suspend up to its scheduling point: seL4-MCS's `cancelIPC`, the
removal from the pre-state's placement, the two writes to the victim,
`tcbReleaseRemove` and the yield-link cancel. -/
theorem suspendThreadOnCore_cancelled_runQueueEntryStage {st : SystemState}
    {vtid : SeLe4n.ValidThreadId} {tcb : TCB}
    (hNI : isIdleThreadId vtid.val = false) (hRings : waitRingsConsistent st)
    (hT : st.getTcb? vtid.val = some tcb) (hA : ¬ (tcb.threadState == .Inactive) = true) :
    SystemState.RunQueueEntryStage st
      (cancelYieldTo (releaseRemoveThread
        ((clearPendingStateValid (descheduleAt (cancelIpcKeepingContexts st vtid.val tcb) vtid.val
          (placedCoreOf? st vtid.val)) vtid).updateTcb vtid.val
          fun t => { t with threadState := .Inactive }) vtid.val) vtid.val) := by
  have hS1 := cancelIpcKeepingContexts_runQueueStage st vtid.val tcb hRings
    (cancelVictimWaits.of_getTcb hT)
  have hS12 : RunQueueStage (cancelIpcKeepingContexts st vtid.val tcb)
      (cancelIpcKeepingContexts st vtid.val tcb) := by
    exact RunQueueStage.refl _
  have hP12 : (cancelIpcKeepingContexts st vtid.val tcb).objects.invExt →
      placedCoreOf? (cancelIpcKeepingContexts st vtid.val tcb) vtid.val
        = placedCoreOf? (cancelIpcKeepingContexts st vtid.val tcb) vtid.val := by
    intro hInv1
    rfl
  have hS3 := hS1.trans hS12
  refine SystemState.RunQueueEntryStage.trans ?_
    (SystemState.cancelYieldTo_runQueueStage _ vtid.val).entry
  unfold clearPendingStateValid clearPendingState
  refine runQueueEntryStage_trans_of_invExt ?_ fun hInv hR =>
    (releaseRemoveThread_runQueueStage _ vtid.val fun t ht => ?_).entry
  rotate_left
  · obtain ⟨hI3, hR3⟩ := hS3.1.links hInv hR
    rw [SystemState.updateTcb_getTcb?_self _ _ _ ?_] at ht
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ht
      rfl
    · exact SystemState.updateTcb_preserves_objects_invExt _ vtid.val _
        ((descheduleAt_runQueueStage _ vtid.val _).1.links hI3 hR3).1
  refine SystemState.RunQueueEntryStage.of_inv ?_ fun hInv hR _ => ?_
  · exact (hS3.1.trans (descheduleAt_runQueueStage _ vtid.val _).1).trans
      ((SystemState.RunQueueLinkStage.updateTcb _ vtid.val
        (f := fun tcb => { tcb with
          pendingMessage := none
          timeoutBudget := none })
        (fun _ _ => rfl)).trans
        (SystemState.RunQueueLinkStage.updateTcb _ vtid.val
          (f := fun t => { t with threadState := .Inactive }) (fun _ _ => rfl)))
  obtain ⟨hInv1, hR1⟩ := hS1.1 hInv hR
  have hP := ((hP12 hInv1).trans (cancelIpcKeepingContexts_placedCoreOf? _ _ _ hInv _)).symm
  have hRun3 := (hS12.mono hInv1 hR1).runnable
      (cancelIpcKeepingContexts_victim_runnable st _ tcb hInv
        (ValidThreadId.isReserved_false vtid) hT
        (fun h => hA (by rw [h]; first | rfl | decide | simp)))
  refine hS3.entry.trans ?_
  have key : ∀ (M : SystemState) p, p = placedCoreOf? M vtid.val → M.runnable vtid.val →
      SystemState.RunQueueEntryStage M
        (((descheduleAt M vtid.val p).updateTcb vtid.val fun tcb => { tcb with
            pendingMessage := none
            timeoutBudget := none }).updateTcb vtid.val
          fun t => { t with threadState := .Inactive }) := by
    intro M p hp hRun
    subst hp
    exact descheduleAtPlacedThenOffWrites_runQueueEntryStage M vtid.val
      (fun _ x hx => by
        obtain ⟨y, hy, hr⟩ := hRun
        rw [hx] at hy; cases hy; exact hr.1)
      hNI (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => h)
  exact key _ _ hP hRun3

/-- The thread suspend: seL4-MCS's `cancelIPC` and the chain revert — stages
that leave the victim runnable and placed where the pre-state placed it — then
the removal from that placement, two writes to the victim no core runs and no
queue holds, `tcbReleaseRemove` of the now `.Inactive` victim, the yield-link
cancel and the scheduling point.  The victim is no idle thread: the arm's
validator refuses one. -/
theorem suspendThreadOnCore_runQueueEntryStage {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {executingCore : Concurrency.CoreId}
    {sgi? : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hNI : isIdleThreadId vtid.val = false) (hRings : waitRingsConsistent st)
    (hStep : suspendThreadOnCore st vtid executingCore = .ok (st', sgi?)) :
    SystemState.RunQueueEntryStage st st' := by
  simp only [suspendThreadOnCore] at hStep
  split at hStep
  case h_2 => exact absurd hStep (by simp)
  case h_1 tcb hT =>
    split at hStep
    case isTrue => cases hStep; exact (RunQueueStage.refl _).entry
    case isFalse hA =>
      exact (suspendThreadOnCore_cancelled_runQueueEntryStage hNI hRings hT hA).trans
        (suspendRescheduleOnCore_runQueueEntryStage hStep)

/-- Between scheduling points a thread blocked in an IPC is placed on no core:
every queued thread and every current one is runnable, so ready in IPC. -/
theorem placedCoreOf?_eq_none_of_blocked {st : SystemState} {tid : SeLe4n.ThreadId} {tcb : TCB}
    (hD : st.currentDequeuedUnique) (hT : st.getTcb? tid = some tcb)
    (hB : tcb.ipcState ≠ .ready) : placedCoreOf? st tid = none := by
  have hNR : ¬ st.runnable tid := fun ⟨x, hx, hr⟩ => by
    rw [hT] at hx; cases hx; exact hB hr.1
  unfold placedCoreOf?
  refine List.find?_eq_none.mpr fun c _ => ?_
  simp only [Bool.or_eq_true, beq_iff_eq, not_or]
  refine ⟨fun hq => hNR (hD.queuedRunnable c tid hq), fun hc => ?_⟩
  rcases (hD.current c tid hc).2.2 with h | h
  · cases h
  · exact hNR h

/-- WS-SX SX4: **the restart's cancel** (seL4-MCS's `cancelIPC`): the suspend's
cancel, then the pending-state clear and the `Inactive` store on a thread that,
blocked in an IPC, no core holds — so nothing is taken off a run queue. -/
theorem restartCancel_runQueueEntryStage {st : SystemState}
    {vtid : SeLe4n.ValidThreadId} {tcb : TCB}
    (hNI : isIdleThreadId vtid.val = false) (hRings : waitRingsConsistent st)
    (hT : st.getTcb? vtid.val = some tcb) (hA : tcb.threadState ≠ .Inactive)
    (hB : tcb.ipcState ≠ .ready) :
    SystemState.RunQueueEntryStage st (restartCancel st vtid tcb) := by
  have hS1 := cancelIpcKeepingContexts_runQueueStage st vtid.val tcb hRings
    (cancelVictimWaits.of_getTcb hT)
  unfold restartCancel clearPendingStateValid clearPendingState
  refine SystemState.RunQueueEntryStage.of_inv ?_ fun hInv hR hD => ?_
  · exact hS1.1.trans
      ((SystemState.RunQueueLinkStage.updateTcb _ vtid.val
        (f := fun tcb => { tcb with
          pendingMessage := none
          timeoutBudget := none })
        (fun _ _ => rfl)).trans
        (SystemState.RunQueueLinkStage.updateTcb _ vtid.val
          (f := fun t => { t with threadState := .Inactive }) (fun _ _ => rfl)))
  have hP : placedCoreOf? (cancelIpcKeepingContexts st vtid.val tcb) vtid.val = none :=
    (cancelIpcKeepingContexts_placedCoreOf? _ _ _ hInv _).trans
      (placedCoreOf?_eq_none_of_blocked hD hT hB)
  have hRun := cancelIpcKeepingContexts_victim_runnable st _ tcb hInv
    (ValidThreadId.isReserved_false vtid) hT hA
  refine hS1.entry.trans ?_
  have h := descheduleAtPlacedThenOffWrites_runQueueEntryStage
    (cancelIpcKeepingContexts st vtid.val tcb) vtid.val
    (f := fun tcb => { tcb with
      pendingMessage := none
      timeoutBudget := none })
    (g := fun t => { t with threadState := .Inactive })
    (fun _ x hx => by
      obtain ⟨y, hy, hr⟩ := hRun
      rw [hx] at hy; cases hy; exact hr.1)
    hNI (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => h)
  rw [hP] at h
  exact h

/-- The resume's fault retirement: one TCB rewrite of the restart frame. -/
theorem retirePendingFaultForResume_runQueueStage (st : SystemState) (tid : SeLe4n.ThreadId) :
    RunQueueStage st (retirePendingFaultForResume st tid) := by
  unfold retirePendingFaultForResume
  split
  · split
    · split
      · unfold discardPendingFault; exact RunQueueStage.updateTcb _ _ (fun _ _ => rfl)
      · unfold applyFaultRestart; exact RunQueueStage.updateTcb _ _ (fun _ _ => rfl)
    · exact RunQueueStage.refl _
  · exact RunQueueStage.refl _

/-- WS-ZA ZA6.33: the resume's ready mark: a TCB rewrite keeping the run-queue
fields, then the `.Ready` mark, which unsuspends the thread — a frame stage off
the contexts it holds (`RunQueueFrameStage.updateTcb_heldBy`), whose refill
obligations the mark makes read anew. -/
theorem resumeReadyMidState_runQueueFrameStage (st : SystemState) (tid : SeLe4n.ThreadId) :
    SystemState.RunQueueFrameStage (SystemState.HeldBy st tid) st (resumeReadyMidState st tid) :=
  SystemState.RunQueueFrameStage.of_invExt fun hInv => by
    have hS1 : RunQueueStage st (restoreToReady st tid) := by
      unfold restoreToReady restoreToReadyStaging
      exact RunQueueStage.updateTcb _ _ (fun _ _ => rfl)
    have hG : ∀ x, (restoreToReady st tid).getSchedContext? x = st.getSchedContext? x := by
      intro x; unfold restoreToReady restoreToReadyStaging
      exact SystemState.updateTcb_getSchedContext? _ _ _ hInv x
    unfold resumeReadyMidState
    exact (hS1.toFrame _).trans
      ((SystemState.RunQueueFrameStage.updateTcb_heldBy _ tid
        (f := fun t => { t with
          threadState := .Restart })
        (fun _ _ => rfl)).mono
        (P' := SystemState.HeldBy st tid) fun x (hx : SystemState.HeldBy (restoreToReady st tid) tid x) => by
          obtain ⟨sc, h1, h2⟩ := hx
          exact ⟨sc, by rw [← hG]; exact h1, h2⟩)

/-- WS-ZA ZA6.33: **every context a thread holds is the one its binding
names** — the half of `schedContextBindingConsistent` a resume reads: the
contexts whose refill obligations its ready mark wakes are the one context it
settles. -/
def holdersNameTheirContexts (st : SystemState) : Prop :=
  ∀ s sc t, st.getSchedContext? s = some sc → sc.boundThread = some t →
    ∀ x, st.getTcb? t = some x → x.schedContextBinding.scId? = some s

theorem holdersNameTheirContexts_of_schedContextBindingConsistent {st : SystemState}
    (h : schedContextBindingConsistent st) : holdersNameTheirContexts st := by
  intro s sc t hs hb x hx
  obtain ⟨y, hy, hB⟩ := h.2 s sc ((SystemState.getSchedContext?_eq_some_iff _ _ _).mp hs) t hb
  rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp hx] at hy
  cases hy
  rcases hB with hB | ⟨o, hB⟩ <;> rw [hB] <;> rfl

/-- ...and it holds across a TCB rewrite that keeps the binding. -/
theorem holdersNameTheirContexts.updateTcb {st : SystemState} (h : holdersNameTheirContexts st)
    (tid : SeLe4n.ThreadId) (f : TCB → TCB) (hInv : st.objects.invExt)
    (hf : ∀ t, (f t).schedContextBinding = t.schedContextBinding) :
    holdersNameTheirContexts (st.updateTcb tid f) := by
  intro s sc t hs hb x hx
  rw [SystemState.updateTcb_getSchedContext? _ _ _ hInv] at hs
  have hB := getTcb?_binding_updateTcb st tid f hInv hf t
  rw [hx] at hB
  obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.mp hB.symm
  rw [← e]
  exact h s sc t hs hb y hy

/-- WS-ZA ZA6.33: the resume's fault retirement keeps every thread's binding. -/
theorem holdersNameTheirContexts.retirePendingFaultForResume {st : SystemState}
    (h : holdersNameTheirContexts st) (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    holdersNameTheirContexts (SeLe4n.Kernel.retirePendingFaultForResume st tid) := by
  unfold SeLe4n.Kernel.retirePendingFaultForResume
  split
  · split
    · split
      · unfold discardPendingFault; exact h.updateTcb _ _ hInv (fun _ => rfl)
      · unfold applyFaultRestart; exact h.updateTcb _ _ hInv (fun _ => rfl)
    · exact h
  · exact h

/-- WS-ZA ZA6.33: **the resume of a context closes the ready mark's frame**:
the contexts the resumed thread holds are the one its binding names
(`holdersNameTheirContexts`), and that one is refill-checked in place and
settled — purged, then placed exactly when its holder is not suspended.  A
thread naming no context the store holds holds none, and the frame is a stage. -/
theorem resumeContext_runQueueStage {st X : SystemState} {tid : SeLe4n.ThreadId} {tcb : TCB}
    (home : Concurrency.CoreId)
    (hF : SystemState.RunQueueFrameStage (SystemState.HeldBy st tid) st X)
    (hH : holdersNameTheirContexts st) (hT : st.getTcb? tid = some tcb)
    (hXI : st.objects.invExt → X.objects.invExt)
    (hXB : st.objects.invExt →
      (X.getTcb? tid).map TCB.schedContextBinding = some tcb.schedContextBinding)
    (hXS : st.objects.invExt → ∀ s, X.getSchedContext? s = st.getSchedContext? s) :
    RunQueueStage st (resumeContext X tid home) := by
  refine RunQueueStage.of_invExt fun hInv => ?_
  have hHeld : ∀ x, SystemState.HeldBy st tid x → tcb.schedContextBinding.scId? = some x :=
    fun x ⟨sc, h1, h2⟩ => hH x sc tid h1 h2 tcb hT
  have close0 : (∀ x, ¬ SystemState.HeldBy st tid x) → RunQueueStage st X := fun h0 =>
    let h := hF.mono (P' := fun _ => False) (fun x hx => h0 x hx)
    ⟨⟨h.1.links, h.1.release, fun S => h.1.refills S (fun _ h => h.elim), h.1.yield, h.1.notificationLinks,
      h.1.live⟩,
      h.2⟩
  obtain ⟨x, hx, hxb⟩ := Option.map_eq_some_iff.mp (hXB hInv)
  unfold resumeContext
  rw [hx]
  dsimp only
  rw [hxb]
  cases hs : tcb.schedContextBinding.scId? with
  | none => exact close0 fun y hy => by rw [hHeld y hy] at hs; cases hs
  | some s =>
    dsimp only
    have hEq : ∀ y, SystemState.HeldBy st tid y → y = s := fun y hy => by
      have h := hHeld y hy; rw [hs] at h; exact (Option.some.inj h).symm
    cases hc : X.getSchedContext? s with
    | none =>
      exact close0 fun y hy => by
        have e := hEq y hy; subst e
        obtain ⟨sc, h1, _⟩ := hy
        rw [← hXS hInv, hc] at h1; cases h1
    | some a =>
      dsimp only
      refine SchedContextOps.settleReturnedContext_runQueueStage
        ((hF.mono hEq).trans (updateSchedContext_runQueueFrameStage X s
          (fun sc => sc.refillUnblockCheck X.machine.timer) (fun sc => ⟨sc.refillUnblockCheck_releaseNextCode _,
            sc.refillUnblockCheck_releaseCoreCode _, sc.refillUnblockCheck_releaseAt _,
              sc.refillUnblockCheck_releasePrevCode _⟩))) ?_
      intro S hS hI hSnd _ b hb
      rw [SystemState.updateSchedContext_getSchedContext?_self _ _ _ (hXI hI), hc] at hb
      cases hb
      exact refillUnblockCheck_preserves_schedContextWellFormed _ _
        (hSnd.1 s a hS (by rw [← hXS hI]; exact hc))

/-- WS-ZA ZA6.33: the resume of a context is a frame stage off every context:
the refill-unblock check in place, then the settle's purge and placement. -/
theorem resumeContext_runQueueFrameStage (st : SystemState) (tid : SeLe4n.ThreadId)
    (home : Concurrency.CoreId) :
    SystemState.RunQueueFrameStage (fun _ => True) st (resumeContext st tid home) := by
  rcases resumeContext_cases st tid home with e | ⟨s, e⟩ <;> rw [e]
  · exact (RunQueueStage.refl _).toFrame _
  · refine ((updateSchedContext_runQueueFrameStage st s
      (fun sc => sc.refillUnblockCheck st.machine.timer) (fun sc => ⟨sc.refillUnblockCheck_releaseNextCode _,
        sc.refillUnblockCheck_releaseCoreCode _, sc.refillUnblockCheck_releaseAt _,
              sc.refillUnblockCheck_releasePrevCode _⟩)).mono
      fun _ _ => trivial).trans ?_
    rcases SchedContextOps.settleReturnedContext_cases
      (st.updateSchedContext s fun sc => sc.refillUnblockCheck st.machine.timer) home s with
      e' | e' <;> rw [e']
    · exact (SchedContextOps.purgeReplenishment_runQueueFrameStage _ s).mono fun _ _ => trivial
    · exact ((SchedContextOps.purgeReplenishment_runQueueFrameStage _ s).trans
        (SchedContextOps.releasePlace_runQueueFrameStage' _ home s)).mono fun _ _ => trivial

/-- The thread resume up to its scheduling point: the ready mark, the key hook,
the context's resume and the wake on the home core. -/
theorem resumeThreadOnCore_enqueued_runQueueEntryStage {st : SystemState}
    {vtid : SeLe4n.ValidThreadId} {tcb : TCB} (hH : holdersNameTheirContexts st)
    (hT : st.getTcb? vtid.val = some tcb) (hIn' : tcb.threadState = .Inactive) :
    SystemState.RunQueueEntryStage st (enqueueRunnableOnCore
      (resumeContext (markKeyChangeFrom st (resumeReadyMidState st vtid.val) vtid.val)
        vtid.val (determineTargetCore st vtid.val))
      (determineTargetCore st vtid.val) vtid.val) := by
  have hFA : SystemState.RunQueueFrameStage (SystemState.HeldBy st vtid.val) st
      (markKeyChangeFrom st (resumeReadyMidState st vtid.val) vtid.val) :=
    (resumeReadyMidState_runQueueFrameStage st vtid.val).trans
      ((markKeyChangeFrom_runQueueStage _ _ _).toFrame _)
  have hAI : st.objects.invExt →
      (markKeyChangeFrom st (resumeReadyMidState st vtid.val) vtid.val).objects.invExt :=
    fun hInv => by
      rw [markKeyChangeFrom_objects]
      exact resumeReadyMidState_objects_invExt st _ hInv
  have hSB := resumeContext_runQueueStage (determineTargetCore st vtid.val) hFA hH hT hAI
    (fun hInv => by
      rw [markKeyChangeFrom_getTcb?, resumeReadyMidState_binding st _ hInv, hT]; rfl)
    (fun hInv s => by
      rw [markKeyChangeFrom_getSchedContext?, resumeReadyMidState_getSchedContext? st _ hInv])
  refine SystemState.RunQueueEntryStage.of_inv
    (hSB.1.trans (enqueueRunnableOnCore_runQueueLinkStage _ _ _)) fun hInv _ d => ?_
  have hBT : ∀ x, (resumeContext (markKeyChangeFrom st (resumeReadyMidState st vtid.val)
      vtid.val) vtid.val (determineTargetCore st vtid.val)).getTcb? x =
      (resumeReadyMidState st vtid.val).getTcb? x := fun x => by
    rw [resumeContext_getTcb? _ _ _ (hAI hInv), markKeyChangeFrom_getTcb?]
  refine (hSB.trans (enqueueRunnableOnCore_runQueueStage _ _ _ (fun c hc => ?_) ?_
    (fun x hx => ?_))).entry
  rotate_left 2
  · obtain ⟨tm, htm, ha⟩ :=
      CoreDispatch.resumeReadyMidState_getTcb?_affinity st _ tcb hT hInv
    rw [hBT, htm] at hx; cases hx
    rw [ha]; exact homedOn_determineTargetCore st _ tcb hT
  · rw [resumeContext_currentOnCore, markKeyChangeFrom_currentOnCore] at hc
    have hc' : st.scheduler.currentOnCore c = some vtid.val := by
      unfold SchedulerState.currentOnCore at hc ⊢
      rw [CoreDispatch.resumeReadyMidState_scheduler_eq] at hc; exact hc
    obtain ⟨x, hx, ha⟩ := d.currentActive c _ hc'
    rw [hT] at hx; cases hx
    exact ha hIn'
  · obtain ⟨tm, htm, hr⟩ :=
      CoreDispatch.resumeReadyMidState_getTcb?_restart st _ tcb hT hInv
    refine ⟨tm, ?_, by unfold TCB.Active; rw [hr]; decide⟩
    rw [hBT]; exact htm

/-- The thread resume: the ready mark and the key hook — a frame stage off the
contexts the thread holds — closed by its context's resume (seL4-MCS's
`refill_unblock_check` and `schedContext_resume`), then, when the thread is
schedulable, the wake on the home core and the local scheduling point.  The
resumed thread was suspended, so between scheduling points no core runs it; the
ready mark makes it active. -/
theorem resumeThreadOnCore_runQueueEntryStage {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {executingCore : Concurrency.CoreId}
    {sgi? : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hH : holdersNameTheirContexts st)
    (h : resumeThreadOnCore st vtid executingCore = .ok (st', sgi?)) :
    SystemState.RunQueueEntryStage st st' := by
  unfold resumeThreadOnCore at h
  dsimp only at h
  split at h
  · rename_i tcb hT
    split at h
    · cases h
    · rename_i hIn
      have hIn' : tcb.threadState = .Inactive := by simpa using hIn
      have hFA : SystemState.RunQueueFrameStage (SystemState.HeldBy st vtid.val) st
          (markKeyChangeFrom st (resumeReadyMidState st vtid.val) vtid.val) :=
        (resumeReadyMidState_runQueueFrameStage st vtid.val).trans
          ((markKeyChangeFrom_runQueueStage _ _ _).toFrame _)
      have hAI : st.objects.invExt →
          (markKeyChangeFrom st (resumeReadyMidState st vtid.val) vtid.val).objects.invExt :=
        fun hInv => by
          rw [markKeyChangeFrom_objects]
          exact resumeReadyMidState_objects_invExt st _ hInv
      have hSB := resumeContext_runQueueStage (determineTargetCore st vtid.val) hFA hH hT hAI
        (fun hInv => by
          rw [markKeyChangeFrom_getTcb?, resumeReadyMidState_binding st _ hInv, hT]; rfl)
        (fun hInv s => by
          rw [markKeyChangeFrom_getSchedContext?, resumeReadyMidState_getSchedContext? st _ hInv])
      have hS := resumeThreadOnCore_enqueued_runQueueEntryStage (vtid := vtid) hH hT hIn'
      split at h
      · split at h
        · split at h
          · rename_i hR
            rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
            exact hS.trans (handleRescheduleSgiOnCore_runQueueEntryStage hR)
          · cases h
        · rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hS
      · rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hSB.entry
  · cases h

/-- WS-WQ: a notification rewritten over a notification, keeping its scheduling
context, keeps the run-queue agreement. -/
theorem rewriteNotificationOver_runQueueStage {st : SystemState} {k : SeLe4n.ObjId}
    {n n' : Notification} (hOld : st.objects[k]? = some (.notification n))
    (hA : st.rewriteAdmissible k (.notification n'))
    (hC : n'.schedContextCode = n.schedContextCode) :
    RunQueueStage st (st.rewriteObject k (.notification n') hA) :=
  RunQueueStage.insert rfl rfl rfl (fun c => by rw [hOld]; rfl)
    (by rw [hOld]; exact SystemState.objStateMono_nonTcb rfl rfl)
    (hR := fun c => by rw [hOld]; rfl) (hV := by rw [hOld]; rfl) (hY := by rw [hOld]; rfl)
    (hN := by rw [hOld]; simp only [objNotificationLinkCodes, hC])

/-- WS-WQ WQ3.3: **the ring a waiter's removal leaves**: the other members, as
the unlinking left them at every key they occupy, form a ring from the first
waiter the removal names. -/
theorem waitRing_removed {st : SystemState} {oid : SeLe4n.ObjId} {h : UInt64}
    {q : List WaitRing.Word} (hq : waitRing st oid h q) {t : SeLe4n.ThreadId}
    (ht : t.word ∈ q) {s : SystemState}
    (hM : ∀ x ∈ q, x ≠ t.word → s.objects[WaitRing.keyOf x]? =
      (WaitRing.removeLinks st.objects h t.word)[WaitRing.keyOf x]?) :
    ∃ l : List WaitRing.Word, (∀ x ∈ l, x ∈ q ∧ x ≠ t.word) ∧
      WaitRing.Inv (WaitRing.view s.objects (WaitRing.removeHead st.objects h t.word)) l ∧
      ∀ x ∈ l, WaitRing.Live s.objects x := by
  have hlive : ∀ x ∈ q, WaitRing.Live st.objects x := fun x hx => hq.live hx
  obtain ⟨l1, l2, hqe, hI1⟩ := WaitRing.remove_inv hq.1 hlive ht
  have hnd := hq.1.nodup
  rw [hqe] at hnd
  have hsub : ∀ x ∈ l1 ++ l2, x ∈ q ∧ x ≠ t.word := by
    intro x hx
    have hxq : x ∈ q := by
      rw [hqe]; simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    refine ⟨hxq, fun e => ?_⟩
    subst e
    rcases List.mem_append.mp hx with h | h
    · exact (List.nodup_append.mp hnd).2.2 _ h _ (by simp) rfl
    · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 h
  have hl1 : ∀ x ∈ l1 ++ l2, WaitRing.Live (WaitRing.removeLinks st.objects h t.word) x :=
    fun x hx => WaitRing.live_removeLinks.mpr (hlive x (hsub x hx).1)
  have hI : WaitRing.Inv (WaitRing.view s.objects (WaitRing.removeHead st.objects h t.word))
      (l1 ++ l2) :=
    hI1.view_ringFields hl1 fun x hx ty hy =>
      ⟨ty, by rw [hM x (hsub x hx).1 (hsub x hx).2]; exact hy, WaitRing.SameRingFields.refl ty⟩
  have hls : ∀ x ∈ l1 ++ l2, WaitRing.Live s.objects x := fun x hx => by
    obtain ⟨hx0, y, hy⟩ := hl1 x hx
    exact ⟨hx0, y, by rw [hM x (hsub x hx).1 (hsub x hx).2]; exact hy⟩
  exact ⟨l1 ++ l2, hsub, hI, hls⟩

/-- WS-WQ WQ3.3: **a waiter's re-join after its removal writes no queued
thread**.  `t` left the ring `q` that `st` holds over `h`, and `s` holds, at
every other member's key, what the removal left there; the join walks the ring
that remains, so it writes `t` and members of `q` alone, and a member of `q`
waits on it, so is on no run queue. -/
theorem linkNtfnWaiter_get_queued_of_removed {st : SystemState}
    (hRings : waitRingsConsistent st) {oid : SeLe4n.ObjId} {h : UInt64}
    {q : List WaitRing.Word} (hq : waitRing st oid h q) {t : SeLe4n.ThreadId}
    (ht : t.word ∈ q) {hd : UInt64} (hHd : hd = WaitRing.removeHead st.objects h t.word)
    {s : SystemState}
    (hM : ∀ x ∈ q, x ≠ t.word → s.objects[WaitRing.keyOf x]? =
      (WaitRing.removeLinks st.objects h t.word)[WaitRing.keyOf x]?)
    {k : SeLe4n.ObjId} {t0 : TCB} (h0 : s.objects[k]? = some (.tcb t0))
    (hQ : t0.runCoreCode < SeLe4n.Kernel.Concurrency.numCores) (hkt : k.word ≠ t.word) :
    (linkNtfnWaiter s t hd).objects[k]? = s.objects[k]? := by
  subst hHd
  obtain ⟨l, hsub, hI, hls⟩ := waitRing_removed hq ht hM
  have hL := WaitRing.LinkRewrite.removeLinks st.objects h t.word
  have hk : k = WaitRing.keyOf k.word := by cases k; rfl
  by_cases hk0 : k.word = 0
  · rw [hk, hk0]; exact WaitRing.insertLinks_get_zero _ _ _ _
  have hy : k.word ∉ l := fun hm => by
    obtain ⟨hmq, hmt⟩ := hsub _ hm
    have e := hM _ hmq hmt
    rw [← hk, h0] at e
    obtain ⟨t1, h1, r⟩ := hL.tcb_bwd e.symm
    obtain ⟨tcb, hT, hb⟩ := (hq.2 _).mp hmq
    rw [← hk, h1] at hT; cases hT
    have := hRings.unqueued (tid := SeLe4n.ThreadId.ofObjId k) h1 hb
    rw [← tcbNtfnLinkRewrite.runCoreCode r] at this
    omega
  rw [hk]
  exact WaitRing.insertLinks_get_of_not_mem hI hls
    (fun x hx => hq.fits x (hsub x hx).1) (hq.fits _ ht) hy hkt hk0

/-- WS-WQ WQ3.3: what a notification waiter's removal leaves: the
notification names the ring's first waiter once the waiter has left, and every
other key holds what the unlinking left there. -/
theorem removeFromNotificationWaitQueue_removed {st : SystemState} {tid : SeLe4n.ThreadId}
    (hInv : st.objects.invExt) {n : SeLe4n.ObjId} {notif : Notification}
    (hN : st.objects[n]? = some (.notification notif)) {t : TCB}
    (hT : st.objects[tid.toObjId]? = some (.tcb t)) (hW : t.ipcState = .blockedOnNotification n) :
    (∃ notif', (removeFromNotificationWaitQueue st tid).objects[n]? =
        some (.notification notif') ∧
      notif'.waitHeadCode = WaitRing.removeHead st.objects notif.waitHeadCode tid.word) ∧
    ∀ k, k ≠ n → (removeFromNotificationWaitQueue st tid).objects[k]? =
      (WaitRing.removeLinks st.objects notif.waitHeadCode tid.word)[k]? := by
  unfold removeFromNotificationWaitQueue
  rw [(SystemState.getTcb?_eq_some_iff st tid t).mpr hT]
  simp only [hW]
  rw [SystemState.getNotificationWitnessed?_eq_some
    ((SystemState.getNotification?_eq_some_iff st n notif).mpr hN)]
  dsimp only
  have hInv1 := (WaitRing.LinkRewrite.removeLinks st.objects notif.waitHeadCode tid.word).1 hInv
  exact ⟨⟨_, SystemState.rewriteObject_objects_self _ _ _ _ hInv1, rfl⟩,
    fun k hk => SystemState.rewriteObject_objects_ne _ _ _ _ _ (Ne.symm hk) hInv1⟩

/-- WS-WQ WQ3.3: what an endpoint waiter's removal leaves, as for a
notification. -/
theorem removeFromBlockingEndpoint_removed {st : SystemState} {tid : SeLe4n.ThreadId}
    (hInv : st.objects.invExt) {e : SeLe4n.ObjId} {ep : Endpoint}
    (hE : st.objects[e]? = some (.endpoint ep)) :
    (∃ ep', (removeFromBlockingEndpoint st tid e).objects[e]? = some (.endpoint ep') ∧
      ep'.waitHeadCode = WaitRing.removeHead st.objects ep.waitHeadCode tid.word) ∧
    ∀ k, k ≠ e → (removeFromBlockingEndpoint st tid e).objects[k]? =
      (WaitRing.removeLinks st.objects ep.waitHeadCode tid.word)[k]? := by
  unfold removeFromBlockingEndpoint
  rw [SystemState.getEndpointWitnessed?_eq_some
    ((SystemState.getEndpoint?_eq_some_iff st e ep).mpr hE)]
  dsimp only
  have hInv1 := (WaitRing.LinkRewrite.removeLinks st.objects ep.waitHeadCode tid.word).1 hInv
  exact ⟨⟨_, SystemState.rewriteObject_objects_self _ _ _ _ hInv1, rfl⟩,
    fun k hk => SystemState.rewriteObject_objects_ne _ _ _ _ _ (Ne.symm hk) hInv1⟩

/-- WS-WQ: the notification unlink keeps the run-queue agreement: ring links,
then the notification's first waiter.  WQ3.3: the unlinked thread's ring is
the ring the rings invariant names, whose members are on no run queue. -/
theorem removeFromNotificationWaitQueue_runQueueStage (st : SystemState) (tid : SeLe4n.ThreadId)
    (hRings : waitRingsConsistent st) :
    RunQueueStage st (removeFromNotificationWaitQueue st tid) := by
  unfold removeFromNotificationWaitQueue
  split
  · next tcb hG =>
    split
    · next oid hS =>
      split
      · next notif hN _ =>
        have hN' := (SystemState.getNotification?_eq_some_iff st _ notif).mp hN
        have hT := (SystemState.getTcb?_eq_some_iff st tid tcb).mp hG
        have hL := WaitRing.LinkRewrite.removeLinks st.objects notif.waitHeadCode tid.word
        obtain ⟨q, hq⟩ := hRings.holderRing hN' trivial
        exact (runQueueStage_of_ntfnLinksRewritten (fun hInv =>
            (ntfnLinksRewritten.refl hInv).ofLinkRewrite hL)
            fun _ _ _ _ h0 hQ => hRings.removeLinks_get_queued hq
              (hq.mem_of_waits hT (by rw [hS]; rfl)) h0 hQ).trans
          (rewriteNotificationOver_runQueueStage (n := notif)
            (by rw [hL.non_tcb fun x e => by rw [hN'] at e; cases e]; exact hN') _ rfl)
      · exact RunQueueStage.of_eq rfl
    · exact RunQueueStage.of_eq rfl
  · exact RunQueueStage.of_eq rfl

/-- WS-WQ: an endpoint rewritten over an endpoint keeps the run-queue
agreement: no run-queue fact reads an endpoint. -/
theorem rewriteEndpointOver_runQueueStage {st : SystemState} {k : SeLe4n.ObjId}
    {e e' : Endpoint} (hOld : st.objects[k]? = some (.endpoint e))
    (hA : st.rewriteAdmissible k (.endpoint e')) :
    RunQueueStage st (st.rewriteObject k (.endpoint e') hA) :=
  RunQueueStage.insert rfl rfl rfl (fun c => by rw [hOld]; rfl)
    (by rw [hOld]; exact SystemState.objStateMono_nonTcb rfl rfl)
    (hR := fun c => by rw [hOld]; rfl) (hV := by rw [hOld]; rfl) (hY := by rw [hOld]; rfl)
    (hN := by rw [hOld]; rfl)

/-- WS-WQ: the endpoint unlink keeps the run-queue agreement: ring links, then
the endpoint's word.  WQ3.3: of a thread waiting on the endpoint, whose ring's
members are on no run queue. -/
theorem removeFromBlockingEndpoint_runQueueStage (st : SystemState) (tid : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) (hRings : waitRingsConsistent st) {t : TCB}
    (hT : st.objects[tid.toObjId]? = some (.tcb t)) (hB : t.ipcState.ringWait? = some e) :
    RunQueueStage st (removeFromBlockingEndpoint st tid e) := by
  unfold removeFromBlockingEndpoint
  split
  · next ep hE _ =>
    have hE' := (SystemState.getEndpoint?_eq_some_iff st e ep).mp hE
    have hL := WaitRing.LinkRewrite.removeLinks st.objects ep.waitHeadCode tid.word
    obtain ⟨q, hq⟩ := hRings.holderRing hE' trivial
    exact (runQueueStage_of_ntfnLinksRewritten (fun hInv =>
        (ntfnLinksRewritten.refl hInv).ofLinkRewrite hL)
        fun _ _ _ _ h0 hQ => hRings.removeLinks_get_queued hq (hq.mem_of_waits hT hB) h0 hQ).trans
      (rewriteEndpointOver_runQueueStage (e := ep)
        (by rw [hL.non_tcb fun x h => by rw [hE'] at h; cases h]; exact hE') _)
  · exact RunQueueStage.of_eq rfl

/-- WS-WQ WQ3.3: what the re-join reads of the state its waiter's removal and
priority write left: the holder names the ring's first waiter once the waiter
had left, every other member holds what the unlinking left, and the waiter is
on no run queue. -/
structure RejoinPremises (st0 : SystemState) (oid : SeLe4n.ObjId) (h : UInt64)
    (q : List WaitRing.Word) (tid : SeLe4n.ThreadId) (st : SystemState) (n : SeLe4n.ObjId) :
    Prop where
  rings : waitRingsConsistent st0
  ring : waitRing st0 oid h q
  member : tid.word ∈ q
  head : ∀ o, st.objects[n]? = some o → o.ringHeadCode = WaitRing.removeHead st0.objects h tid.word
  holder : ∀ o, st.objects[n]? = some o → ∀ x, o ≠ .tcb x
  others : ∀ x ∈ q, x ≠ tid.word → st.objects[WaitRing.keyOf x]? =
    (WaitRing.removeLinks st0.objects h tid.word)[WaitRing.keyOf x]?
  unqueued : ∀ t0, st.objects[tid.toObjId]? = some (.tcb t0) →
    SeLe4n.Kernel.Concurrency.numCores ≤ t0.runCoreCode

/-- WS-WQ WQ3.3: the re-join, read off its premises, writes no queued thread. -/
theorem RejoinPremises.linkQueuedKept {st0 st : SystemState} {oid n : SeLe4n.ObjId}
    {h : UInt64} {q : List WaitRing.Word} {tid : SeLe4n.ThreadId}
    (P : RejoinPremises st0 oid h q tid st n) (hInv : st.objects.invExt) {o : KernelObject}
    (hN : st.objects[n]? = some o) (o' : KernelObject) (hA : st.rewriteAdmissible n o')
    (hO' : ∀ x, o' ≠ .tcb x) :
    (st.rewriteObject n o' hA).objects.invExt → (st.rewriteObject n o' hA).runQueueRefined →
    ∀ (k : SeLe4n.ObjId) (t0 : TCB), (st.rewriteObject n o' hA).objects[k]? = some (.tcb t0) →
      t0.runCoreCode < SeLe4n.Kernel.Concurrency.numCores →
      (linkNtfnWaiter (st.rewriteObject n o' hA) tid o.ringHeadCode).objects[k]? =
        (st.rewriteObject n o' hA).objects[k]? := by
  intro _ _ k t0 h0 hQ
  have hkn : n ≠ k := fun e => by
    subst e; rw [SystemState.rewriteObject_objects_self _ _ _ _ hInv] at h0; cases h0
    exact hO' t0 rfl
  rw [SystemState.rewriteObject_objects_ne _ _ _ _ _ hkn hInv] at h0
  have hkt : k.word ≠ tid.word := fun e => by
    have hk : k = tid.toObjId := by cases k; cases tid; cases e; rfl
    subst hk; exact absurd hQ (Nat.not_lt.mpr (P.unqueued t0 h0))
  refine linkNtfnWaiter_get_queued_of_removed P.rings P.ring P.member (P.head o hN)
    (fun x hx hxt => ?_) (by rw [SystemState.rewriteObject_objects_ne _ _ _ _ _ hkn hInv]; exact h0)
    hQ hkt
  have hxn : n ≠ WaitRing.keyOf x := fun e => by
    obtain ⟨_, y, hy⟩ := WaitRing.live_removeLinks (h := h) (t := tid.word) |>.mpr (P.ring.live hx)
    rw [← P.others x hx hxt, ← e, hN] at hy; cases hy; exact P.holder _ hN y rfl
  rw [SystemState.rewriteObject_objects_ne _ _ _ _ _ hxn hInv]
  exact P.others x hx hxt

/-- WS-WQ WQ3.3: **the re-join reads only pairs the ring holds**: the first
waiter and the insertion point are members of the ring the removal left, each
a waiter its unlinking kept waiting and off every run queue. -/
theorem RejoinPremises.joinHeld {st0 st : SystemState} {oid n : SeLe4n.ObjId}
    {h : UInt64} {q : List WaitRing.Word} {tid : SeLe4n.ThreadId}
    (P : RejoinPremises st0 oid h q tid st n) {o : KernelObject}
    (hN : st.objects[n]? = some o) : WaitRing.JoinHeld st.objects o.ringHeadCode tid.word := by
  obtain ⟨l, hsub, hI, -⟩ := waitRing_removed P.ring P.member P.others
  rw [P.head o hN]
  have hH : ∀ x ∈ l, WaitRing.HeldAt st.objects x := fun x hx tcb hT => by
    obtain ⟨hxq, hxt⟩ := hsub x hx
    rw [P.others x hxq hxt] at hT
    obtain ⟨t1, h1, r⟩ := (WaitRing.LinkRewrite.removeLinks st0.objects h tid.word).tcb_bwd hT
    have hh := P.ring.heldAt P.rings hxq t1 h1
    exact ⟨by rw [tcbNtfnLinkRewrite.ipcState r]; exact hh.1,
      by rw [tcbNtfnLinkRewrite.runCoreCode r]; exact hh.2⟩
  intro h0
  have hm : WaitRing.removeHead st0.objects h tid.word ∈ l := by
    have hh := hI.head
    cases l with
    | nil => exact absurd (by simpa [WaitRing.view] using hh) h0
    | cons a r => simp only [List.headD_cons, WaitRing.view] at hh; rw [hh]; exact List.mem_cons_self
  exact ⟨hH _ hm, fun hb => (WaitRing.insertPoint_eq_zero_or_mem hI h0 _).elim
    (fun e => absurd e hb) (hH _)⟩

/-- WS-WQ: the endpoint re-queue keeps the run-queue agreement.  WQ3.3: after
the waiter's removal, the join writes no queued thread. -/
theorem requeueEpWaiter_runQueueStage {st0 : SystemState} {oid : SeLe4n.ObjId} {h : UInt64}
    {q : List WaitRing.Word} (st : SystemState) (tid : SeLe4n.ThreadId) (e : SeLe4n.ObjId)
    (P : RejoinPremises st0 oid h q tid st e) :
    RunQueueStage st (SchedContext.PriorityManagement.requeueEpWaiter st tid e) := by
  refine RunQueueStage.of_invExt fun hInv => ?_
  unfold SchedContext.PriorityManagement.requeueEpWaiter
  split
  · next ep hE _ =>
    have hE' := (SystemState.getEndpoint?_eq_some_iff st e ep).mp hE
    exact (rewriteEndpointOver_runQueueStage (e := ep) hE' _).trans
      (linkNtfnWaiter_runQueueStage rfl
        (P.linkQueuedKept hInv hE' _ _ fun _ h => by cases h))
  · exact RunQueueStage.of_eq rfl

/-- WS-WQ: the re-queue keeps the run-queue agreement.  WQ3.3: after the
waiter's removal, the join writes no queued thread. -/
theorem requeueNtfnWaiter_runQueueStage {st0 : SystemState} {oid : SeLe4n.ObjId} {h : UInt64}
    {q : List WaitRing.Word} (st : SystemState) (tid : SeLe4n.ThreadId) (n : SeLe4n.ObjId)
    (P : RejoinPremises st0 oid h q tid st n) :
    RunQueueStage st (SchedContext.PriorityManagement.requeueNtfnWaiter st tid n) := by
  refine RunQueueStage.of_invExt fun hInv => ?_
  unfold SchedContext.PriorityManagement.requeueNtfnWaiter
  split
  · next notif hN _ =>
    have hN' := (SystemState.getNotification?_eq_some_iff st n notif).mp hN
    split
    · exact RunQueueStage.of_eq rfl
    · dsimp only
      exact (rewriteNotificationOver_runQueueStage (n := notif)
        (n' := SchedContext.PriorityManagement.notificationRejoined notif
          (WaitRing.headAfterInsert st.objects notif.waitHeadCode tid.word))
        hN' (SystemState.rewriteAdmissible_notification hN _) rfl).trans
        (linkNtfnWaiter_runQueueStage rfl
          (P.linkQueuedKept hInv hN' _ _ fun _ h => by cases h))
  · exact RunQueueStage.of_eq rfl

/-- WS-WQ WQ3.3: the re-join's premises after a waiter's removal and its
priority write: what the removal left (`hHead`, `hRest`) is what the re-join
reads, the priority write touches the waiter alone, and the waiter, a ring
waiter before, is on no run queue. -/
theorem rejoinPremises_of_removal {st s1 : SystemState} (hRings : waitRingsConsistent st)
    {tid : SeLe4n.ThreadId} {t : TCB} (hT : st.objects[tid.toObjId]? = some (.tcb t))
    {n : SeLe4n.ObjId} (hW : t.ipcState.ringWait? = some n) {o : KernelObject}
    (hO : st.objects[n]? = some o) (hH : o.isRingHolder) {q : List WaitRing.Word}
    (hq : waitRing st n o.ringHeadCode q) (hInv1 : s1.objects.invExt)
    (hHead : ∃ o1, s1.objects[n]? = some o1 ∧ (∀ x, o1 ≠ .tcb x) ∧
      o1.ringHeadCode = WaitRing.removeHead st.objects o.ringHeadCode tid.word)
    (hRest : ∀ k, k ≠ n → s1.objects[k]? =
      (WaitRing.removeLinks st.objects o.ringHeadCode tid.word)[k]?)
    (tcb : TCB) (p : SeLe4n.Priority) :
    RejoinPremises st n o.ringHeadCode q tid
      (SchedContext.PriorityManagement.updatePrioritySource s1 tid tcb p) n := by
  obtain ⟨o1, hO1, hNT, hH1⟩ := hHead
  have hNT0 : ∀ x, o ≠ .tcb x := fun x e => by subst e; exact absurd hH (by simp [KernelObject.isRingHolder])
  have hTn : tid.toObjId ≠ n := fun e => by rw [e, hO] at hT; cases hT; exact hNT0 t rfl
  have hS2 : ∀ k, k ≠ tid.toObjId →
      (SchedContext.PriorityManagement.updatePrioritySource s1 tid tcb p).objects[k]? =
        s1.objects[k]? := fun k hk =>
    SystemState.updateTcb_objects_ne _ _ _ _ (Ne.symm hk) hInv1
  have ht := hq.mem_of_waits hT hW
  refine ⟨hRings, hq, ht, fun o' h' => ?_, fun o' h' => ?_, fun x hx hxt => ?_, fun t0 h0 => ?_⟩
  · rw [hS2 n (Ne.symm hTn), hO1] at h'; cases h'; exact hH1
  · rw [hS2 n (Ne.symm hTn), hO1] at h'; cases h'; exact hNT
  · have hxk : WaitRing.keyOf x ≠ tid.toObjId := fun e => hxt (WaitRing.keyOf_eq_toObjId e)
    have hxn : WaitRing.keyOf x ≠ n := fun e => by
      obtain ⟨_, y, hy⟩ := hq.live hx
      rw [e, hO] at hy; cases hy; exact hNT0 y rfl
    rw [hS2 _ hxk, hRest _ hxn]
  · obtain ⟨t1, h1, r⟩ := (WaitRing.LinkRewrite.removeLinks st.objects o.ringHeadCode tid.word).tcb_fwd hT
    have h1' : s1.getTcb? tid = some t1 :=
      (SystemState.getTcb?_eq_some_iff _ _ _).mpr (by rw [hRest _ hTn]; exact h1)
    have h0' := (SystemState.getTcb?_eq_some_iff _ _ _).mpr h0
    unfold SchedContext.PriorityManagement.updatePrioritySource at h0'
    rw [SystemState.updateTcb_getTcb?_self s1 tid _ hInv1, h1'] at h0'
    simp only [Option.map_some, Option.some.injEq] at h0'
    subst h0'
    show SeLe4n.Kernel.Concurrency.numCores ≤ t1.runCoreCode
    rw [tcbNtfnLinkRewrite.runCoreCode r]
    exact hRings.unqueued hT hW

/-- WS-WQ WQ3.3: an endpoint waiter's re-sort, after its removal and priority
write, re-joins on the premises its ring gives. -/
theorem reprioritiseEp_rejoinPremises {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    {e : SeLe4n.ObjId} (hRings : waitRingsConsistent st) (hInv : st.objects.invExt)
    (hT : st.objects[tid.toObjId]? = some (.tcb t)) (hB : t.ipcState.ringWait? = some e)
    (hNN : ∀ n, t.ipcState ≠ .blockedOnNotification n) (tcb : TCB) (p : SeLe4n.Priority) :
    ∃ (h : UInt64) (q : List WaitRing.Word), RejoinPremises st e h q tid
      (SchedContext.PriorityManagement.updatePrioritySource (removeFromBlockingEndpoint st tid e)
        tid tcb p) e := by
  obtain ⟨obj, hO, hF⟩ := hRings.holder hT hB
  have hE : ∃ ep, obj = .endpoint ep := by
    cases hS : t.ipcState <;> rw [hS] at hB hF hNN <;> cases hB <;>
      cases obj <;> simp_all [ThreadIpcState.ringHolderFits]
  obtain ⟨ep, rfl⟩ := hE
  obtain ⟨q, hq⟩ := hRings.epRing hO
  obtain ⟨⟨ep', hE1, hH1⟩, hRest⟩ := removeFromBlockingEndpoint_removed (tid := tid) hInv hO
  exact ⟨_, q, rejoinPremises_of_removal (o := .endpoint ep) hRings hT hB hO trivial hq
    (removeFromBlockingEndpoint_preserves_objects_invExt st tid e hInv)
    ⟨_, hE1, fun _ h => (by cases h), hH1⟩ hRest tcb p⟩

/-- WS-WQ WQ3.3: a notification waiter's re-sort re-joins on the premises its
ring gives. -/
theorem reprioritiseNtfn_rejoinPremises {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    {n : SeLe4n.ObjId} (hRings : waitRingsConsistent st) (hInv : st.objects.invExt)
    (hT : st.objects[tid.toObjId]? = some (.tcb t)) (hS : t.ipcState = .blockedOnNotification n)
    (tcb : TCB) (p : SeLe4n.Priority) :
    ∃ (h : UInt64) (q : List WaitRing.Word), RejoinPremises st n h q tid
      (SchedContext.PriorityManagement.updatePrioritySource (removeFromNotificationWaitQueue st tid)
        tid tcb p) n := by
  have hB : t.ipcState.ringWait? = some n := by rw [hS]; rfl
  obtain ⟨obj, hO, hF⟩ := hRings.holder hT hB
  rw [hS] at hF
  cases obj <;> simp only [ThreadIpcState.ringHolderFits] at hF
  rename_i notif
  obtain ⟨q, hq⟩ := hRings.ntfnRing hO
  obtain ⟨⟨notif', hN1, hH1⟩, hRest⟩ := removeFromNotificationWaitQueue_removed hInv hO hT hS
  exact ⟨_, q, rejoinPremises_of_removal (o := .notification notif) hRings hT hB hO trivial hq
    (removeFromNotificationWaitQueue_preserves_objects_invExt st tid hInv)
    ⟨_, hN1, fun _ h => (by cases h), hH1⟩ hRest tcb p⟩

/-- WS-WQ: the priority write, a waiter's re-sort included, keeps the run-queue
agreement.  WQ3.3: the re-sorted waiter's ring is the one the rings invariant
names, so its removal and re-join write no queued thread. -/
theorem reprioritiseThread_runQueueStage (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (p : SeLe4n.Priority) (hRings : waitRingsConsistent st) :
    RunQueueStage st (SchedContext.PriorityManagement.reprioritiseThread st tid tcb p) := by
  refine RunQueueStage.of_invExt fun hInv => ?_
  have hEp : ∀ {t : TCB} (e : SeLe4n.ObjId), st.objects[tid.toObjId]? = some (.tcb t) →
      t.ipcState.ringWait? = some e → (∀ n, t.ipcState ≠ .blockedOnNotification n) →
      RunQueueStage st (SchedContext.PriorityManagement.requeueEpWaiter
        (SchedContext.PriorityManagement.updatePrioritySource (removeFromBlockingEndpoint st tid e)
          tid tcb p) tid e) := by
    intro t e hT hB hNN
    obtain ⟨_, _, P⟩ := reprioritiseEp_rejoinPremises hRings hInv hT hB hNN tcb p
    exact ((removeFromBlockingEndpoint_runQueueStage st tid e hRings hT hB).trans
      (SchedContext.PriorityManagement.updatePrioritySource_runQueueStage _ tid tcb p)).trans
      (requeueEpWaiter_runQueueStage _ tid e P)
  unfold SchedContext.PriorityManagement.reprioritiseThread
  split
  · next t hG =>
    have hT := (SystemState.getTcb?_eq_some_iff st tid t).mp hG
    split
    · next n hS =>
      obtain ⟨_, _, P⟩ := reprioritiseNtfn_rejoinPremises hRings hInv hT hS tcb p
      exact ((removeFromNotificationWaitQueue_runQueueStage st tid hRings).trans
        (SchedContext.PriorityManagement.updatePrioritySource_runQueueStage _ tid tcb p)).trans
        (requeueNtfnWaiter_runQueueStage _ tid n P)
    · next e hS => exact hEp e hT (by rw [hS]; rfl) (fun _ h => by rw [hS] at h; cases h)
    · next e hS => exact hEp e hT (by rw [hS]; rfl) (fun _ h => by rw [hS] at h; cases h)
    · next e hS => exact hEp e hT (by rw [hS]; rfl) (fun _ h => by rw [hS] at h; cases h)
    · exact SchedContext.PriorityManagement.updatePrioritySource_runQueueStage st tid tcb p
  · exact SchedContext.PriorityManagement.updatePrioritySource_runQueueStage st tid tcb p

/-- The priority ops' preemption seam: the reschedule on the executing core or nothing. -/
theorem priorityRescheduleOnCore_runQueueEntryStage {st st' : SystemState}
    {running? : Option Concurrency.CoreId} {ec : Concurrency.CoreId} {sp : Bool}
    {sgi? : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (h : SchedContext.PriorityManagement.priorityRescheduleOnCore st running? ec sp =
      .ok (st', sgi?)) : SystemState.RunQueueEntryStage st st' := by
  rcases SchedContext.PriorityManagement.priorityRescheduleOnCore_state_cases _ _ _ _ _ _ h
    with hEq | hH
  · exact (RunQueueStage.of_eq hEq).entry
  · exact handleRescheduleSgiOnCore_runQueueEntryStage hH

/-- WS-WQ WQ3.3: a thread rewritten keeping its IPC state, what its ring reads
of it and its run core keeps the rings (the ceiling write of
`setMCPriorityOnCore`). -/
theorem waitRingsConsistent_rewriteObject_tcb_keeping {st : SystemState} {tid : SeLe4n.ThreadId}
    {t t' : TCB} (hInv : st.objects.invExt) (hT : st.objects[tid.toObjId]? = some (.tcb t))
    (hA : st.rewriteAdmissible tid.toObjId (.tcb t')) (hC : waitRingsConsistent st)
    (hI : t'.ipcState = t.ipcState) (hS : WaitRing.SameRingFields t' t)
    (hc : t'.runCoreCode = t.runCoreCode) :
    waitRingsConsistent (st.rewriteObject tid.toObjId (.tcb t') hA) := by
  have hSelf := SystemState.rewriteObject_objects_self _ _ _ hA hInv
  have hO : ∀ k, tid.toObjId ≠ k → (st.rewriteObject tid.toObjId (.tcb t') hA).objects[k]? =
      st.objects[k]? := fun k hk => SystemState.rewriteObject_objects_ne _ _ _ _ _ hk hInv
  refine waitRingsConsistent_of_tcbLinkFrame hC ?_ ?_ ?_ ?_
  · intro k obj hk hH
    by_cases e : tid.toObjId = k
    · subst e; rw [hSelf] at hk; cases hk; exact absurd hH id
    · rwa [hO k e] at hk
  · intro k obj hk hH
    by_cases e : tid.toObjId = k
    · subst e; rw [hT] at hk; cases hk; exact absurd hH id
    · rwa [hO k e]
  · intro k ty hk
    by_cases e : tid.toObjId = k
    · subst e; rw [hT] at hk; cases hk; exact ⟨t', hSelf, hI, hS⟩
    · exact ⟨ty, by rw [hO k e]; exact hk, rfl, WaitRing.SameRingFields.refl ty⟩
  · intro k tx hk
    by_cases e : tid.toObjId = k
    · subst e; rw [hSelf] at hk; cases hk; exact ⟨t, hT, hI, hS.2.1, hS.1, hc⟩
    · exact ⟨tx, by rw [← hO k e]; exact hk, rfl, rfl, rfl, rfl⟩

/-- The priority ops' shared effect: the source write, the re-bucket, the key
hook, the chain re-walk and the preemption seam. -/
theorem applyPriorityChangeOnCore_runQueueEntryStage {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB} {p : SeLe4n.Priority} {ec : Concurrency.CoreId} {b : Bool}
    {sgi? : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hRings : waitRingsConsistent st)
    (h : SchedContext.PriorityManagement.applyPriorityChangeOnCore st tid tcb p ec b =
      .ok (st', sgi?)) : SystemState.RunQueueEntryStage st st' := by
  unfold SchedContext.PriorityManagement.applyPriorityChangeOnCore at h
  exact ((((reprioritiseThread_runQueueStage st tid tcb p hRings).trans
    (SchedContext.PriorityManagement.migrateRunQueueBucketOnCore_runQueueStage _ tid p
      (determineTargetCore st tid))).trans
    ((markKeyChangeFor_runQueueStage _ tid tcb.schedKey))).entry).trans
    (priorityRescheduleOnCore_runQueueEntryStage h)

theorem setPriorityOnCore_runQueueEntryStage {st st' : SystemState}
    {vCallerTid vTargetTid : SeLe4n.ValidThreadId} {p : SeLe4n.Priority} {ec : Concurrency.CoreId}
    {sgi? : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hRings : waitRingsConsistent st)
    (h : SchedContext.PriorityManagement.setPriorityOnCore st vCallerTid vTargetTid p ec =
      .ok (st', sgi?)) : SystemState.RunQueueEntryStage st st' := by
  unfold SchedContext.PriorityManagement.setPriorityOnCore at h
  split at h
  · split at h
    · cases h
    · split at h
      · exact applyPriorityChangeOnCore_runQueueEntryStage hRings h
      · cases h
  · cases h

theorem setMCPriorityOnCore_runQueueEntryStage {st st' : SystemState}
    {vCallerTid vTargetTid : SeLe4n.ValidThreadId} {p : SeLe4n.Priority} {ec : Concurrency.CoreId}
    {sgi? : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hRings : waitRingsConsistent st)
    (h : SchedContext.PriorityManagement.setMCPriorityOnCore st vCallerTid vTargetTid p ec =
      .ok (st', sgi?)) : SystemState.RunQueueEntryStage st st' := by
  refine SystemState.RunQueueEntryStage.of_invExt fun hInv => ?_
  unfold SchedContext.PriorityManagement.setMCPriorityOnCore at h
  split at h
  · split at h
    · cases h
    · split at h
      · rename_i targetTcb hTarget _
        dsimp only at h
        have hS := RunQueueStage.rewriteObject_tcb (t' := { targetTcb with maxControlledPriority := p })
          hTarget (fun _ => by rfl) (SystemState.rewriteAdmissible_tcb hTarget _)
        split at h
        · exact hS.entry.trans (applyPriorityChangeOnCore_runQueueEntryStage
            (waitRingsConsistent_rewriteObject_tcb_keeping hInv
              ((SystemState.getTcb?_eq_some_iff _ _ _).mp hTarget) _ hRings rfl
              (WaitRing.SameRingFields.refl _) rfl) h)
        · rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hS.entry
      · cases h
  · cases h

/-- A thread core `c`'s queue holds has links that admit `c`: they name it. -/
theorem _root_.SeLe4n.Model.SystemState.runLinksAdmit_of_contains {st : SystemState}
    {c : Concurrency.CoreId} {t : SeLe4n.ThreadId} (hR : st.runQueueRefined)
    (h : (st.scheduler.runQueueOnCore c).contains t = true) : st.runLinksAdmit c t = true := by
  rw [← (hR c).contains] at h
  unfold SystemState.runLinkOn at h
  unfold SystemState.runLinksAdmit
  cases hT : st.getTcb? t with
  | none => rw [hT] at h; cases h
  | some tcb =>
    rw [hT] at h
    dsimp only at h
    unfold TCB.runLinkOn at h
    by_cases hc : tcb.runCoreCode = c.val
    · simp [hc]
    · rw [ite_eq_right hc] at h; cases h

/-- The link half of a TCB rewritten through the witnessed lookup keeping its
run-queue fields, whatever it writes to its state fields and affinity. -/
theorem _root_.SeLe4n.Model.SystemState.RunQueueLinkStage.rewriteObject_tcb {st : SystemState}
    {tid : SeLe4n.ThreadId} {t t' : TCB} (h : st.getTcb? tid = some t)
    (hL : ∀ c, t'.runLinkOn c = t.runLinkOn c) (hA : st.rewriteAdmissible tid.toObjId (.tcb t'))
    (hY : t'.yieldToCode = t.yieldToCode := by first | rfl | simp_all)
    (hTS : t'.threadState = t.threadState := by first | rfl | simp_all) :
    SystemState.RunQueueLinkStage st (st.rewriteObject tid.toObjId (.tcb t') hA) :=
  SystemState.RunQueueLinkStage.insert (st' := st.rewriteObject tid.toObjId (.tcb t') hA) rfl rfl rfl
    (fun c => by rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp h]; exact hL c)
    (hV := by
      rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp h]
      simp only [objRefillView, tcbRefillView, hTS])
    (hY := by rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp h]; simp only [objYieldCodes, hY])

/-- The affinity migration moves a thread from the queue that holds it to its
new home core's: after the removal it is on no queue, so the enqueue is admitted
and the run queues stay in agreement with the threads.  Its placement half is
the affinity change's (`setThreadCpuAffinityOnCore_runQueueEntryStage`), which
reads where it leaves the thread (`migrateRunQueueOnAffinityChange_queuedOn`). -/
theorem migrateRunQueueOnAffinityChange_runQueueLinkStage (st : SystemState)
    (tid : SeLe4n.ThreadId) (fromCore toCore : Concurrency.CoreId) :
    SystemState.RunQueueLinkStage st (migrateRunQueueOnAffinityChange st tid fromCore toCore) := by
  unfold migrateRunQueueOnAffinityChange
  split
  · exact .refl _
  · split
    · exact .refl _
    · rename_i tcb hTcb
      split
      · rename_i hC
        refine SystemState.RunQueueLinkStage.trans
          (st' := (st.runRemoveOnCore fromCore tid).runEnqueueAdmitted toCore tid tcb.priority)
          ?_ (RunQueueStage.of_frame
            (st := (st.runRemoveOnCore fromCore tid).runEnqueueAdmitted toCore tid tcb.priority)
            (st' := { (st.runRemoveOnCore fromCore tid).runEnqueueAdmitted toCore tid
                tcb.priority with
              scheduler := ((st.runRemoveOnCore fromCore tid).runEnqueueAdmitted toCore tid
                tcb.priority).scheduler.markReschedulePendingOnCore toCore })
            rfl rfl rfl).1
        refine .of_frames (fun hInv hR => ?_)
          (fun _ => .of_agreeOffRunLinks
          ((SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks _ _ _ _).trans
            (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks _ _ _))
            (by rw [SystemState.runEnqueueAdmitted_scheduler, SystemState.runRemoveOnCore_scheduler]; rfl))
          (fun _ => RefillViewsKept.of_agreeOffRunLinks
            ((SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks _ _ _ _).trans
              (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks _ _ _)))
          (fun _ => YieldLinksKept.of_agreeOffRunLinks
            ((SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks _ _ _ _).trans
              (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks _ _ _)))
          (fun _ => NotificationLinksKept.of_agreeOffRunLinks
            ((SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks _ _ _ _).trans
              (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks _ _ _)))
        have hS := (RunQueueStage.runRemoveOnCore st fromCore tid).1 hInv hR
        refine ⟨SystemState.runEnqueueAdmitted_objects_invExt _ _ _ _ hS.1,
          SystemState.runEnqueueAdmitted_refined hS.2 ?_
            (RunQueue.ne_zero_of_contains _ ((hR fromCore).contains_of_runCoreCode hTcb hC))
            ((hR fromCore).linkable ((hR fromCore).contains_of_runCoreCode hTcb hC)).2 ?_⟩
        · rw [SystemState.runRemoveOnCore_getTcb?_isSome, hTcb]; rfl
        · intro c' hc'
          by_cases hf : c' = fromCore
          · subst hf
            rw [SystemState.runRemoveOnCore_runQueueOnCore_self, RunQueue.contains_remove]
            simp
          · rw [SystemState.runRemoveOnCore_runQueueOnCore_ne _ _ _ _ (Ne.symm hf)]
            exact SystemState.runLinksAdmit_not_contains hR
              (SystemState.runLinksAdmit_of_contains hR
                ((hR fromCore).contains_of_runCoreCode hTcb hC)) c' hf
      · exact .refl _

/-- The requeue of a vacated thread: the guarded enqueue, then the reschedule
flag. -/
theorem requeueVacatedOnNewHome_runQueueLinkStage (st : SystemState) (tid : SeLe4n.ThreadId)
    (newCore : Concurrency.CoreId) (vacated : Bool) :
    SystemState.RunQueueLinkStage st (requeueVacatedOnNewHome st tid newCore vacated) := by
  unfold requeueVacatedOnNewHome
  split
  · split
    · exact (SystemState.RunQueueLinkStage.runEnqueueOnCore _ _ _ _).trans
        (SystemState.RunQueueLinkStage.of_frame rfl rfl rfl)
    · exact .refl _
  · exact .refl _

/-- The vacate writes a `current` slot and a reschedule flag alone. -/
theorem vacateForAffinityChange_runQueueLinkStage (st : SystemState) (tid : SeLe4n.ThreadId)
    (oldCore newCore : Concurrency.CoreId) :
    SystemState.RunQueueLinkStage st (vacateForAffinityChange st tid oldCore newCore) := by
  unfold vacateForAffinityChange
  split
  · exact SystemState.RunQueueLinkStage.of_frame rfl rfl rfl
  · exact .refl _

/-- **Where a committed affinity change leaves every thread** (WS-ZA ZA6.3): the
`current` slots are the vacate's, every other thread keeps its TCB off its
run-queue links and its queue, the target keeps its TCB but for the affinity,
and the target ends queued only on its new home or where it already was off its
old home — newly so only when it was queued on or running on the home it left. -/
theorem setThreadCpuAffinityWithMigration_placement {st st' : SystemState}
    {t : SeLe4n.ThreadId} {affinity : Option Concurrency.CoreId} {ec : Concurrency.CoreId}
    {sgi : Option (Concurrency.CoreId × Concurrency.SgiKind)} (hInv : st.objects.invExt)
    (h : setThreadCpuAffinityWithMigration st t affinity ec = .ok (st', sgi)) :
    ∃ tcb, st.getTcb? t = some tcb ∧ Kernel.isIdleThreadId t = false ∧
      affinityRunningElsewhere st t (determineTargetCore st t) Concurrency.allCores = false ∧
      (∀ c, st'.scheduler.currentOnCore c = (vacateForAffinityChange st t
        (determineTargetCore st t) (affinity.getD Concurrency.bootCoreId)).scheduler.currentOnCore c) ∧
      (∀ u, u ≠ t → (st'.getTcb? u).map TCB.withoutRunLinks =
        (st.getTcb? u).map TCB.withoutRunLinks) ∧
      (st'.getTcb? t).map TCB.withoutRunLinks =
        some ({ tcb with cpuAffinity := affinity }).withoutRunLinks ∧
      (∀ c u, u ≠ t → st'.queuedOn c u = st.queuedOn c u) ∧
      (∀ c, st'.queuedOn c t = true → c = affinity.getD Concurrency.bootCoreId ∨
        (c ≠ determineTargetCore st t ∧ st.queuedOn c t = true)) ∧
      (∀ c, st'.queuedOn c t = true → st.queuedOn c t = true ∨
        (determineTargetCore st t ≠ affinity.getD Concurrency.bootCoreId ∧
          (st.queuedOn (determineTargetCore st t) t = true ∨
            st.scheduler.currentOnCore (determineTargetCore st t) = some t))) := by
  obtain ⟨tcb, stSet, hT, -, hI, hR, hSet, rfl, -⟩ := setThreadCpuAffinityWithMigration_ok_shape h
  have hInvV : (vacateForAffinityChange st t (determineTargetCore st t)
      (affinity.getD Concurrency.bootCoreId)).objects.invExt := by
    rw [vacateForAffinityChange_objects]; exact hInv
  have hTV : (vacateForAffinityChange st t (determineTargetCore st t)
      (affinity.getD Concurrency.bootCoreId)).getTcb? t = some tcb := by
    rw [vacateForAffinityChange_getTcb?]; exact hT
  obtain ⟨hS1, hS2, hS3⟩ := setThreadCpuAffinity_getTcb?_view hInvV hTV hSet
  refine ⟨tcb, hT, hI, hR, ?_⟩
  cases hb : tcb.schedContextBinding.scId? with
  | none =>
    exact affinityChange_placement_of_mid hT hS1
      (fun u hu => by rw [hS2 u hu, vacateForAffinityChange_getTcb?]) (fun c => by rw [hS3])
  | some scId =>
    exact affinityChange_placement_of_mid hT
      (by rw [migrateSchedContextReplenishment_getTcb?]; exact hS1)
      (fun u hu => by
        rw [migrateSchedContextReplenishment_getTcb?, hS2 u hu, vacateForAffinityChange_getTcb?])
      (fun c => by rw [(migrateSchedContextReplenishment_runQueue_current_eq _ _ _ _ c).2, hS3])

/-- **The affinity op is a kernel entry** (WS-ZA ZA6.3): the vacate, the
affinity write, the replenishment move, the run-queue migration and the requeue
keep the run queues in agreement with the threads, and every thread current or
queued on a core stays homed on it — the target, moved, is current or queued
only on its new home (`currentDequeuedUniqueExcept_of_rehome`). -/
theorem setThreadCpuAffinityWithMigration_runQueueEntryStage {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {affinity : Option Concurrency.CoreId}
    {ec : Concurrency.CoreId} {sgi? : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (h : setThreadCpuAffinityWithMigration st tid affinity ec = .ok (st', sgi?)) :
    SystemState.RunQueueEntryStage st st' := by
  refine ⟨?_, fun hInv _ _ hD => ?_⟩
  · obtain ⟨tcb, stSet, -, -, -, -, hSet, rfl, -⟩ := setThreadCpuAffinityWithMigration_ok_shape h
    have hL2 : SystemState.RunQueueLinkStage (vacateForAffinityChange st tid
        (determineTargetCore st tid) (affinity.getD Concurrency.bootCoreId)) stSet := by
      unfold setThreadCpuAffinity at hSet
      split at hSet
      · rename_i t0 hT0 _
        rw [Except.ok.injEq] at hSet; subst hSet
        exact SystemState.RunQueueLinkStage.rewriteObject_tcb
          (t' := { t0 with cpuAffinity := affinity }) hT0 (fun _ => rfl) _
      · cases hSet
    refine (vacateForAffinityChange_runQueueLinkStage _ _ _ _).trans (hL2.trans ?_)
    refine SystemState.RunQueueLinkStage.trans ?_
      ((migrateRunQueueOnAffinityChange_runQueueLinkStage _ _ _ _).trans
        (requeueVacatedOnNewHome_runQueueLinkStage _ _ _ _))
    split
    · exact (migrateSchedContextReplenishment_runQueueStage _ _ _ _).1
    · exact .refl _
  · obtain ⟨tcb, hT, hI, hR, hCur, hNe, hTv, hQne, hQself, hQnew⟩ :=
      setThreadCpuAffinityWithMigration_placement hInv h
    have hTv' : (st'.getTcb? tid).map TCB.withoutRunLinks =
        (some { tcb with cpuAffinity := affinity }).map TCB.withoutRunLinks := hTv
    have hHomeNew : st'.homedOn tid (affinity.getD Concurrency.bootCoreId) :=
      fun x' hx' => by
        have := TCB.map_proj_eq_of_map_withoutRunLinks_eq (·.cpuAffinity) hTv'
        rw [hx'] at this
        simp only [Option.map_some, Option.some.injEq] at this
        rw [this]
    have hStay : ∀ c, st'.scheduler.currentOnCore c = some tid →
        c = determineTargetCore st tid ∧
          determineTargetCore st tid = affinity.getD Concurrency.bootCoreId := by
      intro c hc
      rw [hCur, vacateForAffinityChange_currentOnCore] at hc
      split at hc
      · cases hc
      · rename_i hn
        have hco := affinityRunningElsewhere_false hR c hc
        exact ⟨hco, Classical.byContradiction fun hon => hn ⟨hco, hon, hco ▸ hc⟩⟩
    have hPair : ∀ u, (st'.getTcb? u).map (fun x => (x.ipcState, x.threadState)) =
        (st.getTcb? u).map (fun x => (x.ipcState, x.threadState)) := fun u => by
      by_cases hu : u = tid
      · rw [hu, TCB.map_proj_eq_of_map_withoutRunLinks_eq
          (fun x => (x.ipcState, x.threadState)) hTv', hT]
        rfl
      · exact TCB.map_proj_eq_of_map_withoutRunLinks_eq _ (hNe u hu)
    have hM := SystemState.stateFieldsKept_of_pair hPair
    refine SystemState.currentDequeuedUniqueExcept_of_rehome (t := tid)
      (fun c u hc => ?_) (fun c u hc c' hq => ?_) (fun u hu c' hq => ?_) (fun c u hq => ?_)
      hM (fun u c hu _ hh => ?_) (fun c hq => ?_) (fun c hc => ?_) hI hD
    · rw [hCur, vacateForAffinityChange_currentOnCore] at hc
      split at hc
      · cases hc
      · exact hc
    · by_cases hu : u = tid
      · rw [hu] at hc hq ⊢
        rcases hQnew c' hq with h0 | ⟨hne, -⟩
        · exact h0
        · exact absurd (hStay c hc).2 hne
      · rw [hQne c' u hu] at hq; exact hq
    · have hut : u ≠ tid := fun e => by rw [e, hI] at hu; cases hu
      rw [hQne c' u hut] at hq; exact hq
    · by_cases hu : u = tid
      · rw [hu] at hq ⊢
        rcases hQnew c hq with h0 | ⟨-, h0⟩
        · exact .inl h0
        · refine .inr ⟨rfl, (hM _).1 ?_⟩
          rcases h0 with hq0 | hc0
          · exact hD.queuedRunnable _ _ hq0
          · exact hD.runnable hc0
      · rw [hQne c u hu] at hq; exact .inl hq
    · intro x' hx'
      have := TCB.map_proj_eq_of_map_withoutRunLinks_eq (·.cpuAffinity) (hNe u hu)
      rw [hx'] at this
      cases hx : st.getTcb? u with
      | none => rw [hx] at this; cases this
      | some x =>
        rw [hx] at this
        simp only [Option.map_some, Option.some.injEq] at this
        rw [this]; exact hh x hx
    · rcases hQself c hq with h0 | ⟨hne, hq0⟩
      · rw [h0]; exact hHomeNew
      · exact absurd (SeLe4n.Kernel.determineTargetCore_eq_of_homedOn hT
          (hD.queuedHome c _ hq0)).symm hne
    · obtain ⟨h1, h2⟩ := hStay c hc
      rw [h1, h2]; exact hHomeNew

theorem setThreadCpuAffinityOnCore_runQueueEntryStage {st st' : SystemState}
    {vTargetTid : SeLe4n.ValidThreadId} {affinity : Option Concurrency.CoreId}
    {ec : Concurrency.CoreId} {sgi? : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (h : setThreadCpuAffinityOnCore st vTargetTid affinity ec = .ok (st', sgi?)) :
    SystemState.RunQueueEntryStage st st' :=
  setThreadCpuAffinityWithMigration_runQueueEntryStage h

/-- WS-ZA ZA6.4: **a configure through a core's control is a kernel entry**: the
move of the context's thread to the control's core (the affinity change's entry
stage), then the configure there (a stage). -/
theorem schedControlConfigure_runQueueEntryStage {core : Concurrency.CoreId}
    {vScId : SeLe4n.ValidObjId} {budget period : UInt64} {extraRefills badge flags : UInt64}
    {st st' : SystemState}
    (h : SchedContextOps.schedControlConfigure core vScId budget period extraRefills badge flags st =
      .ok ((), st')) : SystemState.RunQueueEntryStage st st' := by
  rcases SchedContextOps.schedControlConfigure_ok_cases h with h | ⟨_, _, _, _, -, -, -, hM, h⟩
  · exact RunQueueStage.entry (schedContextConfigure_runQueueStage h)
  · exact (setThreadCpuAffinityWithMigration_runQueueEntryStage hM).trans
      (RunQueueStage.entry (schedContextConfigure_runQueueStage h))

/-- The register save: one TCB rewrite of the register context. -/
theorem saveOutgoingContextOnCore_runQueueStage (st : SystemState) (c : Concurrency.CoreId) :
    RunQueueStage st (saveOutgoingContextOnCore st c) := by
  unfold saveOutgoingContextOnCore
  split
  · exact RunQueueStage.refl _
  · exact RunQueueStage.updateTcb _ _ (fun _ _ => rfl)

/-- The register restore writes the machine alone. -/
theorem restoreIncomingContextOnCore_runQueueStage (st : SystemState) (c : Concurrency.CoreId)
    (tid : SeLe4n.ThreadId) : RunQueueStage st (restoreIncomingContextOnCore st c tid) := by
  unfold restoreIncomingContextOnCore
  split
  · exact RunQueueStage.of_frame rfl rfl rfl
  · exact RunQueueStage.refl _

/-- A stage, then a dispatch that may assume the first state's store invariant
and link agreement, is a dispatch. -/
theorem _root_.SeLe4n.Model.SystemState.RunQueueStage.dispatch_of_refined {c : Concurrency.CoreId}
    {st st' st'' : SystemState} (h1 : RunQueueStage st st')
    (hL2 : SystemState.RunQueueLinkStage st' st'')
    (h2 : st.objects.invExt → st.runQueueRefined → SystemState.RunQueueDispatchStage c st' st'') :
    SystemState.RunQueueDispatchStage c st st'' :=
  ⟨h1.1.trans hL2, fun e e' he h r r'' d =>
    let ⟨h', r'⟩ := h1.1 h r
    (h2 h r).2.1 e e' he h' r' r'' (h1.2.1 e h r r' d),
    fun h r => let ⟨h', r'⟩ := h1.1 h r; (h1.2.2 h r).trans ((h2 h r).2.2 h' r')⟩

/-- The link half of a dequeue-and-run. -/
theorem dequeueRun_runQueueLinkStage {st st' : SystemState} {c : Concurrency.CoreId}
    {tid : SeLe4n.ThreadId}
    (hO : st'.objects = (st.runRemoveOnCore c tid).objects)
    (hQ : st'.scheduler.runQueue = (st.runRemoveOnCore c tid).scheduler.runQueue)
    (hE : st'.scheduler.runQueueEnds = (st.runRemoveOnCore c tid).scheduler.runQueueEnds)
    (hS : st'.scheduler.releaseSlots = (st.runRemoveOnCore c tid).scheduler.releaseSlots := by
      release_frame)
    (hRes : st'.machine.residentCode = st.machine.residentCode := by resident_frame) :
    SystemState.RunQueueLinkStage st st' :=
  (RunQueueStage.runRemoveOnCore st c tid).1.trans
    (SystemState.RunQueueLinkStage.of_frame hO hQ hE hS
      (hRes.trans (congrArg MachineState.residentCode
        (SystemState.runRemoveOnCore_machine st c tid)).symm))

/-- **A dequeue-and-run on core `c`**: `tid` leaves `c`'s queue and takes `c`'s
current slot, every other slot kept — a dispatch on `c`.  The incoming thread is
one `c`'s links queue or `c`'s idle thread, so it is runnable; it ends queued
nowhere and current on `c` alone. -/
theorem dequeueRun_runQueueDispatchStage {st st' : SystemState} {c : Concurrency.CoreId}
    {tid : SeLe4n.ThreadId}
    (hO : st'.objects = (st.runRemoveOnCore c tid).objects)
    (hQ : st'.scheduler.runQueue = (st.runRemoveOnCore c tid).scheduler.runQueue)
    (hE : st'.scheduler.runQueueEnds = (st.runRemoveOnCore c tid).scheduler.runQueueEnds)
    (hCur : ∀ c', st'.scheduler.currentOnCore c' =
      if c' = c then some tid else st.scheduler.currentOnCore c')
    (hSel : st.runQueueRefined → st.queuedOn c tid = true ∨ tid = Kernel.idleThreadId c)
    (hS : st'.scheduler.releaseSlots = (st.runRemoveOnCore c tid).scheduler.releaseSlots := by
      release_frame)
    (hRes : st'.machine.residentCode = st.machine.residentCode := by resident_frame) :
    SystemState.RunQueueDispatchStage c st st' := by
  have hM : SystemState.StateMono st st' := SystemState.StateMono.of_agreeOffRunLinks
    ((SystemState.objectsAgreeOffRunLinks.of_objects_eq hO).trans
      (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks st c tid))
  refine ⟨dequeueRun_runQueueLinkStage hO hQ hE hS hRes, ?_, fun _ _ => hM⟩
  intro e e' he _ hRf _ hD
  have hQ' : ∀ c' x, st'.queuedOn c' x = if x = tid ∧ c' = c then false else st.queuedOn c' x :=
    fun c' x => by
      rw [SystemState.queuedOn_eq_runLinkOn, SystemState.runLinkOn_of_objects hO,
        ← SystemState.queuedOn_eq_runLinkOn, SystemState.runRemoveOnCore_queuedOn]
  refine SystemState.currentDequeuedUniqueExcept_of_dispatch (c := c) (new := some tid) hD he
    hCur (fun t ht => ?_) (fun c0 h0 => ?_) (fun c' x hq => ?_) hM
  · cases ht
    refine ⟨fun c' => ?_, fun c' hne hc' => ?_, ?_⟩
    · rw [hQ']
      by_cases hc : c' = c
      · simp [hc]
      · rw [ite_eq_right (fun e => hc e.2)]
        cases hq : st.queuedOn c' tid
        · rfl
        · rcases hSel hRf with hq1 | hI
          · exact absurd (SystemState.queuedOn_core_unique hq hq1) hc
          · subst hI
            rw [hD.idleOff _ (Kernel.isIdleThreadId_idleThreadId c) c'] at hq; cases hq
    · rcases hSel hRf with hq1 | hI
      · exact hne ((hD.current c' tid hc').1 c hq1).2.symm
      · subst hI; exact hne (hD.idleHome c c' hc')
    · rcases hSel hRf with hq1 | hI
      · exact ⟨hM.runnable (hD.queuedRunnable c tid hq1),
          hM.homedOn (hD.queuedRunnable c tid hq1).activeAt (hD.queuedHome c tid hq1)⟩
      · subst hI
        exact ⟨hM.runnable (hD.idleRunnable c),
          hM.homedOn (hD.idleRunnable c).activeAt (hD.idleHomed c)⟩
  · cases h0
    rcases hSel hRf with hq1 | hI
    · rw [hD.idleOff _ (Kernel.isIdleThreadId_idleThreadId c0) c] at hq1; cases hq1
    · exact Kernel.idleThreadId_injective hI
  · rw [hQ'] at hq
    split at hq
    · cases hq
    · exact .inl hq

/-- An empty current slot on core `c`, every other slot kept and no queue
written: a dispatch on `c` with nothing incoming. -/
theorem vacateCurrent_runQueueDispatchStage {st st' : SystemState} {c : Concurrency.CoreId}
    (hO : st'.objects = st.objects) (hQ : st'.scheduler.runQueue = st.scheduler.runQueue)
    (hE : st'.scheduler.runQueueEnds = st.scheduler.runQueueEnds)
    (hS : ∀ c', st'.scheduler.currentOnCore c' =
      if c' = c then none else st.scheduler.currentOnCore c')
    (hRS : st'.scheduler.releaseSlots = st.scheduler.releaseSlots := by release_frame)
    (hRes : st'.machine.residentCode = st.machine.residentCode := by resident_frame) :
    SystemState.RunQueueDispatchStage c st st' :=
  ⟨SystemState.RunQueueLinkStage.of_frame hO hQ hE hRS hRes, fun _ _ he _ _ _ hD =>
    SystemState.currentDequeuedUniqueExcept_of_dispatch (c := c) (new := none) hD he hS
      (fun _ ht => by cases ht) (fun _ h0 => by cases h0)
      (fun c' x hq => .inl (by
        rw [SystemState.queuedOn_eq_runLinkOn, SystemState.runLinkOn_of_objects hO] at hq
        rwa [SystemState.queuedOn_eq_runLinkOn]))
      (SystemState.StateMono.of_objects hO),
    fun _ _ => SystemState.StateMono.of_objects hO⟩

/-- The idle dispatch: dequeue, restore, current-slot write. -/
theorem dispatchIdleOnCore_runQueueDispatchStage (st : SystemState) (c : Concurrency.CoreId) :
    SystemState.RunQueueDispatchStage c st (dispatchIdleOnCore st c) :=
  dequeueRun_runQueueDispatchStage (restoreIncomingContextOnCore_objects _ _ _)
    (by simp [dispatchIdleOnCore]; rfl) (by simp [dispatchIdleOnCore]; rfl)
    (fun c' => by
      unfold dispatchIdleOnCore; dsimp only
      by_cases hc : c' = c
      · subst hc; simp
      · rw [ite_eq_right hc, SchedulerState.setCurrentOnCore_currentOnCore_ne _ _ _ _ (Ne.symm hc)]
        unfold SchedulerState.currentOnCore
        rw [restoreIncomingContextOnCore_scheduler, SystemState.runRemoveOnCore_current])
    (fun _ => .inr rfl)
    (hS := by unfold dispatchIdleOnCore; dsimp only; rw [restoreIncomingContextOnCore_scheduler]; rfl)
    (hRes := by
      unfold dispatchIdleOnCore; dsimp only
      rw [restoreIncomingContextOnCore_residentCode, SystemState.runRemoveOnCore_machine])

theorem idleFallbackOnCore_runQueueDispatchStage (st : SystemState) (c : Concurrency.CoreId) :
    SystemState.RunQueueDispatchStage c st (idleFallbackOnCore st c) := by
  unfold idleFallbackOnCore
  split
  · exact dispatchIdleOnCore_runQueueDispatchStage st c
  · refine vacateCurrent_runQueueDispatchStage rfl rfl rfl fun c' => ?_
    by_cases hc : c' = c
    · subst hc; simp
    · rw [ite_eq_right hc]
      exact SchedulerState.setCurrentOnCore_currentOnCore_ne _ _ _ _ (Ne.symm hc)

/-- The drop-current reschedule: save, then the idle fallback or the dequeue,
restore and current-slot write of the chosen thread, then the flag clear — a
dispatch on `c`. -/
theorem scheduleEffectiveOnCore_runQueueDispatchStage {st st' : SystemState}
    {c : Concurrency.CoreId} (h : scheduleEffectiveOnCore st c = .ok st') :
    SystemState.RunQueueDispatchStage c st st' := by
  unfold scheduleEffectiveOnCore at h
  split at h
  · cases h
  · rw [Except.ok.injEq] at h; subst h
    exact ((saveOutgoingContextOnCore_runQueueStage st c).dispatch
      (idleFallbackOnCore_runQueueDispatchStage _ c)).trans_stage
      (RunQueueStage.parkUnfundedHeadOnCore _ _)
  · rename_i tid hChoose
    split at h
    · split at h
      · rw [Except.ok.injEq] at h; subst h
        refine (saveOutgoingContextOnCore_runQueueStage st c).dispatch_of_refined
          (dequeueRun_runQueueLinkStage (restoreIncomingContextOnCore_objects _ _ _)
            (by simp; rfl) (by simp; rfl)
            (by simp only [restoreIncomingContextOnCore_scheduler]; rfl)) fun _ hR =>
          dequeueRun_runQueueDispatchStage (restoreIncomingContextOnCore_objects _ _ _)
            (by simp; rfl) (by simp; rfl) (fun c' => ?_) (fun hRf => .inl ?_)
            (by simp only [restoreIncomingContextOnCore_scheduler]; rfl)
        · by_cases hc : c' = c
          · subst hc
            simp [SeLe4n.ThreadId.linkNorm_some _ (chooseThreadEffectiveOnCore_some_ne_reserved _ _ _ hChoose)]
          · rw [ite_eq_right hc]
            simp only [SchedulerState.clearReschedulePendingOnCore_currentOnCore]
            rw [SchedulerState.setCurrentOnCore_currentOnCore_ne _ _ _ _ (Ne.symm hc)]
            unfold SchedulerState.currentOnCore
            rw [restoreIncomingContextOnCore_scheduler, SystemState.runRemoveOnCore_current]
        · refine SystemState.queuedOn_of_mem_runQueueOnCore hRf ?_
          rw [saveOutgoingContextOnCore_scheduler]
          exact (RunQueue.mem_toList_iff_mem _ _).mp
            (chooseThreadEffectiveOnCore_some_mem_runQueueOnCore st c tid (hR c) hChoose)
      · cases h
    · cases h

/-- A SchedContext rewritten through its witnessed lookup: a frame stage off it
(WS-ZA ZA6.4: a charge writes its refills, and the charge's own end closes it). -/
theorem _root_.SeLe4n.Model.SystemState.RunQueueFrameStage.rewriteObject_schedContext
    {st : SystemState} {scId : SeLe4n.SchedContextId} {sc sc' : SchedContext}
    (h : st.getSchedContext? scId = some sc) (hA : st.rewriteAdmissible scId.toObjId (.schedContext sc'))
    (hRL : ∀ c, sc'.releaseLinkOn c = sc.releaseLinkOn c)
    (hY : sc'.yieldFromCode = sc.yieldFromCode := by first | rfl | simp_all)
    (hNc : sc'.notificationCode = sc.notificationCode := by first | rfl | simp_all) :
    SystemState.RunQueueFrameStage (· = scId) st
      (st.rewriteObject scId.toObjId (.schedContext sc') hA) :=
  SystemState.RunQueueFrameStage.insert (st' := st.rewriteObject scId.toObjId (.schedContext sc') hA)
    (hY := by rw [(SystemState.getSchedContext?_eq_some_iff _ _ _).mp h]; simp only [objYieldCodes, hY])
    (hN := by
      rw [(SystemState.getSchedContext?_eq_some_iff _ _ _).mp h]
      simp only [Kernel.objNotificationLinkCodes, hNc])
    rfl rfl rfl
    (fun c => by rw [(SystemState.getSchedContext?_eq_some_iff _ _ _).mp h]; rfl)
    (SystemState.objStateMono_nonTcb
      (by rw [(SystemState.getSchedContext?_eq_some_iff _ _ _).mp h]; rfl) rfl)
    (hR := fun c => by rw [(SystemState.getSchedContext?_eq_some_iff _ _ _).mp h]; exact hRL c)

/-- WS-ZA ZA6.4: **a context write that leaves its head holding budget is a
stage**: the context stays well formed and bound as it was and has no place, so
no refill of it is stranded — the tick's charge that does not use the head up. -/
theorem _root_.SeLe4n.Model.SystemState.RunQueueStage.rewriteObject_schedContext_keyless
    {st : SystemState} {scId : SeLe4n.SchedContextId} {sc sc' : SchedContext}
    (h : st.getSchedContext? scId = some sc) (hA : st.rewriteAdmissible scId.toObjId (.schedContext sc'))
    (hRL : ∀ c, sc'.releaseLinkOn c = sc.releaseLinkOn c)
    (hWF : schedContextWellFormed sc → schedContextWellFormed sc')
    (hK : sc'.releaseKey? = none) (hBT : sc'.boundThread = sc.boundThread)
    (hY : sc'.yieldFromCode = sc.yieldFromCode := by first | rfl | simp_all)
    (hNc : sc'.notificationCode = sc.notificationCode := by first | rfl | simp_all) :
    RunQueueStage st (st.rewriteObject scId.toObjId (.schedContext sc') hA) :=
  (SystemState.RunQueueFrameStage.rewriteObject_schedContext h hA hRL hY hNc).withRefills
    fun _ hs hI _ _ _ _ h0 h4 => SystemState.refillsSoundExcept_close_keyless (st0 := st) (fun _ => rfl) hs h0 h4
      (SystemState.rewriteObject_schedContext_getSchedContext?_self st scId sc' hA hI) h
      (hWF (h0.1 scId sc hs h)) hK hBT

theorem chargeBudget_boundThread (sc : SchedContext) (start ticks now : UInt64) :
    (sc.chargeBudget start ticks now).boundThread = sc.boundThread := by
  unfold SchedContext.boundThread
  rw [(SchedContext.fields_of_refillsErased (sc.chargeBudget_refillsErased start ticks now)).2.2.2.2.2.2.1]

/-- The context a refill writes back names the thread it named. -/
theorem refilledSchedContext_boundThread (sc : SchedContext) (now : UInt64) :
    ((sc.releaseReadyHead now)).boundThread = sc.boundThread := by
  unfold SchedContext.boundThread
  rw [(SchedContext.fields_of_refillsErased (sc.releaseReadyHead_refillsErased now)).2.2.2.2.2.2.1]

/-- **A tick that does not use the head up leaves the context no place**: its
head still holds budget (`chargeBudget_tick_pos`). -/
theorem chargeBudget_tick_releaseKey (sc : SchedContext) (start now : UInt64)
    (h : sc.tickExhausts start = false) : (sc.chargeBudget start 1 now).releaseKey? = none := by
  have hp := SchedContext.chargeBudget_tick_pos sc start now h
  unfold SchedContext.releaseKey?
  rw [ite_eq_right (fun h' => Nat.ne_of_gt hp ((Budget.word_eq_zero_iff _).mp h'.1))]

/-- WS-ZA ZA6.4: **core `c`'s current thread's context can be placed on `c`**:
the context its binding names is bound and linked on `c`'s release queue or on
none — what a charge's postpone needs, as seL4-MCS's `postpone` of the current
scheduling context goes on the current core's release queue.  The context names
the thread as its bound one and the thread is `.ready` (WS-WQ WQ3.3): the
exhausting charge's timeout pass visits only the context's bound thread, so it
finds nothing blocked to time out (`spendBudgetOnCore_timeoutPassQuiet`).  The
binding pair, the placement invariants and the current threads' readiness give
it (`timerTickOnCorePrepared_currentContextPlaceableOnCore`). -/
def _root_.SeLe4n.Model.SystemState.currentContextPlaceableOnCore (st : SystemState)
    (c : Concurrency.CoreId) : Prop :=
  ∀ tid tcb scId sc, st.scheduler.currentOnCore c = some tid → st.getTcb? tid = some tcb →
    tcb.schedContextBinding.scId? = some scId → st.getSchedContext? scId = some sc →
    sc.boundThread = some tid ∧ tcb.ipcState = .ready ∧ st.releaseFreeFor c scId = true

/-- **The timeout pass is quiet on a context whose bound thread is `.ready`**:
the pass visits the context's one bound thread and times it out only when it is
blocked in IPC (`tcbBlockingInfo`). -/
theorem timeoutPassQuiet_of_boundReady {S : SystemState} {scId : SeLe4n.SchedContextId}
    {tid : SeLe4n.ThreadId}
    (hB : (S.getSchedContext? scId).map (·.boundThread) = some (some tid))
    (hR : ∀ t, S.getTcb? tid = some t → t.ipcState = .ready) :
    timeoutPassQuiet S scId = true := by
  unfold timeoutPassQuiet
  cases e : S.getSchedContext? scId with
  | none => simp [e] at hB
  | some sc =>
    simp only [e, Option.map_some, Option.some.injEq] at hB
    simp only [hB]
    cases e2 : S.getTcb? tid with
    | none => rfl
    | some t => simp only [tcbBlockingInfo, hR t e2, Option.isNone_none]

/-- WS-WQ WQ3.3: **the exhausting charge's timeout pass is quiet** when the
charged context names the charged thread as its bound one and that thread is
`.ready` — as it is on every core's current thread
(`SystemState.currentContextPlaceableOnCore`): the spend writes the context's
refills and the thread's run-queue links, neither its binding nor its IPC
state.  So the pass aborts nothing and wakes nothing. -/
theorem spendBudgetOnCore_timeoutPassQuiet (st : SystemState) (c : Concurrency.CoreId)
    (tid : SeLe4n.ThreadId) (preKey : SeLe4n.Priority × SeLe4n.DomainId)
    (scId : SeLe4n.SchedContextId) (sc : SchedContext)
    (hSc : st.getSchedContext? scId = some sc) (start ticks : UInt64)
    (hInv : st.objects.invExt) (hB : sc.boundThread = some tid)
    (hR : ∀ t, st.getTcb? tid = some t → t.ipcState = .ready) :
    timeoutPassQuiet (markKeyChangeFor (spendBudgetOnCore st c tid scId sc hSc start ticks)
      tid preKey) scId = true := by
  refine timeoutPassQuiet_of_boundReady (tid := tid) ?_ ?_
  · rw [markKeyChangeFor_getSchedContext?]
    unfold spendBudgetOnCore; dsimp only
    rw [(SystemState.runEnqueueOnCore_objectsAgreeOffRunLinks _ _ _ _).getSchedContext?,
      replenishOnCore_boundThread,
      SystemState.rewriteObject_schedContext_getSchedContext?_self _ _ _ _ hInv, Option.map_some,
      chargeBudget_boundThread, hB]
  · intro t ht
    rw [markKeyChangeFor_getTcb?] at ht
    unfold spendBudgetOnCore at ht; dsimp only at ht
    obtain ⟨t0, h0, e⟩ := (SystemState.runEnqueueOnCore_objectsAgreeOffRunLinks _ _ _ _).getTcb?_some' ht
    rw [replenishOnCore_getTcb?, SystemState.rewriteObject_schedContext_getTcb? _ _ _ _ hInv] at h0
    exact (congrArg TCB.ipcState e).trans (hR t0 h0)

/-- An unbound thread's slice end: a slice reset and the guarded enqueue.  The
thread is core `c`'s current one, so the enqueue opens `c`'s scheduling point. -/
theorem sliceExpireOnCore_runQueueWindowStage (st : SystemState) (c : Concurrency.CoreId)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (hTcb : st.getTcb? tid = some tcb)
    (hCur : st.scheduler.currentOnCore c = some tid) :
    SystemState.RunQueueWindowStage (.preempt c) st (sliceExpireOnCore st c tid tcb hTcb) :=
  ((RunQueueStage.rewriteObject_tcb hTcb (fun _ => by rfl) _).window (.preempt c)).trans
    (SystemState.RunQueueWindowStage.requeueCurrent _ c tid _ hCur)

/-- A bound thread's budget spend: the context rewrite, the replenish-queue
insert and the guarded enqueue of core `c`'s current thread. -/
theorem spendBudgetOnCore_runQueueWindowStage (st : SystemState) (c : Concurrency.CoreId)
    (tid : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (sc : SchedContext)
    (hSc : st.getSchedContext? scId = some sc) (start ticks : UInt64)
    (hCur : st.scheduler.currentOnCore c = some tid)
    (hP : sc.boundThread.isSome = true ∧ st.releaseFreeFor c scId = true) :
    SystemState.RunQueueWindowStage (.preempt c) st
      (spendBudgetOnCore st c tid scId sc hSc start ticks) := by
  unfold spendBudgetOnCore
  refine SystemState.RunQueueWindowStage.trans (RunQueueStage.window ?_ (.preempt c))
    (SystemState.RunQueueWindowStage.requeueCurrent _ c tid _
      (by simpa [replenishOnCore_currentOnCore, SystemState.rewriteObject_scheduler] using hCur))
  obtain ⟨h1, h2, h3⟩ := spendRecord_release sc start ticks st.machine.timer
  exact SystemState.RunQueueFrameStage.closePlace
    (SystemState.RunQueueFrameStage.rewriteObject_schedContext hSc
      (SystemState.rewriteAdmissible_schedContext hSc _)
      (fun _ => by simp only [SchedContext.releaseLinkOn, h1, h2, h3]))
    (fun S hs hI _ _ hS _ => SystemState.closePlace_facts_bound
      (SystemState.rewriteObject_schedContext_getSchedContext?_self st scId _ _ hI)
      (chargeBudget_preserves_schedContextWellFormed _ _ _ _ (hS.1 scId sc hs hSc))
      (by rw [chargeBudget_boundThread]; exact hP.1)
      (by
        unfold SystemState.releaseFreeFor
        rw [SystemState.releaseCoreOf_rewriteObject_schedContext _ _ _ _ hSc hI h2]
        exact hP.2))

/-- The tick's exhausted bound arm: the spend, the timeouts and the diagnostic. -/
theorem budgetExhaustOnCore_runQueueWindowStage (st : SystemState) (c : Concurrency.CoreId)
    (tid : SeLe4n.ThreadId) (preKey : SeLe4n.Priority × SeLe4n.DomainId)
    (scId : SeLe4n.SchedContextId) (sc : SchedContext)
    (hSc : st.getSchedContext? scId = some sc) (ticks : UInt64)
    (hCur : st.scheduler.currentOnCore c = some tid)
    (hP : sc.boundThread = some tid ∧ (∀ t, st.getTcb? tid = some t → t.ipcState = .ready) ∧
      st.releaseFreeFor c scId = true) :
    SystemState.RunQueueWindowStage (.preempt c) st
      (budgetExhaustOnCore st c tid preKey scId sc hSc ticks) :=
  SystemState.RunQueueWindowStage.of_invExt fun hInv =>
  (((spendBudgetOnCore_runQueueWindowStage st c tid scId sc hSc _ ticks hCur
      ⟨by rw [hP.1]; rfl, hP.2.2⟩).trans
    ((markKeyChangeFor_runQueueStage _ tid preKey).window (.preempt c))).trans
    (by
      rw [timeoutBlockedThreads_of_quiet (spendBudgetOnCore_timeoutPassQuiet st c tid preKey scId
        sc hSc _ ticks hInv hP.1 hP.2.1) c]
      exact SystemState.RunQueueWindowStage.refl _ _)).trans
    ((RunQueueStage.of_frame
      (st := (timeoutBlockedThreads (markKeyChangeFor
        (spendBudgetOnCore st c tid scId sc hSc (timeSub st.machine.timer ticks) ticks)
        tid preKey) scId c).1)
      (st' := (budgetExhaustOnCore st c tid preKey scId sc hSc ticks)) rfl
      (by show (markRescheduleTargets _ _).runQueue = _; rw [markRescheduleTargets_eq]; rfl)
      (by show (markRescheduleTargets _ _).runQueueEnds = _; rw [markRescheduleTargets_eq]; rfl)
      (by show (markRescheduleTargets _ _).currentCode = _; rw [markRescheduleTargets_eq]; rfl)
      (by show (markRescheduleTargets _ _).releaseSlots = _; rw [markRescheduleTargets_eq]; rfl)).window
      (.preempt c))

/-- The tick's charge of core `c`'s current thread: a slice or budget step, and
on its end the requeue that opens `c`'s scheduling point. -/
theorem timerTickBudgetOnCore_runQueueWindowStage {st : SystemState} {c : Concurrency.CoreId}
    {tid : SeLe4n.ThreadId} {tcb : TCB} {hTcb : st.getTcb? tid = some tcb}
    {r : SystemState × Bool}
    (h : timerTickBudgetOnCore st c tid tcb hTcb = r)
    (hCur : st.scheduler.currentOnCore c = some tid)
    (hH : st.currentContextPlaceableOnCore c) :
    SystemState.RunQueueWindowStage (.preempt c) st r.1 := by
  subst h
  unfold timerTickBudgetOnCore
  split
  · split
    · exact sliceExpireOnCore_runQueueWindowStage st c tid tcb hTcb hCur
    · exact (RunQueueStage.rewriteObject_tcb hTcb (fun _ => by rfl)
        (SystemState.rewriteAdmissible_tcb hTcb _)).window (.preempt c)
  all_goals
    rename_i hBd
    split
    · rename_i sc hSc _
      dsimp only
      split
      · have hP := hH tid tcb _ sc hCur hTcb (by rw [hBd]; rfl) hSc
        exact budgetExhaustOnCore_runQueueWindowStage st c tid _ _ sc hSc 1 hCur
          ⟨hP.1, fun t ht => by rw [hTcb] at ht; cases ht; exact hP.2.1, hP.2.2⟩
      · rename_i hEx
        exact (RunQueueStage.rewriteObject_schedContext_keyless hSc
          (SystemState.rewriteAdmissible_schedContext hSc _)
          (SchedContext.releaseLinkOn_of_refillsErased (sc.chargeBudget_refillsErased _ _ _))
          (chargeBudget_preserves_schedContextWellFormed _ _ _ _)
          (chargeBudget_tick_releaseKey _ _ _ (Bool.eq_false_iff.mpr hEx))
          (chargeBudget_boundThread _ _ _ _)).window (.preempt c)
    · exact (RunQueueStage.of_frame rfl rfl rfl).window (.preempt c)

/-- A charge that does not preempt requeues nothing: a stage. -/
theorem timerTickBudgetOnCore_runQueueStage_of_not_preempted {st : SystemState}
    {c : Concurrency.CoreId} {tid : SeLe4n.ThreadId} {tcb : TCB} {hTcb : st.getTcb? tid = some tcb}
    {st3 : SystemState}
    (h : timerTickBudgetOnCore st c tid tcb hTcb = (st3, false)) :
    RunQueueStage st st3 := by
  unfold timerTickBudgetOnCore at h
  split at h
  · split at h
    · simp only [Prod.mk.injEq] at h; exact absurd h.2 (by decide)
    · simp only [Prod.mk.injEq] at h; rw [← h.1]
      exact RunQueueStage.rewriteObject_tcb hTcb (fun _ => by rfl)
        (SystemState.rewriteAdmissible_tcb hTcb _)
  all_goals
    split at h
    · rename_i sc hSc _
      dsimp only at h
      split at h
      · simp only [Prod.mk.injEq] at h; exact absurd h.2 (by decide)
      · rename_i hEx
        simp only [Prod.mk.injEq] at h; rw [← h.1]
        exact RunQueueStage.rewriteObject_schedContext_keyless hSc
          (SystemState.rewriteAdmissible_schedContext hSc _)
          (SchedContext.releaseLinkOn_of_refillsErased (sc.chargeBudget_refillsErased _ _ _))
          (chargeBudget_preserves_schedContextWellFormed _ _ _ _)
          (chargeBudget_tick_releaseKey _ _ _ (Bool.eq_false_iff.mpr hEx))
          (chargeBudget_boundThread _ _ _ _)
    · simp only [Prod.mk.injEq] at h; rw [← h.1]
      exact RunQueueStage.of_frame rfl rfl rfl

/-- The yield's charge: the slice end or the budget forfeit with the key hook,
each requeueing core `c`'s current thread. -/
theorem yieldChargeOnCore_runQueueWindowStage {st st' : SystemState} {c : Concurrency.CoreId}
    {tid : SeLe4n.ThreadId} (h : yieldChargeOnCore st c tid = .ok st')
    (hCur : st.scheduler.currentOnCore c = some tid) (hH : st.currentContextPlaceableOnCore c) :
    SystemState.RunQueueWindowStage (.preempt c) st st' := by
  unfold yieldChargeOnCore at h
  split at h
  · cases h
  · rename_i tcb hTcb _
    split at h
    · rw [Except.ok.injEq] at h; subst h
      exact sliceExpireOnCore_runQueueWindowStage st c tid tcb hTcb hCur
    all_goals
      rename_i hBd
      split at h
      · rename_i sc hSc _
        rw [Except.ok.injEq] at h; subst h
        have hP := hH tid tcb _ sc hCur hTcb (by rw [hBd]; rfl) hSc
        exact (spendBudgetOnCore_runQueueWindowStage st c tid _ sc hSc _ _ hCur
          ⟨by rw [hP.1]; rfl, hP.2.2⟩).trans
          ((markKeyChangeFor_runQueueStage _ _ _).window (.preempt c))
      · cases h

/-- The yield: the charge opens core `c`'s scheduling point, the reschedule
closes it — a kernel entry. -/
theorem yieldOnCore_runQueueEntryStage {st st' : SystemState} {c : Concurrency.CoreId}
    (h : yieldOnCore st c = .ok st') (hH : st.currentContextPlaceableOnCore c) :
    SystemState.RunQueueEntryStage st st' := by
  unfold yieldOnCore at h
  split at h
  · cases h
  · rename_i tid hCur
    split at h
    · cases h
    · rename_i hC
      exact (yieldChargeOnCore_runQueueWindowStage hC hCur hH).dispatch
        (scheduleEffectiveOnCore_runQueueDispatchStage h)

/-- A replenishment wakes only a runnable thread: the target test asks it. -/
theorem replenishWakeTarget_runnable {stPre refilled : SystemState}
    {scId : SeLe4n.SchedContextId} {tid : SeLe4n.ThreadId}
    (h : replenishWakeTarget stPre refilled scId = some tid) : refilled.runnable tid := by
  unfold replenishWakeTarget at h
  dsimp only at h
  have key : ∀ o : Option SeLe4n.ThreadId,
      o.filter (fun t => (refilled.getTcb? t).any TCB.isRunnable) = some tid →
      refilled.runnable tid := by
    intro o ho
    obtain ⟨-, hp⟩ := Option.filter_eq_some_iff.mp ho
    cases hT : refilled.getTcb? tid with
    | none => rw [hT] at hp; cases hp
    | some x =>
      rw [hT] at hp
      exact ⟨x, hT, TCB.runnable_of_isRunnable (by simpa using hp)⟩
  repeat' split at h
  all_goals first | cases h | exact key _ h

/-- One due replenishment: the refill and, for a runnable thread it makes
eligible and no core runs, the wake, under the refill's key hook — a frame stage
off the refilled context (WS-ZA ZA6.4), which the drain's placement closes. -/
theorem processOneReplenishmentOnCore_runQueueFrameStage (st : SystemState)
    (c : Concurrency.CoreId) (scId : SeLe4n.SchedContextId) (now : UInt64) :
    SystemState.RunQueueFrameStage (· = scId) st (processOneReplenishmentOnCore st c scId now) := by
  have hRefill : SystemState.RunQueueFrameStage (· = scId) st (refillSchedContext st scId now) := by
    unfold refillSchedContext
    exact updateSchedContext_runQueueFrameStage _ _ _ (fun sc => refillRecord_release sc now)
  unfold processOneReplenishmentOnCore
  refine SystemState.RunQueueFrameStage.trans ?_
    (SystemState.RunQueueStage.toFrame (markRefillKeyChange_runQueueStage _ _ _) _)
  unfold refillWakeOnCore
  dsimp only
  split
  · rename_i tid hW
    split
    · exact hRefill
    · rename_i hRun
      refine hRefill.trans (SystemState.RunQueueStage.toFrame
        ((wakeThread_runQueueStage _ _ c
          (runningOnSomeCore_eq_false_currentOnCore_ne (Bool.eq_false_iff.mpr hRun))
          (replenishWakeTarget_runnable hW).activeAt).trans ?_) _)
      exact RunQueueStage.of_frame rfl rfl rfl
  · exact hRefill

/-- One pass of the drain: core `c`'s head context, refilled and placed again.
The head is queued on `c`, so it is bound (`releaseQueuedBound`) and free for
`c`; the refill keeps it well formed and bound. -/
theorem drainPass_runQueueStage (s : SystemState) (c : Concurrency.CoreId)
    (x : SeLe4n.SchedContextId) (now : UInt64) (h0 : s.scheduler.releaseHeadOnCore c ≠ 0)
    (hx : ReleaseChain.decode (s.scheduler.releaseHeadOnCore c) = x) :
    RunQueueStage s ((processOneReplenishmentOnCore s c x now).releasePlace c x) := by
  refine SystemState.RunQueueFrameStage.closePlace
    (processOneReplenishmentOnCore_runQueueFrameStage s c x now)
    (fun S hs hI _ hQ hS _ => ?_)
  have hq : s.releaseQueuedOn c x = true := ((hQ c).queued x).mpr (hx ▸ releaseHead_mem (hQ c) h0)
  obtain ⟨b, hb, hbd⟩ := hS.2.2 c _ hs ((hQ c).mem_of_queued hq)
  have hA := processOneReplenishmentOnCore_releaseStateAgree s c x now hI
  refine SystemState.closePlace_facts_bound (u := (b.releaseReadyHead now))
    ?_ (releaseReadyHead_preserves_schedContextWellFormed _ _ (hS.1 x b hs hb))
    (by rw [refilledSchedContext_boundThread]; exact hbd) ?_
  · rw [processOneReplenishmentOnCore_getSchedContext? s c x now hI, refillSchedContext,
      SystemState.updateSchedContext_getSchedContext?_self _ _ _ hI, hb]
    rfl
  · have hq' : (processOneReplenishmentOnCore s c x now).releaseQueuedOn c x = true := by
      rw [hA.1.queuedOn c]; exact hq
    unfold SystemState.releaseFreeFor
    rw [SystemState.releaseCoreOf_of_queuedOn hq']
    simp

/-- The replenishment drain: each pass refills core `c`'s head and places it
again, a stage. -/
theorem processReplenishmentsDueOnCore_runQueueStage (st : SystemState) (c : Concurrency.CoreId)
    (now : UInt64) : RunQueueStage st (processReplenishmentsDueOnCore st c now) := by
  unfold processReplenishmentsDueOnCore
  exact drainDueOnCore_induction_pass (RunQueueStage st) c now
    (fun s x h h0 hx => h.trans (drainPass_runQueueStage s c x now h0 hx)) _ st
    (RunQueueStage.refl st)

/-- The per-core timer tick: the diagnostic clear, the replenishment drain, the
charge, and the reschedule or the local reschedule decision.  A charge that
preempts opens core `c`'s scheduling point and the reschedule closes it, so the
tick is a kernel entry. -/
theorem timerTickOnCore_runQueueEntryStage (st : SystemState) (c : Concurrency.CoreId)
    (hH : (timerTickOnCorePrepared st c).currentContextPlaceableOnCore c) :
    SystemState.RunQueueEntryStage st (timerTickOnCore st c) := by
  have hP : RunQueueStage st (timerTickOnCorePrepared st c) :=
    (RunQueueStage.of_frame (st := st)
      (st' := { st with scheduler := st.scheduler.setLastTimeoutErrorsOnCore c [] })
      rfl rfl rfl).trans
      (processReplenishmentsDueOnCore_runQueueStage
      { st with scheduler := st.scheduler.setLastTimeoutErrorsOnCore c [] } c st.machine.timer)
  have hR : ∀ s, RunQueueStage st s →
      SystemState.RunQueueEntryStage st (rescheduleIfPendingOnCore s c) := fun s hs => by
    unfold rescheduleIfPendingOnCore
    split
    · exact hs.entry.trans (handleRescheduleSgiOnCore_runQueueEntryStage
        (handleRescheduleSgiOnCore_eq_state s c))
    · exact hs.entry
  rcases timerTickOnCore_cases st c with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨tid, tcb, hTcb, st3, hCur, hB, h⟩ |
      ⟨tid, tcb, hTcb, st3, hCur, hB, h⟩ <;> rw [h]
  · exact hR _ hP
  · exact hR _ hP
  · exact hP.entry.trans ((timerTickBudgetOnCore_runQueueWindowStage hB hCur hH).dispatch
      (scheduleEffectiveOnCore_runQueueDispatchStage (scheduleEffectiveOnCore_eq_state st3 c)))
  · exact hR _ (hP.trans (timerTickBudgetOnCore_runQueueStage_of_not_preempted hB))

/-- The live `.untypedRetype` arm: the carve. -/
theorem untypedRetypeFromCap_runQueueStage {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {srcAddr : SeLe4n.CPtr} {root? : Option SeLe4n.CPtr}
    {args? : Except KernelError SeLe4n.Kernel.Architecture.SyscallArgDecode.UntypedRetypeArgs}
    {st st' : SystemState} (hReady : st.retypeReady)
    (h : untypedRetypeFromCap tid ec srcAddr root? args? st = .ok ((), st')) :
    RunQueueStage st st' :=
  (untypedRetypeFromCap_chain hReady h).rel (P := fun _ => True) RunQueueStage.refl
    (fun h1 h2 => h1.trans h2) (fun _ _ _ => trivial)
    (fun _ hF hC => untypedRetypeObject_runQueueStage hF hC)
    (fun _ _ => RunQueueStage.of_frame rfl rfl rfl) trivial

/-- The per-core context unbind: the single-core unbind's state
(`schedContextUnbindOnCore_ok`). -/
theorem schedContextUnbindOnCore_runQueueEntryStage {vScId : SeLe4n.ValidObjId}
    {ec : Concurrency.CoreId} {st st' : SystemState}
    {sgi? : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (h : SchedContextOps.schedContextUnbindOnCore vScId ec st = .ok (st', sgi?)) :
    SystemState.RunQueueEntryStage st st' :=
  SchedContextOps.schedContextUnbind_runQueueEntryStage vScId st st'
    (SchedContextOps.schedContextUnbindOnCore_ok h).2.1

/-! ## The yieldTo invocation (WS-ZA ZA6.29) -/

/-- **The resume's placement of a bound context is a stage**: free for core
`c`, the context is placed by its refills (`closePlace`); held on another core's
queue, the placement writes nothing. -/
theorem releasePlace_runQueueStage_of_bound (X : SystemState) (c : Concurrency.CoreId)
    (s : SeLe4n.SchedContextId) {u : SchedContext} (hXs : X.getSchedContext? s = some u)
    (hB : u.boundThread.isSome = true) : RunQueueStage X (X.releasePlace c s) := by
  cases hF : X.releaseFreeFor c s
  · rw [SystemState.releasePlace_of_not_free hF]; exact .refl X
  · exact SystemState.RunQueueFrameStage.closePlace ((RunQueueStage.refl X).toFrame _)
      fun S hs _ _ _ hS _ => SystemState.closePlace_facts_bound hXs (hS.1 s u hs hXs) hB hF

/-- **The unlinked branch's requeue is a kernel entry**: a target running on its
home core is left; any other leaves its home core's queue and joins its band's
head there, current on no core because a current thread is homed on the core it
runs on. -/
theorem yieldToRequeue_runQueueEntryStage (st : SystemState) (home : Concurrency.CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) (hRun : st.runnable t)
    (hHome : st.homedOn t home) :
    SystemState.RunQueueEntryStage st (SchedContextOps.yieldToRequeue st home t p) := by
  unfold SchedContextOps.yieldToRequeue
  split
  · exact (RunQueueStage.refl st).entry
  · rename_i hNot
    have hR := RunQueueStage.runRemoveOnCore st home t
    refine SystemState.RunQueueEntryStage.of_cond ((hR.1.trans
      (SystemState.RunQueueLinkStage.runEnqueueHeadOnCore _ home t p)).trans
      (SystemState.RunQueueStage.markReschedulePendingOnCore _ home).1) fun d => ?_
    refine (RunQueueStage.then_enqueueHead (p := p) hR ?_ hRun ?_).trans
      (SystemState.RunQueueStage.markReschedulePendingOnCore _ home)
    · intro c' hc'
      have h' : st.scheduler.currentOnCore c' = some t := by
        simpa only [SchedulerState.currentOnCore, SystemState.runRemoveOnCore_current] using hc'
      obtain ⟨x, hx, -⟩ := hRun
      have he : c' = home := (d.currentHome c' t h' x hx).symm.trans (hHome x hx)
      exact hNot (he ▸ h')
    · exact (SystemState.StateMono.of_agreeOffRunLinks
        (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks st home t)).homedOn hRun.activeAt hHome

/-- **The linked branch is a kernel entry that links its caller alone**: the
link set with both ends clear (`setYieldLink_runQueueEntryStageOn`), the target
off core `c`'s queue, the caller off `c`'s slot and at its band's head, the
target at its band's head — each current on no core when enqueued, the caller
having left its slot and the target homed on `c` — and `c`'s reschedule. -/
theorem yieldToLink_runQueueEntryStageOn {L : SeLe4n.ObjId → Prop} (st : SystemState)
    (c : Concurrency.CoreId) (s : SeLe4n.SchedContextId) (caller t : SeLe4n.ThreadId)
    (pC pT : SeLe4n.Priority) (hs : s.val ≠ 0) (hL : L caller.toObjId)
    (hCur : st.scheduler.currentOnCore c = some caller)
    (hRun : st.runnable t) (hHome : st.homedOn t c)
    (hClear : st.objects.invExt → ∃ sc x, st.getSchedContext? s = some sc ∧
      sc.yieldFromCode = 0 ∧ st.getTcb? caller = some x ∧ x.yieldToCode = 0) :
    SystemState.RunQueueEntryStageOn L st (SchedContextOps.yieldToLink st c s caller t pC pT) := by
  refine SystemState.RunQueueEntryStageOn.of_invExt fun hInv => ?_
  have hc : caller.val ≠ 0 := fun e =>
    SeLe4n.ThreadId.ofLinkCode_ne_reserved (st.scheduler.currentCode.get c)
      (show st.scheduler.currentOnCore c = some ⟨0⟩ by
        have e' := (SeLe4n.ThreadId.val_eq_zero_iff _).mp e
        rw [hCur]; rcases caller with ⟨w⟩; dsimp only at e'; subst e'; rfl)
  have hY := SystemState.setYieldLink_runQueueEntryStageOn st s caller hs hc hL hClear
  have hM : SystemState.StateMono st (setYieldLink st s caller) :=
    SystemState.StateMono.of_stateFields fun u =>
      (SystemState.setYieldLink_objectsAgreeOffYield st s caller hInv).getTcb?_map _ (t := u)
  have hSch := SystemState.setYieldLink_scheduler st s caller
  have hE := handleRescheduleSgiOnCore_runQueueEntryStage
    (SchedContextOps.yieldToLink_sgi st c s caller t pC pT)
  unfold SchedContextOps.yieldToLink at hE ⊢
  unfold SchedContextOps.yieldToLinkPrefix at hE ⊢
  generalize setYieldLink st s caller = S at hY hM hSch hE ⊢
  have hCurS : S.scheduler.currentOnCore c = some caller := by rw [hSch]; exact hCur
  have hRunS : S.runnable t := hM.runnable hRun
  have hHomeS : S.homedOn t c := hM.homedOn hRun.activeAt hHome
  have hR := RunQueueStage.runRemoveOnCore S c t
  have hD := RunQueueStage.runDescheduleOnCore (S.runRemoveOnCore c t) c caller
  have hCur1 : (S.runRemoveOnCore c t).scheduler.currentOnCore c = some caller := by
    simpa only [SchedulerState.currentOnCore, SystemState.runRemoveOnCore_current] using hCurS
  have hCur2 := SystemState.runDescheduleOnCore_currentOnCore_of_current _ c caller hCur1
  have hM2 : SystemState.StateMono S ((S.runRemoveOnCore c t).runDescheduleOnCore c caller) :=
    (SystemState.StateMono.of_agreeOffRunLinks
      (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks S c t)).trans
      (SystemState.StateMono.of_agreeOffRunLinks
        (SystemState.runDescheduleOnCore_objectsAgreeOffRunLinks _ c caller))
  have hM3 : SystemState.StateMono S
      (((S.runRemoveOnCore c t).runDescheduleOnCore c caller).runEnqueueHeadOnCore c caller pC) :=
    hM2.trans (SystemState.StateMono.of_agreeOffRunLinks
      (SystemState.runEnqueueHeadOnCore_objectsAgreeOffRunLinks _ c caller pC))
  refine hY.trans ((SystemState.RunQueueEntryStage.trans ?_ hE).toOn L)
  refine SystemState.RunQueueEntryStage.of_cond (((hR.1.trans hD.1).trans
    (SystemState.RunQueueLinkStage.runEnqueueHeadOnCore _ c caller pC)).trans
    (SystemState.RunQueueLinkStage.runEnqueueHeadOnCore _ c t pT)) fun d => ?_
  have hRunC : S.runnable caller := d.runnable hCurS
  have h3 := RunQueueStage.then_enqueueHead (p := pC) (hR.trans hD) (t := caller)
    (fun c' h => by
      rw [hCur2] at h
      split at h
      · cases h
      · rename_i hc
        apply hc
        have h' : S.scheduler.currentOnCore c' = some caller := by
          simpa only [SchedulerState.currentOnCore, SystemState.runRemoveOnCore_current] using h
        exact (d.current c caller hCurS).2.1 c' h')
    hRunC (hM2.homedOn hRunC.activeAt (d.currentHome c caller hCurS))
  refine RunQueueStage.then_enqueueHead (p := pT) h3 ?_ hRunS (hM3.homedOn hRunS.activeAt hHomeS)
  intro c' h
  rw [SystemState.runEnqueueHeadOnCore_currentOnCore, hCur2] at h
  split at h
  · cases h
  · rename_i hc
    have h' : S.scheduler.currentOnCore c' = some t := by
      simpa only [SchedulerState.currentOnCore, SystemState.runRemoveOnCore_current] using h
    obtain ⟨x, hx, -⟩ := hRunS
    exact hc ((d.currentHome c' t h' x hx).symm.trans (hHomeS x hx))

/-- WS-ZA ZA6.29 (**the yieldTo invocation is a kernel entry that links the
executing core's current thread alone**): the completion of the context's
earlier yield, the resume's placement of the bound context, then the requeue and
the consumed time, the link (which links the caller, current on `c`), or the
consumed time alone. -/
theorem schedContextYieldToOnCore_runQueueEntryStage {s : SeLe4n.SchedContextId}
    {c : Concurrency.CoreId} {st st' : SystemState}
    (h : SchedContextOps.schedContextYieldToOnCore s c st = .ok st') :
    SystemState.RunQueueEntryStageOn (SystemState.currentObjOn st c) st st' := by
  have hs0 := SchedContextOps.schedContextYieldToOnCore_ok_ne_reserved h
  obtain ⟨caller, sc0, t, -, cT0, hCur, hS, hb, hNe, -, hC, -, hY, rfl⟩ :=
    SchedContextOps.schedContextYieldToOnCore_ok h
  refine SystemState.RunQueueEntryStageOn.of_invExt fun hInv => ?_
  have hL : SystemState.currentObjOn st c caller.toObjId := ⟨caller, hCur, rfl⟩
  have hA := SystemState.completeYieldFrom_objectsAgreeOffYield st s hInv
  obtain ⟨u, hu, hub⟩ : ∃ u, (completeYieldFrom st s).getSchedContext? s = some u ∧
      SeLe4n.ThreadId.linkIs u.boundThreadCode t = true := by
    have e := hA.getSchedContext?_map (·.boundThreadCode) (fun _ => rfl) s
    rw [hS] at e
    cases h1 : (completeYieldFrom st s).getSchedContext? s with
    | none => rw [h1] at e; cases e
    | some u => rw [h1] at e; exact ⟨u, rfl, by have e' : u.boundThreadCode = sc0.boundThreadCode := Option.some.inj e; rw [e']; exact hb⟩
  have hP := releasePlace_runQueueStage_of_bound (completeYieldFrom st s)
    (determineTargetCore (completeYieldFrom st s) t) s hu
    (by rw [SchedContext.boundThread, (SeLe4n.ThreadId.ofLinkCode_eq_some_iff _ _).mpr hub]; rfl)
  have hAg := SystemState.releasePlace_agree (completeYieldFrom st s)
    (determineTargetCore (completeYieldFrom st s) t) s
  have hCur2 : ((completeYieldFrom st s).releasePlace
      (determineTargetCore (completeYieldFrom st s) t) s).scheduler.currentOnCore c =
      some caller := by
    rw [(SystemState.releasePlace_releaseOnlyWrite _ _ _).currentOnCore c,
      SystemState.completeYieldFrom_scheduler]
    exact hCur
  have hHome2 : ((completeYieldFrom st s).releasePlace
      (determineTargetCore (completeYieldFrom st s) t) s).homedOn t
      (determineTargetCore (completeYieldFrom st s) t) :=
    fun x hx => homedOn_determineTargetCore _ t x (by rw [← hAg.getTcb? t]; exact hx)
  have hY2 : ∀ x, ((completeYieldFrom st s).releasePlace
      (determineTargetCore (completeYieldFrom st s) t) s).getTcb? caller = some x →
      x.yieldToCode = 0 := fun x hx =>
    SystemState.completeYieldFrom_yieldToCode_zero st s hInv caller
      (fun y hy => by rw [hC] at hy; cases hy; exact hY) (by rw [← hAg.getTcb? caller]; exact hx)
  have hF2 : ∀ x, ((completeYieldFrom st s).releasePlace
      (determineTargetCore (completeYieldFrom st s) t) s).getSchedContext? s = some x →
      x.yieldFromCode = 0 := fun x hx => by
    have e := hAg.getSchedContext?_map (·.yieldFromCode) (fun _ => rfl) s
    rw [hx, hu] at e
    have e' : x.yieldFromCode = u.yieldFromCode := Option.some.inj e
    rw [e']
    exact SystemState.completeYieldFrom_yieldFromCode_self st s hInv hu
  refine (((SystemState.completeYieldFrom_runQueueStage st s).trans hP).entry.toOn _).trans ?_
  unfold SchedContextOps.yieldToBound
  dsimp only
  generalize determineTargetCore (completeYieldFrom st s) t = home at hCur2 hHome2 hY2 hF2 ⊢
  generalize (completeYieldFrom st s).releasePlace home s = st2 at hCur2 hHome2 hY2 hF2 ⊢
  have hSet : ∀ X : SystemState,
      SystemState.RunQueueEntryStageOn (SystemState.currentObjOn st c) X (setConsumed X s caller true) :=
    fun X => (SystemState.setConsumed_runQueueStage X s caller).entry.toOn _
  split
  · exact hSet _
  · rename_i tT hT
    split
    · exact hSet _
    · rename_i cT hCT
      split
      · exact hSet _
      · rename_i sc hSc
        split
        · rename_i hSched
          simp only [Bool.and_eq_true] at hSched
          have hRunT : st2.runnable t := ⟨tT, hT, TCB.runnable_of_isRunnable hSched.1.1⟩
          split
          · exact ((yieldToRequeue_runQueueEntryStage st2 home t _ hRunT hHome2).toOn _).trans
              (hSet _)
          · rename_i hLink
            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or,
              Classical.not_not] at hLink
            have hc : home = c := Fin.ext hLink.1
            subst hc
            exact yieldToLink_runQueueEntryStageOn st2 home s caller t _ _ hs0 hL hCur2 hRunT
              hHome2 (fun _ => ⟨sc, cT, hSc, hF2 sc hSc, hCT, hY2 cT hCT⟩)
        · exact hSet _

/-- The requeue writes run-queue links and core `home`'s flag alone: every
thread keeps its state fields. -/
theorem yieldToRequeue_stateMono (S : SystemState) (home : Concurrency.CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    SystemState.StateMono S (SchedContextOps.yieldToRequeue S home t p) := by
  unfold SchedContextOps.yieldToRequeue
  split
  · exact .refl S
  · exact ((SystemState.StateMono.of_agreeOffRunLinks
      (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks S home t)).trans
      (SystemState.StateMono.of_agreeOffRunLinks
        (SystemState.runEnqueueHeadOnCore_objectsAgreeOffRunLinks _ home t p))).trans
      (SystemState.StateMono.of_getTcb fun _ => rfl)

/-- The requeue keeps the link invariants. -/
theorem yieldToRequeue_links (S : SystemState) (home : Concurrency.CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (hI : S.objects.invExt) (hR : S.runQueueRefined) :
    (SchedContextOps.yieldToRequeue S home t p).objects.invExt ∧
      (SchedContextOps.yieldToRequeue S home t p).runQueueRefined := by
  unfold SchedContextOps.yieldToRequeue
  split
  · exact ⟨hI, hR⟩
  · exact (((RunQueueStage.runRemoveOnCore S home t).1.trans
      (SystemState.RunQueueLinkStage.runEnqueueHeadOnCore _ home t p)).trans
      (SystemState.RunQueueStage.markReschedulePendingOnCore _ home).1).links hI hR

/-- The link's set writes the two link ends alone: it keeps the link
invariants. -/
theorem setYieldLink_links (st : SystemState) (s : SeLe4n.SchedContextId)
    (caller : SeLe4n.ThreadId) (hI : st.objects.invExt) (hR : st.runQueueRefined) :
    (setYieldLink st s caller).objects.invExt ∧ (setYieldLink st s caller).runQueueRefined := by
  have hA := SystemState.setYieldLink_objectsAgreeOffYield st s caller hI
  have hS := SystemState.setYieldLink_scheduler st s caller
  have hL : ∀ c t, (setYieldLink st s caller).runLinkOn c t = st.runLinkOn c t := by
    intro c t
    have e := hA.getTcb?_map (fun x => x.runLinkOn c) (t := t)
    unfold SystemState.runLinkOn
    cases h1 : (setYieldLink st s caller).getTcb? t <;> cases h2 : st.getTcb? t <;>
      rw [h1, h2] at e <;> first | rfl | cases e | exact Option.some.inj e
  exact ⟨SchedContextOps.setYieldLink_objects_invExt st s caller hI,
    SystemState.runQueueRefined_of_frame hL (by rw [hS]) (by rw [hS]) hR⟩

/-- The linked branch's writes before its scheduling point keep the link
invariants and every thread's state fields. -/
theorem yieldToLinkPrefix_links (st : SystemState) (c : Concurrency.CoreId)
    (s : SeLe4n.SchedContextId) (caller t : SeLe4n.ThreadId) (pC pT : SeLe4n.Priority)
    (hI : st.objects.invExt) (hR : st.runQueueRefined) :
    ((SchedContextOps.yieldToLinkPrefix st c s caller t pC pT).objects.invExt ∧
      (SchedContextOps.yieldToLinkPrefix st c s caller t pC pT).runQueueRefined) ∧
    SystemState.StateMono st (SchedContextOps.yieldToLinkPrefix st c s caller t pC pT) := by
  have hY := setYieldLink_links st s caller hI hR
  have hM : SystemState.StateMono st (setYieldLink st s caller) :=
    SystemState.StateMono.of_stateFields fun u =>
      (SystemState.setYieldLink_objectsAgreeOffYield st s caller hI).getTcb?_map _ (t := u)
  unfold SchedContextOps.yieldToLinkPrefix
  generalize setYieldLink st s caller = Y at hY hM
  refine ⟨((((RunQueueStage.runRemoveOnCore Y c t).1.trans
    (RunQueueStage.runDescheduleOnCore _ c caller).1).trans
    (SystemState.RunQueueLinkStage.runEnqueueHeadOnCore _ c caller pC)).trans
    (SystemState.RunQueueLinkStage.runEnqueueHeadOnCore _ c t pT)).links hY.1 hY.2, ?_⟩
  exact hM.trans ((((SystemState.StateMono.of_agreeOffRunLinks
    (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks Y c t)).trans
    (SystemState.StateMono.of_agreeOffRunLinks
      (SystemState.runDescheduleOnCore_objectsAgreeOffRunLinks _ c caller))).trans
    (SystemState.StateMono.of_agreeOffRunLinks
      (SystemState.runEnqueueHeadOnCore_objectsAgreeOffRunLinks _ c caller pC))).trans
    (SystemState.StateMono.of_agreeOffRunLinks
      (SystemState.runEnqueueHeadOnCore_objectsAgreeOffRunLinks _ c t pT)))

/-- The fault retire keeps the thread a TCB in the state it was in. -/
theorem retirePendingFaultForResume_getTcb?_threadState {st : SystemState}
    {t : SeLe4n.ThreadId} {x : TCB} (hInv : st.objects.invExt) (hT : st.getTcb? t = some x) :
    ∃ y, (retirePendingFaultForResume st t).getTcb? t = some y ∧
      y.threadState = x.threadState := by
  unfold retirePendingFaultForResume
  rw [hT]
  dsimp only
  split
  · split
    · unfold discardPendingFault
      rw [SystemState.updateTcb_getTcb?_self _ _ _ hInv, hT]
      exact ⟨_, rfl, rfl⟩
    · unfold applyFaultRestart
      rw [SystemState.updateTcb_getTcb?_self _ _ _ hInv, hT]
      exact ⟨_, rfl, rfl⟩
  · exact ⟨x, hT, rfl⟩

/-- **The resume of an `Inactive` thread is never refused**: it checks only
that the target is an `Inactive` TCB, and its inline reschedule never refuses
(`handleRescheduleSgiOnCore_eq_state`). -/
theorem resumeThreadOnCore_ok_of_inactive {st : SystemState} {vtid : SeLe4n.ValidThreadId}
    {e : Concurrency.CoreId} {t : TCB} (hT : st.getTcb? vtid.val = some t) (hI : t.threadState = .Inactive) :
    ∃ r, resumeThreadOnCore st vtid e = .ok r := by
  unfold resumeThreadOnCore
  dsimp only
  rw [hT]
  simp only [hI, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  split
  · split
    · rw [handleRescheduleSgiOnCore_eq_state]; exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- **The restart's cancel leaves a thread the resume admits** (seL4-MCS's
`restart`: `cancelIPC`, then `setThreadState(Restart)` and the resume, which
cannot fail): the cancel keeps a blocked, non-`Inactive` thread a TCB
(`cancelIpcKeepingContexts_victim_runnable`), marks it `Inactive`, and the
fault retire keeps that state, so the resume after them is never refused.  The
restart's fallback for a declined resume is therefore unreachable on every
state the store invariant holds in. -/
theorem restartCancel_resume_ok {st : SystemState} {vtid : SeLe4n.ValidThreadId} {tcb : TCB}
    {e : Concurrency.CoreId} (hInv : st.objects.invExt) (hT : st.getTcb? vtid.val = some tcb)
    (hA : tcb.threadState ≠ .Inactive) :
    ∃ r, resumeThreadOnCore (retirePendingFaultForResume (restartCancel st vtid tcb) vtid.val)
      vtid e = .ok r := by
  obtain ⟨x, hx, -⟩ := cancelIpcKeepingContexts_victim_runnable st vtid.val tcb hInv
    (ValidThreadId.isReserved_false vtid) hT hA
  have h1Inv := cancelIpcKeepingContexts_preserves_objects_invExt st vtid.val tcb hInv
  have hC : (restartCancel st vtid tcb).getTcb? vtid.val =
      some { ({ x with pendingMessage := none, timeoutBudget := none } : TCB) with
        threadState := .Inactive } := by
    unfold restartCancel clearPendingStateValid clearPendingState
    dsimp only
    rw [SystemState.updateTcb_getTcb?_self _ _ _
        (SystemState.updateTcb_preserves_objects_invExt _ _ _ h1Inv),
      SystemState.updateTcb_getTcb?_self _ _ _ h1Inv, hx]
    rfl
  obtain ⟨y, hy, hyS⟩ := retirePendingFaultForResume_getTcb?_threadState
    (restartCancel_preserves_objects_invExt st vtid tcb hInv) hC
  exact resumeThreadOnCore_ok_of_inactive hy hyS

/-- **The restart of a blocked thread is its cancel, its fault retire and its
resume**: the fallback for a declined resume is never taken. -/
theorem restartThreadOnCore_blocked_resumes {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {e : Concurrency.CoreId} {sgi : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    {tcb : TCB} (hInv : st.objects.invExt) (hT : st.getTcb? vtid.val = some tcb)
    (hA : tcb.threadState ≠ .Inactive) (hB : tcb.ipcState ≠ .ready)
    (h : restartThreadOnCore st vtid e = .ok (st', sgi)) :
    resumeThreadOnCore (retirePendingFaultForResume (restartCancel st vtid tcb) vtid.val)
      vtid e = .ok (st', sgi) := by
  obtain ⟨r, hr⟩ := restartCancel_resume_ok (e := e) hInv hT hA
  unfold restartThreadOnCore at h
  rw [hT] at h
  simp only [show (tcb.threadState == .Inactive) = false from beq_eq_false_iff_ne.mpr hA,
    show (tcb.ipcState != .ready) = true from bne_iff_ne.mpr hB, Bool.false_eq_true,
    ↓reduceIte, hr] at h
  rw [hr]; exact h

end SeLe4n.Kernel
