-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.QueueLabels.Timer
import SeLe4n.Kernel.KernelRecords.Dispatch

/-! # The scheduling-context arms keep the full records

WS-WQ WQ3.3.  The run queue shares the wait pair (seL4 MCS's one
`tcbSchedNext`/`tcbSchedPrev` pair), so a run write keeps a thread's record
view — which reads the pair as a wait ring holds it (`TCB.ringHeld`) — only
when no thread it links is on a ring: every neighbour is on a run queue (the
queues agree with the links, `runQueueRefined`) and every thread it enqueues is
on one already or ready in IPC (`TCB.RunPairStep`).  The capability arms that
move a thread between run queues — the context unbind, the configure, the
affinity change and the yield — keep the full records under those premises:
the queues agree at every step (each step is a run-queue stage), and each
thread they enqueue is queued, current or found runnable by the arm's own
check (`currentDequeuedUnique`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- A runnable thread is ready in IPC. -/
theorem ready_of_runnable {st : SystemState} {t : SeLe4n.ThreadId} (h : st.runnable t) :
    ∀ x, st.objects[t.toObjId]? = some (.tcb x) → x.ipcState = .ready := fun x hx => by
  obtain ⟨y, hy, hr⟩ := h
  rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp hy] at hx
  cases hx
  exact hr.1

/-- A thread ready in IPC stays so across a records frame: the record view
holds the IPC state. -/
theorem RecordsFrame.ready_after {st s : SystemState} (F : RecordsFrame st s)
    {t : SeLe4n.ThreadId}
    (h : ∀ x, st.objects[t.toObjId]? = some (.tcb x) → x.ipcState = .ready) :
    ∀ x, s.objects[t.toObjId]? = some (.tcb x) → x.ipcState = .ready := fun x hx => by
  obtain ⟨y, hy, hv⟩ := F.getTcb?_view ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hx)
  have e : y.ipcState = x.ipcState := congrArg TcbRecordView.ipc hv
  rw [← e]
  exact h y ((SystemState.getTcb?_eq_some_iff _ _ _).mp hy)

/-- The unbind's run-queue stage on a state the records and the queues reach
from `st`: a queued thread is runnable there, so its requeue is a run write; a
thread that was current is runnable, so its enqueue is one. -/
theorem RecordsFrame.schedContextUnbindQueueStage_of_stage {P : SeLe4n.SchedContextId → Prop}
    {st X : SystemState} (home : CoreId) (tid : SeLe4n.ThreadId) (p : SeLe4n.Priority)
    (w : Bool) (hInv : st.objects.invExt) (hR : st.runQueueRefined)
    (hD : st.currentDequeuedUnique) (F : RecordsFrame st X)
    (S : SystemState.RunQueueFrameStage P st X) (hW : w = true → st.runnable tid) :
    RecordsFrame st (SchedContextOps.schedContextUnbindQueueStage X home tid p w) := by
  have hRX := (S.1.links hInv hR).2
  have hDX := S.2.1 none hInv hR hRX hD
  refine F.trans ?_
  unfold SchedContextOps.schedContextUnbindQueueStage
  split
  · rename_i hq
    exact RecordsFrame.runRequeueOnCore _ _ _ _ hRX
      (ready_of_runnable (hDX.queuedRunnable _ _ hq)) F.invExt
  · split
    · rename_i _ hw
      exact (RecordsFrame.runEnqueueOnCore _ _ _ _ (hRX _)
        (fun x hx => .inr (F.ready_after (ready_of_runnable (hW hw)) x hx)) F.invExt).andThen
        fun h => RecordsFrame.markReschedulePendingOnCore _ _ h
    · exact RecordsFrame.refl F.invExt

/-- **The context unbind keeps the records**: the current slot cleared, the
context and the thread's binding rewritten in place, the run-queue stage on
that state, the purge and the key hooks. -/
theorem RecordsFrame.schedContextUnbind_of_dequeued {vScId : SeLe4n.ValidObjId}
    {st st' : SystemState} (hInv : st.objects.invExt) (hR : st.runQueueRefined)
    (hD : st.currentDequeuedUnique)
    (hStep : SchedContextOps.schedContextUnbind vScId st = .ok ((), st')) :
    RecordsFrame st st' := by
  unfold SchedContextOps.schedContextUnbind at hStep
  split at hStep
  · rename_i sc hSc _
    have hScRaw := (SystemState.getSchedContext?_eq_some_iff st
      (SeLe4n.SchedContextId.ofObjId vScId.val) sc).mp hSc
    split at hStep
    · contradiction
    · rename_i tid hBound
      split at hStep
      · rename_i tcb hTcb
        dsimp only [] at hStep
        cases hStep
        have hVac : SystemState.RunQueueStage st { st with scheduler := match runningCoreOf? st tid with
            | some r => (st.scheduler.setCurrentOnCore r none).markReschedulePendingOnCore r
            | none => st.scheduler } :=
          SystemState.RunQueueStage.of_frame_vacate rfl (by split <;> rfl) (by split <;> rfl)
            (fun c y h' => by
              revert h'; split
              · rename_i r _; intro h'
                by_cases hrc : r = c
                · subst hrc; simp at h'
                · rwa [SchedulerState.markReschedulePendingOnCore_currentOnCore,
                    SchedulerState.setCurrentOnCore_currentOnCore_ne _ _ _ _ hrc] at h'
              · exact id)
        refine RecordsFrame.chain ?_ (fun h => RecordsFrame.markKeyChangeFor _ _ _ h) hInv
        refine RecordsFrame.chain ?_ (fun h => RecordsFrame.markCandidacyGainFor _ _ _ h)
        refine RecordsFrame.chain ?_ (fun h => RecordsFrame.purgeReplenishment _ _ h)
        intro _
        refine RecordsFrame.schedContextUnbindQueueStage_of_stage (P := (· = SeLe4n.SchedContextId.ofObjId vScId.val)) _ _ _ _
          hInv hR hD ?_ ?_ ?_
        · refine RecordsFrame.chain (RecordsFrame.chain (RecordsFrame.withScheduler _ _)
            fun h => RecordsFrame.rewriteObject _ h ?_) (fun h =>
              RecordsFrame.updateTcb _ _ h fun _ => rfl) hInv
          exact Eq.trans rfl (congrArg recordViewOf hScRaw).symm
        · refine SystemState.RunQueueFrameStage.trans (st' := SystemState.rewriteObject _ _ _ _) ?_
            (SystemState.RunQueueStage.toFrame (SystemState.RunQueueStage.updateTcb _ _
              (f := fun t => { t with scBindingScCode := 0, scBindingOwnerCode := 0 })
              (by intro _ _; rfl)) _)
          refine SystemState.RunQueueFrameStage.trans
            (st' := { st with scheduler := match runningCoreOf? st tid with
              | some r => (st.scheduler.setCurrentOnCore r none).markReschedulePendingOnCore r
              | none => st.scheduler })
            (SystemState.RunQueueStage.toFrame hVac _) ?_
          exact SystemState.RunQueueFrameStage.insert rfl rfl rfl
            (fun c => by dsimp only; rw [show st.objects[vScId.val]? = _ from hScRaw]; rfl)
            (SystemState.objStateMono_nonTcb
              (by dsimp only; rw [show st.objects[vScId.val]? = _ from hScRaw]; rfl) rfl)
            (hR := fun _ => by rw [show st.objects[vScId.val]? = _ from hScRaw]; rfl)
            (hY := by rw [show st.objects[vScId.val]? = _ from hScRaw]; rfl)
        · intro hw
          obtain ⟨r, hRC⟩ := Option.isSome_iff_exists.mp hw
          exact hD.runnable (runningCoreOf?_some_currentOnCore hRC)
      · dsimp only [] at hStep
        cases hStep
        refine (RecordsFrame.chain ?_ (RecordsFrame.purgeReplenishment _ _) hInv)
        exact RecordsFrame.rewriteObject_schedContext hSc _ _
  · cases hStep

theorem RecordsFrame.schedContextUnbindOnCore_of_dequeued {vScId : SeLe4n.ValidObjId}
    {ec : CoreId} {st st' : SystemState} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (h : SchedContextOps.schedContextUnbindOnCore vScId ec st = .ok (st', sgi?)) :
    RecordsFrame st st' :=
  RecordsFrame.schedContextUnbind_of_dequeued hInv hR hD
    (SchedContextOps.schedContextUnbindOnCore_ok h).2.1

/-- **`SchedContext_Unbind` keeps the records**: the thread unbind, then the
notification unbind and the reply-stack unlink. -/
theorem RecordsFrame.schedContextUnbindAllOnCore_of_dequeued {vScId : SeLe4n.ValidObjId}
    {ec : CoreId} {st st' : SystemState} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (h : SchedContextOps.schedContextUnbindAllOnCore vScId ec st = .ok (st', sgi?)) :
    RecordsFrame st st' := by
  obtain ⟨stU, hU | ⟨-, hU, -⟩, rfl⟩ := SchedContextOps.schedContextUnbindAllOnCore_ok h
  · obtain ⟨rfl, -⟩ := hU
    have F := RecordsFrame.unbindSchedContextNotification _
      (SeLe4n.SchedContextId.ofObjId vScId.val) hInv
    exact F.trans (RecordsFrame.schedContextUnbindReply _ _ F.invExt)
  · have F := RecordsFrame.schedContextUnbindOnCore_of_dequeued hInv hR hD hU
    have F2 := RecordsFrame.unbindSchedContextNotification _
      (SeLe4n.SchedContextId.ofObjId vScId.val) F.invExt
    exact F.trans (F2.trans (RecordsFrame.schedContextUnbindReply _ _ F2.invExt))

/-- **`SchedContext_UnbindObject` keeps the records** on a thread. -/
theorem RecordsFrame.schedContextUnbindThreadObjectOnCore_of_dequeued
    {vScId : SeLe4n.ValidObjId} {tid : SeLe4n.ThreadId} {ec : CoreId} {st st' : SystemState}
    {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (h : SchedContextOps.schedContextUnbindThreadObjectOnCore vScId tid ec st = .ok (st', sgi?)) :
    RecordsFrame st st' :=
  RecordsFrame.schedContextUnbindOnCore_of_dequeued hInv hR hD
    (SchedContextOps.schedContextUnbindThreadObjectOnCore_ok h)

/-! ### The configure -/

/-- The configure's resume tail over queues that agree with the links: the
removal of a queued thread, or the enqueue of a parked thread the placement
check found runnable. -/
theorem RecordsFrame.configureResumeBound_of_refined (X : SystemState) (t : SeLe4n.ThreadId)
    (sc : SchedContext) (hI : X.objects.invExt) (hR : X.runQueueRefined) :
    RecordsFrame X (SchedContextOps.configureResumeBound X t sc) := by
  unfold SchedContextOps.configureResumeBound
  dsimp only
  split
  · split
    · exact RecordsFrame.refl hI
    · exact RecordsFrame.runRemoveOnCore _ _ _ (hR _) hI
  · split
    · rename_i tcb hT
      split
      · rename_i hP
        exact (RecordsFrame.runEnqueueOnCore _ _ _ _ (hR _) (fun x hx => .inr
          (ready_of_runnable (bindPlacesParkedThread_runnable hP hT) x hx)) hI).andThen
          fun h => RecordsFrame.markReschedulePendingOnCore _ _ h
      · split
        · exact RecordsFrame.markReschedulePendingOnCore _ _ hI
        · exact RecordsFrame.refl hI
    · exact RecordsFrame.refl hI

/-- **The configure keeps the records**: the purge, the store, the placement,
the candidacy hook and the resume tail, each over queues that agree with the
links (`schedContextConfigure_storeStage`). -/
theorem RecordsFrame.schedContextConfigure_of_refined {vScId : SeLe4n.ValidObjId}
    {budget period : UInt64} {extraRefills badge flags : UInt64} {st st' : SystemState}
    (hInv : st.objects.invExt) (hR : st.runQueueRefined)
    (h : SchedContextOps.schedContextConfigure vScId budget period extraRefills badge flags st =
      .ok ((), st')) : RecordsFrame st st' := by
  cases hSc : st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vScId.val) with
  | none =>
    unfold SchedContextOps.schedContextConfigure at h
    split at h
    · exact absurd h (by simp)
    · rw [hSc] at h; exact absurd h (by simp)
  | some sc =>
    have hScRaw := (SystemState.getSchedContext?_eq_some_iff st
      (SeLe4n.SchedContextId.ofObjId vScId.val) sc).mp hSc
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
        have Fp := RecordsFrame.purgeReplenishment st ⟨vScId.val.word⟩ hInv
        have F1 : RecordsFrame st stStored := Fp.trans (RecordsFrame.storeObject Fp.invExt hStore
          (by rw [Fp.views]; exact (congrArg recordViewOf hScRaw).symm))
        split at h
        · rw [Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]; exact F1
        · rename_i boundTid hBnd
          have F2 := F1.andThen fun h => RecordsFrame.releasePlace _
            (determineTargetCore st boundTid) ⟨vScId.val.word⟩ h
          split at h
          · rename_i boundTcb _
            rw [Except.ok.injEq, Prod.mk.injEq] at h
            rw [← h.2]
            have F3 := F2.andThen fun h => RecordsFrame.markCandidacyGainFor _ boundTid
              (hasSufficientBudget st boundTcb) h
            have S3 := (K.2 boundTid hBnd).trans (markCandidacyGainFor_runQueueStage _ boundTid
              (hasSufficientBudget st boundTcb))
            exact F3.trans (RecordsFrame.configureResumeBound_of_refined _ _ _ F3.invExt
              (S3.1.links hInv hR).2)
          · rw [Except.ok.injEq, Prod.mk.injEq] at h
            rw [← h.2]; exact F2

/-! ### The affinity change -/

/-- An admitted enqueue of a thread queued or ready. -/
theorem RecordsFrame.runEnqueueAdmitted (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (hR : st.runQueueRefinedOnCore c)
    (hT : ∀ x, st.objects[t.toObjId]? = some (.tcb x) →
      x.runCoreCode < SeLe4n.Kernel.Concurrency.numCores ∨ x.ipcState = .ready)
    (hInv : st.objects.invExt) : RecordsFrame st (st.runEnqueueAdmitted c t p) :=
  RecordsFrame.of_runLinkStep (SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks st c t p)
    (SystemState.runEnqueueAdmitted_objectsRunStep p hR hT)
    (SystemState.runEnqueueAdmitted_onlyObjectsSchedulerDiffer st c t p)
    (SystemState.runEnqueueAdmitted_objects_invExt st c t p hInv)

/-- A head enqueue of a thread queued or ready. -/
theorem RecordsFrame.runEnqueueHeadOnCore (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (hR : st.runQueueRefinedOnCore c)
    (hT : ∀ x, st.objects[t.toObjId]? = some (.tcb x) →
      x.runCoreCode < SeLe4n.Kernel.Concurrency.numCores ∨ x.ipcState = .ready)
    (hInv : st.objects.invExt) : RecordsFrame st (st.runEnqueueHeadOnCore c t p) :=
  RecordsFrame.of_runLinkStep (SystemState.runEnqueueHeadOnCore_objectsAgreeOffRunLinks st c t p)
    (SystemState.runEnqueueHeadOnCore_objectsRunStep p hR hT)
    (SystemState.runEnqueueHeadOnCore_onlyObjectsSchedulerDiffer st c t p)
    (SystemState.runEnqueueHeadOnCore_objects_invExt st c t p hInv)

/-- The run-queue migration of a thread queued on its old home, which is
runnable there. -/
theorem RecordsFrame.migrateRunQueueOnAffinityChange_of (Y : SystemState)
    (tid : SeLe4n.ThreadId) (o n : CoreId) (hI : Y.objects.invExt) (hR : Y.runQueueRefined)
    (hT : ∀ x, Y.getTcb? tid = some x → x.runCoreCode = o.val → x.ipcState = .ready) :
    RecordsFrame Y (migrateRunQueueOnAffinityChange Y tid o n) := by
  unfold migrateRunQueueOnAffinityChange
  split
  · exact RecordsFrame.refl hI
  · split
    · exact RecordsFrame.refl hI
    · rename_i tcb hTcb
      split
      · rename_i hC
        have F1 := RecordsFrame.runRemoveOnCore Y o tid (hR o) hI
        have hR1 := ((SystemState.RunQueueStage.runRemoveOnCore Y o tid).1.links hI hR).2
        have hY : ∀ y, Y.objects[tid.toObjId]? = some (.tcb y) → y.ipcState = .ready :=
          fun y hy => by
            have e := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hy
            rw [hTcb] at e
            cases e
            exact hT _ hTcb hC
        have F2 := F1.trans (RecordsFrame.runEnqueueAdmitted _ n tid tcb.priority (hR1 n)
          (fun x hx => .inr (F1.ready_after hY x hx)) F1.invExt)
        exact F2.trans (RecordsFrame.withScheduler _ _ F2.invExt)
      · exact RecordsFrame.refl hI

/-- The requeue of a vacated thread, which was running, so ready. -/
theorem RecordsFrame.requeueVacatedOnNewHome_of (Z : SystemState) (tid : SeLe4n.ThreadId)
    (n : CoreId) (v : Bool) (hI : Z.objects.invExt) (hR : Z.runQueueRefined)
    (hT : v = true → ∀ x, Z.objects[tid.toObjId]? = some (.tcb x) → x.ipcState = .ready) :
    RecordsFrame Z (requeueVacatedOnNewHome Z tid n v) := by
  unfold requeueVacatedOnNewHome
  split
  · rename_i hv
    split
    · rename_i tcb _
      have F := RecordsFrame.runEnqueueOnCore Z n tid tcb.priority (hR n)
        (fun x hx => .inr (hT hv x hx)) hI
      exact F.trans (RecordsFrame.withScheduler _ _ F.invExt)
    · exact RecordsFrame.refl hI
  · exact RecordsFrame.refl hI

/-- The affinity change's run-queue tail: the migration, then the requeue. -/
theorem RecordsFrame.affinityChangeTail {st Y : SystemState} (tid : SeLe4n.ThreadId)
    (o n : CoreId) (v : Bool) (F : RecordsFrame st Y) (hR : Y.runQueueRefined)
    (hTm : ∀ x, Y.getTcb? tid = some x → x.runCoreCode = o.val → x.ipcState = .ready)
    (hTv : v = true → ∀ x, st.objects[tid.toObjId]? = some (.tcb x) → x.ipcState = .ready) :
    RecordsFrame st (requeueVacatedOnNewHome (migrateRunQueueOnAffinityChange Y tid o n) tid n v) := by
  have F2 := F.trans (RecordsFrame.migrateRunQueueOnAffinityChange_of Y tid o n F.invExt hR hTm)
  have hR2 := ((migrateRunQueueOnAffinityChange_runQueueLinkStage Y tid o n).links F.invExt hR).2
  exact F2.trans (RecordsFrame.requeueVacatedOnNewHome_of _ tid n v F2.invExt hR2
    fun hv => F2.ready_after (hTv hv))

/-- **The affinity change keeps the records**: the vacate, the affinity written
in place, the replenishment move and the run-queue tail; the thread it moves
was queued on its old home or running there, so runnable. -/
theorem RecordsFrame.setThreadCpuAffinityWithMigration_of_dequeued {st st' : SystemState}
    {t : SeLe4n.ThreadId} {affinity : Option CoreId} {ec : CoreId}
    {sgi? : Option (CoreId × Concurrency.SgiKind)} (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (h : setThreadCpuAffinityWithMigration st t affinity ec = .ok (st', sgi?)) :
    RecordsFrame st st' := by
  obtain ⟨tcb, stSet, hT, -, -, -, hSet, rfl, -⟩ := setThreadCpuAffinityWithMigration_ok_shape h
  have hV := RecordsFrame.vacateForAffinityChange st t (determineTargetCore st t)
    (affinity.getD Concurrency.bootCoreId) hInv
  unfold setThreadCpuAffinity at hSet
  split at hSet
  · rename_i x hx _
    rw [Except.ok.injEq] at hSet
    subst hSet
    have hxt : x = tcb := by
      rw [vacateForAffinityChange_getTcb?, hT] at hx; exact (Option.some.inj hx).symm
    subst hxt
    have F1 := hV.andThen fun h => RecordsFrame.rewriteObject_tcb hx
      { x with cpuAffinity := affinity } rfl (SystemState.rewriteAdmissible_tcb hx _) h
    have L1 := (vacateForAffinityChange_runQueueLinkStage st t (determineTargetCore st t)
      (affinity.getD Concurrency.bootCoreId)).trans
      (SystemState.RunQueueLinkStage.rewriteObject_tcb (t' := { x with cpuAffinity := affinity })
        hx (fun _ => rfl) (SystemState.rewriteAdmissible_tcb hx _))
    have hR1 := (L1.links hInv hR).2
    have hT1 := SystemState.rewriteObject_tcb_getTcb?_self _ t { x with cpuAffinity := affinity }
      (SystemState.rewriteAdmissible_tcb hx _) hV.invExt
    have hTm : ∀ y, ({ x with cpuAffinity := affinity } : TCB) = y →
        y.runCoreCode = (determineTargetCore st t).val → y.ipcState = .ready := by
      intro y hy hc
      subst hy
      have hq : st.queuedOn (determineTargetCore st t) t = true := by
        unfold SystemState.queuedOn; rw [hT]; simpa using hc
      exact ready_of_runnable (hD.queuedRunnable _ _ hq) x
        ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)
    have hTv : (decide (determineTargetCore st t ≠ affinity.getD Concurrency.bootCoreId ∧
        st.scheduler.currentOnCore (determineTargetCore st t) = some t)) = true →
        ∀ y, st.objects[t.toObjId]? = some (.tcb y) → y.ipcState = .ready := fun hv =>
      ready_of_runnable (hD.runnable (of_decide_eq_true hv).2)
    split
    · exact RecordsFrame.affinityChangeTail t _ _ _
        (F1.andThen fun h => RecordsFrame.migrateSchedContextReplenishment _ _ _ _ h)
        ((migrateSchedContextReplenishment_runQueueStage _ _ _ _).1.links F1.invExt hR1).2
        (fun y hy => hTm y (by
          rw [migrateSchedContextReplenishment_getTcb?, hT1] at hy; exact Option.some.inj hy))
        hTv
    · exact RecordsFrame.affinityChangeTail t _ _ _ F1 hR1
        (fun y hy => hTm y (by rw [hT1] at hy; exact Option.some.inj hy)) hTv
  · cases hSet

theorem RecordsFrame.setThreadCpuAffinityOnCore_of_dequeued {st st' : SystemState}
    {vTarget : SeLe4n.ValidThreadId} {affinity : Option CoreId} {ec : CoreId}
    {sgi? : Option (CoreId × Concurrency.SgiKind)} (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (h : setThreadCpuAffinityOnCore st vTarget affinity ec = .ok (st', sgi?)) :
    RecordsFrame st st' :=
  RecordsFrame.setThreadCpuAffinityWithMigration_of_dequeued hInv hR hD h

/-- **The SchedControl configure keeps the records**: the bound thread's move,
then the configure on the moved state. -/
theorem RecordsFrame.schedControlConfigure_of_dequeued {core : CoreId}
    {vScId : SeLe4n.ValidObjId} {budget period : UInt64} {extraRefills badge flags : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt) (hR : st.runQueueRefined)
    (hD : st.currentDequeuedUnique)
    (h : SchedContextOps.schedControlConfigure core vScId budget period extraRefills badge flags
      st = .ok ((), st')) : RecordsFrame st st' := by
  rcases SchedContextOps.schedControlConfigure_ok_cases h with h | ⟨_, _, _, _, -, -, -, hM, h⟩
  · exact RecordsFrame.schedContextConfigure_of_refined hInv hR h
  · have F := RecordsFrame.setThreadCpuAffinityWithMigration_of_dequeued hInv hR hD hM
    exact F.trans (RecordsFrame.schedContextConfigure_of_refined F.invExt
      ((setThreadCpuAffinityWithMigration_runQueueEntryStage hM).1.links hInv hR).2 h)

/-! ### The yield -/

/-- The unlinked branch's requeue of a ready target. -/
theorem RecordsFrame.yieldToRequeue_of (X : SystemState) (home : CoreId) (t : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (hI : X.objects.invExt) (hR : X.runQueueRefined)
    (hT : ∀ x, X.objects[t.toObjId]? = some (.tcb x) → x.ipcState = .ready) :
    RecordsFrame X (SchedContextOps.yieldToRequeue X home t p) := by
  unfold SchedContextOps.yieldToRequeue
  split
  · exact RecordsFrame.refl hI
  · have F1 := RecordsFrame.runRemoveOnCore X home t (hR home) hI
    have hR1 := ((SystemState.RunQueueStage.runRemoveOnCore X home t).1.links hI hR).2
    have F2 := F1.trans (RecordsFrame.runEnqueueHeadOnCore _ home t p (hR1 home)
      (fun x hx => .inr (F1.ready_after hT x hx)) F1.invExt)
    exact F2.trans (RecordsFrame.markReschedulePendingOnCore _ home F2.invExt)

/-- The linked branch: the link, the target off the queue, the caller off its
slot, both at their bands' heads — the caller running and the target found
runnable, so both ready — and the scheduling point of a core that now runs
nothing. -/
theorem RecordsFrame.yieldToLink_of (X : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (caller t : SeLe4n.ThreadId) (pC pT : SeLe4n.Priority) (hI : X.objects.invExt)
    (hR : X.runQueueRefined) (hCur : X.scheduler.currentOnCore c = some caller)
    (hC : ∀ x, X.objects[caller.toObjId]? = some (.tcb x) → x.ipcState = .ready)
    (hT : ∀ x, X.objects[t.toObjId]? = some (.tcb x) → x.ipcState = .ready) :
    RecordsFrame X (SchedContextOps.yieldToLink X c s caller t pC pT) := by
  unfold SchedContextOps.yieldToLink SchedContextOps.yieldToLinkPrefix
  have L0 := setYieldLink_links X s caller hI hR
  have F0 := RecordsFrame.setYieldLink X s caller hI
  have F1 := F0.trans (RecordsFrame.runRemoveOnCore _ c t (L0.2 c) F0.invExt)
  have R1 := ((SystemState.RunQueueStage.runRemoveOnCore _ c t).1.links F0.invExt L0.2).2
  have F2 := F1.trans (RecordsFrame.runDescheduleOnCore _ c caller (R1 c) F1.invExt)
  have R2 := ((SystemState.RunQueueStage.runDescheduleOnCore _ c caller).1.links F1.invExt R1).2
  have F3 := F2.trans (RecordsFrame.runEnqueueHeadOnCore _ c caller pC (R2 c)
    (fun x hx => .inr (F2.ready_after hC x hx)) F2.invExt)
  have R3 := ((SystemState.RunQueueLinkStage.runEnqueueHeadOnCore _ c caller pC).links
    F2.invExt R2).2
  have F4 := F3.trans (RecordsFrame.runEnqueueHeadOnCore _ c t pT (R3 c)
    (fun x hx => .inr (F3.ready_after hT x hx)) F3.invExt)
  have R4 := ((SystemState.RunQueueLinkStage.runEnqueueHeadOnCore _ c t pT).links
    F3.invExt R3).2
  have hCur1 : ((_root_.SeLe4n.Kernel.setYieldLink X s caller).runRemoveOnCore c t).scheduler.currentOnCore c =
      some caller := by
    unfold SchedulerState.currentOnCore
    rw [SystemState.runRemoveOnCore_current, SystemState.setYieldLink_scheduler]
    exact hCur
  have hNone : (((((_root_.SeLe4n.Kernel.setYieldLink X s caller).runRemoveOnCore c t).runDescheduleOnCore c
      caller).runEnqueueHeadOnCore c caller pC).runEnqueueHeadOnCore c t pT).scheduler.currentOnCore
      c = none := by
    rw [SystemState.runEnqueueHeadOnCore_currentOnCore, SystemState.runEnqueueHeadOnCore_currentOnCore,
      SystemState.runDescheduleOnCore_currentOnCore_of_current _ _ _ hCur1]
    simp
  exact F4.trans (RecordsFrame.handleRescheduleSgiOnCore F4.invExt R4 (currentReadyOn_of_none hNone)
    (handleRescheduleSgiOnCore_eq_state _ c))

/-- **The yield keeps the records**: the earlier yield's completion, the
context's placement, then the consumed time alone, the requeue of a runnable
target, or the link. -/
theorem RecordsFrame.schedContextYieldToOnCore_of_dequeued {s : SeLe4n.SchedContextId}
    {c : CoreId} {st st' : SystemState} (hInv : st.objects.invExt) (hR : st.runQueueRefined)
    (hD : st.currentDequeuedUnique)
    (h : SchedContextOps.schedContextYieldToOnCore s c st = .ok st') : RecordsFrame st st' := by
  obtain ⟨caller, -, t, -, -, hCur, -, -, -, -, -, -, -, rfl⟩ :=
    SchedContextOps.schedContextYieldToOnCore_ok h
  have F := (RecordsFrame.completeYieldFrom st s hInv).andThen fun h =>
    RecordsFrame.releasePlace _ (determineTargetCore (_root_.SeLe4n.Kernel.completeYieldFrom st s) t) s h
  have S := ((SystemState.completeYieldFrom_runQueueStage st s).toFrame (· = s)).trans
    (SchedContextOps.releasePlace_runQueueFrameStage' _
      (determineTargetCore (_root_.SeLe4n.Kernel.completeYieldFrom st s) t) s)
  have hR2 := (S.1.links hInv hR).2
  have hD2 := S.2.1 none hInv hR hR2 hD
  have hCur2 : ((_root_.SeLe4n.Kernel.completeYieldFrom st s).releasePlace
      (determineTargetCore (_root_.SeLe4n.Kernel.completeYieldFrom st s) t) s).scheduler.currentOnCore c =
      some caller := by
    rw [(SystemState.releasePlace_releaseOnlyWrite _ _ _).currentOnCore c,
      SystemState.completeYieldFrom_scheduler]
    exact hCur
  have hCR := ready_of_runnable (SystemState.currentDequeuedUnique.runnable hD2 hCur2)
  unfold SchedContextOps.yieldToBound
  dsimp only
  generalize determineTargetCore (_root_.SeLe4n.Kernel.completeYieldFrom st s) t = home at F S hR2 hD2 hCur2 hCR ⊢
  generalize (_root_.SeLe4n.Kernel.completeYieldFrom st s).releasePlace home s = st2 at F S hR2 hD2 hCur2 hCR ⊢
  refine F.trans ?_
  have hSet : ∀ X : SystemState, X.objects.invExt →
      RecordsFrame X (_root_.SeLe4n.Kernel.setConsumed X s caller (callOnly := true)) :=
    fun X hX => RecordsFrame.setConsumed X s caller hX
  split
  · exact hSet _ F.invExt
  · rename_i tT hT
    split
    · exact hSet _ F.invExt
    · rename_i cT hCT
      split
      · exact hSet _ F.invExt
      · rename_i sc hSc
        split
        · rename_i hSched
          simp only [Bool.and_eq_true] at hSched
          have hRT := ready_of_runnable (st := st2) ⟨tT, hT, TCB.runnable_of_isRunnable hSched.1.1⟩
          split
          · have F2 := RecordsFrame.yieldToRequeue_of st2 home t tT.priority F.invExt hR2 hRT
            exact F2.trans (hSet _ F2.invExt)
          · rename_i hLink
            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or,
              Classical.not_not] at hLink
            have hc : home = c := Fin.ext hLink.1
            subst hc
            exact RecordsFrame.yieldToLink_of st2 home s caller t _ _ F.invExt hR2 hCur2 hCR hRT
        · exact hSet _ F.invExt

end SeLe4n.Kernel
