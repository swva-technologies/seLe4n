-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.PerCoreSchedulerNonInterference
import SeLe4n.Kernel.InformationFlow.ReceiveNonInterference
import SeLe4n.Kernel.IPC.CrossCore.CancellationNI
import SeLe4n.Kernel.QueueLabels.Capability

/-!
# The per-core priority operations under the projection

`setPriorityOnCore` and `setMCPriorityOnCore` (the live `.tcbSetPriority` and
`.tcbSetMCPriority` arms) end in a preemption seam
(`priorityRescheduleOnCore`), which may run the executing core's reschedule.
Their projection theorems are stated over the operation's step: the reschedule
is discharged from what it reads, hidden (`schedulingPointHidden` on the
executing core: its run queue, its current thread and its idle thread), with
the run queues in agreement with the links.  Nothing here takes the
projection of the reschedule as a premise (WS-SX SX52, D78/D80).

The priority write, the re-bucket and the inheritance re-walk change no core's
run-queue membership and no core's `current` slot, so the executing core's
scheduling point reads the same hidden threads after them as before.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId bootCoreId)

section PriorityProjection

variable {ctx : LabelingContext} {observer : IfObserver}

/-- A scheduling point stays hidden across a step that keeps core `c`'s
run-queue membership and `current` slot, the store's table invariant and the
run queues' agreement with the links. -/
theorem schedulingPointHidden_of_frame {st st' : SystemState} {c : CoreId}
    (h : schedulingPointHidden ctx observer st c)
    (hInv : st'.objects.invExt) (hRef : st'.runQueueRefined)
    (hMem : ∀ x, x ∈ st'.scheduler.runQueueOnCore c ↔ x ∈ st.scheduler.runQueueOnCore c)
    (hCur : st'.scheduler.currentOnCore c = st.scheduler.currentOnCore c) :
    schedulingPointHidden ctx observer st' c :=
  ⟨hInv, hRef, fun t ht => h.queue t ((hMem t).mp ht),
    fun t ht => h.current t (hCur ▸ ht), h.idle, h.coherent⟩

/-- **The priority ops' preemption seam is invisible on every core** when the
executing core's scheduling point is hidden: the remote and the no-preempt
arms return the state they were given, and the local arm is the executing
core's reschedule. -/
theorem priorityRescheduleOnCore_lowEquivalent {st st' : SystemState}
    {running? : Option CoreId} {executingCore : CoreId} {shouldPreempt : Bool}
    {sgi : Option (CoreId × Concurrency.SgiKind)}
    (hSched : schedulingPointHidden ctx observer st executingCore)
    (hStep : SchedContext.PriorityManagement.priorityRescheduleOnCore st running?
      executingCore shouldPreempt = .ok (st', sgi)) :
    lowEquivalent_smp ctx observer st' st := by
  rcases SchedContext.PriorityManagement.priorityRescheduleOnCore_state_cases _ _ _ _ _ _ hStep
    with h | h
  · rw [h]; exact lowEquivalent_smp_refl st
  · exact handleRescheduleSgiOnCore_lowEquivalent st st' executingCore hSched h

/-- WS-WQ: **a hidden notification waiter put back on its ring is invisible**:
its gate admitted it at the notification, so the notification carries its
label, and every ring neighbour the insertion writes carries the
notification's (`notificationWaitRing_label`). -/
theorem requeueNtfnWaiter_preserves_projection {st : SystemState} {tid : SeLe4n.ThreadId}
    {n : SeLe4n.ObjId} (hValid : LabelingContextValid ctx)
    (hHigh : threadObservable ctx observer tid = false)
    (hGate : notificationFlowGate ctx n tid = true)
    (hN : notificationLabelsAgree ctx st)
    (hJ : ∀ o, st.objects[n]? = some o → WaitRing.JoinHeld st.objects o.ringHeadCode tid.word)
    (hInv : st.objects.invExt) :
    projectState ctx observer (SchedContext.PriorityManagement.requeueNtfnWaiter st tid n) =
      projectState ctx observer st := by
  have hObjHigh := hValid.coherenceImpliesObjectHigh observer tid hHigh
  have hNHigh := notificationObjectHigh_of_admittedThreadHigh ctx observer n tid hGate hHigh
  unfold SchedContext.PriorityManagement.requeueNtfnWaiter
  split
  · next notif hNt _ =>
    split
    · rfl
    · next hPB =>
      dsimp only
      have hO := (SystemState.getNotification?_eq_some_iff _ _ _).mp hNt
      have hPB' : notif.pendingBadge = none := by
        unfold Notification.pendingBadge; rw [ite_eq_right (by simpa using hPB)]
      have hA := SchedContext.PriorityManagement.ringFieldsAgree_insert_notification
        (notif' := SchedContext.PriorityManagement.notificationRejoined notif
          (WaitRing.headAfterInsert st.objects notif.waitHeadCode tid.word)) hO hInv
      have hRing : ∀ t, (notificationWaitRing st n tid).Names t →
          objectObservable ctx observer t.toObjId = false := fun t ht => by
        have hE := notificationWaitRing_label hN (by
          unfold notificationWaitHeadCode; rw [hNt]; dsimp only; rw [hPB']; exact hJ _ hO) ht
        refine hValid.coherenceImpliesObjectHigh observer t ?_
        have hL : ctx.threadLabelOf tid = ctx.objectLabelOf n := by
          unfold notificationFlowGate at hGate
          exact ((twoWayLabelGate_iff_eq _ _).mp hGate).symm
        unfold threadObservable at hHigh ⊢
        rw [hE, ← hL]
        exact hHigh
      have hL := linkNtfnWaiter_preserves_projection_of_agree ctx observer
        (stP := st.rewriteObject n _ (SystemState.rewriteAdmissible_notification hNt _))
        hA.leads (.of_prev fun x => SchedContext.PriorityManagement.tcbWordAt_insert_notTcb hO
          (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h) hInv _ x)
        hObjHigh hRing
      rw [notificationWaitHeadCode_of_objects hO hPB'] at hL
      rw [hL]
      exact objects_insert_preserves_projection_high ctx observer st n _ hNHigh hInv
  · rfl

/-- WS-WQ: **a hidden endpoint waiter put back on its ring is invisible**: it
carries the endpoint's label (`hL`), so the endpoint is hidden with it, and
every ring neighbour the insertion writes carries the endpoint's label
(`endpointJoinNeighbours_label`). -/
theorem requeueEpWaiter_preserves_projection {st : SystemState} {tid : SeLe4n.ThreadId}
    {e : SeLe4n.ObjId} (hValid : LabelingContextValid ctx)
    (hHigh : threadObservable ctx observer tid = false)
    (hL : ctx.threadLabelOf tid = ctx.endpointLabelOf e)
    (hN : notificationLabelsAgree ctx st) (hQ : endpointQueueLabelsAgree ctx st)
    (hJ : ∀ o, st.objects[e]? = some o → WaitRing.JoinHeld st.objects o.ringHeadCode tid.word)
    (hInv : st.objects.invExt) :
    projectState ctx observer (SchedContext.PriorityManagement.requeueEpWaiter st tid e) =
      projectState ctx observer st := by
  have hObjHigh := hValid.coherenceImpliesObjectHigh observer tid hHigh
  have hEHigh := endpointObjectHigh_of_admittedThreadHigh ctx observer e tid hValid
    (by rw [hL]; exact securityFlowsTo_refl _) hHigh
  unfold SchedContext.PriorityManagement.requeueEpWaiter
  split
  · next ep hE _ =>
    dsimp only
    have hO := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
    have hA := SchedContext.PriorityManagement.ringFieldsAgree_insert_endpoint
      (ep' := { ep with waitHeadCode := WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word })
      hO hInv
    have hRing : ∀ t, (ringJoinNeighbours st.objects ep.waitHeadCode tid).Names t →
        objectObservable ctx observer t.toObjId = false := fun t ht => by
      have hJ' : (endpointJoinNeighbours st e tid).Names t := by
        unfold endpointJoinNeighbours; rw [hE]; exact ht
      refine hValid.coherenceImpliesObjectHigh observer t ?_
      unfold threadObservable at hHigh ⊢
      rw [(endpointJoinNeighbours_label hN hQ (fun ep' hE' => by
        rw [hE] at hE'; cases hE'; exact hJ _ hO) hJ').trans hL.symm]
      exact hHigh
    refine Eq.trans ?_ (objects_insert_preserves_projection_high ctx observer st e
      (.endpoint { ep with waitHeadCode := WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word })
      hEHigh hInv)
    refine projectState_of_objects_only ctx observer rfl ?_
    funext k
    unfold projectObjects SystemState.getObject?
    split
    · rename_i hObs
      rw [linkNtfnWaiter_objects_off_ring hA.leads
        (.of_prev fun x => SchedContext.PriorityManagement.tcbWordAt_insert_notTcb hO
          (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h) hInv _ x) k
        (fun h => by rw [h, hObs] at hObjHigh; cases hObjHigh)
        (fun t ht h => by have h' := hRing t ht; rw [h, hObs] at h'; cases h')]
      rfl
    · rfl
  · rfl

/-- WS-WQ: **the priority write of a hidden thread is invisible**, a
notification waiter's re-sort included: the removal and the re-insertion
touch only the waiter, its notification and ring neighbours of its label. -/
theorem reprioritiseThread_preserves_projection {st : SystemState} {tid : SeLe4n.ThreadId}
    {tcb : TCB} {p : SeLe4n.Priority} (hValid : LabelingContextValid ctx)
    (hHigh : threadObservable ctx observer tid = false)
    (hN : notificationLabelsAgree ctx st) (hQ : endpointQueueLabelsAgree ctx st)
    (hW : endpointWaitersLabelsEqual ctx st) (hR : tid.isReserved = false)
    (hRings : waitRingsConsistent st) (hInv : st.objects.invExt) :
    projectState ctx observer (SchedContext.PriorityManagement.reprioritiseThread st tid tcb p) =
      projectState ctx observer st := by
  have hObjHigh := hValid.coherenceImpliesObjectHigh observer tid hHigh
  have epArm : ∀ (t : TCB) (e : SeLe4n.ObjId), st.getTcb? tid = some t →
      ipcWaitsOnEndpoint t.ipcState e →
      projectState ctx observer (SchedContext.PriorityManagement.requeueEpWaiter
        (SchedContext.PriorityManagement.updatePrioritySource
          (removeFromBlockingEndpoint st tid e) tid tcb p) tid e) =
        projectState ctx observer st := by
    intro t e hT hB
    have hLk := lookupTcb_of_objects_of_not_reserved st tid t
      ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) (by simp [hR])
    have hL : ctx.threadLabelOf tid = ctx.endpointLabelOf e := by
      rcases hB with h | h | h
      · exact hW.1 tid t e hLk (.inl h)
      · exact hW.1 tid t e hLk (.inr h)
      · exact hW.2 tid t e hLk h
    have hTo := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
    have hBw : t.ipcState.ringWait? = some e := by rcases hB with h | h | h <;> rw [h] <;> rfl
    have F1 := QueueLabelsFrame.removeFromBlockingEndpoint st tid e hInv hRings
      (hRings.heldAt_of_waits hTo hBw)
    have F2 := F1.trans
      (QueueLabelsFrame.of_frame (RecordsFrame.updatePrioritySource _ tid tcb p F1.invExt))
    obtain ⟨_, _, P⟩ := reprioritiseEp_rejoinPremises hRings hInv hTo hBw
      (fun n h => by rcases hB with h' | h' | h' <;> rw [h'] at h <;> cases h) tcb p
    rw [requeueEpWaiter_preserves_projection hValid hHigh hL (F2.ntfn ctx hN)
        (F2.endpointQueue ctx hN hQ) (fun _ hO => P.joinHeld hO) F2.invExt,
      updatePrioritySource_preserves_projection ctx observer _ tid tcb p hObjHigh F1.invExt,
      removeFromBlockingEndpoint_preserves_projection_high ctx observer st tid e hValid hHigh
        hQ hN ⟨t, hT, hRings.ringHeld_eq hTo hBw⟩ hInv]
  unfold SchedContext.PriorityManagement.reprioritiseThread
  split
  · next t hT =>
    split
    · next n hB =>
      have hGate := (hN _ _ ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)).1 n hB
      have F1 := QueueLabelsFrame.removeFromNotificationWaitQueue st tid hInv hRings
      have F2 := F1.trans
        (QueueLabelsFrame.of_frame (RecordsFrame.updatePrioritySource _ tid tcb p F1.invExt))
      obtain ⟨_, _, P⟩ := reprioritiseNtfn_rejoinPremises hRings hInv
        ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hB tcb p
      rw [requeueNtfnWaiter_preserves_projection hValid hHigh hGate (F2.ntfn ctx hN)
          (fun _ hO => P.joinHeld hO) F2.invExt,
        updatePrioritySource_preserves_projection ctx observer _ tid tcb p hObjHigh F1.invExt,
        removeFromNotificationWaitQueue_preserves_projection_high ctx observer st tid hValid hHigh
          hN hRings hInv]
    · next e hB => exact epArm t e hT (by rw [hB]; exact .inl rfl)
    · next e hB => exact epArm t e hT (by rw [hB]; exact .inr (.inr rfl))
    · next e hB => exact epArm t e hT (by rw [hB]; exact .inr (.inl rfl))
    · exact updatePrioritySource_preserves_projection ctx observer st tid tcb p hObjHigh hInv
  · exact updatePrioritySource_preserves_projection ctx observer st tid tcb p hObjHigh hInv

/-- **The priority ops' shared effect is invisible** to an observer that sees
neither the target thread nor its object, when the executing core's scheduling
point is hidden: the source write, the re-bucket and the key hook touch
hidden threads only, and the preemption seam reads a scheduling point they
leave as hidden as they found it. -/
theorem applyPriorityChangeOnCore_preserves_projection {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB} {newPriority : SeLe4n.Priority}
    {executingCore : CoreId} {shouldPreempt : Bool}
    {sgi : Option (CoreId × Concurrency.SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hTargetThreadHigh : threadObservable ctx observer tid = false)
    (hN : notificationLabelsAgree ctx st) (hQ : endpointQueueLabelsAgree ctx st)
    (hW : endpointWaitersLabelsEqual ctx st) (hR : tid.isReserved = false)
    (hRings : waitRingsConsistent st)
    (hSched : schedulingPointHidden ctx observer st executingCore)
    (hRefined : st.runQueueRefined)
    (hStep : SchedContext.PriorityManagement.applyPriorityChangeOnCore st tid tcb newPriority
      executingCore shouldPreempt = .ok (st', sgi)) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold SchedContext.PriorityManagement.applyPriorityChangeOnCore at hStep
  have hObjMid := SchedContext.PriorityManagement.markKeyChangeFor_migrate_reprioritiseThread_objects_invExt
    st tid tcb newPriority (determineTargetCore st tid) tcb.schedKey hSched.objects
  have hProjMid :
      projectState ctx observer
        (markKeyChangeFor
            (SchedContext.PriorityManagement.migrateRunQueueBucketOnCore
              (SchedContext.PriorityManagement.reprioritiseThread st tid tcb newPriority)
              tid newPriority (determineTargetCore st tid))
            tid tcb.schedKey) = projectState ctx observer st :=
    ((markKeyChangeFor_preserves_projection ctx observer _ _ _).trans
        ((migrateRunQueueBucketOnCore_preserves_projection ctx observer _ tid newPriority _
            hTargetThreadHigh).trans
          (reprioritiseThread_preserves_projection hValid hTargetThreadHigh hN hQ hW hR
            hRings hSched.objects)))
  have hStage :=
    ((reprioritiseThread_runQueueStage st tid tcb newPriority hRings).trans
      (SchedContext.PriorityManagement.migrateRunQueueBucketOnCore_runQueueStage _ tid newPriority
        (determineTargetCore st tid))).trans
    ((markKeyChangeFor_runQueueStage _ tid tcb.schedKey))
  obtain ⟨hInvMid, hRefMid⟩ := hStage.1.links hSched.objects hRefined
  have hSchedMid := schedulingPointHidden_of_frame hSched hInvMid hRefMid
    (fun x => by
      rw [markKeyChangeFor_runQueueOnCore,
        migrateRunQueueBucketOnCore_mem_runQueueOnCore,
        SchedContext.PriorityManagement.reprioritiseThread_scheduler])
    (by
      rw [markKeyChangeFor_currentOnCore,
        migrateRunQueueBucketOnCore_currentOnCore,
        SchedContext.PriorityManagement.reprioritiseThread_scheduler])
  exact ((priorityRescheduleOnCore_lowEquivalent hSchedMid hStep) bootCoreId).trans hProjMid

/-- **`setPriorityOnCore` is invisible** to an observer that does not see the
target, when the executing core's scheduling point is hidden.  The live
`.tcbSetPriority` arm's operation. -/
theorem setPriorityOnCore_preserves_projection
    (st st' : SystemState) (vCallerTid vTargetTid : SeLe4n.ValidThreadId)
    (newPriority : SeLe4n.Priority) (executingCore : CoreId)
    (sgi : Option (CoreId × Concurrency.SgiKind))
    (hValid : LabelingContextValid ctx)
    (hTargetThreadHigh : threadObservable ctx observer vTargetTid.val = false)
    (hN : notificationLabelsAgree ctx st) (hQ : endpointQueueLabelsAgree ctx st)
    (hW : endpointWaitersLabelsEqual ctx st)
    (hRings : waitRingsConsistent st)
    (hSched : schedulingPointHidden ctx observer st executingCore)
    (hRefined : st.runQueueRefined)
    (hStep : SchedContext.PriorityManagement.setPriorityOnCore st vCallerTid vTargetTid
              newPriority executingCore = .ok (st', sgi)) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold SchedContext.PriorityManagement.setPriorityOnCore at hStep
  split at hStep
  · split at hStep
    · exact absurd hStep (by simp)
    · split at hStep
      · exact applyPriorityChangeOnCore_preserves_projection hValid hTargetThreadHigh hN hQ hW
          (ValidThreadId.isReserved_false vTargetTid) hRings hSched hRefined hStep
      · exact absurd hStep (by simp)
  · exact absurd hStep (by simp)

/-- **`setMCPriorityOnCore` is invisible** under the hypotheses of
`setPriorityOnCore_preserves_projection`: the ceiling write is the target's
own hidden TCB, kept in its run-queue fields, and a ceiling that bites is the
shared priority change.  The live `.tcbSetMCPriority` arm's operation. -/
theorem setMCPriorityOnCore_preserves_projection
    (st st' : SystemState) (vCallerTid vTargetTid : SeLe4n.ValidThreadId)
    (newMCP : SeLe4n.Priority) (executingCore : CoreId)
    (sgi : Option (CoreId × Concurrency.SgiKind))
    (hValid : LabelingContextValid ctx)
    (hTargetThreadHigh : threadObservable ctx observer vTargetTid.val = false)
    (hN : notificationLabelsAgree ctx st) (hQ : endpointQueueLabelsAgree ctx st)
    (hW : endpointWaitersLabelsEqual ctx st)
    (hRings : waitRingsConsistent st)
    (hSched : schedulingPointHidden ctx observer st executingCore)
    (hRefined : st.runQueueRefined)
    (hStep : SchedContext.PriorityManagement.setMCPriorityOnCore st vCallerTid vTargetTid
              newMCP executingCore = .ok (st', sgi)) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold SchedContext.PriorityManagement.setMCPriorityOnCore at hStep
  split at hStep
  · split at hStep
    · exact absurd hStep (by simp)
    · split at hStep
      · next targetTcb hTarget _ =>
        have hTargetObjHigh := hValid.coherenceImpliesObjectHigh observer _ hTargetThreadHigh
        have hS := SystemState.RunQueueStage.rewriteObject_tcb
          (t' := { targetTcb with maxControlledPriority := newMCP })
          hTarget (fun _ => by rfl) (SystemState.rewriteAdmissible_tcb hTarget _)
        obtain ⟨hInvMcp, hRefMcp⟩ := hS.1.links hSched.objects hRefined
        have hProjMcp :
            projectState ctx observer
              (st.rewriteObject vTargetTid.val.toObjId
                (.tcb { targetTcb with maxControlledPriority := newMCP })
                (SystemState.rewriteAdmissible_tcb hTarget _)) =
            projectState ctx observer st := by
          dsimp only [SystemState.rewriteObject]
          exact objects_insert_preserves_projection_high ctx observer st
            vTargetTid.val.toObjId _ hTargetObjHigh hSched.objects
        have hSchedMcp := schedulingPointHidden_of_frame hSched hInvMcp hRefMcp
          (fun _ => Iff.rfl) rfl
        dsimp only at hStep
        split at hStep
        · have FM := QueueLabelsFrame.of_frame (RecordsFrame.rewriteObject
            (o := .tcb { targetTcb with maxControlledPriority := newMCP })
            (SystemState.rewriteAdmissible_tcb hTarget _) hSched.objects
            (by rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp hTarget]; rfl))
          exact (applyPriorityChangeOnCore_preserves_projection hValid hTargetThreadHigh
            (FM.ntfn ctx hN) (FM.endpointQueue ctx hN hQ) (FM.waiters hW)
            (ValidThreadId.isReserved_false vTargetTid)
            (waitRingsConsistent_rewriteObject_tcb_keeping hSched.objects
              ((SystemState.getTcb?_eq_some_iff _ _ _).mp hTarget) _ hRings rfl
              (WaitRing.SameRingFields.refl _) rfl) hSchedMcp hRefMcp hStep).trans hProjMcp
        · rw [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨hs, -⟩ := hStep
          exact hs ▸ hProjMcp
      · exact absurd hStep (by simp)
  · exact absurd hStep (by simp)

end PriorityProjection

end SeLe4n.Kernel
