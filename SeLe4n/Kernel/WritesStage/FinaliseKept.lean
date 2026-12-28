-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.WritesStage.SchedulingKept
import SeLe4n.Kernel.IPC.Invariant.CancelAllFrame

/-!
# The object finalisation keeps the physical-write ledger

WS-UC UC8: a final delete's finalisation of the object it destroyed
(`finaliseFinalObject`) records no physical write, so the delete chains' page
steps read the writes the delete owes off its table and frame teardown alone.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.LedgerKept

/-- The settle of a returned context records nothing. -/
theorem settleReturnedContext_pendingPhysicalWrites (st : SystemState) (c : Concurrency.CoreId)
    (s : SeLe4n.SchedContextId) :
    (SchedContextOps.settleReturnedContext st c s).pendingPhysicalWrites = st.pendingPhysicalWrites :=
  pendingPhysicalWrites_of_ledger (by simp) (by simp)

/-- **The finalisation records no physical write**, on any state: every step
of it writes objects, the scheduler and the per-core holds alone, or stores an
object (`finaliseFinalObject_cdt`, read for the ledger). -/
theorem finaliseFinalObject_pendingPhysicalWrites (target : UInt64) (st : SystemState) :
    (finaliseFinalObject target st).pendingPhysicalWrites = st.pendingPhysicalWrites := by
  have hU : ∀ (s : SystemState) (t : SeLe4n.ThreadId) (f : TCB → TCB),
      onlyObjectsSchedulerCoreHoldsDiffer (s.updateTcb t f) s := by
    intro s t f; unfold SystemState.updateTcb; split <;> rfl
  have hM : ∀ (s : SystemState) (k : SeLe4n.ObjId) (f : KernelObject → KernelObject),
      onlyObjectsSchedulerCoreHoldsDiffer (s.modifyObject k f) s := fun _ _ _ => rfl
  have hP : ∀ (s : SystemState) (e : SeLe4n.ObjId) (h : SeLe4n.ThreadId),
      onlyObjectsSchedulerCoreHoldsDiffer (SeLe4n.Kernel.storePopHead s e h) s :=
    fun _ _ _ => rfl
  have hS : ∀ (s : SystemState) (k : SeLe4n.SchedContextId) (f : SchedContext → SchedContext),
      onlyObjectsSchedulerCoreHoldsDiffer (s.updateSchedContext k f) s := by
    intro s k f; unfold SystemState.updateSchedContext; split <;> rfl
  have hK : ∀ (pre s : SystemState) (t : SeLe4n.ThreadId),
      onlyObjectsSchedulerCoreHoldsDiffer (markKeyChangeFrom pre s t) s := by
    intro pre s t
    let post := markKeyChangeFrom pre s t
    exact markKeyChangeFrom_extract_frame
      (fun x : SystemState =>
        ({ x with objects := post.objects, scheduler := post.scheduler,
                  machine := { x.machine with fpOwnerCode := post.machine.fpOwnerCode,
                                              residentCode := post.machine.residentCode } } :
          SystemState)) pre s t (fun _ _ => rfl)
  have hNc : ∀ (s : SystemState) (t : SeLe4n.ThreadId) (tcb : TCB) (n : SeLe4n.ObjId),
      tcb.ipcState = .blockedOnNotification n →
      onlyObjectsSchedulerCoreHoldsDiffer (Lifecycle.Suspend.cancelIpcBlocking s t tcb) s := by
    intro s t tcb n hB
    have hEq : Lifecycle.Suspend.cancelIpcBlocking s t tcb =
        Lifecycle.Suspend.restoreToReadyCancelled (removeFromNotificationWaitQueue s t) t := by
      unfold Lifecycle.Suspend.cancelIpcBlocking; rw [hB]
    rw [hEq]
    obtain ⟨objs, e⟩ := removeFromNotificationWaitQueue_eq_objects s t
    have hR : onlyObjectsSchedulerCoreHoldsDiffer (removeFromNotificationWaitQueue s t) s := by
      rw [e]; rfl
    exact (hU _ _ _).trans hR
  have hQR : ∀ (s : SystemState) (e : SeLe4n.ObjId) (q : Bool) (t : SeLe4n.ThreadId)
      (ep : Endpoint), onlyObjectsSchedulerCoreHoldsDiffer
        (SeLe4n.Kernel.storeEndpointBlockedCancelled s e q t ep) s := by
    intro s e q t ep
    unfold SeLe4n.Kernel.storeEndpointBlockedCancelled
    exact (hU _ _ _).trans rfl
  have hC : ∀ {a b : SystemState}, onlyObjectsSchedulerCoreHoldsDiffer a b → a.pendingPhysicalWrites = b.pendingPhysicalWrites := by
    intro a b e; unfold onlyObjectsSchedulerCoreHoldsDiffer at e; rw [e]; rfl
  have hSt : ∀ {a b : SystemState} {k : SeLe4n.ObjId} {o : KernelObject},
      SeLe4n.Model.storeObject k o a = .ok ((), b) → b.pendingPhysicalWrites = a.pendingPhysicalWrites :=
    fun e => storeObject_pendingPhysicalWrites_eq _ _ _ _ e
  refine finaliseFinalObject_closed (fun s => s.pendingPhysicalWrites = st.pendingPhysicalWrites)
    (fun _ s _ t _ h _ _ _ _ => ?_) (fun _ s _ t tcb h _ _ _ hC' => ?_)
    (fun _ s _ t h _ _ _ _ => ?_)
    (fun s t _ h _ _ _ => (hC (onlyObjectsSchedulerCoreHoldsDiffer.of_onlyObjectsSchedulerDiffer (descheduleAtPlacement_onlyObjectsSchedulerDiffer s t))).trans h)
    (fun s s' t tcb _ x h _ _ _ _ hOk => ?_)
    (fun s n t tcb _ h _ hI _ _ => (hC (hNc s t tcb n hI)).trans h)
    (fun s e q t ep _ h _ _ _ => (hC (hQR s e q t ep)).trans h)
    (fun s t _ h _ _ _ _ => (hC ((hU _ t _).trans
      (onlyObjectsSchedulerCoreHoldsDiffer.of_onlyObjectsSchedulerDiffer (descheduleAtPlacement_onlyObjectsSchedulerDiffer s t)))).trans h)
    (fun s t h => h)
    (fun s s1 x _ _ _ h _ _ _ _ hSt1 _ _ _ _ => ?_)
    (fun s x r c t h hX hCc _ hG => ?_) (fun s _ _ tid _ h _ _ e => e ▸ (hC (hU s tid _)).trans h)
    ⟨fun s t h => by rw [SystemState.cancelYieldTo_eq_objects]; exact h,
     fun s c h => by rw [SystemState.completeYieldFrom_eq_objects]; exact h⟩
    (fun s _ r c _ h _ _ _ _ => by
      refine Eq.trans ?_ h
      rcases finaliseReplyUnheldPop_cases s r c with e | ⟨_, _, _, _, _, hOk, e⟩ |
          ⟨_, _, _, _, _, _, hOk, e⟩
      · rw [e]
      · obtain ⟨_, _, _, s1, s2, s3, -, -, -, -, -, hS1, hClear, -, hS3, hEq⟩ :=
          returnUnheldSchedContext_ok_storeChain _ _ _ _ _ hOk
        rw [e, settleReturnedContext_pendingPhysicalWrites, hEq, markKeyChangeFrom_pendingPhysicalWrites]
        exact (hSt hS3).trans ((pendingPhysicalWrites_of_ledger (storeDonationHeadPop_physicalWrites hClear) (storeDonationHeadPop_physicalWritesDrained hClear)).trans (hSt hS1))
      · rw [e]; exact pendingPhysicalWrites_of_ledger (severUnheldSchedContext_physicalWrites hOk) (severUnheldSchedContext_physicalWritesDrained hOk))
    (fun s _ _ _ t h _ _ _ _ =>
      Lifecycle.Suspend.cutCancelledCallerHead_closed (fun s => s.pendingPhysicalWrites = st.pendingPhysicalWrites)
        (fun s0 s1 _ _ scId h0 _ _ hS => by
          have e : (s1.updateSchedContext scId fun sc =>
              { sc with scReplyCode := 0 }).pendingPhysicalWrites = s1.pendingPhysicalWrites := by
            unfold SystemState.updateSchedContext; split <;> rfl
          exact e.trans ((hSt hS).trans h0))
        (fun s0 _ holder _ _ h0 _ _ _ => by
          show (markKeyChangeFrom _ _ _).pendingPhysicalWrites = _
          rw [markKeyChangeFrom_pendingPhysicalWrites]; exact (hC (hU s0 holder _)).trans h0)
        s t h)
    (fun s c h => by
      unfold unbindSchedContextNotification
      split
      · exact h
      · dsimp only
        split
        · exact h
        · split
          · exact (hC ((hM _ _ _).trans (hS _ _ _))).trans h
          · exact (hC (hS _ _ _)).trans h)
    target st rfl
  · unfold storeEndpointWaiterCancelled
    split
    · unfold storeEndpointWaiterFaulted
      exact (hC ((hU _ _ _).trans (hP _ _ _))).trans h
    · unfold storeEndpointWaiterRestarted wakeCancelledWaiter
      exact (hC ((onlyObjectsSchedulerCoreHoldsDiffer.of_onlyObjectsSchedulerDiffer (enqueueRunnableOnCore_onlyObjectsSchedulerDiffer _ _ _)).trans
        ((hU _ _ _).trans (hP _ _ _)))).trans h
  · have hEq : Lifecycle.Suspend.cancelIpcBlocking s t tcb =
        Lifecycle.Suspend.restoreToReadyCancelled (removeFromNotificationWaitQueue s t) t := by
      unfold Lifecycle.Suspend.cancelIpcBlocking; rw [notificationWaiterCancellable_blocked hC']
    unfold wakeCancelledWaiter
    rw [hEq]
    obtain ⟨objs, e⟩ := removeFromNotificationWaitQueue_eq_objects s t
    have hR : onlyObjectsSchedulerCoreHoldsDiffer (removeFromNotificationWaitQueue s t) s := by
      rw [e]; rfl
    exact (hC ((onlyObjectsSchedulerCoreHoldsDiffer.of_onlyObjectsSchedulerDiffer (enqueueRunnableOnCore_onlyObjectsSchedulerDiffer _ _ _)).trans
      ((hU _ _ _).trans hR))).trans h
  · unfold SeLe4n.Kernel.storeUnbindNotification
    exact (hC ((hM _ _ _).trans (hU _ _ _))).trans h
  · unfold cancelBoundDonationOnCore at hOk
    split at hOk
    · rename_i scId _
      injection hOk with hOk; subst hOk
      have h1 := hS s scId
        (fun sc => { sc with boundThreadCode := 0, isActive := false })
      generalize s.updateSchedContext scId _ = s1 at h1 ⊢
      have h2 : onlyObjectsSchedulerCoreHoldsDiffer
          (SchedContextOps.purgeReplenishment s1 scId) s :=
        onlyObjectsSchedulerCoreHoldsDiffer.trans
          (onlyObjectsSchedulerCoreHoldsDiffer.of_eq (SchedContextOps.purgeReplenishment_releaseOnlyWrite s1 scId).1) h1
      exact (hC ((hK _ _ _).trans ((hU _ _ _).trans h2))).trans h
    · cases hOk
  · exact (hC (hS s1 _ _)).trans ((hSt hSt1).trans h)
  · obtain ⟨-, -, -, -, ⟨ep, hB⟩, -, -, -, -⟩ := replyCallerFinalisable_parts hG
    have hRecl : (cancelIpcBlockingReclaimed c t s).pendingPhysicalWrites =
        (Lifecycle.Suspend.cancelIpcBlocking s c t).pendingPhysicalWrites := by
      unfold cancelIpcBlockingReclaimed
      refine (hC (onlyObjectsSchedulerCoreHoldsDiffer.of_onlyObjectsSchedulerDiffer (descheduleUnboundHolder_onlyObjectsSchedulerDiffer _ _ _ _))).trans ?_
      rcases cancelIpcBlockingMigrated_cases c t s with h | ⟨_, _, _, _, h⟩ <;> rw [h]
      exact settleReturnedContext_pendingPhysicalWrites _ _ _
    have hRet : (Lifecycle.Suspend.returnDonationToCancelledCaller s c t).pendingPhysicalWrites = s.pendingPhysicalWrites := by
      refine Lifecycle.Suspend.returnDonationToCancelledCaller_elimPops
        (P := fun a => a.pendingPhysicalWrites = s.pendingPhysicalWrites) rfl (fun _ _ n _ _ hPop => ?_)
        (fun _ _ _ _ _ hK => pendingPhysicalWrites_of_ledger (keepDonatedSchedContext_physicalWrites hK) (keepDonatedSchedContext_physicalWritesDrained hK))
      obtain ⟨_, _, _, _, s1, s2, s3, s4, -, -, -, -, hS1, hClear, -, hS3, -, hS4, hEq⟩ :=
        returnDonatedSchedContext_ok_storeChain _ _ _ _ _ n hPop
      have eC := congrArg SystemState.pendingPhysicalWrites hEq
      exact eC.trans ((hSt hS4).trans ((hSt hS3).trans ((pendingPhysicalWrites_of_ledger (storeDonationHeadPop_physicalWrites hClear) (storeDonationHeadPop_physicalWritesDrained hClear)).trans
        (hSt hS1))))
    rw [hRecl, cancelIpcBlocking_replyArm_unfold s c t hB]
    replace h : (Lifecycle.Suspend.returnDonationToCancelledCaller s c t).pendingPhysicalWrites = st.pendingPhysicalWrites :=
      hRet.trans h
    have hCons : ∀ (a : SystemState), (Lifecycle.Suspend.consumeReplyLink a c t).pendingPhysicalWrites = a.pendingPhysicalWrites := by
      intro a
      unfold Lifecycle.Suspend.consumeReplyLink
      split
      · rfl
      · rename_i rid _
        have hE := SystemState.consumeCallerReply_eq_link a c rid
        unfold SystemState.consumeCallerReply at hE
        cases hR : SystemState.consumeReply rid a with
        | error _ => rw [hR] at hE; cases hE
        | ok p =>
          obtain ⟨⟨⟩, a1⟩ := p
          rw [hR] at hE
          have h1 : a1.pendingPhysicalWrites = a.pendingPhysicalWrites := by
            unfold SystemState.consumeReply at hR
            split at hR
            · exact hSt hR
            · cases hR; rfl
          simp only at hE
          split at hE
          · cases hE; exact h1
          · exact (hSt hE).trans h1
    refine (hCons _).trans ?_
    unfold Lifecycle.Suspend.restoreToReadyCancelled Lifecycle.Suspend.restoreToReadyStaging
    rw [hC (hU _ _ _)]
    unfold cutThreadReplyFrameOut
    split
    · exact h
    · exact (pendingPhysicalWrites_of_ledger (by simp) (by simp)).trans h

end SeLe4n.Kernel
