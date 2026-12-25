-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.ContextLenders.Call
import SeLe4n.Kernel.ContextLenders.Timer
import SeLe4n.Kernel.KernelRecords.Dispatch

/-! # seL4's `cancelIPC` keeps the lenders' flow

WS-SX SX8.  The IPC cancel a suspend, a reply holder's cancel and the
finalisation run (`cancelIpcKeepingContexts`, seL4-MCS's `cancelIPC` with
`reply_remove_tcb` first) only removes: the head cut
(`cutHeadFrameKeepingContext`), the endpoint and notification dequeues, the
restore, the donation return, the frame cut and the caller consume.  Each is a
links shrink (`contextStackLinksShrink`), so the cancel is a `LendersFrame` with
no premise but the store's invariant, which each step's records frame carries
(`RecordsStep`). -/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

namespace LendersFrame

theorem of_shrink {st st' : SystemState} (L : contextStackLinksShrink st st')
    (h : st'.objects.invExt) : LendersFrame st st' := ⟨L, h⟩

theorem removeFromBlockingEndpoint (st : SystemState) (t : SeLe4n.ThreadId) (e : SeLe4n.ObjId)
    (hInv : st.objects.invExt) : LendersFrame st (SeLe4n.Kernel.removeFromBlockingEndpoint st t e) := by
  have key : ∀ (k : SeLe4n.ObjId) (o : KernelObject), (∀ x, o ≠ .endpoint x) → (∀ x, o ≠ .tcb x) →
      (SeLe4n.Kernel.removeFromBlockingEndpoint st t e).objects[k]? = some o →
        st.objects[k]? = some o := fun k o hE hT h =>
    (spliceOutMidQueueNode_nonTcb st t hInv k o hT).mp
      ((removeFromBlockingEndpoint_nonEndpoint st t e
        (spliceOutMidQueueNode_preserves_objects_invExt st t hInv) k o hE).mp h)
  exact of_shrink (chainObjectsKept.linksShrink
      ⟨fun x r h => key x _ (fun _ e => by cases e) (fun _ e => by cases e) h,
       fun x sc h => key x _ (fun _ e => by cases e) (fun _ e => by cases e) h,
       bindingViewsShrink_of_tcbBinding (removeFromBlockingEndpoint_binding_frame st t e hInv)
         (fun s sc h => (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr
           (key _ _ (fun _ e => by cases e) (fun _ e => by cases e)
             ((SystemState.getSchedContext?_eq_some_iff _ _ _).mp h)))
         (fun n ntfn h => (SystemState.getNotification?_eq_some_iff _ _ _).mpr
           (key _ _ (fun _ e => by cases e) (fun _ e => by cases e)
             ((SystemState.getNotification?_eq_some_iff _ _ _).mp h)))⟩)
    (removeFromBlockingEndpoint_preserves_objects_invExt st t e hInv)

theorem removeFromNotificationWaitQueue (st : SystemState) (t : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) :
    LendersFrame st (SeLe4n.Kernel.removeFromNotificationWaitQueue st t) :=
  of_shrink (chainObjectsKept.linksShrink
      ⟨fun x r h => (removeFromNotificationWaitQueue_other_slot st t hInv x _
          (fun _ e => by cases e) (fun _ e => by cases e)).mp h,
       fun x sc h => (removeFromNotificationWaitQueue_other_slot st t hInv x _
          (fun _ e => by cases e) (fun _ e => by cases e)).mp h,
       bindingViewsShrink_of_objects fun x => .of_eq (by
         rcases (removeFromNotificationWaitQueue_reach st t hInv).2 x with
           h | ⟨n, n', hn, hn', -, -, -, hS⟩ | ⟨t1, t2, ht, ht', np, nn, lp, ln, hR⟩
         · rw [h]
         · rw [hn, hn']; simp only [objBindingWords, hS]
         · rw [ht, ht', hR]; rfl)⟩)
    (removeFromNotificationWaitQueue_preserves_objects_invExt st t hInv)

/-- WS-WQ: a step that moves ring links and notification queue words alone
(`ntfnUnlinkReach`) writes no reply, no context and no binding word. -/
theorem of_ntfnUnlinkReach {st s : SystemState} (R : ntfnUnlinkReach st s) : LendersFrame st s :=
  have keep : ∀ (x : SeLe4n.ObjId) (o : KernelObject), (∀ n, o ≠ .notification n) →
      (∀ t, o ≠ .tcb t) → s.objects[x]? = some o → st.objects[x]? = some o :=
    fun x o hn ht h => by
      rcases R.2 x with e | ⟨n, n', -, hn', -⟩ | ⟨t1, t2, -, ht', -⟩
      · rw [← e]; exact h
      · rw [hn'] at h; exact absurd (Option.some.inj h).symm (hn n')
      · rw [ht'] at h; exact absurd (Option.some.inj h).symm (ht t2)
  of_shrink (chainObjectsKept.linksShrink
      ⟨fun x r h => keep x _ (fun _ e => by cases e) (fun _ e => by cases e) h,
       fun x sc h => keep x _ (fun _ e => by cases e) (fun _ e => by cases e) h,
       bindingViewsShrink_of_objects fun x => .of_eq (by
         rcases R.2 x with
           h | ⟨n, n', hn, hn', -, -, -, hS⟩ | ⟨t1, t2, ht, ht', np, nn, lp, ln, hR⟩
         · rw [h]
         · rw [hn, hn']; simp only [objBindingWords, hS]
         · rw [ht, ht', hR]; rfl)⟩)
    R.1

theorem restoreToReadyCancelled (st : SystemState) (t : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) : LendersFrame st (Lifecycle.Suspend.restoreToReadyCancelled st t) :=
  of_shrink (chainObjectsKept.updateTcb st t _ hInv).linksShrink
    (RecordsStep.restoreToReadyCancelled st t hInv).invExt

theorem cutThreadReplyFrameOut (st : SystemState) (t : TCB) (hInv : st.objects.invExt) :
    LendersFrame st (SeLe4n.Kernel.cutThreadReplyFrameOut st t) :=
  of_shrink (cutThreadReplyFrameOut_linksShrink st t hInv)
    (FinaliseFrameAny.cutThreadReplyFrameOut st t hInv).invExt

theorem consumeReplyLink (st : SystemState) (c : SeLe4n.ThreadId) (t : TCB)
    (hInv : st.objects.invExt) : LendersFrame st (Lifecycle.Suspend.consumeReplyLink st c t) := by
  refine of_shrink ?_ (FinaliseFrameAny.consumeReplyLink st c t hInv).invExt
  unfold Lifecycle.Suspend.consumeReplyLink
  split
  · exact .refl _
  · exact consumeCallerReplyLink_linksShrink st c _ hInv

theorem cutCancelledCallerHead (st : SystemState) (t : TCB) (hInv : st.objects.invExt) :
    LendersFrame st (Lifecycle.Suspend.cutCancelledCallerHead st t) := by
  refine of_shrink ?_ (RecordsFrame.cutCancelledCallerHead st t hInv).invExt
  unfold Lifecycle.Suspend.cutCancelledCallerHead
  split
  · unfold Lifecycle.Suspend.cutThreadHeadFrameKeepingContext
    split
    · exact .refl _
    · exact cutHeadFrameKeepingContext_linksShrink st _ hInv
  · exact .refl _

end LendersFrame

namespace LendersStep

variable {ctx : LabelingContext}

/-- **The cancel's donation return, a labelled step** (WS-SX SX16; SX14.1's D41 guard): the
pop's recipient is the frame's recorded caller, so its owner obligation is
`contextLendersLabelsEqual` at the pop's own pre-state; no premise. -/
theorem returnDonationToCancelledCaller (st : SystemState) (c : SeLe4n.ThreadId) (t : TCB)
    (hInv : st.objects.invExt) :
    LendersStep ctx st (Lifecycle.Suspend.returnDonationToCancelledCaller st c t) :=
  ⟨fun h => returnDonationToCancelledCaller_preserves_lendingLabelsEqual hInv h,
   (FinaliseFrameAny.returnDonationToCancelledCaller st c t hInv).invExt⟩

/-- **The IPC teardown is a labelled step**: every arm of `cancelIpcBlocking`;
the reply arm's donation return is its one pop. -/
theorem cancelIpcBlocking (st : SystemState) (t : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt) :
    LendersStep ctx st (Lifecycle.Suspend.cancelIpcBlocking st t tcb) := by
  cases hB : tcb.ipcState with
  | ready => unfold Lifecycle.Suspend.cancelIpcBlocking; rw [hB]; exact refl hInv
  | blockedOnSend e | blockedOnReceive e | blockedOnCall e =>
    unfold Lifecycle.Suspend.cancelIpcBlocking; rw [hB]
    exact of_frame ((LendersFrame.removeFromBlockingEndpoint st t e hInv).andThen fun h =>
      LendersFrame.restoreToReadyCancelled _ t h)
  | blockedOnReply ep =>
    rw [cancelIpcBlocking_replyArm_unfold st t tcb hB]
    exact (returnDonationToCancelledCaller st t tcb hInv).andThen fun h => of_frame
      (((LendersFrame.cutThreadReplyFrameOut _ tcb h).andThen fun h =>
        LendersFrame.restoreToReadyCancelled _ t h).andThen fun h =>
          LendersFrame.consumeReplyLink _ t tcb h)
  | blockedOnNotification n =>
    unfold Lifecycle.Suspend.cancelIpcBlocking; rw [hB]
    exact of_frame ((LendersFrame.removeFromNotificationWaitQueue st t hInv).andThen fun h =>
      LendersFrame.restoreToReadyCancelled _ t h)

/-- **seL4-MCS's `cancelIPC` as the suspend runs it**: the head cut, then the
teardown. -/
theorem cancelIpcKeepingContexts (st : SystemState) (t : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt) :
    LendersStep ctx st (Lifecycle.Suspend.cancelIpcKeepingContexts st t tcb) :=
  (LendersFrame.cutCancelledCallerHead st tcb hInv).andThenStep fun h => cancelIpcBlocking _ t tcb h

/-- **A reply holder's cancel** (seL4-MCS `cancelIPC` on the reply's holder):
the suspend's cancel, then the `Inactive` write. -/
theorem cancelReplyHolder (st : SystemState) (holder : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) :
    LendersStep ctx st (SeLe4n.Kernel.cancelReplyHolder st holder) := by
  rcases cancelReplyHolder_cases st holder with e | ⟨tcb, -, -, e⟩ <;> rw [e]
  · exact refl hInv
  · exact (cancelIpcKeepingContexts st holder tcb hInv).andThen fun h =>
      of_frame (LendersFrame.of_shrink (chainObjectsKept.updateTcb _ holder _ h).linksShrink
        (SystemState.updateTcb_preserves_objects_invExt _ _ _ h))

end LendersStep

end SeLe4n.Kernel
