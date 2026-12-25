/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.Invariant.CancelAllReachability

/-!
# A reverted reply cancel heads no context

What a finalised reply's revert leaves of the contexts: none names the reply as
its head, and the scheduling links are framed.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

theorem threadId_toObjId_ne {v w : SeLe4n.ThreadId} (h : v ≠ w) : w.toObjId ≠ v.toObjId := by
  intro e
  apply h
  cases v; cases w
  simp only [SeLe4n.ThreadId.toObjId, SeLe4n.ObjId.mk.injEq] at e
  rw [e]

/-- **The removal of a reply heading no stack**: on a state where its caller is
finalisable, the caller is blocked on the reply, hands nothing back, and the
removal is the splice, restore, consume and unlink on the state itself, then the
revert. -/
theorem finaliseReplyRevertCancel_noHead (st : SystemState) {x : SeLe4n.ObjId}
    {c : SeLe4n.ThreadId} {t : TCB} {r : Reply}
    (hR : st.getObject? x = some (.reply r))
    (hNH : replyStackLinkIsHead r.next = false)
    (hF : replyCallerFinalisable st x r c t = true) :
    (∃ ep, t.ipcState = .blockedOnReply ep) ∧
      t.replyObject = some ⟨x.word⟩ ∧
      Lifecycle.Suspend.cancelledCallerDonation? st c t = none ∧
      (finaliseReplyCancel st r c t) = ((Lifecycle.Suspend.consumeReplyLink
            (Lifecycle.Suspend.restoreToReadyCancelled (cutThreadReplyFrameOut st t) c) c t)) := by
  obtain ⟨-, -, -, -, ⟨ep, hB⟩, hRO, -, -, -⟩ := replyCallerFinalisable_parts hF
  have hD : Lifecycle.Suspend.cancelledCallerDonation? st c t = none := by
    rcases replyCallerFinalisable_cases hR hF with ⟨-, hD⟩ | ⟨s, -, -, -, hN, -⟩
    · exact hD
    · rw [hN] at hNH; cases hNH
  refine ⟨⟨ep, hB⟩, hRO, hD, ?_⟩
  unfold finaliseReplyCancel
  rw [hNH]
  simp only [Bool.false_eq_true, ite_false]
  rw [cancelIpcBlocking_replyArm_of_noDonation st c t hB hD]

/-- **The removal of a reply heading no stack writes no binding.** -/
theorem finaliseReplyRevertCancel_noHead_schedLinkFrame (st : SystemState)
    (hInv : st.objects.invExt) {x : SeLe4n.ObjId} {c : SeLe4n.ThreadId} {t : TCB} {r : Reply}
    (hR : st.getObject? x = some (.reply r))
    (hNH : replyStackLinkIsHead r.next = false)
    (hF : replyCallerFinalisable st x r c t = true) :
    SchedLinkFrame st (finaliseReplyCancel st r c t) ∧
      (finaliseReplyCancel st r c t).objects.invExt := by
  obtain ⟨⟨ep, hB⟩, -, hD, hEq⟩ := finaliseReplyRevertCancel_noHead st hR hNH hF
  rw [hEq]
  have F := SchedLinkFrame.replyCancelTail st c t hInv
  have hI : ((Lifecycle.Suspend.consumeReplyLink
        (Lifecycle.Suspend.restoreToReadyCancelled (cutThreadReplyFrameOut st t) c) c t)).objects.invExt := by
    rw [← cancelIpcBlocking_replyArm_of_noDonation st c t hB hD]
    exact Lifecycle.Suspend.cancelIpcBlocking_preserves_objects_invExt st c t hInv
  exact ⟨F, hI⟩

end SeLe4n.Kernel
