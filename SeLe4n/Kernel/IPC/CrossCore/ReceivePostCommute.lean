/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReceiveCallHandoff
import SeLe4n.Kernel.IPC.CrossCore.ReplyRecvCapsDelivered

/-!
# The step after a take commutes with the delivery

A reply-receive's leg takes the holder of the returned context off its core
after the take (`receiveOtherPostW`); the specification stages the received
message last.  Neither step touches what the other reads or writes of the
receiver: the stage writes the receiver's answer slots and the ledger of buffer
words, and reads its IPC state, message and buffer; the deschedule moves run
links.  So the stage may run first, as the compiled take runs it.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.Concurrency Architecture

/-- **The stage commutes with a step that keeps what it reads and commutes
with what it writes**: `F` commutes with the receiver's answer-slot write and
with the ledger, keeps the receiver's IPC state and message
(`answerReadsKept`) and reads every IPC buffer's words alike. -/
theorem stageDeliveredMessage_commute_kept (F : SystemState → SystemState) (X : SystemState)
    (c : SeLe4n.ThreadId) (n : Nat)
    (hM : ∀ ρ μ π κ, F (X.mapTcbInPlace c (TCB.withAnswerSlots ρ μ π κ)) =
      (F X).mapTcbInPlace c (TCB.withAnswerSlots ρ μ π κ))
    (hR : ∀ (Y : SystemState) ws, F (recordPhysicalWrites Y ws) = recordPhysicalWrites (F Y) ws)
    (hA : answerReadsKept c X (F X)) (hW : ipcWordReadsAgree (F X) X) :
    F (Architecture.stageDeliveredMessage X c n) =
      Architecture.stageDeliveredMessage (F X) c n := by
  rw [stageDeliveredMessage_eq_answerSlots X c n, stageDeliveredMessage_eq_answerSlots (F X) c n]
  unfold answerReadsKept at hA
  cases hX : X.getTcb? c with
  | none =>
    rw [hX] at hA
    cases hF : (F X).getTcb? c with
    | none => rfl
    | some _ => rw [hF] at hA; cases hA
  | some t =>
    rw [hX] at hA
    cases hF : (F X).getTcb? c with
    | none => rw [hF] at hA; cases hA
    | some t' =>
      rw [hF] at hA
      simp only [Option.map_some, Option.some.injEq, tcbAnswerReads, Prod.mk.injEq] at hA
      obtain ⟨hI, hP⟩ := hA
      simp only [hI, hP]
      split
      · cases t.pendingMessage with
        | none => rfl
        | some m =>
          simp only
          rw [hR, hM, messageOverflowWrites_of_wordReadsAgree hW c t t' hX hF m]
      · rfl

section AnswerSlots

variable (r : SeLe4n.ThreadId) (ρ : SeLe4n.RegisterFile → SeLe4n.RegisterFile)
  (μ : Option IpcMessage → Option IpcMessage) (π : UInt64 → UInt64) (κ : Nat → Nat)

theorem receiveOtherPostW_answer (rr dn : Bool) (holder : SeLe4n.ThreadId)
    (st : SystemState) :
    receiveOtherPostW rr dn holder (st.mapTcbInPlace r (TCB.withAnswerSlots ρ μ π κ)) =
      (receiveOtherPostW rr dn holder st).mapTcbInPlace r (TCB.withAnswerSlots ρ μ π κ) := by
  unfold receiveOtherPostW
  cases rr
  · rfl
  · cases dn
    · exact rfl
    · simp only [↓reduceIte]
      rw [descheduleAtPlacement_answer]

end AnswerSlots

theorem receiveOtherPostW_ledger (rr dn : Bool) (holder : SeLe4n.ThreadId)
    (st : SystemState) (ws : List PhysicalWrite) :
    receiveOtherPostW rr dn holder (recordPhysicalWrites st ws) =
      recordPhysicalWrites (receiveOtherPostW rr dn holder st) ws := by
  unfold receiveOtherPostW
  cases rr
  · rfl
  · cases dn
    · exact rfl
    · simp only [↓reduceIte]
      rw [descheduleAtPlacement_ledger]

theorem receiveOtherPostW_answerReadsKept (c : SeLe4n.ThreadId) (rr dn : Bool)
    (holder : SeLe4n.ThreadId) (st : SystemState) :
    answerReadsKept c st (receiveOtherPostW rr dn holder st) := by
  unfold receiveOtherPostW
  cases rr
  · exact .refl _
  · cases dn
    · exact .refl _
    · exact (descheduleAtPlacement_answerReadsKept c st holder)

theorem receiveOtherPostW_bufferReadsAgree (rr dn : Bool) (holder : SeLe4n.ThreadId)
    (st : SystemState) :
    ipcBufferReadsAgree (receiveOtherPostW rr dn holder st) st := by
  unfold receiveOtherPostW
  cases rr
  · exact .refl _
  · cases dn
    · exact ipcBufferReadsAgree.refl _
    · exact (ipcBufferReadsAgree_descheduleAtPlacement st holder)

/-- **The step after a take commutes with the stage.** -/
theorem stageDeliveredMessage_receiveOtherPostW (rr dn : Bool) (holder : SeLe4n.ThreadId)
    (X : SystemState) (c : SeLe4n.ThreadId) (n : Nat) :
    receiveOtherPostW rr dn holder (Architecture.stageDeliveredMessage X c n) =
      Architecture.stageDeliveredMessage (receiveOtherPostW rr dn holder X) c n :=
  stageDeliveredMessage_commute_kept (receiveOtherPostW rr dn holder) X c n
    (fun ρ μ π κ => receiveOtherPostW_answer c ρ μ π κ rr dn holder X)
    (fun Y ws => receiveOtherPostW_ledger rr dn holder Y ws)
    (receiveOtherPostW_answerReadsKept c rr dn holder X)
    (receiveOtherPostW_bufferReadsAgree rr dn holder X).words

/-- **A take whose sender is no caller stages, then steps**: where the hand-off
found no caller dequeued, the staged result of the hand-off is the step after
the take on the staged take. -/
theorem stage_handoffG_of_no_call {rr dn : Bool} {holder : SeLe4n.ThreadId}
    {S1 S2 : SystemState} {receiver d : SeLe4n.ThreadId} (n : Nat)
    (hDQ : rendezvousDequeuedCall S1 d = false)
    (h2 : receiveRendezvousHandoffG rr dn holder S1 receiver d = .ok S2) :
    Architecture.stageDeliveredMessage S2 receiver n =
      receiveOtherPostW rr dn holder (Architecture.stageDeliveredMessage S1 receiver n) := by
  rw [receiveRendezvousHandoffG_of_no_call _ _ _ _ _ _ hDQ] at h2
  cases h2
  exact (stageDeliveredMessage_receiveOtherPostW rr dn holder S1 receiver n).symm


/-! ## The reply-receive's post-receive steps are the general hand-off -/

/-- Two states whose threads carry the same IPC states, read both ways. -/
def ipcStatesKept (s s' : SystemState) : Prop :=
  ∀ t, (s'.getTcb? t).map TCB.ipcState = (s.getTcb? t).map TCB.ipcState

/-- **The reply-receive's post-receive half is the
general hand-off** at the reply leg's words: whether the pop returned a
context, and its holder. -/
theorem replyRecvPostReceiveDonationR_handoffG (tid d : SeLe4n.ThreadId)
    (ret? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (st S3 : SystemState) (u : Unit)
    (h : replyRecvPostReceiveDonationR tid d ret? st = .ok (u, S3)) :
    receiveRendezvousHandoffG true ret?.isSome ((ret?.map Prod.snd).getD tid) st tid d =
      .ok S3 := by
  unfold replyRecvPostReceiveDonationR at h
  unfold receiveRendezvousHandoffG
  rw [ite_eq_left rfl]
  cases ret? with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hC : rendezvousDequeuedCall st d = true
    · rw [ite_eq_left hC] at h ⊢
      have hD := applyRendezvousCallDonationR_eq tid d st
      cases hR : applyRendezvousCallDonationR tid d st with
      | error es => rw [hR] at h; cases h
      | ok st2 =>
        rw [hR] at h hD
        cases h
        simp only [refusalCarrying_mapError_ok] at hD
        rw [← hD]
    · rw [ite_eq_right hC] at h ⊢
      cases h
      rfl
  | some p =>
    obtain ⟨sc, hd⟩ := p
    simp only [Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and] at h ⊢
    have hDS : (if (!decide (hd = tid)) = true then descheduleAtPlacement st hd else st) =
        replyRecvHolderDeschedule tid hd st := by
      unfold replyRecvHolderDeschedule
      by_cases e : hd = tid <;> simp [e]
    by_cases hC : rendezvousDequeuedCall st d = true
    · rw [ite_eq_left hC] at h ⊢
      rw [hDS]
      have hD := applyRendezvousCallDonationR_eq tid d (replyRecvHolderDeschedule tid hd st)
      cases hR : applyRendezvousCallDonationR tid d (replyRecvHolderDeschedule tid hd st) with
      | error es => rw [hR] at h; cases h
      | ok st2 =>
        rw [hR] at h hD
        cases h
        simp only [refusalCarrying_mapError_ok] at hD
        rw [← hD]
    · rw [ite_eq_right hC] at h ⊢
      cases h
      rfl

/-- **A refused post-receive half is the general hand-off refused**, with the
same error. -/
theorem replyRecvPostReceiveDonationR_handoffG_error (tid d : SeLe4n.ThreadId)
    (ret? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (st s : SystemState)
    (e : KernelError)
    (h : replyRecvPostReceiveDonationR tid d ret? st = .error (e, s)) :
    receiveRendezvousHandoffG true ret?.isSome ((ret?.map Prod.snd).getD tid) st tid d =
      .error e := by
  unfold replyRecvPostReceiveDonationR at h
  unfold receiveRendezvousHandoffG
  rw [ite_eq_left rfl]
  cases ret? with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hC : rendezvousDequeuedCall st d = true
    · rw [ite_eq_left hC] at h ⊢
      have hD := applyRendezvousCallDonationR_eq tid d st
      cases hR : applyRendezvousCallDonationR tid d st with
      | ok st2 => rw [hR] at h; cases h
      | error es =>
        rw [hR] at h hD
        cases h
        simp only [refusalCarrying_mapError_error] at hD
        rw [← hD]
    · rw [ite_eq_right hC] at h; cases h
  | some p =>
    obtain ⟨sc, hd⟩ := p
    simp only [Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and] at h ⊢
    have hDS : (if (!decide (hd = tid)) = true then descheduleAtPlacement st hd else st) =
        replyRecvHolderDeschedule tid hd st := by
      unfold replyRecvHolderDeschedule
      by_cases e : hd = tid <;> simp [e]
    by_cases hC : rendezvousDequeuedCall st d = true
    · rw [ite_eq_left hC] at h ⊢
      rw [hDS]
      have hD := applyRendezvousCallDonationR_eq tid d (replyRecvHolderDeschedule tid hd st)
      cases hR : applyRendezvousCallDonationR tid d (replyRecvHolderDeschedule tid hd st) with
      | ok st2 => rw [hR] at h; cases h
      | error es =>
        rw [hR] at h hD
        cases h
        simp only [refusalCarrying_mapError_error] at hD
        rw [← hD]
    · rw [ite_eq_right hC] at h; cases h

end SeLe4n.Kernel
