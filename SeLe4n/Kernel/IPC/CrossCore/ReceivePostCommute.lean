/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReceiveCallHandoff
import SeLe4n.Kernel.IPC.CrossCore.ReplyRecvCapsDelivered

/-!
# The step after a take commutes with the delivery

A reply-receive's leg takes the holder of the returned context off its core and
walks the priority chain after the take (`receiveOtherPostW`); the
specification stages the received message last.  Neither step touches what the
other reads or writes of the receiver: the stage writes the receiver's answer
slots and the ledger of buffer words, and reads its IPC state, message and
buffer; the deschedule and the walk move run links and priorities.  So the
stage may run first, as the compiled take runs it.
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
  (μ : Option IpcMessage → Option IpcMessage) (π : Nat → Nat) (κ : Nat → Nat)

theorem receiveOtherPostW_answer (rr dn : Bool) (holder rs : SeLe4n.ThreadId) (core : CoreId)
    (st : SystemState) :
    receiveOtherPostW rr dn holder rs core (st.mapTcbInPlace r (TCB.withAnswerSlots ρ μ π κ)) =
      (receiveOtherPostW rr dn holder rs core st).mapTcbInPlace r (TCB.withAnswerSlots ρ μ π κ) := by
  unfold receiveOtherPostW
  cases rr
  · rfl
  · cases dn
    · exact propagatePipChainCrossCore_answer r ρ μ π κ st rs core
    · simp only [↓reduceIte]
      rw [descheduleAtPlacement_answer]
      exact propagatePipChainCrossCore_answer r ρ μ π κ _ rs core

end AnswerSlots

theorem receiveOtherPostW_ledger (rr dn : Bool) (holder rs : SeLe4n.ThreadId) (core : CoreId)
    (st : SystemState) (ws : List PhysicalWrite) :
    receiveOtherPostW rr dn holder rs core (recordPhysicalWrites st ws) =
      recordPhysicalWrites (receiveOtherPostW rr dn holder rs core st) ws := by
  unfold receiveOtherPostW
  cases rr
  · rfl
  · cases dn
    · exact propagatePipChainCrossCore_ledger ws st rs core
    · simp only [↓reduceIte]
      rw [descheduleAtPlacement_ledger]
      exact propagatePipChainCrossCore_ledger ws _ rs core

theorem receiveOtherPostW_answerReadsKept (c : SeLe4n.ThreadId) (rr dn : Bool)
    (holder rs : SeLe4n.ThreadId) (core : CoreId) (st : SystemState) :
    answerReadsKept c st (receiveOtherPostW rr dn holder rs core st) := by
  unfold receiveOtherPostW
  cases rr
  · exact .refl _
  · cases dn
    · exact propagatePipChainCrossCore_answerReadsKept c st rs core
    · exact (descheduleAtPlacement_answerReadsKept c st holder).trans
        (propagatePipChainCrossCore_answerReadsKept c _ rs core)

theorem receiveOtherPostW_bufferReadsAgree (rr dn : Bool) (holder rs : SeLe4n.ThreadId)
    (core : CoreId) (st : SystemState) :
    ipcBufferReadsAgree (receiveOtherPostW rr dn holder rs core st) st := by
  unfold receiveOtherPostW
  cases rr
  · exact .refl _
  · cases dn
    · exact ipcBufferReadsAgree_propagatePipChainCrossCore st rs core
    · exact (ipcBufferReadsAgree_propagatePipChainCrossCore _ rs core).trans
        (ipcBufferReadsAgree_descheduleAtPlacement st holder)

/-- **The step after a take commutes with the stage.** -/
theorem stageDeliveredMessage_receiveOtherPostW (rr dn : Bool) (holder rs : SeLe4n.ThreadId)
    (core : CoreId) (X : SystemState) (c : SeLe4n.ThreadId) (n : Nat) :
    receiveOtherPostW rr dn holder rs core (Architecture.stageDeliveredMessage X c n) =
      Architecture.stageDeliveredMessage (receiveOtherPostW rr dn holder rs core X) c n :=
  stageDeliveredMessage_commute_kept (receiveOtherPostW rr dn holder rs core) X c n
    (fun ρ μ π κ => receiveOtherPostW_answer c ρ μ π κ rr dn holder rs core X)
    (fun Y ws => receiveOtherPostW_ledger rr dn holder rs core Y ws)
    (receiveOtherPostW_answerReadsKept c rr dn holder rs core X)
    (receiveOtherPostW_bufferReadsAgree rr dn holder rs core X).words

/-- **A take whose sender is no caller stages, then steps**: where the hand-off
found no caller dequeued, the staged result of the hand-off is the step after
the take on the staged take. -/
theorem stage_handoffG_of_no_call {rr dn : Bool} {holder rs : SeLe4n.ThreadId}
    {S1 S2 : SystemState} {receiver d : SeLe4n.ThreadId} {core : CoreId} (n : Nat)
    (hDQ : rendezvousDequeuedCall S1 d = false)
    (h2 : receiveRendezvousHandoffG rr dn holder rs S1 receiver d core = .ok S2) :
    Architecture.stageDeliveredMessage S2 receiver n =
      receiveOtherPostW rr dn holder rs core (Architecture.stageDeliveredMessage S1 receiver n) := by
  rw [receiveRendezvousHandoffG_of_no_call _ _ _ _ _ _ _ _ hDQ] at h2
  cases h2
  exact (stageDeliveredMessage_receiveOtherPostW rr dn holder rs core S1 receiver n).symm

end SeLe4n.Kernel
