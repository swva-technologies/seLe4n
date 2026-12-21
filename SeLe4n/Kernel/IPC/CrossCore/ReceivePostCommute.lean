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
  (μ : Option IpcMessage → Option IpcMessage) (π : UInt64 → UInt64) (κ : Nat → Nat)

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


/-! ## The reply-receive's post-receive steps are the general hand-off -/

/-- Two states whose threads carry the same IPC states, read both ways. -/
def ipcStatesKept (s s' : SystemState) : Prop :=
  ∀ t, (s'.getTcb? t).map TCB.ipcState = (s.getTcb? t).map TCB.ipcState

theorem ipcStatesKept.trans {s s' s'' : SystemState} (h1 : ipcStatesKept s s')
    (h2 : ipcStatesKept s' s'') : ipcStatesKept s s'' := fun t => (h2 t).trans (h1 t)

theorem ipcStatesKept_refl (s : SystemState) : ipcStatesKept s s := fun _ => rfl

theorem ipcStatesKept_of_agree {s s' : SystemState} (h : s'.objectsAgreeOffRunLinks s) :
    ipcStatesKept s s' :=
  fun t => TCB.map_proj_eq_of_map_withoutRunLinks_eq TCB.ipcState (h.getTcb? t)

theorem ipcStatesKept_of_objects_eq {s s' : SystemState} (h : s'.objects = s.objects) :
    ipcStatesKept s s' := by
  intro t
  unfold SystemState.getTcb?
  rw [h]

theorem ipcStatesKept_mapTcbInPlace (s : SystemState) (r : SeLe4n.ThreadId) (g : TCB → TCB)
    (hg : ∀ x, (g x).ipcState = x.ipcState) : ipcStatesKept s (s.mapTcbInPlace r g) := by
  intro t
  by_cases e : r.toObjId = t.toObjId
  · have := SeLe4n.ThreadId.toObjId_injective _ _ e
    subst this
    rw [SystemState.mapTcbInPlace_getTcb?_self]
    cases s.getTcb? r <;> simp [hg]
  · rw [SystemState.mapTcbInPlace_getTcb?_ne _ _ _ _ e]

theorem updatePipBoostOnCore_ipcStatesKept (s : SystemState) (c : CoreId) (t : SeLe4n.ThreadId) :
    ipcStatesKept s (PriorityInheritance.updatePipBoostOnCore s c t) := by
  rw [PriorityInheritance.updatePipBoostOnCore_eq_impl]
  unfold PriorityInheritance.updatePipBoostOnCoreImpl
  split
  · dsimp only
    split
    · exact ipcStatesKept_refl s
    · rw [SystemState.updateTcb_eq_mapTcbInPlace s t
        (fun x => { x with pipBoostCode := PriorityInheritance.computeMaxWaiterCode s t })]
      refine ((ipcStatesKept_mapTcbInPlace s t
        (fun x => { x with pipBoostCode := PriorityInheritance.computeMaxWaiterCode s t })
        (fun _ => rfl)).trans ?_).trans
        (ipcStatesKept_of_objects_eq (markKeyChangeParts_objects _ _ _ _ _))
      split
      · exact ipcStatesKept_of_agree
          (SystemState.runRequeueOnCore_objectsAgreeOffRunLinks _ _ _ _)
      · exact ipcStatesKept_refl _
  · exact ipcStatesKept_refl s

/-- **The chain walk keeps every thread's IPC state, both ways.** -/
theorem propagatePipChainCrossCore_ipcStatesKept (s : SystemState) (t : SeLe4n.ThreadId)
    (ec : CoreId) :
    ipcStatesKept s (PriorityInheritance.propagatePipChainCrossCore s t ec).1 := by
  rw [PriorityInheritance.propagatePipChainCrossCore_eq_walks]
  dsimp only
  generalize s.objects.size = fuel
  induction fuel generalizing s t with
  | zero => exact ipcStatesKept_refl s
  | succ n ih =>
    unfold PriorityInheritance.propagatePipChainStateWalk
    split
    · exact (updatePipBoostOnCore_ipcStatesKept s _ t).trans (ih _ _)
    · exact updatePipBoostOnCore_ipcStatesKept s _ t

theorem rendezvousDequeuedCall_of_ipcStatesKept {s s' : SystemState} (h : ipcStatesKept s s')
    (t : SeLe4n.ThreadId) : rendezvousDequeuedCall s' t = rendezvousDequeuedCall s t := by
  have hm := h t
  unfold rendezvousDequeuedCall lookupTcb
  cases t.isReserved
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases e2 : s'.getTcb? t <;> cases e1 : s.getTcb? t <;> rw [e1, e2] at hm <;>
      first
        | rfl
        | (simp at hm; done)
        | (simp only [Option.map_some, Option.some.injEq] at hm; simp only [hm])
  · rfl

/-- A dequeued caller stays a caller across states carrying IPC states forward. -/
theorem rendezvousDequeuedCall_of_ipcStateCarried {s s' : SystemState}
    (h : ipcStateCarried s s') {t : SeLe4n.ThreadId} (ht : rendezvousDequeuedCall s t = true) :
    rendezvousDequeuedCall s' t = true := by
  unfold rendezvousDequeuedCall lookupTcb at *
  cases hR : t.isReserved
  · simp only [hR, Bool.false_eq_true, ↓reduceIte] at ht ⊢
    cases e : s.getTcb? t with
    | none => rw [e] at ht; cases ht
    | some x =>
      rw [e] at ht
      obtain ⟨x', h', hx⟩ := h t x e
      rw [h']; dsimp only at ht ⊢; rw [hx]; exact ht
  · simp only [hR, ↓reduceIte] at ht; cases ht

/-- **A rendezvous donation that succeeds moves no thread's IPC state.** -/
theorem applyRendezvousCallDonation_ok_ipcStateCarried {X Y : SystemState}
    {receiver donor : SeLe4n.ThreadId} (h : applyRendezvousCallDonation X receiver donor = .ok Y) :
    ipcStateCarried X Y := by
  cases hD : callDonationSchedContext? X donor receiver with
  | none => rw [applyRendezvousCallDonation_ok_self hD h]; exact ipcStateCarried_refl X
  | some sc =>
    rw [applyRendezvousCallDonation_ok_lend hD h]
    exact (donateSchedContextInPlace_ipcStateCarried _ _ _ _).trans
      (ipcStateCarried_migrateSchedContextReplenishment _ _ _ _)

/-- **The reply-receive's post-receive half and priority hand-off are the
general hand-off** at the reply leg's words: whether the pop returned a
context, its holder, and the recorded server. -/
theorem replyRecvPostReceiveDonationR_handoffG (tid rs d : SeLe4n.ThreadId) (core : CoreId)
    (ret? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (st S3 : SystemState) (u : Unit)
    (h : replyRecvPostReceiveDonationR tid rs d core ret? st = .ok (u, S3)) :
    receiveRendezvousHandoffG true ret?.isSome ((ret?.map Prod.snd).getD tid) rs st tid d core =
      .ok (applyReceiveLegPipHandoff S3 tid d rs core) := by
  unfold replyRecvPostReceiveDonationR at h
  unfold receiveRendezvousHandoffG applyReceiveLegPipHandoff
  rw [if_pos rfl]
  cases ret? with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hC : rendezvousDequeuedCall st d = true
    · rw [if_pos hC] at h ⊢
      have hD := applyRendezvousCallDonationR_eq tid d st
      cases hR : applyRendezvousCallDonationR tid d st with
      | error es => rw [hR] at h; cases h
      | ok st2 =>
        rw [hR] at h hD
        cases h
        simp only [refusalCarrying_mapError_ok] at hD
        rw [← hD]
        have hC2 : rendezvousDequeuedCall
            (PriorityInheritance.propagatePipChainCrossCore st2 rs core).1 d = true :=
          rendezvousDequeuedCall_of_ipcStateCarried
            ((applyRendezvousCallDonation_ok_ipcStateCarried hD.symm).trans
              (propagatePipChainCrossCore_ipcStateCarried _ _ _)) hC
        by_cases hE : (rs == tid) = true <;>
          simp only [hE, hC2, ↓reduceIte, applyReceiverPipHandoff, Bool.false_eq_true]
    · have hF : rendezvousDequeuedCall st d = false := by simpa using hC
      rw [if_neg hC] at h ⊢
      cases h
      have hC2 := rendezvousDequeuedCall_of_ipcStatesKept
        (propagatePipChainCrossCore_ipcStatesKept st rs core) d
      rw [hF] at hC2
      by_cases hE : (rs == tid) = true <;>
        simp only [hE, hC2, ↓reduceIte, receiveOtherPostW, Bool.false_eq_true] <;> rfl
  | some p =>
    obtain ⟨sc, hd⟩ := p
    simp only [Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and] at h ⊢
    have hDS : (if (!decide (hd = tid)) = true then descheduleAtPlacement st hd else st) =
        replyRecvHolderDeschedule tid hd st := by
      unfold replyRecvHolderDeschedule
      by_cases e : hd = tid <;> simp [e]
    by_cases hC : rendezvousDequeuedCall st d = true
    · rw [if_pos hC] at h ⊢
      rw [hDS]
      have hD := applyRendezvousCallDonationR_eq tid d (replyRecvHolderDeschedule tid hd st)
      cases hR : applyRendezvousCallDonationR tid d (replyRecvHolderDeschedule tid hd st) with
      | error es => rw [hR] at h; cases h
      | ok st2 =>
        rw [hR] at h hD
        cases h
        simp only [refusalCarrying_mapError_ok] at hD
        rw [← hD]
        have hA : ipcStateCarried st (replyRecvHolderDeschedule tid hd st) := by
          rw [← hDS]; exact ipcStateCarried_of_agree (receiveLegDeschedule_agree _ hd st)
        have hC2 : rendezvousDequeuedCall
            (PriorityInheritance.propagatePipChainCrossCore st2 rs core).1 d = true :=
          rendezvousDequeuedCall_of_ipcStateCarried
            ((hA.trans (applyRendezvousCallDonation_ok_ipcStateCarried hD.symm)).trans
              (propagatePipChainCrossCore_ipcStateCarried _ _ _)) hC
        by_cases hE : (rs == tid) = true <;>
          simp only [hE, hC2, ↓reduceIte, applyReceiverPipHandoff, Bool.false_eq_true]
    · have hF : rendezvousDequeuedCall st d = false := by simpa using hC
      rw [if_neg hC] at h ⊢
      cases h
      have hC2 := rendezvousDequeuedCall_of_ipcStatesKept
        ((ipcStatesKept_of_agree (descheduleAtPlacement_objectsAgreeOffRunLinks st hd)).trans
          (propagatePipChainCrossCore_ipcStatesKept _ rs core)) d
      rw [hF] at hC2
      by_cases hE : (rs == tid) = true <;>
        simp only [hE, hC2, ↓reduceIte, receiveOtherPostW, Bool.false_eq_true] <;> rfl


/-- **A refused post-receive half is the general hand-off refused**, with the
same error. -/
theorem replyRecvPostReceiveDonationR_handoffG_error (tid rs d : SeLe4n.ThreadId) (core : CoreId)
    (ret? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (st s : SystemState)
    (e : KernelError)
    (h : replyRecvPostReceiveDonationR tid rs d core ret? st = .error (e, s)) :
    receiveRendezvousHandoffG true ret?.isSome ((ret?.map Prod.snd).getD tid) rs st tid d core =
      .error e := by
  unfold replyRecvPostReceiveDonationR at h
  unfold receiveRendezvousHandoffG
  rw [if_pos rfl]
  cases ret? with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hC : rendezvousDequeuedCall st d = true
    · rw [if_pos hC] at h ⊢
      have hD := applyRendezvousCallDonationR_eq tid d st
      cases hR : applyRendezvousCallDonationR tid d st with
      | ok st2 => rw [hR] at h; cases h
      | error es =>
        rw [hR] at h hD
        cases h
        simp only [refusalCarrying_mapError_error] at hD
        rw [← hD]
    · rw [if_neg hC] at h; cases h
  | some p =>
    obtain ⟨sc, hd⟩ := p
    simp only [Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and] at h ⊢
    have hDS : (if (!decide (hd = tid)) = true then descheduleAtPlacement st hd else st) =
        replyRecvHolderDeschedule tid hd st := by
      unfold replyRecvHolderDeschedule
      by_cases e : hd = tid <;> simp [e]
    by_cases hC : rendezvousDequeuedCall st d = true
    · rw [if_pos hC] at h ⊢
      rw [hDS]
      have hD := applyRendezvousCallDonationR_eq tid d (replyRecvHolderDeschedule tid hd st)
      cases hR : applyRendezvousCallDonationR tid d (replyRecvHolderDeschedule tid hd st) with
      | ok st2 => rw [hR] at h; cases h
      | error es =>
        rw [hR] at h hD
        cases h
        simp only [refusalCarrying_mapError_error] at hD
        rw [← hD]
    · rw [if_neg hC] at h; cases h

end SeLe4n.Kernel
