/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReceiveLegRefusal
import SeLe4n.Kernel.IPC.CrossCore.ReceivePostCommute

/-!
# The reply-receive's receive leg refuses as the receive leg does

seL4's `handleReplyRecv` runs `receiveIPC` after the reply.  Its receive leg
differs from the plain receive's only after the take
(`receiveRendezvousHandoffG`): the holder of the context the reply's pop
returned is taken off its core before the dequeued caller's context is lent.
The deschedule moves run links alone, so the lend refuses on that state as on
the state before it, and the leg refuses exactly as `receiveLegRefusal?` reads
the state it is handed.  A reply object with the reserved id `0` is refused
wherever the receive would use it, and is the receive with no reply object
everywhere else.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **The general hand-off refuses as its lend does**, on the state with the
pop's holder taken off its core where the reply-receive takes it off. -/
theorem receiveRendezvousHandoffG_refusal (rr dn : Bool) (holder rs : SeLe4n.ThreadId)
    (st : SystemState) (r d : SeLe4n.ThreadId) (c : Concurrency.CoreId) :
    refusalOf (receiveRendezvousHandoffG rr dn holder rs st r d c) =
      receiveRendezvousDonationRefusal?
        (if rr && dn && !decide (holder = r) then descheduleAtPlacement st holder else st) r d := by
  cases rr
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact applyReceiveRendezvousHandoff_refusal st r d c
  · simp only [Bool.true_and]
    unfold receiveRendezvousHandoffG
    rw [if_pos rfl]
    have hA := receiveLegDeschedule_agree (dn && !decide (holder = r)) holder st
    generalize (if (dn && !decide (holder = r)) = true then descheduleAtPlacement st holder
      else st) = Z at hA ⊢
    have hZ := rendezvousDequeuedCall_of_objectsAgreeOffRunLinks hA d
    by_cases hC : rendezvousDequeuedCall st d = true
    · rw [if_pos hC, ← applyReceiveRendezvousDonation_refusal]
      unfold applyReceiveRendezvousDonation
      rw [hZ, if_pos hC]
      cases applyRendezvousCallDonation Z r d <;> rfl
    · have hF : rendezvousDequeuedCall st d = false := by simpa using hC
      rw [if_neg hC]
      unfold receiveRendezvousDonationRefusal?
      rw [hZ, hF]
      rfl

/-- **The receive leg with the general hand-off refuses as
`receiveLegRefusal?` reads**, on any state, for either receive leg. -/
theorem receiveLegG_refusal (rr dn : Bool) (holder rs : SeLe4n.ThreadId)
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId) (c : Concurrency.CoreId) (st : SystemState) :
    refusalOf (match endpointReceiveDualWithCapsOnCore endpointId receiver replyId c st with
      | (st', .ok (dequeued, summary, _sgi)) =>
          match receiveRendezvousHandoffG rr dn holder rs st' receiver dequeued c with
          | .error e => .error e
          | .ok stDon => .ok ((), Architecture.stageDeliveredMessage stDon receiver summary.capInfo)
      | (_, .error e) => .error e) = receiveLegRefusal? endpointId receiver replyId st := by
  have hR := endpointReceiveDualOnCore_refusal endpointId receiver replyId c st
  unfold receiveLegRefusal?
  unfold endpointReceiveDualWithCapsOnCore
  cases hD : endpointReceiveDualOnCore endpointId receiver replyId c st with
  | mk st' r =>
  rw [hD] at hR
  cases r with
  | error e => simp only [refusalOf] at hR ⊢; rw [← hR]
  | ok v =>
    obtain ⟨dq, sgi⟩ := v
    simp only [refusalOf] at hR
    rw [← hR]
    dsimp only
    have hDon := fun (sF : SystemState) (hF : handoffReadsKept sF st') =>
      endpointReceiveDualOnCore_donationRefusal endpointId receiver replyId c hD hF
    have hKeep := fun (X : SystemState) => handoffReadsKept_of_offRunLinks
      (receiveLegDeschedule_agree (rr && dn && !decide (holder = receiver)) holder X)
    by_cases hN : (receiveRendezvousSender? st endpointId).isNone = true
    · rw [if_pos hN]
      dsimp only
      rw [← hDon _ (hKeep st'), ← receiveRendezvousHandoffG_refusal rr dn holder rs _ _ _ c]
      cases receiveRendezvousHandoffG rr dn holder rs st' receiver dq c <;> rfl
    · obtain ⟨summary, st'', hT⟩ := receiveTransferCaps_ok (receiveCapRequest st endpointId)
        (some endpointId) (receiverCapTarget? st receiver) st'
      rw [if_neg hN, hT]
      dsimp only
      rw [← hDon _ ((hKeep st'').trans (receiveTransferCaps_handoffReadsKept _ _ _ hT)),
        ← receiveRendezvousHandoffG_refusal rr dn holder rs _ _ _ c]
      cases receiveRendezvousHandoffG rr dn holder rs st'' receiver dq c <;> rfl

/-- **A receive given the reserved reply id succeeds only as the receive given
none**: the reserved id is refused wherever the receive would link or stash
it (`linkReply`, `replyStashValid`), and is read nowhere else. -/
theorem endpointReceiveDualOnCore_reserved_ok {endpointId : SeLe4n.ObjId}
    {receiver : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {c : Concurrency.CoreId}
    {st s : SystemState} {v : SeLe4n.ThreadId × Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (h0 : rid.val = 0)
    (h : endpointReceiveDualOnCore endpointId receiver (some rid) c st = (s, .ok v)) :
    endpointReceiveDualOnCore endpointId receiver none c st = (s, .ok v) := by
  obtain ⟨n⟩ := rid
  obtain rfl : n = 0 := h0
  have hLink : ∀ (t : SeLe4n.ThreadId) (X : SystemState),
      ∃ e, SystemState.linkCallerReply t ⟨0⟩ X = .error e := by
    intro t X
    unfold SystemState.linkCallerReply SystemState.linkReply
    cases X.getReply? ⟨0⟩ with
    | none => exact ⟨_, rfl⟩
    | some r =>
      simp only [SeLe4n.ReplyId.isReserved, decide_true, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
  have hStash : st.replyStashValid (some ⟨0⟩) = false := by
    show (match st.getReply? ⟨0⟩ with
      | some r => r.isFree && !(SeLe4n.ReplyId.isReserved ⟨0⟩) && !st.replyStashedAt ⟨0⟩ r
      | none => false) = false
    cases st.getReply? ⟨0⟩ <;> simp [SeLe4n.ReplyId.isReserved]
  unfold endpointReceiveDualOnCore at h ⊢
  cases hE : st.getEndpoint? endpointId with
  | none => rw [hE] at h; dsimp only at h; split at h <;> cases h
  | some ep =>
    rw [hE] at h
    (try dsimp only at h ⊢)
    cases hH : ep.sendQ.head with
    | none =>
      rw [hH] at h
      (try dsimp only at h ⊢)
      split at h
      · cases h
      · rename_i stClean hC
        try rw [hC]
        (try dsimp only at h ⊢)
        split at h
        · cases h
        · rename_i st' hQ
          try rw [hQ]
          (try dsimp only at h ⊢)
          split at h
          · cases h
          · rename_i st'' hS
            try rw [hS]
            (try dsimp only at h ⊢)
            split at h
            · rename_i hT; (try rw [hT]); exact h
            · rw [hStash] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              simp at h
    | some _ =>
      rw [hH] at h
      (try dsimp only at h ⊢)
      split at h
      · cases h
      · rename_i sender senderTcb st' hP
        try rw [hP]
        (try dsimp only at h ⊢)
        cases hI : senderTcb.ipcState <;> simp only [hI, ↓reduceIte, Bool.false_eq_true] at h ⊢
        all_goals first | exact h | skip
        generalize (senderTcb.ipcCanGrant || senderTcb.ipcCanGrantReply) = g at h ⊢
        cases g
        · exact h
        exfalso
        simp only [Option.isSome_some, Bool.and_self, ↓reduceIte] at h
        split at h
        · simp at h
        split at h
        · simp at h
        rename_i st'' _
        obtain ⟨e, he⟩ := hLink sender st''
        simp only [he] at h
        simp at h

/-- The capability-transferring receive given the reserved reply id succeeds
only as the one given none. -/
theorem endpointReceiveDualWithCapsOnCore_reserved_ok {endpointId : SeLe4n.ObjId}
    {receiver : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {c : Concurrency.CoreId}
    {st s : SystemState}
    {v : SeLe4n.ThreadId × CapTransferSummary × Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (h0 : rid.val = 0)
    (h : endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) c st = (s, .ok v)) :
    endpointReceiveDualWithCapsOnCore endpointId receiver none c st = (s, .ok v) := by
  unfold endpointReceiveDualWithCapsOnCore at h ⊢
  dsimp only at h ⊢
  cases hD : endpointReceiveDualOnCore endpointId receiver (some rid) c st with
  | mk s1 r =>
    rw [hD] at h
    cases r with
    | error e => simp at h
    | ok w => rw [endpointReceiveDualOnCore_reserved_ok h0 hD]; exact h

end SeLe4n.Kernel
