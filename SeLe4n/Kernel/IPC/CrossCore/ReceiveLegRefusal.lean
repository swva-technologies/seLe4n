/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.API
import SeLe4n.Kernel.IPC.CrossCore.ReceiveHandoffRefusal

/-!
# The receive leg's refusal, read off its entry state

WS-SX SX53.3 (checks-first): the receive's endpoint leg is the per-core receive,
its capability transfer and the rendezvous hand-off.  The transfer never
refuses (`receiveTransferCaps_ok`) and keeps what the hand-off reads, and the
hand-off's boost never refuses, so the leg refuses exactly as the receive
(`dualReceiveRefusal?`) and then the donation (`handoffRefusal?`) read the
state the leg is handed.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- Its closed terms belong to the compiled reader it is inlined into, so the
-- image holds none under this name.
set_option compiler.extract_closed false in
/-- **The refusal the receive leg answers**, read off the state it is handed:
the receive's, else the hand-off donation's. -/
@[inline] def receiveLegRefusal? (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId) (st : SystemState) (unbound : Bool := false) :
    Option KernelError :=
  match dualReceiveRefusal? endpointId receiver replyId st unbound with
  | some e => some e
  | none => handoffRefusal? endpointId receiver replyId st unbound

/-- The hand-off refuses exactly as its donation does. -/
theorem applyReceiveRendezvousHandoff_refusal (st : SystemState) (receiver dequeued : SeLe4n.ThreadId)
    (c : Concurrency.CoreId) :
    refusalOf (applyReceiveRendezvousHandoff st receiver dequeued c) =
      receiveRendezvousDonationRefusal? st receiver dequeued := by
  rw [← applyReceiveRendezvousDonation_refusal]
  unfold applyReceiveRendezvousHandoff
  cases applyReceiveRendezvousDonation st receiver dequeued <;> rfl

/-- **The receive leg refuses as `receiveLegRefusal?` reads**, on any state. -/
theorem receiveLeg_refusal (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId) (c : Concurrency.CoreId) (st : SystemState) :
    refusalOf (match endpointReceiveDualWithCapsOnCore endpointId receiver replyId c st with
      | (st', .ok (dequeued, summary, _sgi)) =>
          match applyReceiveRendezvousHandoff st' receiver dequeued c with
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
    by_cases hN : (receiveRendezvousSender? st endpointId).isNone = true
    · rw [if_pos hN]
      dsimp only
      rw [← hDon _ (.refl _), ← applyReceiveRendezvousHandoff_refusal _ _ _ c]
      cases applyReceiveRendezvousHandoff st' receiver dq c <;> rfl
    · obtain ⟨summary, st'', hT⟩ := receiveTransferCaps_ok (receiveCapRequest st endpointId)
        (some endpointId) (receiverCapTarget? st receiver) st'
      rw [if_neg hN, hT]
      dsimp only
      rw [← hDon _ (receiveTransferCaps_handoffReadsKept _ _ _ hT),
        ← applyReceiveRendezvousHandoff_refusal _ _ _ c]
      cases applyReceiveRendezvousHandoff st'' receiver dq c <;> rfl

end SeLe4n.Kernel
