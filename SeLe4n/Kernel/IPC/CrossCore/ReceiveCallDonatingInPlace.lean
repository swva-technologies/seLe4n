-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.LongReceiveInPlace
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallDonatingInPlace
import SeLe4n.Kernel.IPC.CrossCore.ReplyCapsReturnDelivered

/-!
# A receive that takes a queued caller and is donated its SchedContext, in place

seL4-MCS's `receiveIPC` taking a caller blocked on the endpoint: the caller is
popped and blocked on the reply, `reply_push` links it to the receiver's reply
object, and, when the receiver is passive (no SchedContext of its own) and the
caller runs on one, `schedContext_donate` hands the caller's context to the
receiver.  When every check of the take
and of the donation passes on the pre-state (`receiveCallDonatesInPlace`), the
take's writes are `storeReceiveCallReady`'s, the donation's each land in their
slot (`donateSchedContextInPlace`), the replenishment migrates between the
caller's and the receiver's home cores (both read off the pre-state), and a
message of at most four words is written straight into the receiver's saved
registers (`performReceiveCallDonatingDelivered`): the receive builds no
object, no message and no table (`receiveCallDonatingTake_delivered`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.Concurrency
open Architecture.RegisterDecode

/-- **A receive taking a queued caller and donated its context writes only its
slots**: the take's (`receiveCallTakesReplyInPlace`) and the donation's
(`callDonationReady`, the caller the donor and the receiver the donee).  Read
off the codes, so the test builds nothing. -/
@[inline] def receiveCallDonatesInPlace (st : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver s : SeLe4n.ThreadId) (sTcb : TCB) (rid : SeLe4n.ReplyId) : Bool :=
  receiveCallTakesReplyInPlace st endpointId receiver s sTcb rid &&
  (match st.getTcb? receiver with
   | some rt => callDonationReady st s receiver sTcb rt rid
   | none => false)

/-- **The receive's take of a donating caller within the inline words,
delivered**: the caller popped, blocked on the reply and linked, the receiver
made ready holding no message, the caller's context donated to the receiver,
its replenishment migrated from `donorHome` to `doneeHome`, then the caller's inline
words, read from its saved registers `rf`, written into the receiver's saved registers.
The proofs' form: the compiled take runs `performReceiveCallLending`, one body for both
values of its `donating` flag. -/
noncomputable def performReceiveCallDonatingDelivered (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId)
    (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome : CoreId) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (rr dn : Bool) (holder : SeLe4n.ThreadId) :
    SystemState :=
  let Y := (receiveCallMidW rr dn holder (storeReceiveCallReady st endpointId s receiver rid)
        s receiver scId donorHome doneeHome true)
  writeDeliveredFrameIfReady Y receiver
    (Architecture.regMessageFrameW SeLe4n.arm64DefaultLayout rf len badgeWord badged)
    (fun _ => Y)

/-- **The receive's take of a donating caller within the inline words,
delivered, is the specification's**: under `receiveCallDonatesInPlace`, for a
caller blocked by a routed capability-free call of at most four words, the
WithCaps receive installs nothing and commits the take, the rendezvous donates
the caller's context to the receiver (`donateSchedContext`, in place) and
migrates its replenishment between the two threads' home cores, which the take
leaves where the pre-state had them, and staging the receiver's message writes
`performReceiveCallDonatingDelivered`'s state. -/
theorem receiveCallDonatingTake_delivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (core : CoreId)
    (s : SeLe4n.ThreadId) (sTcb : TCB) (len : Nat)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hG : receiveCallDonatesInPlace st endpointId receiver s sTcb rid = true)
    (hLT : sTcb.lendsOnTake = true)
    (hS : BlockedSenderShort st endpointId s sTcb len) :
    endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
        (receiveCallTakeState st endpointId s sTcb receiver rid,
          .ok (s, { results := #[] }, none)) ∧
      applyReceiveRendezvousDonation (receiveCallTakeState st endpointId s sTcb receiver rid)
          receiver s =
        .ok (migrateSchedContextReplenishment
          (donateSchedContextInPlace (receiveCallTakeState st endpointId s sTcb receiver rid)
            s receiver ⟨sTcb.scBindingScCode⟩) ⟨sTcb.scBindingScCode⟩
          (determineTargetCore st s) (determineTargetCore st receiver)) ∧
      Architecture.stageDeliveredMessage (migrateSchedContextReplenishment
            (donateSchedContextInPlace (receiveCallTakeState st endpointId s sTcb receiver rid)
              s receiver ⟨sTcb.scBindingScCode⟩) ⟨sTcb.scBindingScCode⟩
            (determineTargetCore st s) (determineTargetCore st receiver)) receiver 0 =
        performReceiveCallDonatingDelivered st endpointId s receiver rid
          ⟨sTcb.scBindingScCode⟩ (determineTargetCore st s) (determineTargetCore st receiver) sTcb.registerContext len (SeLe4n.Badge.ofWord sTcb.ipcBadge)
          sTcb.ipcBadged false false receiver ∧
      rendezvousDequeuedCall (receiveCallTakeState st endpointId s sTcb receiver rid) s = true ∧
      applyRendezvousCallDonation (receiveCallTakeState st endpointId s sTcb receiver rid)
          receiver s =
        .ok (migrateSchedContextReplenishment
          (donateSchedContextInPlace (receiveCallTakeState st endpointId s sTcb receiver rid)
            s receiver ⟨sTcb.scBindingScCode⟩) ⟨sTcb.scBindingScCode⟩
          (determineTargetCore st s) (determineTargetCore st receiver)) := by
  have hG' := hG
  simp only [receiveCallDonatesInPlace, Bool.and_eq_true] at hG'
  obtain ⟨hTR, hDR⟩ := hG'
  obtain ⟨hTake, hIpc, hBs, hBr, hF1, hF2, hF3, hF4, ⟨ct', hTc', hro'⟩, hDs, hDr⟩ :=
    receiveCallTake_inPlace_facts st endpointId ep receiver rid core s sTcb hE hH hT hTR
  have hTR' := hTR
  simp only [receiveCallTakesReplyInPlace, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne,
    ne_eq] at hTR'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSG, hRRes⟩, hRS⟩, hLR⟩, hFR⟩, hLQ⟩, hFQ⟩, _⟩, _⟩, hRp⟩, _⟩ := hTR'
  have hSG' := hSG
  simp only [sendWakesInPlace, Bool.and_eq_true, Bool.not_eq_true'] at hSG'
  obtain ⟨⟨hSRes, _⟩, hFE⟩ := hSG'
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  split at hDR
  case h_2 => cases hDR
  rename_i rt hRTo
  split at hRp
  case h_2 => cases hRp
  rename_i rp hRp0
  have hFree := hRp
  simp only [Reply.isFree, Bool.and_eq_true, Option.isNone_iff_eq_none] at hFree
  obtain ⟨⟨⟨-, hRpPrev⟩, hRpNext⟩, -⟩ := hFree
  unfold callDonationReady at hDR
  rw [Bool.and_eq_true, beq_iff_eq] at hDR
  obtain ⟨hRB, hDR⟩ := hDR
  obtain ⟨k, hk, hk0⟩ : ∃ k, sTcb.scBindingScCode = k ∧ ¬k = 0 :=
    ⟨_, rfl, fun h => by simp only [h, ↓reduceIte, Bool.false_eq_true] at hDR⟩
  rw [hk] at hDR
  simp only [hk0, ↓reduceIte, Bool.and_eq_true] at hDR
  obtain ⟨⟨hLsc, hFsc⟩, hScM⟩ := hDR
  obtain ⟨sc, hSc⟩ : ∃ sc, st.getSchedContext? ⟨k⟩ = some sc := by
    cases h : st.getSchedContext? ⟨k⟩ with
    | none => rw [h] at hScM; cases hScM
    | some sc => exact ⟨sc, rfl⟩
  rw [hSc] at hScM
  simp only [Bool.and_eq_true] at hScM
  obtain ⟨hBT, hOldM⟩ := hScM
  have hScId : (⟨sTcb.scBindingScCode⟩ : SeLe4n.SchedContextId) = ⟨k⟩ := by rw [hk]
  rw [hScId]
  generalize hT' : receiveCallTakeState st endpointId s sTcb receiver rid = T at *
  have hR' := hF4 rp hRp0
  have hRpO : st.objects[rid.toObjId]? = some (.reply rp) :=
    (SystemState.getReply?_eq_some_iff _ _ _).mp hRp0
  have hScO : st.objects[(SeLe4n.SchedContextId.toObjId ⟨k⟩)]? = some (.schedContext sc) :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
  have hScR : (SeLe4n.SchedContextId.toObjId ⟨k⟩) ≠ rid.toObjId := fun h => by
    rw [h, hRpO] at hScO; cases hScO
  have hSc' : T.getSchedContext? ⟨k⟩ = some sc :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr
      (hF3 _ _ (fun _ h => by cases h) (fun _ h => by cases h) hScR hScO)
  have hB : sc.boundThread = some s :=
    (SeLe4n.ThreadId.ofLinkCode_eq_some_iff _ _).mpr hBT
  have hC' : lookupTcb T s = some ct' := by
    unfold lookupTcb; simp only [hSRes, Bool.false_eq_true, ↓reduceIte, hTc']
  have hCaller : ({ rp with callerCode := SeLe4n.ThreadId.linkCode (some s) } : Reply).caller
      ≠ none := by
    show SeLe4n.ThreadId.ofLinkCode (SeLe4n.ThreadId.linkCode (some s)) ≠ none
    rw [SeLe4n.ThreadId.ofLinkCode_linkCode _
      (fun e => lookupTcb_some_link_ne hC' (Option.some.inj e))]
    exact Option.some_ne_none _
  have hNe : sc.scReply ≠ some rid := by
    revert hOldM
    cases sc.scReply with
    | none => intro _ h; cases h
    | some old =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      intro h e; exact h.1.1.1 (Option.some.inj e)
  have hOld : ∀ old, sc.scReply = some old →
      (∃ oR, T.getReply? old = some oR) ∧
      storeLeavesIndexAndTypes T old.toObjId .reply = true ∧
      T.objects.findsKey old.toObjId = true := by
    intro old hso
    rw [hso] at hOldM
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isSome_iff_exists] at hOldM
    obtain ⟨⟨⟨hOR, hOL⟩, hOF⟩, oR, hoR⟩ := hOldM
    have hON : old.toObjId ≠ rid.toObjId := fun h => hOR (SeLe4n.ReplyId.toObjId_injective _ _ h)
    exact ⟨⟨oR, (SystemState.getReply?_eq_some_iff _ _ _).mpr
        (hF3 _ _ (fun _ h => by cases h) (fun _ h => by cases h) hON
          ((SystemState.getReply?_eq_some_iff _ _ _).mp hoR))⟩,
      hF2 hOL, (hF1 _).trans hOF⟩
  obtain ⟨rt', hTr', hbr'⟩ := Option.map_eq_some_iff.mp (hBr.trans (by rw [hRTo]; rfl))
  have hDon := donateSchedContext_eq_inPlace T s receiver ⟨k⟩ sc ct' rt' rid _ hSc' hB hC' hro'
    hR' hRpPrev hRpNext hCaller hNe hOld hTr' hRRes (hF2 hLsc) ((hF1 _).trans hFsc) (hF2 hLQ)
    ((hF1 _).trans hFQ) (hF2 (storeLeavesIndexAndTypes_of_getTcb? hTs))
    ((hF1 _).trans (SeLe4n.Model.ObjectStore.findsKey_of_getElem? hT)) (hF2 hLR)
  have hDonId : callDonationSchedContext? T s receiver = some ⟨k⟩ := by
    rw [callDonationSchedContext?_congr (s := st) hBs hBr, callDonationSchedContext?_eq_bindings]
    simp only [lookupTcb, hRRes, hSRes, Bool.false_eq_true, ↓reduceIte, hRTo, hTs,
      Option.map_some]
    show donationOfBindings (some (SchedContextBinding.ofCodes rt.scBindingScCode
      rt.scBindingOwnerCode)) (some (SchedContextBinding.ofCodes sTcb.scBindingScCode
      sTcb.scBindingOwnerCode)) = _
    rw [hRB, hk]
    by_cases ho : sTcb.scBindingOwnerCode = 0 <;>
      simp [SchedContextBinding.ofCodes, donationOfBindings, ho, hk0, SchedContextBinding.scId?]
  obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIpc
  have hCall : rendezvousDequeuedCall T s = true := by
    unfold rendezvousDequeuedCall
    simp only [lookupTcb, hSRes, Bool.false_eq_true, ↓reduceIte, hx, hxI]
    exact (receiveCallTakeState_lendsOnTake (t := sTcb) hT' hx (by assumption)).trans hLT
  obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp
    ((SeLe4n.ThreadId.toValid?_isSome_iff s).mpr hSRes)
  obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp
    ((SeLe4n.ThreadId.toValid?_isSome_iff receiver).mpr hRRes)
  have hsv' := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hsv
  have hrv' := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hrv
  have hDonE : applyRendezvousCallDonation T receiver s =
      .ok (migrateSchedContextReplenishment (donateSchedContextInPlace T s receiver ⟨k⟩) ⟨k⟩
        (determineTargetCore st s) (determineTargetCore st receiver)) := by
    unfold applyRendezvousCallDonation
    simp only [hsv, hrv]
    unfold applyCallDonationOnCore
    rw [applyCallDonation_characterisation, hsv', hrv', hDonId]
    dsimp only
    rw [hDon]
    simp only [hDs, hDr]
  refine ⟨?_, ?_, ?_, hCall, hDonE⟩
  · have hSnd : receiveRendezvousSender? st endpointId = some s := by
      simp only [receiveRendezvousSender?, (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE,
        Option.bind_some, hH]
    have hReq : receiveCapRequest st endpointId = none := by
      unfold receiveCapRequest
      rw [hSnd]
      simp only [hTs]
      exact hS.1
    unfold endpointReceiveDualWithCapsOnCore
    rw [hTake]
    simp only [hSnd, hReq, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rw [applyReceiveRendezvousDonation_of_call _ _ _ hCall, hDonE]
  · rw [← hT', receiveCallTakeState_eq_hold _ _ _ _ _ _,
      donateSchedContextInPlace_msg _ _ _ _ _ _ _ _ hRS,
      migrateSchedContextReplenishment_mapTcbInPlace]
    have hSz : (blockedSenderMessage (storePopHead st endpointId s) s
        sTcb).registers.size ≤ 4 := by
      rw [hS.2]
      simp only [Architecture.regMessageBody_size, Architecture.regMessageLength]
      have : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
      omega
    rw [stageDeliveredMessage_holdMessage _ _ _ hSz,
      hS.2,
      Architecture.returnFrameOfMessage_regMessageBody, TCB.ipcBadgeView_eq_opt]
    unfold performReceiveCallDonatingDelivered
    rw [receiveCallMidW_false_lend, Architecture.regMessageFrameW_eq]
    exact writeDeliveredFrameIfReady_of_ready _ _ _
      (ipcStateHolds.forall (ipcStateHolds.of_carried (fun t x hx => ⟨x,
        (migrateSchedContextReplenishment_getTcb? _ _ _ _ t).trans hx, rfl⟩)
        (ipcStateHolds.of_carried (donateSchedContextInPlace_ipcStateCarried _ _ _ _)
          (storeReceiveCallReady_ready_of_tcb st endpointId receiver rid s rt hRTo hRS))))

/-- **A call that lends lends the caller's context**: where the donation is not
nothing, the receiver is unbound and the caller's binding word names the
context it lends. -/
theorem donationOfBindings_of_lends {ct rt : TCB} (h : callDonatesNothing ct rt = false) :
    donationOfBindings (some rt.schedContextBinding) (some ct.schedContextBinding) =
      some ⟨ct.scBindingScCode⟩ := by
  have hr : rt.schedContextBinding = .unbound ∧ ct.schedContextBinding ≠ .unbound := by
    unfold callDonatesNothing at h; revert h
    cases rt.schedContextBinding <;> cases ct.schedContextBinding <;> simp
  rw [hr.1]
  show ct.schedContextBinding.scId? = _
  have h0 : ct.scBindingScCode ≠ 0 := fun e => hr.2 (by
    show SchedContextBinding.ofCodes _ _ = _
    rw [e]; rfl)
  exact SchedContextBinding.scId?_ofCodes_of_ne_zero _ h0

/-- **The donating take that succeeds, delivered**: as
`receiveCallTake_delivered_ok` for a caller whose call lends its context to the
receiver (`callLendsNothing` false), asking only the caller's shape, that the
receiver has a TCB, and a short frame.  Each write the
specification made succeeded, so the take is the written take
(`receiveCallTake_ok_eq`) and the donation is the in-place lend
(`applyRendezvousCallDonation_ok_lend`); no slot guard is asked. -/
theorem receiveCallDonatingTake_delivered_ok (st S1 S2 : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (core : CoreId)
    (s d : SeLe4n.ThreadId) (sTcb : TCB) (len : Nat)
    (summary : CapTransferSummary) (sgi : Option (CoreId × SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : callerLinksReply sTcb true = true)
    (hLT : sTcb.lendsOnTake = true)
    (hDL : callLendsNothing st receiver sTcb = false)
    (hRx : ∃ rt, st.getTcb? receiver = some rt)
    (hS : BlockedSenderShort st endpointId s sTcb len)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
      (S1, .ok (d, summary, sgi)))
    {rr dn : Bool} {holder : SeLe4n.ThreadId}
    (h2 : receiveRendezvousHandoffG rr dn holder S1 receiver d = .ok S2) :
    Architecture.stageDeliveredMessage S2 receiver summary.capInfo =
      performReceiveCallDonatingDelivered st endpointId s receiver rid
        ⟨sTcb.scBindingScCode⟩ (determineTargetCore st s) (determineTargetCore st receiver) sTcb.registerContext len (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged rr dn holder := by
  have hEp : st.getEndpoint? endpointId = some ep :=
    (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, hEp, Option.bind_some, hH]
  have hReq : receiveCapRequest st endpointId = none := by
    unfold receiveCapRequest
    rw [hSnd]
    simp only [hTs]
    exact hS.1
  unfold endpointReceiveDualWithCapsOnCore at h1
  simp only [hSnd, hReq, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h1
  split at h1
  · cases h1
  · rename_i S0 d0 sgi0 hDual
    have hTC : receiveTransferCaps none endpointId (receiverCapTarget? st receiver) S0 =
        .ok ({ results := #[] }, S0) := rfl
    rw [hTC] at h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    obtain ⟨rfl, -, hS0, ⟨t0, hP⟩, hRRes, hRS⟩ :=
      receiveCallTake_ok_eq (receiver := receiver) hEp hH hTs hNC hDual
    subst hS0
    have hSRes : d0.isReserved = false := by
      unfold lookupTcb at hP; cases h : d0.isReserved <;> simp_all
    have hIpc := receiveCallTakeState_callerBlocked st endpointId d0 sTcb receiver rid t0
      (getTcb?_of_lookupTcb _ _ _ hP) hRS
    have hBs := receiveCallTakeState_bindings st endpointId d0 sTcb receiver rid d0
    have hBr := receiveCallTakeState_bindings st endpointId d0 sTcb receiver rid receiver
    obtain ⟨rt, hRTo, hDN⟩ : ∃ rt, st.getTcb? receiver = some rt ∧
        callDonatesNothing sTcb rt = false := by
      obtain ⟨rt, hrt⟩ := hRx
      unfold callLendsNothing at hDL
      rw [hrt] at hDL
      exact ⟨rt, hrt, hDL⟩
    obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIpc
    generalize hTdef : receiveCallTakeState st endpointId d0 sTcb receiver rid = T at *
    have hCall : rendezvousDequeuedCall T d0 = true := by
      unfold rendezvousDequeuedCall
      simp only [lookupTcb, hSRes, Bool.false_eq_true, ↓reduceIte, hx, hxI]
      exact (receiveCallTakeState_lendsOnTake (t := sTcb) hTdef hx (by assumption)).trans hLT
    have hDonId : callDonationSchedContext? T d0 receiver = some ⟨sTcb.scBindingScCode⟩ := by
      rw [callDonationSchedContext?_congr (s := st) hBs hBr, callDonationSchedContext?_eq_bindings]
      simp only [lookupTcb, hRRes, hSRes, Bool.false_eq_true, ↓reduceIte, hRTo, hTs,
        Option.map_some]
      exact donationOfBindings_of_lends hDN
    obtain rfl := receiveRendezvousHandoffG_call_lend hCall hDonId h2
    rw [← hTdef, receiveCallTakeState_determineTargetCore,
      receiveCallTakeState_determineTargetCore, CapTransferSummary.capInfo_empty,
      receiveCallTakeState_eq_hold _ _ _ _ _ _,
      receiveCallMidW_msg _ _ _ _ _ _ _ _ _ _ _ _ _ _ hRS]
    have hSz : (blockedSenderMessage (storePopHead st endpointId d0) d0
        sTcb).registers.size ≤ 4 := by
      rw [hS.2]
      simp only [Architecture.regMessageBody_size, Architecture.regMessageLength]
      have : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
      omega
    rw [stageDeliveredMessage_holdMessage _ _ _ hSz, hS.2,
      Architecture.returnFrameOfMessage_regMessageBody, TCB.ipcBadgeView_eq_opt]
    unfold performReceiveCallDonatingDelivered
    rw [Architecture.regMessageFrameW_eq]
    exact writeDeliveredFrameIfReady_of_ready _ _ _
      (ipcStateHolds.of_carried (receiveCallMidW_ipcStateCarried _ _ _ _ _ _ _ _ _ _)
        (storeReceiveCallReady_ready_of_tcb st endpointId receiver rid d0 rt hRTo hRS)).forall

/-- **The in-place donation reads no IPC buffer**: it rewrites a context, the
taken caller's reply frame and the frame below it, two threads' binding codes
and the scheduler's marks, never a VSpace root, a buffer address, a frame, a
CNode or the machine. -/
theorem ipcBufferReadsAgree_donateSchedContextInPlace (st : SystemState)
    (client server : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) :
    ipcBufferReadsAgree (donateSchedContextInPlace st client server scId) st := by
  unfold donateSchedContextInPlace
  split
  · exact .refl st
  rename_i sc _
  split
  · exact .refl st
  rename_i donor _
  dsimp only
  by_cases hk : donor.replyObjectCode = 0
  · rw [ite_eq_left hk]; exact .refl st
  rw [ite_eq_right hk]
  split
  · exact .refl st
  split
  · exact .refl st
  refine (ipcBufferReadsAgree_markKeyChangeParts _ _ _ _).trans ?_
  refine (ipcBufferReadsAgree_markCandidacyGainFor _ _ _).trans ?_
  refine (ipcBufferReadsAgree_markKeyChangeParts _ _ _ _).trans ?_
  refine (ipcBufferReadsAgree_markCandidacyGainFor _ _ _).trans ?_
  have hRV : ∀ (g : Reply → Reply) (o : KernelObject),
      ipcBufferViewOf (SystemState.mapReplyObject g o) = ipcBufferViewOf o := by
    intro g o; cases o <;> rfl
  have U : ∀ (f : SchedContext → SchedContext) (k : SeLe4n.ObjId) (g : Reply → Reply),
      ipcBufferReadsAgree ((st.updateSchedContext scId f).modifyObject k
        (SystemState.mapReplyObject g)) st := fun f k g =>
    (ipcBufferReadsAgree_modifyObject _ _ _ (hRV g)).trans
      (ipcBufferReadsAgree_updateSchedContext st scId f)
  split
  · refine (ipcBufferReadsAgree_updateTcb _ _ _ ?_).trans
      ((ipcBufferReadsAgree_updateTcb _ _ _ ?_).trans ?_)
    · exact fun _ => ⟨rfl, rfl⟩
    · exact fun _ => ⟨rfl, rfl⟩
    · exact U _ _ _
  · refine (ipcBufferReadsAgree_updateTcb _ _ _ ?_).trans
      ((ipcBufferReadsAgree_updateTcb _ _ _ ?_).trans
        ((ipcBufferReadsAgree_modifyObject _ _ _ (hRV _)).trans ?_))
    · exact fun _ => ⟨rfl, rfl⟩
    · exact fun _ => ⟨rfl, rfl⟩
    · exact U _ _ _

/-- **A lend reads no IPC buffer**: the in-place donation and the migration of
the lent context's replenishment write no VSpace root, buffer address, frame
or machine word. -/
theorem ipcBufferReadsAgree_migrateDonateInPlace (X : SystemState)
    (donor donee : SeLe4n.ThreadId) (scS : SeLe4n.SchedContextId) (dh rh : CoreId) :
    ipcBufferReadsAgree (migrateSchedContextReplenishment
      (donateSchedContextInPlace X donor donee scS) scS dh rh) X :=
  (ipcBufferReadsAgree_of_offReleaseLinks (migrateSchedContextReplenishment_agree _ scS dh rh)
    (migrateSchedContextReplenishment_machine _ scS dh rh)).trans
    (ipcBufferReadsAgree_donateSchedContextInPlace X donor donee scS)

/-- **The middle of a take reads every buffer alike**: the holder's deschedule
and the lend write no VSpace root, buffer address, frame or machine word. -/
theorem receiveCallMidW_bufferReadsAgree (rr dn : Bool) (holder : SeLe4n.ThreadId)
    (X : SystemState) (s receiver : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome : CoreId) (donating : Bool) :
    ipcBufferReadsAgree (receiveCallMidW rr dn holder X s receiver scId donorHome doneeHome
      donating) X := by
  cases donating
  · exact receiveCallMidW_noLend_bufferReadsAgree rr dn holder X s receiver scId donorHome
      doneeHome
  unfold receiveCallMidW
  dsimp only
  have h1 : ipcBufferReadsAgree (if (rr && dn && !decide (holder = receiver)) = true then
      descheduleAtPlacement X holder else X) X := by
    split
    · exact ipcBufferReadsAgree_descheduleAtPlacement _ _
    · exact .refl _
  generalize (if (rr && dn && !decide (holder = receiver)) = true then
    descheduleAtPlacement X holder else X) = X1 at h1 ⊢
  exact (ipcBufferReadsAgree_migrateDonateInPlace X1 s receiver scId donorHome doneeHome).trans h1

/-- **The receive's take of a blocked long caller that lends, delivered**:
`performReceiveCallDeliveredLong` with the caller's context lent to the
receiver in place after the caller's link
(`performReceiveCallDonatingDelivered`'s lend). The proofs'
form: the compiled take runs `performReceiveCallLendingLong`, one body for both values of its
`donating` flag. -/
noncomputable def performReceiveCallDonatingDeliveredLong (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId)
    (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome : CoreId) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (rr dn : Bool) (holder : SeLe4n.ThreadId) :
    SystemState :=
  deliverLongSendFrame (receiveCallMidW rr dn holder (storeReceiveCallReady st endpointId s receiver rid)
        s receiver scId donorHome doneeHome true) receiver
    SeLe4n.arm64DefaultLayout rf len s badgeWord badged 0

/-- **The donating long take that succeeds, delivered**: as
`receiveCallDonatingTake_delivered_ok` for a caller blocked by a routed long
frame whose overflow slots all read (`receiveCallLongTake_delivered_ok`'s
frame); the lend writes no buffer, so the overflow words read after it are the
caller's. -/
theorem receiveCallDonatingLongTake_delivered_ok (st S1 S2 : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (core : CoreId) (s d : SeLe4n.ThreadId) (sTcb : TCB)
    (capAddr : SeLe4n.CPtr) (mi : MessageInfo)
    (summary : CapTransferSummary) (sgi : Option (CoreId × SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : callerLinksReply sTcb true = true)
    (hLT : sTcb.lendsOnTake = true)
    (hDL : callLendsNothing st receiver sTcb = false)
    (hRx : ∃ rt, st.getTcb? receiver = some rt)
    (hF : sTcb.ipcFaultSend = false)
    (hR : registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
        .sendLong capAddr mi ∨
      registerRoutedSyscall
      (SeLe4n.Kernel.Architecture.RegisterDecode.blockedSenderCode SeLe4n.arm64DefaultLayout sTcb.registerContext) SeLe4n.arm64DefaultLayout sTcb.registerContext 32 =
        .callLong capAddr mi)
    (hRead : ∀ j, j < mi.length - 4 →
      ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st s j = .ok w)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
      (S1, .ok (d, summary, sgi)))
    {rr dn : Bool} {holder : SeLe4n.ThreadId}
    (h2 : receiveRendezvousHandoffG rr dn holder S1 receiver d = .ok S2) :
    Architecture.stageDeliveredMessage S2 receiver summary.capInfo =
      performReceiveCallDonatingDeliveredLong st endpointId s receiver rid
        ⟨sTcb.scBindingScCode⟩ (determineTargetCore st s) (determineTargetCore st receiver) sTcb.registerContext mi.length (SeLe4n.Badge.ofWord sTcb.ipcBadge)
        sTcb.ipcBadged rr dn holder := by
  have hEp : st.getEndpoint? endpointId = some ep :=
    (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, hEp, Option.bind_some, hH]
  have hReq : receiveCapRequest st endpointId = none := by
    unfold receiveCapRequest
    rw [hSnd]
    simp only [hTs]
    exact (blockedSender_of_routedLong st s sTcb capAddr mi hR hRead hF).1
  unfold endpointReceiveDualWithCapsOnCore at h1
  simp only [hSnd, hReq, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h1
  split at h1
  · cases h1
  · rename_i S0 d0 sgi0 hDual
    have hTC : receiveTransferCaps none endpointId (receiverCapTarget? st receiver) S0 =
        .ok ({ results := #[] }, S0) := rfl
    rw [hTC] at h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    obtain ⟨rfl, -, hS0, ⟨t0, hP⟩, hRRes, hRS⟩ :=
      receiveCallTake_ok_eq (receiver := receiver) hEp hH hTs hNC hDual
    subst hS0
    have hSRes : d0.isReserved = false := by
      unfold lookupTcb at hP; cases h : d0.isReserved <;> simp_all
    have hIpc := receiveCallTakeState_callerBlocked st endpointId d0 sTcb receiver rid t0
      (getTcb?_of_lookupTcb _ _ _ hP) hRS
    have hBs := receiveCallTakeState_bindings st endpointId d0 sTcb receiver rid d0
    have hBr := receiveCallTakeState_bindings st endpointId d0 sTcb receiver rid receiver
    obtain ⟨rt, hRTo, hDN⟩ : ∃ rt, st.getTcb? receiver = some rt ∧
        callDonatesNothing sTcb rt = false := by
      obtain ⟨rt, hrt⟩ := hRx
      unfold callLendsNothing at hDL
      rw [hrt] at hDL
      exact ⟨rt, hrt, hDL⟩
    obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIpc
    generalize hTdef : receiveCallTakeState st endpointId d0 sTcb receiver rid = T at *
    have hCall : rendezvousDequeuedCall T d0 = true := by
      unfold rendezvousDequeuedCall
      simp only [lookupTcb, hSRes, Bool.false_eq_true, ↓reduceIte, hx, hxI]
      exact (receiveCallTakeState_lendsOnTake (t := sTcb) hTdef hx (by assumption)).trans hLT
    have hDonId : callDonationSchedContext? T d0 receiver = some ⟨sTcb.scBindingScCode⟩ := by
      rw [callDonationSchedContext?_congr (s := st) hBs hBr, callDonationSchedContext?_eq_bindings]
      simp only [lookupTcb, hRRes, hSRes, Bool.false_eq_true, ↓reduceIte, hRTo, hTs,
        Option.map_some]
      exact donationOfBindings_of_lends hDN
    obtain rfl := receiveRendezvousHandoffG_call_lend hCall hDonId h2
    rw [← hTdef, receiveCallTakeState_determineTargetCore,
      receiveCallTakeState_determineTargetCore, CapTransferSummary.capInfo_empty,
      receiveCallTakeState_eq_hold _ _ _ _ _ _,
      receiveCallMidW_msg _ _ _ _ _ _ _ _ _ _ _ _ _ _ hRS]
    have hAP := ipcBufferReadsAgree_storePopHead st endpointId d0
    have hReadP : ∀ j, j < mi.length - 4 → ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr
        (storePopHead st endpointId d0) d0 j = .ok w := fun j hj => by
      rw [hAP.ipcBufferReadMr]; exact hRead j hj
    rw [(blockedSender_of_routedLong _ d0 sTcb capAddr mi hR hReadP hF).2,
      TCB.ipcBadgeView_eq_opt]
    have hGt := (routedLong_length hR).1
    have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
    rw [hSz] at hGt
    have hAX := ((receiveCallMidW_bufferReadsAgree rr dn holder _ d0 receiver ⟨sTcb.scBindingScCode⟩
        (determineTargetCore st d0) (determineTargetCore st receiver) true).trans
      ((ipcBufferReadsAgree_storeReceiveCallReady st endpointId d0
        receiver rid).trans hAP.symm))
    unfold performReceiveCallDonatingDeliveredLong
    exact (deliverLongSendFrame_eq _ _ receiver d0 SeLe4n.arm64DefaultLayout
      sTcb.registerContext mi.length _ _ 0 hAX.words hSz (by omega)
      (ipcStateHolds.of_carried (receiveCallMidW_ipcStateCarried _ _ _ _ _ _ _ _ _ _)
        (storeReceiveCallReady_ready_of_tcb st endpointId receiver rid d0 rt hRTo hRS)).forall).symm

/-- **The receive's take of a queued fault that lends, delivered**:
`performFaultReceiveDelivered` with the caller's context lent to the receiver
in place after the caller's link. The proofs'
form: the compiled take runs `performFaultReceiveLending`, one body for both values of its
`donating` flag. -/
noncomputable def performFaultReceiveDonatingDelivered (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId)
    (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome : CoreId) (badgeWord : SeLe4n.Badge) (badged : Bool) (k : Nat)
    (flag : Bool) (w0 w1 : UInt64) (lk : UInt64)
    (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) (rr dn : Bool) (holder : SeLe4n.ThreadId) :
    SystemState :=
  deliverFaultFrame (receiveCallMidW rr dn holder (storeReceiveCallReady st endpointId s receiver rid)
        s receiver scId donorHome doneeHome true) receiver
    badgeWord badged k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7

/-- **The donating fault take that succeeds, delivered**: as
`receiveFaultTake_delivered_ok` for a caller whose call lends its context to
the receiver (`callLendsNothing` false); the lend moves no thread's IPC state,
so the receiver is still ready when the fault is written. -/
theorem receiveFaultDonatingTake_delivered_ok (st S1 S2 : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (core : CoreId) (s d : SeLe4n.ThreadId) (sTcb : TCB) (f : Fault)
    (summary : CapTransferSummary) (sgi : Option (CoreId × SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : callerLinksReply sTcb true = true)
    (hLT : sTcb.lendsOnTake = true)
    (hDL : callLendsNothing st receiver sTcb = false)
    (hRx : ∃ rt, st.getTcb? receiver = some rt)
    (hF : sTcb.ipcFaultSend = true) (hf : sTcb.faultWords.fault? = some f)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
      (S1, .ok (d, summary, sgi)))
    {rr dn : Bool} {holder : SeLe4n.ThreadId}
    (h2 : receiveRendezvousHandoffG rr dn holder S1 receiver d = .ok S2) :
    Architecture.stageDeliveredMessage S2 receiver summary.capInfo =
      performFaultReceiveDonatingDelivered st endpointId s receiver rid
        ⟨sTcb.scBindingScCode⟩ (determineTargetCore st s) (determineTargetCore st receiver) (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.faultKind sTcb.faultFlag
        sTcb.faultWord0 sTcb.faultWord1 sTcb.faultLookup sTcb.faultIp sTcb.faultSp sTcb.faultLr
        sTcb.faultSpsr sTcb.faultX0 sTcb.faultX1 sTcb.faultX2 sTcb.faultX3 sTcb.faultX4
        sTcb.faultX5 sTcb.faultX6 sTcb.faultX7 rr dn holder := by
  have hEp : st.getEndpoint? endpointId = some ep :=
    (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE
  have hTs : st.getTcb? s = some sTcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hSnd : receiveRendezvousSender? st endpointId = some s := by
    simp only [receiveRendezvousSender?, hEp, Option.bind_some, hH]
  have hReq : receiveCapRequest st endpointId = none := by
    unfold receiveCapRequest
    rw [hSnd]
    simp only [hTs, blockedSenderCapRequest, hF, ↓reduceIte]
  unfold endpointReceiveDualWithCapsOnCore at h1
  simp only [hSnd, hReq, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h1
  split at h1
  · cases h1
  · rename_i S0 d0 sgi0 hDual
    have hTC : receiveTransferCaps none endpointId (receiverCapTarget? st receiver) S0 =
        .ok ({ results := #[] }, S0) := rfl
    rw [hTC] at h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    obtain ⟨rfl, -, hS0, ⟨t0, hP⟩, hRRes, hRS⟩ :=
      receiveCallTake_ok_eq (receiver := receiver) hEp hH hTs hNC hDual
    subst hS0
    have hSRes : d0.isReserved = false := by
      unfold lookupTcb at hP; cases h : d0.isReserved <;> simp_all
    have hIpc := receiveCallTakeState_callerBlocked st endpointId d0 sTcb receiver rid t0
      (getTcb?_of_lookupTcb _ _ _ hP) hRS
    have hBs := receiveCallTakeState_bindings st endpointId d0 sTcb receiver rid d0
    have hBr := receiveCallTakeState_bindings st endpointId d0 sTcb receiver rid receiver
    obtain ⟨rt, hRTo, hDN⟩ : ∃ rt, st.getTcb? receiver = some rt ∧
        callDonatesNothing sTcb rt = false := by
      obtain ⟨rt, hrt⟩ := hRx
      unfold callLendsNothing at hDL
      rw [hrt] at hDL
      exact ⟨rt, hrt, hDL⟩
    obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIpc
    generalize hTdef : receiveCallTakeState st endpointId d0 sTcb receiver rid = T at *
    have hCall : rendezvousDequeuedCall T d0 = true := by
      unfold rendezvousDequeuedCall
      simp only [lookupTcb, hSRes, Bool.false_eq_true, ↓reduceIte, hx, hxI]
      exact (receiveCallTakeState_lendsOnTake (t := sTcb) hTdef hx (by assumption)).trans hLT
    have hDonId : callDonationSchedContext? T d0 receiver = some ⟨sTcb.scBindingScCode⟩ := by
      rw [callDonationSchedContext?_congr (s := st) hBs hBr, callDonationSchedContext?_eq_bindings]
      simp only [lookupTcb, hRRes, hSRes, Bool.false_eq_true, ↓reduceIte, hRTo, hTs,
        Option.map_some]
      exact donationOfBindings_of_lends hDN
    obtain rfl := receiveRendezvousHandoffG_call_lend hCall hDonId h2
    rw [← hTdef, receiveCallTakeState_determineTargetCore,
      receiveCallTakeState_determineTargetCore, CapTransferSummary.capInfo_empty,
      receiveCallTakeState_eq_hold _ _ _ _ _ _,
      receiveCallMidW_msg _ _ _ _ _ _ _ _ _ _ _ _ _ _ hRS]
    have hMsg : blockedSenderMessage (storePopHead st endpointId d0) d0
        sTcb = faultMessage f sTcb.faultWords.context
          (SeLe4n.Badge.opt (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged) := by
      unfold blockedSenderMessage blockedSenderMessageOf
      rw [ite_eq_left hF, TCB.pendingFault]
      unfold ThreadFaultWords.decode
      rw [hf]
      rfl
    rw [hMsg]
    unfold performFaultReceiveDonatingDelivered
    exact (deliverFaultFrame_eq _ receiver sTcb.faultWords f hf _ _
      (ipcStateHolds.of_carried (ipcStateCarried_refl _)
        (ipcStateHolds.of_carried (receiveCallMidW_ipcStateCarried _ _ _ _ _ _ _ _ _ _)
          (storeReceiveCallReady_ready_of_tcb st endpointId receiver rid d0 rt hRTo
            hRS)))).symm

/-! ## One take for the lending and the non-lending caller

The take of a caller blocked on its linked reply is one body whether or not
the call lends its context: `donating` decides only whether the lend and the
replenishment's migration run after the caller's link.  The two specification-shaped
forms above are its two values (`performReceiveCallLending_false`,
`performReceiveCallLending_true`), so the compiled kernel carries each body once. -/

/-- **The receive's take of a linked caller within the inline words,
delivered, lending or not**: `performReceiveCallDelivered` where `donating` is
false, `performReceiveCallDonatingDelivered` where it is true. -/
@[noinline] def performReceiveCallLending (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId)
    (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome : CoreId) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (donating : Bool)
    (rr dn : Bool) (holder : SeLe4n.ThreadId) : SystemState :=
  let X := storeReceiveCallReady st endpointId s receiver rid
  let Y := (receiveCallMidW rr dn holder X s receiver scId donorHome doneeHome donating)
  writeDeliveredFrameIfReady Y receiver
    (Architecture.regMessageFrameW SeLe4n.arm64DefaultLayout rf len badgeWord badged)
    (fun _ => Y)

/-- The non-lending value of the linked take is `performReceiveCallDelivered`. -/
theorem performReceiveCallLending_false (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId) (donorHome doneeHome core : CoreId)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    {rr dn : Bool} {holder : SeLe4n.ThreadId} :
    performReceiveCallLending st endpointId s receiver rid scId donorHome doneeHome rf len badgeWord badged false
        rr dn holder =
      performReceiveCallDelivered st endpointId s receiver rid core rf len badgeWord
        badged rr dn holder := by
  unfold performReceiveCallLending performReceiveCallDelivered
  rfl

/-- The lending value of the linked take is
`performReceiveCallDonatingDelivered`. -/
theorem performReceiveCallLending_true (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId) (donorHome doneeHome : CoreId)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    {rr dn : Bool} {holder : SeLe4n.ThreadId} :
    performReceiveCallLending st endpointId s receiver rid scId donorHome doneeHome rf len badgeWord badged true
        rr dn holder =
      performReceiveCallDonatingDelivered st endpointId s receiver rid scId donorHome
        doneeHome rf len badgeWord badged rr dn holder := by
  unfold performReceiveCallLending performReceiveCallDonatingDelivered
  rfl

/-- **The receive's take of a linked long caller, delivered, lending or
not**: `performReceiveCallDeliveredLong` where `donating` is false,
`performReceiveCallDonatingDeliveredLong` where it is true. -/
@[noinline] def performReceiveCallLendingLong (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId)
    (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome : CoreId) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (donating : Bool)
    (rr dn : Bool) (holder : SeLe4n.ThreadId) : SystemState :=
  let X := storeReceiveCallReady st endpointId s receiver rid
  deliverLongSendFrame (receiveCallMidW rr dn holder X s receiver scId donorHome doneeHome donating) receiver
    SeLe4n.arm64DefaultLayout rf len s badgeWord badged 0

/-- The non-lending value of the linked long take is
`performReceiveCallDeliveredLong`. -/
theorem performReceiveCallLendingLong_false (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId) (donorHome doneeHome core : CoreId)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    {rr dn : Bool} {holder : SeLe4n.ThreadId} :
    performReceiveCallLendingLong st endpointId s receiver rid scId donorHome
        doneeHome rf len badgeWord badged false
        rr dn holder =
      performReceiveCallDeliveredLong st endpointId s receiver rid core rf len
        badgeWord badged rr dn holder := by
  unfold performReceiveCallLendingLong performReceiveCallDeliveredLong
  rfl

/-- The lending value of the linked long take is
`performReceiveCallDonatingDeliveredLong`. -/
theorem performReceiveCallLendingLong_true (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId) (donorHome doneeHome : CoreId)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    {rr dn : Bool} {holder : SeLe4n.ThreadId} :
    performReceiveCallLendingLong st endpointId s receiver rid scId donorHome
        doneeHome rf len badgeWord badged true
        rr dn holder =
      performReceiveCallDonatingDeliveredLong st endpointId s receiver rid scId
        donorHome doneeHome rf len badgeWord badged rr dn holder := by
  unfold performReceiveCallLendingLong performReceiveCallDonatingDeliveredLong
  rfl

/-- **The receive's take of a queued fault, delivered, lending or not**:
`performFaultReceiveDelivered` where `donating` is false,
`performFaultReceiveDonatingDelivered` where it is true. -/
@[noinline] def performFaultReceiveLending (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId)
    (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome : CoreId) (badgeWord : SeLe4n.Badge) (badged : Bool) (k : Nat)
    (flag : Bool) (w0 w1 : UInt64) (lk : UInt64)
    (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) (donating : Bool)
    (rr dn : Bool) (holder : SeLe4n.ThreadId) : SystemState :=
  let X := storeReceiveCallReady st endpointId s receiver rid
  deliverFaultFrame (receiveCallMidW rr dn holder X s receiver scId donorHome doneeHome donating) receiver
    badgeWord badged k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7

/-- The non-lending value of the fault take is `performFaultReceiveDelivered`. -/
theorem performFaultReceiveLending_false (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId) (donorHome doneeHome core : CoreId)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (k : Nat) (flag : Bool) (w0 w1 lk : UInt64)
    (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64)
    {rr dn : Bool} {holder : SeLe4n.ThreadId} :
    performFaultReceiveLending st endpointId s receiver rid scId donorHome doneeHome badgeWord badged k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 false
        rr dn holder =
      performFaultReceiveDelivered st endpointId s receiver rid core badgeWord badged
        k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 rr dn holder := by
  unfold performFaultReceiveLending performFaultReceiveDelivered
  rfl

/-- The lending value of the fault take is
`performFaultReceiveDonatingDelivered`. -/
theorem performFaultReceiveLending_true (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId) (donorHome doneeHome : CoreId)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (k : Nat) (flag : Bool) (w0 w1 lk : UInt64)
    (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64)
    {rr dn : Bool} {holder : SeLe4n.ThreadId} :
    performFaultReceiveLending st endpointId s receiver rid scId donorHome doneeHome badgeWord badged k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 true
        rr dn holder =
      performFaultReceiveDonatingDelivered st endpointId s receiver rid scId donorHome
        doneeHome badgeWord badged k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 rr dn holder := by
  unfold performFaultReceiveLending performFaultReceiveDonatingDelivered
  rfl
