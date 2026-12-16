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
receiver; the receiver's priority walk follows.  When every check of the take
and of the donation passes on the pre-state (`receiveCallDonatesInPlace`), the
take's writes are `storeReceiveCallReady`'s, the donation's each land in their
slot (`donateSchedContextInPlace`), the replenishment migrates between the
caller's and the receiver's home cores (both read off the pre-state), and a
message of at most four words is written straight into the receiver's saved
registers (`performReceiveCallDonatingDelivered`): the receive builds no
object, no message and no table (`receiveCallDonatingTake_delivered`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood SeLe4n.Kernel.Concurrency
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
its replenishment migrated from `donorHome` to `doneeHome`, the receiver's
priority walk, then the caller's inline words, read from its saved registers
`rf`, written into the receiver's saved registers. The proofs'
form: the compiled take runs `performReceiveCallLending`, one body for both values of its
`donating` flag. -/
noncomputable def performReceiveCallDonatingDelivered (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId) (nextCode : Nat)
    (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome : CoreId) (core : CoreId) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) : SystemState :=
  let Y := (PriorityInheritance.propagatePipChainCrossCore
      (migrateSchedContextReplenishment
        (donateSchedContextInPlace (storeReceiveCallReady st endpointId s nextCode receiver rid)
          s receiver scId) scId donorHome doneeHome) receiver core).1
  writeDeliveredFrameIfReady Y receiver
    (Architecture.regMessageFrameW SeLe4n.arm64DefaultLayout rf len badgeWord badged)
    (fun _ => Y.mapTcbInPlace receiver (holdMessage
      { registers := Architecture.regMessageBody SeLe4n.arm64DefaultLayout rf len,
        badge := SeLe4n.Badge.opt badgeWord badged }))

/-- **The receive's take of a donating caller within the inline words,
delivered, is the specification's**: under `receiveCallDonatesInPlace`, for a
caller blocked by a routed capability-free call of at most four words, the
WithCaps receive installs nothing and commits the take, the rendezvous donates
the caller's context to the receiver (`donateSchedContext`, in place) and
migrates its replenishment between the two threads' home cores, which the take
leaves where the pre-state had them, then runs the receiver's priority walk,
and staging the receiver's message writes `performReceiveCallDonatingDelivered`'s
state. -/
theorem receiveCallDonatingTake_delivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (core : CoreId)
    (s : SeLe4n.ThreadId) (sTcb : TCB) (len : Nat)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendQ.head = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hG : receiveCallDonatesInPlace st endpointId receiver s sTcb rid = true)
    (hS : BlockedSenderShort st endpointId s sTcb len) :
    endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
        (receiveCallTakeState st endpointId s sTcb receiver rid,
          .ok (s, { results := #[] }, none)) ∧
      applyReceiveRendezvousHandoff (receiveCallTakeState st endpointId s sTcb receiver rid)
          receiver s core =
        .ok (applyReceiverPipHandoff (migrateSchedContextReplenishment
          (donateSchedContextInPlace (receiveCallTakeState st endpointId s sTcb receiver rid)
            s receiver ⟨sTcb.scBindingScCode⟩) ⟨sTcb.scBindingScCode⟩
          (determineTargetCore st s) (determineTargetCore st receiver)) receiver core) ∧
      Architecture.stageDeliveredMessage (applyReceiverPipHandoff (migrateSchedContextReplenishment
            (donateSchedContextInPlace (receiveCallTakeState st endpointId s sTcb receiver rid)
              s receiver ⟨sTcb.scBindingScCode⟩) ⟨sTcb.scBindingScCode⟩
            (determineTargetCore st s) (determineTargetCore st receiver)) receiver core) receiver 0 =
        performReceiveCallDonatingDelivered st endpointId s sTcb.queueNextCode receiver rid
          ⟨sTcb.scBindingScCode⟩ (determineTargetCore st s) (determineTargetCore st receiver)
          core sTcb.registerContext len (SeLe4n.Badge.ofWord sTcb.ipcBadge)
          sTcb.ipcBadged ∧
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
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSG, hRRes⟩, hRS⟩, _⟩, hLR⟩, hFR⟩, hLQ⟩, hFQ⟩, _⟩, _⟩, hRp⟩, _⟩ := hTR'
  have hSG' := hSG
  simp only [sendWakesInPlace, Bool.and_eq_true, Bool.not_eq_true'] at hSG'
  obtain ⟨⟨⟨⟨⟨hSRes, _⟩, hFE⟩, hLH⟩, hFH⟩, _⟩ := hSG'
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
  obtain ⟨k, hk⟩ : ∃ k, sTcb.scBindingScCode = k + 1 := by
    cases h : sTcb.scBindingScCode with
    | zero => rw [h] at hDR; cases hDR
    | succ k => exact ⟨k, rfl⟩
  rw [hk] at hDR
  simp only [Bool.and_eq_true] at hDR
  obtain ⟨⟨hLsc, hFsc⟩, hScM⟩ := hDR
  obtain ⟨sc, hSc⟩ : ∃ sc, st.getSchedContext? ⟨k + 1⟩ = some sc := by
    cases h : st.getSchedContext? ⟨k + 1⟩ with
    | none => rw [h] at hScM; cases hScM
    | some sc => exact ⟨sc, rfl⟩
  rw [hSc] at hScM
  simp only [Bool.and_eq_true] at hScM
  obtain ⟨hBT, hOldM⟩ := hScM
  have hScId : (⟨sTcb.scBindingScCode⟩ : SeLe4n.SchedContextId) = ⟨k + 1⟩ := by rw [hk]
  rw [hScId]
  generalize hT' : receiveCallTakeState st endpointId s sTcb receiver rid = T at *
  have hR' := hF4 rp hRp0
  have hRpO : st.objects[rid.toObjId]? = some (.reply rp) :=
    (SystemState.getReply?_eq_some_iff _ _ _).mp hRp0
  have hScO : st.objects[(SeLe4n.SchedContextId.toObjId ⟨k + 1⟩)]? = some (.schedContext sc) :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
  have hScR : (SeLe4n.SchedContextId.toObjId ⟨k + 1⟩) ≠ rid.toObjId := fun h => by
    rw [h, hRpO] at hScO; cases hScO
  have hSc' : T.getSchedContext? ⟨k + 1⟩ = some sc :=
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
  have hDon := donateSchedContext_eq_inPlace T s receiver ⟨k + 1⟩ sc ct' rt' rid _ hSc' hB hC' hro'
    hR' hRpPrev hRpNext hCaller hNe hOld hTr' hRRes (hF2 hLsc) ((hF1 _).trans hFsc) (hF2 hLQ)
    ((hF1 _).trans hFQ) (hF2 hLH) ((hF1 _).trans hFH) (hF2 hLR)
  have hDonId : callDonationSchedContext? T s receiver = some ⟨k + 1⟩ := by
    rw [callDonationSchedContext?_congr (s := st) hBs hBr, callDonationSchedContext?_eq_bindings]
    simp only [lookupTcb, hRRes, hSRes, Bool.false_eq_true, ↓reduceIte, hRTo, hTs,
      Option.map_some]
    show donationOfBindings (some (SchedContextBinding.ofCodes rt.scBindingScCode
      rt.scBindingOwnerCode)) (some (SchedContextBinding.ofCodes sTcb.scBindingScCode
      sTcb.scBindingOwnerCode)) = _
    rw [hRB, hk]
    cases sTcb.scBindingOwnerCode <;> rfl
  obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIpc
  have hCall : rendezvousDequeuedCall T s = true := by
    unfold rendezvousDequeuedCall
    simp only [lookupTcb, hSRes, Bool.false_eq_true, ↓reduceIte, hx, hxI]
  obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp
    ((SeLe4n.ThreadId.toValid?_isSome_iff s).mpr hSRes)
  obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp
    ((SeLe4n.ThreadId.toValid?_isSome_iff receiver).mpr hRRes)
  have hsv' := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hsv
  have hrv' := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hrv
  have hDonE : applyRendezvousCallDonation T receiver s =
      .ok (migrateSchedContextReplenishment (donateSchedContextInPlace T s receiver ⟨k + 1⟩) ⟨k + 1⟩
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
  · unfold applyReceiveRendezvousHandoff
    rw [applyReceiveRendezvousDonation_of_call _ _ _ hCall, hDonE]
    simp only [hCall, ↓reduceIte]
  · obtain ⟨x1, hx1, e1⟩ := donateSchedContextInPlace_ipcStateCarried T s receiver ⟨k + 1⟩ s x hx
    have hx2 : (migrateSchedContextReplenishment (donateSchedContextInPlace T s receiver ⟨k + 1⟩) ⟨k + 1⟩
        (determineTargetCore st s) (determineTargetCore st receiver)).getTcb? s = some x1 :=
      (migrateSchedContextReplenishment_getTcb? _ _ _ _ _).trans hx1
    obtain ⟨x', hx', hxI'⟩ := propagatePipChainCrossCore_ipcStateCarried _ receiver core s x1
      hx2
    unfold applyReceiverPipHandoff
    rw [← hT', receiveCallTakeState_eq_hold _ _ _ _ _ _,
      donateSchedContextInPlace_msg _ _ _ _ _ _ _ _ hRS,
      migrateSchedContextReplenishment_mapTcbInPlace]
    rw [propagatePipChainCrossCore_msg _ _ _ _ _ _ _]
    have hSz : (blockedSenderMessage (storePopHead st endpointId false s sTcb.queueNext) s
        sTcb).registers.size ≤ 4 := by
      rw [hS.2]
      simp only [Architecture.regMessageBody_size, Architecture.regMessageLength]
      have : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
      omega
    rw [stageDeliveredMessage_holdMessage _ _ _ hSz,
      hS.2,
      Architecture.returnFrameOfMessage_regMessageBody, TCB.ipcBadgeView_eq_opt]
    unfold performReceiveCallDonatingDelivered
    rw [Architecture.regMessageFrameW_eq]

/-- **A store at a key holding an object of the same kind passes the store
check**: the kind is kept and no VSpace root is written. -/
theorem storeLeavesIndexAndTypes_of_getElem? {st : SystemState} {id : SeLe4n.ObjId}
    {o : KernelObject} (ho : st.objects[id]? = some o) (hv : o.objectType ≠ .vspaceRoot) :
    storeLeavesIndexAndTypes st id o.objectType = true := by
  unfold storeLeavesIndexAndTypes storeKeepsKind
  rw [ho]
  simp [hv]

/-- **A donation that succeeds is the in-place donation**: every check the
specification makes on the way passed, and each slot the in-place writes ask
for holds an object of the kind written (`storeLeavesIndexAndTypes_of_getElem?`),
so the success is `donateSchedContextInPlace`'s state, asking no guard. -/
theorem donateSchedContext_ok_eq {st S : SystemState} {client server : SeLe4n.ThreadId}
    {scId : SeLe4n.SchedContextId}
    (h : donateSchedContext st client server scId = .ok S) :
    S = donateSchedContextInPlace st client server scId := by
  have h0 := h
  unfold donateSchedContext at h
  split at h
  · rename_i sc hSc
    split at h
    · cases h
    · rename_i hBN
      have hB : sc.boundThread = some client := by simpa using hBN
      split at h
      · cases h
      · rename_i donor hC
        split at h
        · cases h
        · rename_i rid pr hPF
          split at h
          · cases h
          · rename_i hRef
            obtain ⟨hNe, hOldR, hSv⟩ := donationPushRefusal?_none_facts hRef
            obtain ⟨hRO, hR, hPrev, hNext, hCaller⟩ : donor.replyObject = some rid ∧
                st.getReply? rid = some pr ∧ pr.prev = none ∧ pr.next = none ∧
                pr.caller ≠ none := by
              unfold donationPushFrame? at hPF
              split at hPF
              · cases hPF
              · rename_i r0 hr0
                split at hPF
                · cases hPF
                · rename_i pr0 hPr
                  split at hPF
                  · cases hPF
                  · rename_i hL
                    split at hPF
                    · cases hPF
                    · rename_i hCl
                      cases hPF
                      simp only [Bool.or_eq_true, Option.isSome_iff_ne_none, not_or,
                        ne_eq, Decidable.not_not] at hL
                      simp only [Option.isNone_iff_eq_none] at hCl
                      exact ⟨hr0, hPr, hL.1, hL.2, hCl⟩
            obtain ⟨srv, hS⟩ := Option.isSome_iff_exists.mp hSv
            have hSRes : server.isReserved = false := by
              unfold lookupTcb at hS; cases h : server.isReserved <;> simp_all
            have hST : st.getTcb? server = some srv := by
              unfold lookupTcb at hS; rw [hSRes] at hS; exact hS
            have hCRes : client.isReserved = false := by
              unfold lookupTcb at hC; cases h : client.isReserved <;> simp_all
            have hCT : st.getTcb? client = some donor := by
              unfold lookupTcb at hC; rw [hCRes] at hC; exact hC
            have hScO := (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
            have hRO' := (SystemState.getReply?_eq_some_iff _ _ _).mp hR
            have hCO := (SystemState.getTcb?_eq_some_iff _ _ _).mp hCT
            have hSO := (SystemState.getTcb?_eq_some_iff _ _ _).mp hST
            have e := donateSchedContext_eq_inPlace st client server scId sc donor srv rid pr
              hSc hB hC hRO hR hPrev hNext hCaller hNe
              (fun old hO => by
                obtain ⟨oR, hOR⟩ := Option.isSome_iff_exists.mp (hOldR old hO)
                have hOO := (SystemState.getReply?_eq_some_iff _ _ _).mp hOR
                exact ⟨⟨oR, hOR⟩, storeLeavesIndexAndTypes_of_getElem? hOO (by simp [KernelObject.objectType]),
                  ObjectStore.findsKey_of_getElem? hOO⟩)
              hST hSRes (storeLeavesIndexAndTypes_of_getElem? hScO (by simp [KernelObject.objectType]))
              (ObjectStore.findsKey_of_getElem? hScO)
              (storeLeavesIndexAndTypes_of_getElem? hRO' (by simp [KernelObject.objectType]))
              (ObjectStore.findsKey_of_getElem? hRO')
              (storeLeavesIndexAndTypes_of_getElem? hCO (by simp [KernelObject.objectType]))
              (ObjectStore.findsKey_of_getElem? hCO)
              (storeLeavesIndexAndTypes_of_getElem? hSO (by simp [KernelObject.objectType]))
            rw [e] at h0
            exact (Except.ok.inj h0).symm
  · cases h

/-- **The rendezvous donation that succeeds, where it lends, is the in-place
lend**: the donation of the resolved context followed by the replenishment
migration between the two threads' home cores. -/
theorem applyRendezvousCallDonation_ok_lend {X Y : SystemState}
    {receiver donor : SeLe4n.ThreadId} {scS : SeLe4n.SchedContextId}
    (hDon : callDonationSchedContext? X donor receiver = some scS)
    (h : applyRendezvousCallDonation X receiver donor = .ok Y) :
    Y = migrateSchedContextReplenishment (donateSchedContextInPlace X donor receiver scS) scS
      (determineTargetCore X donor) (determineTargetCore X receiver) := by
  obtain ⟨donorV, receiverV, hDv, hRv, hCore⟩ :=
    applyRendezvousCallDonation_ok_decompose X Y receiver donor h
  obtain ⟨st', hA, harm⟩ := applyCallDonationOnCore_ok_decompose X Y donorV receiverV _ _ hCore
  subst hDv hRv
  rcases harm with ⟨hNone, _⟩ | ⟨scId', hSome, hEq⟩
  · exact absurd (hDon.symm.trans hNone) (by simp)
  · obtain rfl : scId' = scS := Option.some.inj (hSome.symm.trans hDon)
    rw [applyCallDonation_eq_donate_of_donation X donorV receiverV scId' hSome] at hA
    rw [hEq, donateSchedContext_ok_eq hA]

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
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendQ.head = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : callerLinksReply sTcb true = true)
    (hDL : callLendsNothing st receiver sTcb = false)
    (hRx : ∃ rt, st.getTcb? receiver = some rt)
    (hS : BlockedSenderShort st endpointId s sTcb len)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
      (S1, .ok (d, summary, sgi)))
    (h2 : applyReceiveRendezvousHandoff S1 receiver d core = .ok S2) :
    Architecture.stageDeliveredMessage S2 receiver summary.capInfo =
      performReceiveCallDonatingDelivered st endpointId s sTcb.queueNextCode receiver rid
        ⟨sTcb.scBindingScCode⟩ (determineTargetCore st s) (determineTargetCore st receiver)
        core sTcb.registerContext len (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged := by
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
    have hDonId : callDonationSchedContext? T d0 receiver = some ⟨sTcb.scBindingScCode⟩ := by
      rw [callDonationSchedContext?_congr (s := st) hBs hBr, callDonationSchedContext?_eq_bindings]
      simp only [lookupTcb, hRRes, hSRes, Bool.false_eq_true, ↓reduceIte, hRTo, hTs,
        Option.map_some]
      exact donationOfBindings_of_lends hDN
    unfold applyReceiveRendezvousHandoff at h2
    rw [applyReceiveRendezvousDonation_of_call _ _ _ hCall] at h2
    simp only [hCall, ↓reduceIte] at h2
    split at h2
    · cases h2
    · rename_i Y hY
      have e2 := Except.ok.inj h2
      subst e2
      have hYe := applyRendezvousCallDonation_ok_lend hDonId hY
      subst hYe
      rw [← hTdef, receiveCallTakeState_determineTargetCore,
        receiveCallTakeState_determineTargetCore, CapTransferSummary.capInfo_empty]
      unfold applyReceiverPipHandoff
      rw [receiveCallTakeState_eq_hold _ _ _ _ _ _,
        donateSchedContextInPlace_msg _ _ _ _ _ _ _ _ hRS,
        migrateSchedContextReplenishment_mapTcbInPlace,
        propagatePipChainCrossCore_msg _ _ _ _ _ _ _]
      have hSz : (blockedSenderMessage (storePopHead st endpointId false d0 sTcb.queueNext) d0
          sTcb).registers.size ≤ 4 := by
        rw [hS.2]
        simp only [Architecture.regMessageBody_size, Architecture.regMessageLength]
        have : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
        omega
      rw [stageDeliveredMessage_holdMessage _ _ _ hSz, hS.2,
        Architecture.returnFrameOfMessage_regMessageBody, TCB.ipcBadgeView_eq_opt]
      unfold performReceiveCallDonatingDelivered
      rw [Architecture.regMessageFrameW_eq]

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
  · rw [if_pos hk]; exact .refl st
  rw [if_neg hk]
  split
  · exact .refl st
  split
  · exact .refl st
  refine (ipcBufferReadsAgree_markKeyChangeParts _ _ _ _ _).trans ?_
  refine (ipcBufferReadsAgree_markCandidacyGainFor _ _ _).trans ?_
  refine (ipcBufferReadsAgree_markKeyChangeParts _ _ _ _ _).trans ?_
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

/-- **The receive's take of a blocked long caller that lends, delivered**:
`performReceiveCallDeliveredLong` with the caller's context lent to the
receiver in place between the caller's link and the receiver's priority walk
(`performReceiveCallDonatingDelivered`'s lend). The proofs'
form: the compiled take runs `performReceiveCallLendingLong`, one body for both values of its
`donating` flag. -/
noncomputable def performReceiveCallDonatingDeliveredLong (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId) (nextCode : Nat)
    (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome core : CoreId) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) : SystemState :=
  deliverLongSendFrame (PriorityInheritance.propagatePipChainCrossCore
      (migrateSchedContextReplenishment (donateSchedContextInPlace
        (storeReceiveCallReady st endpointId s nextCode receiver rid) s receiver scId) scId
        donorHome doneeHome) receiver core).1 receiver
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
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendQ.head = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : callerLinksReply sTcb true = true)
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
    (h2 : applyReceiveRendezvousHandoff S1 receiver d core = .ok S2) :
    Architecture.stageDeliveredMessage S2 receiver summary.capInfo =
      performReceiveCallDonatingDeliveredLong st endpointId s sTcb.queueNextCode receiver rid
        ⟨sTcb.scBindingScCode⟩ (determineTargetCore st s) (determineTargetCore st receiver)
        core sTcb.registerContext mi.length (SeLe4n.Badge.ofWord sTcb.ipcBadge)
        sTcb.ipcBadged := by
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
    have hDonId : callDonationSchedContext? T d0 receiver = some ⟨sTcb.scBindingScCode⟩ := by
      rw [callDonationSchedContext?_congr (s := st) hBs hBr, callDonationSchedContext?_eq_bindings]
      simp only [lookupTcb, hRRes, hSRes, Bool.false_eq_true, ↓reduceIte, hRTo, hTs,
        Option.map_some]
      exact donationOfBindings_of_lends hDN
    unfold applyReceiveRendezvousHandoff at h2
    rw [applyReceiveRendezvousDonation_of_call _ _ _ hCall] at h2
    simp only [hCall, ↓reduceIte] at h2
    split at h2
    · cases h2
    · rename_i Y hY
      have e2 := Except.ok.inj h2
      subst e2
      have hYe := applyRendezvousCallDonation_ok_lend hDonId hY
      subst hYe
      rw [← hTdef, receiveCallTakeState_determineTargetCore,
        receiveCallTakeState_determineTargetCore, CapTransferSummary.capInfo_empty]
      unfold applyReceiverPipHandoff
      rw [receiveCallTakeState_eq_hold _ _ _ _ _ _,
        donateSchedContextInPlace_msg _ _ _ _ _ _ _ _ hRS,
        migrateSchedContextReplenishment_mapTcbInPlace,
        propagatePipChainCrossCore_msg _ _ _ _ _ _ _]
      have hAP := ipcBufferReadsAgree_storePopHead st endpointId false d0 sTcb.queueNext
      have hReadP : ∀ j, j < mi.length - 4 → ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr
          (storePopHead st endpointId false d0 sTcb.queueNext) d0 j = .ok w := fun j hj => by
        rw [hAP.ipcBufferReadMr]; exact hRead j hj
      rw [(blockedSender_of_routedLong _ d0 sTcb capAddr mi hR hReadP hF).2,
        TCB.ipcBadgeView_eq_opt]
      have hGt := (routedLong_length hR).1
      have hSz : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := rfl
      rw [hSz] at hGt
      have hAX := (ipcBufferReadsAgree_propagatePipChainCrossCore _ receiver core).trans
        ((ipcBufferReadsAgree_migrateDonateInPlace _ d0 receiver ⟨sTcb.scBindingScCode⟩
          (determineTargetCore st d0) (determineTargetCore st receiver)).trans
        ((ipcBufferReadsAgree_storeReceiveCallReady st endpointId d0 sTcb.queueNextCode
          receiver rid).trans hAP.symm))
      unfold performReceiveCallDonatingDeliveredLong
      exact (deliverLongSendFrame_eq _ _ receiver d0 SeLe4n.arm64DefaultLayout
        sTcb.registerContext mi.length _ _ 0 hAX.words hSz (by omega)).symm

/-- **The receive's take of a queued fault that lends, delivered**:
`performFaultReceiveDelivered` with the caller's context lent to the receiver
in place between the caller's link and the receiver's priority walk. The proofs'
form: the compiled take runs `performFaultReceiveLending`, one body for both values of its
`donating` flag. -/
noncomputable def performFaultReceiveDonatingDelivered (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId) (nextCode : Nat)
    (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome core : CoreId) (badgeWord : SeLe4n.Badge) (badged : Bool) (k : Nat)
    (flag : Bool) (w0 w1 : UInt64) (lk : UInt64)
    (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) : SystemState :=
  deliverFaultFrame (PriorityInheritance.propagatePipChainCrossCore
      (migrateSchedContextReplenishment (donateSchedContextInPlace
        (storeReceiveCallReady st endpointId s nextCode receiver rid) s receiver scId) scId
        donorHome doneeHome) receiver core).1 receiver
    badgeWord badged k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7

/-- **The donating fault take that succeeds, delivered**: as
`receiveFaultTake_delivered_ok` for a caller whose call lends its context to
the receiver (`callLendsNothing` false); the lend moves no thread's IPC state,
so the receiver is still ready when the fault is written. -/
theorem receiveFaultDonatingTake_delivered_ok (st S1 S2 : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (core : CoreId) (s d : SeLe4n.ThreadId) (sTcb : TCB) (f : Fault)
    (summary : CapTransferSummary) (sgi : Option (CoreId × SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendQ.head = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : callerLinksReply sTcb true = true)
    (hDL : callLendsNothing st receiver sTcb = false)
    (hRx : ∃ rt, st.getTcb? receiver = some rt)
    (hF : sTcb.ipcFaultSend = true) (hf : sTcb.faultWords.fault? = some f)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
      (S1, .ok (d, summary, sgi)))
    (h2 : applyReceiveRendezvousHandoff S1 receiver d core = .ok S2) :
    Architecture.stageDeliveredMessage S2 receiver summary.capInfo =
      performFaultReceiveDonatingDelivered st endpointId s sTcb.queueNextCode receiver rid
        ⟨sTcb.scBindingScCode⟩ (determineTargetCore st s) (determineTargetCore st receiver)
        core (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.faultKind sTcb.faultFlag
        sTcb.faultWord0 sTcb.faultWord1 sTcb.faultLookup sTcb.faultIp sTcb.faultSp sTcb.faultLr
        sTcb.faultSpsr sTcb.faultX0 sTcb.faultX1 sTcb.faultX2 sTcb.faultX3 sTcb.faultX4
        sTcb.faultX5 sTcb.faultX6 sTcb.faultX7 := by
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
    have hDonId : callDonationSchedContext? T d0 receiver = some ⟨sTcb.scBindingScCode⟩ := by
      rw [callDonationSchedContext?_congr (s := st) hBs hBr, callDonationSchedContext?_eq_bindings]
      simp only [lookupTcb, hRRes, hSRes, Bool.false_eq_true, ↓reduceIte, hRTo, hTs,
        Option.map_some]
      exact donationOfBindings_of_lends hDN
    unfold applyReceiveRendezvousHandoff at h2
    rw [applyReceiveRendezvousDonation_of_call _ _ _ hCall] at h2
    simp only [hCall, ↓reduceIte] at h2
    split at h2
    · cases h2
    · rename_i Y hY
      have e2 := Except.ok.inj h2
      subst e2
      have hYe := applyRendezvousCallDonation_ok_lend hDonId hY
      subst hYe
      rw [← hTdef, receiveCallTakeState_determineTargetCore,
        receiveCallTakeState_determineTargetCore, CapTransferSummary.capInfo_empty]
      unfold applyReceiverPipHandoff
      rw [receiveCallTakeState_eq_hold _ _ _ _ _ _,
        donateSchedContextInPlace_msg _ _ _ _ _ _ _ _ hRS,
        migrateSchedContextReplenishment_mapTcbInPlace,
        propagatePipChainCrossCore_msg _ _ _ _ _ _ _]
      have hMsg : blockedSenderMessage (storePopHead st endpointId false d0 sTcb.queueNext) d0
          sTcb = faultMessage f sTcb.faultWords.context
            (SeLe4n.Badge.opt (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged) := by
        unfold blockedSenderMessage blockedSenderMessageOf
        rw [if_pos hF, TCB.pendingFault]
        unfold ThreadFaultWords.decode
        rw [hf]
        rfl
      rw [hMsg]
      unfold performFaultReceiveDonatingDelivered
      exact (deliverFaultFrame_eq _ receiver sTcb.faultWords f hf _ _
        (ipcStateHolds.of_carried (propagatePipChainCrossCore_ipcStateCarried _ receiver core)
          (ipcStateHolds.of_carried (ipcStateCarried_migrateSchedContextReplenishment _ _ _ _)
            (ipcStateHolds.of_carried (donateSchedContextInPlace_ipcStateCarried _ _ _ _)
              (storeReceiveCallReady_ready_of_tcb st endpointId receiver rid d0 sTcb rt hRTo
                hRS))))).symm

/-! ## One take for the lending and the non-lending caller

The take of a caller blocked on its linked reply is one body whether or not
the call lends its context: `donating` decides only whether the lend and the
replenishment's migration run between the caller's link and the receiver's
priority walk.  The two specification-shaped forms above are its two values
(`performReceiveCallLending_false`, `performReceiveCallLending_true`), so the
compiled kernel carries each body once. -/

/-- **The middle of a linked caller's take**, between the take's writes and the
receiver's priority walk: the lend of the caller's context `scId` where
`donating` (migrating its replenishments from `donorHome` to `doneeHome`).
Where the take is a reply-receive's receive leg (`rr`), the holder of the
context the reply's pop returned (`dn`) is first taken off its core unless it
is the receiver, and the chain walk from the reply's recorded server `rs` runs
after the lend, before the receiver's own walk, unless `rs` is the receiver.
On a plain receive (`rr` false) it is the lend alone. -/
@[inline] def receiveCallMidW (rr dn : Bool) (holder rs : SeLe4n.ThreadId) (X : SystemState)
    (s receiver : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome core : CoreId) (donating : Bool) : SystemState :=
  let X1 := if rr && dn && !decide (holder = receiver) then descheduleAtPlacement X holder else X
  let Y0 := if donating then
      migrateSchedContextReplenishment (donateSchedContextInPlace X1 s receiver scId) scId
        donorHome doneeHome
    else X1
  if rr && !(rs == receiver) then (PriorityInheritance.propagatePipChainCrossCore Y0 rs core).1
  else Y0

/-- **The step after a take that dequeued no linked caller**: on a
reply-receive's receive leg (`rr`), the holder of the context the reply's pop
returned (`dn`) taken off its core, then the chain walk from the reply's
recorded server `rs`; nothing on a plain receive. -/
@[inline] def receiveOtherPostW (rr dn : Bool) (holder rs : SeLe4n.ThreadId) (core : CoreId)
    (st : SystemState) : SystemState :=
  if rr then
    (PriorityInheritance.propagatePipChainCrossCore
      (if dn then descheduleAtPlacement st holder else st) rs core).1
  else st

/-- On a plain receive the middle of a linked caller's take is the lend alone. -/
theorem receiveCallMidW_false (dn : Bool) (holder rs : SeLe4n.ThreadId) (X : SystemState)
    (s receiver : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome core : CoreId) (donating : Bool) :
    receiveCallMidW false dn holder rs X s receiver scId donorHome doneeHome core donating =
      if donating then
        migrateSchedContextReplenishment (donateSchedContextInPlace X s receiver scId) scId
          donorHome doneeHome
      else X := rfl

/-- On a plain receive nothing follows a take that dequeued no linked caller. -/
theorem receiveOtherPostW_false (dn : Bool) (holder rs : SeLe4n.ThreadId) (core : CoreId)
    (st : SystemState) : receiveOtherPostW false dn holder rs core st = st := rfl

/-- **The receive's take of a linked caller within the inline words,
delivered, lending or not**: `performReceiveCallDelivered` where `donating` is
false, `performReceiveCallDonatingDelivered` where it is true. -/
@[noinline] def performReceiveCallLending (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId) (nextCode : Nat)
    (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome : CoreId) (core : CoreId) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (donating : Bool)
    (rr dn : Bool) (holder rs : SeLe4n.ThreadId) : SystemState :=
  let X := storeReceiveCallReady st endpointId s nextCode receiver rid
  let Y := (PriorityInheritance.propagatePipChainCrossCore
      (receiveCallMidW rr dn holder rs X s receiver scId donorHome doneeHome core donating)
      receiver core).1
  writeDeliveredFrameIfReady Y receiver
    (Architecture.regMessageFrameW SeLe4n.arm64DefaultLayout rf len badgeWord badged)
    (fun _ => Y.mapTcbInPlace receiver (holdMessage
      { registers := Architecture.regMessageBody SeLe4n.arm64DefaultLayout rf len,
        badge := SeLe4n.Badge.opt badgeWord badged }))

/-- The non-lending value of the linked take is `performReceiveCallDelivered`. -/
theorem performReceiveCallLending_false (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (nextCode : Nat) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId) (donorHome doneeHome core : CoreId)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    {dn : Bool} {holder rs : SeLe4n.ThreadId} :
    performReceiveCallLending st endpointId s nextCode receiver rid scId donorHome doneeHome
        core rf len badgeWord badged false
        false dn holder rs =
      performReceiveCallDelivered st endpointId s nextCode receiver rid core rf len badgeWord
        badged := by
  unfold performReceiveCallLending performReceiveCallDelivered
  rfl

/-- The lending value of the linked take is
`performReceiveCallDonatingDelivered`. -/
theorem performReceiveCallLending_true (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (nextCode : Nat) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId) (donorHome doneeHome core : CoreId)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    {dn : Bool} {holder rs : SeLe4n.ThreadId} :
    performReceiveCallLending st endpointId s nextCode receiver rid scId donorHome doneeHome
        core rf len badgeWord badged true
        false dn holder rs =
      performReceiveCallDonatingDelivered st endpointId s nextCode receiver rid scId donorHome
        doneeHome core rf len badgeWord badged := by
  unfold performReceiveCallLending performReceiveCallDonatingDelivered
  rfl

/-- **The receive's take of a linked long caller, delivered, lending or
not**: `performReceiveCallDeliveredLong` where `donating` is false,
`performReceiveCallDonatingDeliveredLong` where it is true. -/
@[noinline] def performReceiveCallLendingLong (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId) (nextCode : Nat)
    (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome core : CoreId) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (donating : Bool)
    (rr dn : Bool) (holder rs : SeLe4n.ThreadId) : SystemState :=
  let X := storeReceiveCallReady st endpointId s nextCode receiver rid
  deliverLongSendFrame (PriorityInheritance.propagatePipChainCrossCore
      (receiveCallMidW rr dn holder rs X s receiver scId donorHome doneeHome core donating)
      receiver core).1 receiver
    SeLe4n.arm64DefaultLayout rf len s badgeWord badged 0

/-- The non-lending value of the linked long take is
`performReceiveCallDeliveredLong`. -/
theorem performReceiveCallLendingLong_false (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (nextCode : Nat) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId) (donorHome doneeHome core : CoreId)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    {dn : Bool} {holder rs : SeLe4n.ThreadId} :
    performReceiveCallLendingLong st endpointId s nextCode receiver rid scId donorHome
        doneeHome core rf len badgeWord badged false
        false dn holder rs =
      performReceiveCallDeliveredLong st endpointId s nextCode receiver rid core rf len
        badgeWord badged := by
  unfold performReceiveCallLendingLong performReceiveCallDeliveredLong
  rfl

/-- The lending value of the linked long take is
`performReceiveCallDonatingDeliveredLong`. -/
theorem performReceiveCallLendingLong_true (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (nextCode : Nat) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId) (donorHome doneeHome core : CoreId)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool)
    {dn : Bool} {holder rs : SeLe4n.ThreadId} :
    performReceiveCallLendingLong st endpointId s nextCode receiver rid scId donorHome
        doneeHome core rf len badgeWord badged true
        false dn holder rs =
      performReceiveCallDonatingDeliveredLong st endpointId s nextCode receiver rid scId
        donorHome doneeHome core rf len badgeWord badged := by
  unfold performReceiveCallLendingLong performReceiveCallDonatingDeliveredLong
  rfl

/-- **The receive's take of a queued fault, delivered, lending or not**:
`performFaultReceiveDelivered` where `donating` is false,
`performFaultReceiveDonatingDelivered` where it is true. -/
@[noinline] def performFaultReceiveLending (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId) (nextCode : Nat)
    (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome core : CoreId) (badgeWord : SeLe4n.Badge) (badged : Bool) (k : Nat)
    (flag : Bool) (w0 w1 : UInt64) (lk : UInt64)
    (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) (donating : Bool)
    (rr dn : Bool) (holder rs : SeLe4n.ThreadId) : SystemState :=
  let X := storeReceiveCallReady st endpointId s nextCode receiver rid
  deliverFaultFrame (PriorityInheritance.propagatePipChainCrossCore
      (receiveCallMidW rr dn holder rs X s receiver scId donorHome doneeHome core donating)
      receiver core).1 receiver
    badgeWord badged k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7

/-- The non-lending value of the fault take is `performFaultReceiveDelivered`. -/
theorem performFaultReceiveLending_false (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (nextCode : Nat) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId) (donorHome doneeHome core : CoreId)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (k : Nat) (flag : Bool) (w0 w1 lk : UInt64)
    (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64)
    {dn : Bool} {holder rs : SeLe4n.ThreadId} :
    performFaultReceiveLending st endpointId s nextCode receiver rid scId donorHome doneeHome
        core badgeWord badged k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 false
        false dn holder rs =
      performFaultReceiveDelivered st endpointId s nextCode receiver rid core badgeWord badged
        k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 := by
  unfold performFaultReceiveLending performFaultReceiveDelivered
  rfl

/-- The lending value of the fault take is
`performFaultReceiveDonatingDelivered`. -/
theorem performFaultReceiveLending_true (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (nextCode : Nat) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId) (donorHome doneeHome core : CoreId)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (k : Nat) (flag : Bool) (w0 w1 lk : UInt64)
    (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64)
    {dn : Bool} {holder rs : SeLe4n.ThreadId} :
    performFaultReceiveLending st endpointId s nextCode receiver rid scId donorHome doneeHome
        core badgeWord badged k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 true
        false dn holder rs =
      performFaultReceiveDonatingDelivered st endpointId s nextCode receiver rid scId donorHome
        doneeHome core badgeWord badged k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 := by
  unfold performFaultReceiveLending performFaultReceiveDonatingDelivered
  rfl
