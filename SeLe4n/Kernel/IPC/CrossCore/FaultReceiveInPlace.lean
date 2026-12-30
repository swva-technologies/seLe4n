-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.FaultInPlace
import SeLe4n.Kernel.IPC.CrossCore.EndpointReceiveInPlace
import SeLe4n.Kernel.IPC.CrossCore.ReplyLegFrame
import SeLe4n.Kernel.IPC.CrossCore.ReceiveCallHandoff

/-!
# A receive that takes a queued fault, written in place

WS-ZA ZA6.31.  A thread that faults while its handler is not waiting is queued
on the handler's endpoint as a caller holding its fault (`ipcFaultSend`), as
seL4's `sendFaultIPC` queues it.  The handler's receive pops it, blocks it on
the reply, links it to the handler's reply object, and hands the handler the fault's message
(`endpointReceiveDualOnCore`'s call branch); the dispatch then
stages the message.  When every write stays in its
slot (`receiveCallTakesInPlace`), those writes are the in-place pop and four
slot writes (`storeReceiveCallReady`), and the message is written straight
from the queued thread's fault words into the handler's saved registers and
IPC buffer (`deliverFaultFrame`), so neither the fault nor its message is
built (`receiveFaultTake_delivered_ok`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.Concurrency

/-- **A receive taking a queued caller writes only its slots**: the pop's
(`sendWakesInPlace`, on the send side), the receiver an unreserved thread
other than the caller, rewritten where it stands, the reply
object rewritten where it stands and free, the caller holding no reply object
and blocked on a call through a cap that grants (seL4 `receiveIPC` links a
caller to the reply only under `canGrant || canGrantReply`), and no
SchedContext donated. -/
@[inline] noncomputable def receiveCallTakesInPlace (st : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver s : SeLe4n.ThreadId) (sTcb : TCB) (rid : SeLe4n.ReplyId) : Bool :=
  sendWakesInPlace st endpointId s &&
  !receiver.isReserved && receiver != s &&
  storeLeavesIndexAndTypes st receiver.toObjId .tcb &&
  st.objects.findsKey receiver.toObjId &&
  storeLeavesIndexAndTypes st rid.toObjId .reply &&
  st.objects.findsKey rid.toObjId &&
  sTcb.replyObject.isNone &&
  (match st.getTcb? receiver with
   | some rt => callDonatesNothing sTcb rt
   | none => false) &&
  (match st.getReply? rid with
   | some rp => rp.isFree && !rid.isReserved
   | none => false) &&
  (match sTcb.ipcState with
   | .blockedOnCall _ => sTcb.ipcCanGrant || sTcb.ipcCanGrantReply
   | _ => false)

/-- `receiveCallTakesInPlace` as it is compiled: the reply object asked
through `replyLinkable` (`receiveCallTakesInPlace_eq_impl`). -/
@[inline] noncomputable def receiveCallTakesInPlaceImpl (st : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver s : SeLe4n.ThreadId) (sTcb : TCB) (rid : SeLe4n.ReplyId) : Bool :=
  sendWakesInPlace st endpointId s &&
  !receiver.isReserved && receiver != s &&
  storeLeavesIndexAndTypes st receiver.toObjId .tcb &&
  st.objects.findsKey receiver.toObjId &&
  storeLeavesIndexAndTypes st rid.toObjId .reply &&
  st.objects.findsKey rid.toObjId &&
  sTcb.replyObject.isNone &&
  (match st.getTcb? receiver with
   | some rt => callDonatesNothing sTcb rt
   | none => false) &&
  st.replyLinkable rid &&
  (match sTcb.ipcState with
   | .blockedOnCall _ => sTcb.ipcCanGrant || sTcb.ipcCanGrantReply
   | _ => false)

@[csimp] theorem receiveCallTakesInPlace_eq_impl :
    @receiveCallTakesInPlace = @receiveCallTakesInPlaceImpl := by
  funext st endpointId receiver s sTcb rid
  rfl

/-- A take that donates nothing is a take of the reply's slots. -/
theorem receiveCallTakesReplyInPlace_of_inPlace {st : SystemState} {endpointId : SeLe4n.ObjId}
    {receiver s : SeLe4n.ThreadId} {sTcb : TCB} {rid : SeLe4n.ReplyId}
    (h : receiveCallTakesInPlace st endpointId receiver s sTcb rid = true) :
    receiveCallTakesReplyInPlace st endpointId receiver s sTcb rid = true := by
  simp only [receiveCallTakesInPlace, receiveCallTakesReplyInPlace, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hW, hRes⟩, hNeS⟩, hLR⟩, hFR⟩, hLQ⟩, hFQ⟩, hRO⟩, hRT⟩, hRp⟩,
    hCall⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hW, hRes⟩, hNeS⟩, hLR⟩, hFR⟩, hLQ⟩, hFQ⟩, hRO⟩, ?_⟩, hRp⟩, hCall⟩
  split at hRT
  · next rt hR => rw [hR]; rfl
  · cases hRT

/-- **What an in-place take of a queued caller lends**: the caller and the
receiver donate nothing to each other. -/
theorem receiveCallTakesInPlace_lendsNothing {st : SystemState}
    {endpointId : SeLe4n.ObjId} {receiver s : SeLe4n.ThreadId} {sTcb rt : TCB}
    {rid : SeLe4n.ReplyId}
    (h : receiveCallTakesInPlace st endpointId receiver s sTcb rid = true)
    (hR : st.getTcb? receiver = some rt) :
    callDonatesNothing sTcb rt = true := by
  simp only [receiveCallTakesInPlace, Bool.and_eq_true] at h
  have hRT := h.1.1.2
  simp only [hR] at hRT
  exact hRT

/-- The receive's writes taking a queued caller, each in its slot: the caller
popped and blocked on the reply, the reply object linked to it, the caller
linked to the reply object, and the receiver made ready holding no message. -/
@[noinline] def storeReceiveCallReady (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) : SystemState :=
  let s1 := (storePopHead st endpointId s).updateTcb s
    (callCallerTcb endpointId)
  let s2 := (s1.modifyObject rid.toObjId (replyWithCaller s)).updateTcb s
    (fun t => { t with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) })
  (s2.updateTcb receiver receiverReady)

/-- **The take holds its message in one write**: the receiver made ready with
the message is the receiver made ready without it, the message written in
afterwards. -/
theorem receiveCallTakeState_eq_hold (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (sTcb : TCB) (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) :
    receiveCallTakeState st endpointId s sTcb receiver rid =
      (storeReceiveCallReady st endpointId s receiver rid).mapTcbInPlace
        receiver (holdMessage (blockedSenderMessage
          (storePopHead st endpointId s) s sTcb)) := by
  unfold receiveCallTakeState storeReceiveCallReady
  dsimp only
  generalize blockedSenderMessage (storePopHead st endpointId s) s sTcb
    = msg
  generalize (((storePopHead st endpointId s).updateTcb s
      (callCallerTcb endpointId)).modifyObject rid.toObjId (replyWithCaller s)).updateTcb
      s (fun t => { t with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) }) = X at ⊢
  have hHold : X.updateTcb receiver (callReceiverTcb msg) =
      (X.updateTcb receiver receiverReady).mapTcbInPlace receiver (holdMessage msg) := by
    rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
      SystemState.updateTcb_eq_mapTcbInPlace _ _ _, SystemState.mapTcbInPlace_mapTcbInPlace,
      holdMessage_receiverReady]
  rw [hHold]

/-- **The receive's take of a queued fault, delivered**: the caller popped,
blocked on the reply and linked, the receiver made ready holding no message,
then the fault delivered in place from the
caller's fault words (`deliverFaultFrame`), read before any write. The proofs'
form: the compiled take runs `performFaultReceiveLending`, one body for both values of its
lend flag. -/
noncomputable def performFaultReceiveDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (s : SeLe4n.ThreadId) (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (core : CoreId) (badgeWord : SeLe4n.Badge) (badged : Bool) (k : Nat) (flag : Bool)
    (w0 w1 : UInt64) (lk : UInt64) (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64)
    (rr dn : Bool) (holder : SeLe4n.ThreadId) : SystemState :=
  deliverFaultFrame (receiveCallMidW rr dn holder (storeReceiveCallReady st endpointId s receiver rid)
        s receiver ⟨0⟩ core core false) receiver
    badgeWord badged k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7

/-- **The middle of a take moves no thread's IPC state**: the holder's
deschedule and the lend each keep every thread's IPC state. -/
theorem receiveCallMidW_ipcStateCarried (rr dn : Bool) (holder : SeLe4n.ThreadId)
    (X : SystemState) (s receiver : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome : CoreId) (donating : Bool) :
    ipcStateCarried X (receiveCallMidW rr dn holder X s receiver scId donorHome doneeHome
      donating) := by
  unfold receiveCallMidW
  dsimp only
  have h1 := ipcStateCarried_of_agree
    (receiveLegDeschedule_agree (rr && dn && !decide (holder = receiver)) holder X)
  generalize (if (rr && dn && !decide (holder = receiver)) = true then
    descheduleAtPlacement X holder else X) = X1 at h1 ⊢
  split
  · exact h1.trans ((donateSchedContextInPlace_ipcStateCarried _ _ _ _).trans
      (ipcStateCarried_migrateSchedContextReplenishment _ _ _ _))
  · exact h1

/-- **The take leaves the receiver ready, from its TCB alone**: the
receiver, untouched by the pop and the caller's block and link, is made ready
in its slot, asking only that it has
a TCB on entry and is not the caller. -/
theorem storeReceiveCallReady_ready_of_tcb (st : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (s : SeLe4n.ThreadId) (rt : TCB)
    (hR : st.getTcb? receiver = some rt) (hRS : receiver ≠ s) :
    ipcStateHolds (storeReceiveCallReady st endpointId s receiver rid) receiver
      (· = .ready) := by
  have hSR : s ≠ receiver := fun h => hRS h.symm
  unfold storeReceiveCallReady
  dsimp only
  have hP : ((storePopHead st endpointId s).getTcb? receiver).map
      (fun _ => ()) = some () := by
    rw [getTcb?_storePopHead_map _ _ _ _ _ (fun _ _ _ => rfl), hR]
    rfl
  obtain ⟨x1, hx1, -⟩ := Option.map_eq_some_iff.mp hP
  generalize storePopHead st endpointId s = S1 at hx1
  have h1 : ipcStateHolds S1 receiver (fun _ => True) := ⟨x1, hx1, trivial⟩
  have h2 := ipcStateHolds.updateTcb_ne (callCallerTcb endpointId) hSR h1
  have h3 := ipcStateHolds.of_carried (ipcStateCarried_modifyObject _ rid.toObjId
    (replyWithCaller s) (fun _ => rfl)) h2
  have h4 := ipcStateHolds.updateTcb_ne
    (fun t => { t with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) }) hSR h3
  obtain ⟨x, hx, -⟩ := h4
  have h5 := ipcStateHolds_updateTcb_self (P := (· = .ready)) receiverReady hx
    (by simp only [receiverReady, TCB.ipcState_setIpcState])
  exact h5

/-- **The fault take that succeeds, delivered**: the
caller popped, blocked on the reply and linked, the rendezvous handing off no
SchedContext, then the fault written
from the caller's fault words (`performFaultReceiveDelivered`), asking only the caller's shape and that
the take lends no SchedContext; every slot fact the in-place guard asked
follows from the specification's success (`receiveCallTake_ok_eq`). -/
theorem receiveFaultTake_delivered_ok (st S1 S2 : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (core : CoreId)
    (s d : SeLe4n.ThreadId) (sTcb : TCB) (f : Fault)
    (summary : CapTransferSummary) (sgi : Option (CoreId × SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : callerLinksReply sTcb true = true)
    (hLT : sTcb.lendsOnTake = true)
    (hDN : callLendsNothing st receiver sTcb = true)
    (hF : sTcb.ipcFaultSend = true) (hf : sTcb.faultWords.fault? = some f)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
      (S1, .ok (d, summary, sgi)))
    {rr dn : Bool} {holder : SeLe4n.ThreadId}
    (h2 : receiveRendezvousHandoffG rr dn holder S1 receiver d = .ok S2) :
    Architecture.stageDeliveredMessage S2 receiver summary.capInfo =
      performFaultReceiveDelivered st endpointId s receiver rid core
        (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.faultKind sTcb.faultFlag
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
        callDonatesNothing sTcb rt = true := by
      revert hDN
      unfold callLendsNothing
      cases st.getTcb? receiver with
      | none => intro h; cases h
      | some rt => intro h; exact ⟨rt, rfl, h⟩
    obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIpc
    have hCall : rendezvousDequeuedCall (receiveCallTakeState st endpointId d0 sTcb receiver rid)
        d0 = true := by
      unfold rendezvousDequeuedCall
      simp only [lookupTcb, hSRes, Bool.false_eq_true, ↓reduceIte, hx, hxI]
      exact (receiveCallTakeState_lendsOnTake (t := sTcb) rfl hx (by assumption)).trans hLT
    have hNone : callDonationSchedContext? (receiveCallTakeState st endpointId d0 sTcb receiver rid)
        d0 receiver = none := by
      rw [callDonationSchedContext?_congr (s := st) hBs hBr, callDonationSchedContext?_eq_bindings]
      simp only [lookupTcb, hRRes, hSRes, Bool.false_eq_true, ↓reduceIte, hRTo, hTs,
        Option.map_some]
      revert hDN
      unfold callDonatesNothing
      cases rt.schedContextBinding <;> cases sTcb.schedContextBinding <;>
        simp [donationOfBindings, SchedContextBinding.scId?]
    obtain rfl := receiveRendezvousHandoffG_call_nothing hCall hNone h2 ⟨0⟩ core core
    rw [CapTransferSummary.capInfo_empty, receiveCallTakeState_eq_hold _ _ _ _ _ _,
      receiveCallMidW_msg _ _ _ _ _ _ _ _ _ _ _ _ _ _ hRS]
    have hMsg : blockedSenderMessage (storePopHead st endpointId d0) d0 sTcb =
        faultMessage f sTcb.faultWords.context
          (SeLe4n.Badge.opt (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged) := by
      unfold blockedSenderMessage blockedSenderMessageOf
      rw [ite_eq_left hF, TCB.pendingFault]
      unfold ThreadFaultWords.decode
      rw [hf]
      rfl
    rw [hMsg]
    unfold performFaultReceiveDelivered
    exact (deliverFaultFrame_eq _ receiver sTcb.faultWords f hf _ _
      (ipcStateHolds.of_carried (ipcStateCarried_refl _)
        (ipcStateHolds.of_carried (receiveCallMidW_ipcStateCarried _ _ _ _ _ _ _ _ _ _)
          (storeReceiveCallReady_ready_of_tcb st endpointId receiver rid d0 rt hRTo
            hRS)))).symm

/-- **WS-SX SX69.1: the linked take of a timeout fault, delivered**: as
`receiveFaultTake_delivered_ok`, for a faulted caller whose recorded fault is a
timeout (`TCB.lendsOnTake` false): seL4 MCS `receiveIPC` lends no scheduling
context from a timeout faulter, so the take leaves no lending caller dequeued
and the delivered state is the plain receive's take, with no middle. -/
theorem receiveFaultTakeTimeout_delivered_ok (st S1 : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (core : CoreId)
    (s d : SeLe4n.ThreadId) (sTcb : TCB) (f : Fault)
    (summary : CapTransferSummary) (sgi : Option (CoreId × SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : callerLinksReply sTcb true = true)
    (hTO : sTcb.lendsOnTake = false)
    (hRx : ∃ rt, st.getTcb? receiver = some rt)
    (hF : sTcb.ipcFaultSend = true) (hf : sTcb.faultWords.fault? = some f)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver (some rid) core st =
      (S1, .ok (d, summary, sgi)))
    {dn : Bool} {holder : SeLe4n.ThreadId} :
    rendezvousDequeuedCall S1 d = false ∧
    Architecture.stageDeliveredMessage S1 receiver summary.capInfo =
      performFaultReceiveDelivered st endpointId s receiver rid core
        (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.faultKind sTcb.faultFlag
        sTcb.faultWord0 sTcb.faultWord1 sTcb.faultLookup sTcb.faultIp sTcb.faultSp sTcb.faultLr
        sTcb.faultSpsr sTcb.faultX0 sTcb.faultX1 sTcb.faultX2 sTcb.faultX3 sTcb.faultX4
        sTcb.faultX5 sTcb.faultX6 sTcb.faultX7 false dn holder := by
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
    obtain ⟨rt, hRTo⟩ := hRx
    obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIpc
    refine ⟨?_, ?_⟩
    · unfold rendezvousDequeuedCall
      simp only [lookupTcb, hSRes, Bool.false_eq_true, ↓reduceIte, hx, hxI]
      exact (receiveCallTakeState_lendsOnTake (t := sTcb) rfl hx hTs).trans hTO
    · rw [CapTransferSummary.capInfo_empty, receiveCallTakeState_eq_hold _ _ _ _ _ _]
      have hMsg : blockedSenderMessage (storePopHead st endpointId d0) d0 sTcb =
          faultMessage f sTcb.faultWords.context
            (SeLe4n.Badge.opt (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged) := by
        unfold blockedSenderMessage blockedSenderMessageOf
        rw [ite_eq_left hF, TCB.pendingFault]
        unfold ThreadFaultWords.decode
        rw [hf]
        rfl
      rw [hMsg]
      unfold performFaultReceiveDelivered
      rw [receiveCallMidW_false_noLend]
      exact (deliverFaultFrame_eq _ receiver sTcb.faultWords f hf _ _
        (ipcStateHolds.of_carried (ipcStateCarried_refl _)
          (storeReceiveCallReady_ready_of_tcb st endpointId receiver rid d0 rt hRTo
            hRS))).symm

/-- **The receive's take of a queued fault from a thread that is no caller,
delivered**: the sender popped, made ready and woken (`performReceiveDelivered`'s
take), the receiver made ready, then the fault delivered in place from the
sender's fault words (`deliverFaultFrame`), read before any write. -/
@[noinline] def performFaultReceiveSenderDelivered (st : SystemState)
    (endpointId : SeLe4n.ObjId) (s : SeLe4n.ThreadId)
    (receiver : SeLe4n.ThreadId) (core : CoreId) (badgeWord : SeLe4n.Badge) (badged : Bool)
    (k : Nat) (flag : Bool) (w0 w1 : UInt64) (lk : UInt64)
    (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) : SystemState :=
  let X := (wakeThread ((storePopHead st endpointId s).updateTcb s receiverReady) s core).1
  deliverFaultFrame (X.updateTcb receiver receiverReady) receiver badgeWord badged k flag w0 w1
    lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7

/-- **The fault take of a thread that is no caller that succeeds,
delivered**: as `receiveTake_delivered_ok` for a sender holding a decoded
fault (`ipcFaultSend`), asking only that it is no caller and that the
specification succeeded (`receiveTake_ok_take`); the receiver may be the
sender. -/
theorem receiveFaultSenderTake_delivered_ok (st S1 : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId) (core : CoreId) (s d : SeLe4n.ThreadId) (sTcb : TCB)
    (f : Fault) (summary : CapTransferSummary) (sgi : Option (CoreId × SgiKind))
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.sendHead = some s)
    (hT : st.objects[s.toObjId]? = some (.tcb sTcb))
    (hNC : senderNotCaller sTcb = true)
    (hF : sTcb.ipcFaultSend = true) (hf : sTcb.faultWords.fault? = some f)
    (h1 : endpointReceiveDualWithCapsOnCore endpointId receiver replyId core st =
      (S1, .ok (d, summary, sgi)))  :
    rendezvousDequeuedCall S1 d = false ∧
      Architecture.stageDeliveredMessage S1 receiver summary.capInfo =
      performFaultReceiveSenderDelivered st endpointId s receiver core
        (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged sTcb.faultKind sTcb.faultFlag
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
    obtain ⟨hTake, hDQ, rt, hWr⟩ := receiveTake_ok_take st S0 endpointId ep receiver replyId
      core s d0 sTcb sgi0 hE hH hT hNC hDual
    rw [hDual] at hTake
    simp only [Prod.mk.injEq, Except.ok.injEq] at hTake
    obtain ⟨rfl, rfl, -⟩ := hTake
    refine ⟨hDQ, ?_⟩
    rw [CapTransferSummary.capInfo_empty]
    generalize hP : storePopHead st endpointId d0 = P at *
    generalize hW : (wakeThread (P.updateTcb d0 receiverReady) d0 core).1 = W at *
    have hS4 : W.updateTcb receiver (callReceiverTcb (blockedSenderMessage P d0 sTcb)) =
        (W.updateTcb receiver receiverReady).mapTcbInPlace receiver
          (holdMessage (blockedSenderMessage P d0 sTcb)) := by
      rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
        SystemState.updateTcb_eq_mapTcbInPlace _ _ _, SystemState.mapTcbInPlace_mapTcbInPlace,
        holdMessage_receiverReady]
    have hYr : (W.updateTcb receiver receiverReady).getTcb? receiver =
        some (receiverReady rt) := by
      rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
        SystemState.mapTcbInPlace_getTcb?_self, hWr]
      rfl
    have hMsg : blockedSenderMessage P d0 sTcb =
        faultMessage f sTcb.faultWords.context
          (SeLe4n.Badge.opt (SeLe4n.Badge.ofWord sTcb.ipcBadge) sTcb.ipcBadged) := by
      unfold blockedSenderMessage blockedSenderMessageOf
      rw [ite_eq_left hF, TCB.pendingFault]
      unfold ThreadFaultWords.decode
      rw [hf]
      rfl
    rw [hS4, hMsg]
    unfold performFaultReceiveSenderDelivered
    rw [hP, hW]
    exact (deliverFaultFrame_eq _ receiver sTcb.faultWords f hf _ _
      ⟨receiverReady rt, hYr, by simp only [receiverReady, TCB.ipcState_setIpcState]⟩).symm

end SeLe4n.Kernel
