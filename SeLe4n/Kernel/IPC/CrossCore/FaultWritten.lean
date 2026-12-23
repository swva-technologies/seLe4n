-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.CrossCore.CallWritten

/-!
# Fault delivery, written for every shape

WS-SX.  seL4's `handleFault` sends the fault to its handler as a Call
(`sendFaultIPC`), and a Call the handler cannot take suspends the faulting
thread (`handleDoubleFault`).  The delivery handed words
(`faultDeliverHandledWords`) writes every shape of that Call in place, the
call arm's (`CallWritten`) for each: the rendezvous that links no reply, the
one that links the handler's stashed reply with its donation, and the
blocking call; its refusal is read off the entry state before any write
(`callDispatchLinkRefusal?`, the pop's and the block's writability), and a
refused Call is the suspend.  No shape falls back to the specification
(`faultDeliverHandledWords_eq`).
-/

namespace SeLe4n.Kernel

open SeLe4n
open SeLe4n.Model
open SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency

section
attribute [local irreducible] LookupFault.ofStored

/-- **The linking call's receiver is ready**, for every queue shape, the caller
another thread: the pop leaves the head a thread, the receive completion makes
it ready, and no later write of the rendezvous touches its IPC state. -/
theorem storeCallRendezvousReady_ready_of_tcb (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId) (core : CoreId)
    (hT : st.getTcb? r = some rt) (hCR : caller ≠ r) :
    ipcStateHolds (storeCallRendezvousReady st endpointId caller r rt.queueNextCode rid core) r
      (· = .ready) := by
  unfold storeCallRendezvousReady
  dsimp only
  rw [TCB.ofLinkCode_queueNextCode]
  have hM := getTcb?_storePopHead_map (fun _ => ()) st endpointId true r rt.queueNext r
    (fun _ => rfl) (fun _ => rfl)
  generalize storePopHead st endpointId true r rt.queueNext = S1 at hM
  rw [hT] at hM
  obtain ⟨t1, hT1⟩ : ∃ t1, S1.getTcb? r = some t1 := by
    cases h : S1.getTcb? r with
    | none => rw [h] at hM; cases hM
    | some t1 => exact ⟨t1, rfl⟩
  have hFH1 : S1.objects.findsKey r.toObjId = true :=
    ObjectStore.findsKey_of_getElem? ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT1)
  have hT2 := updateTcb_getTcb?_self_of_findsKey receiverReady hT1 hFH1
  have hF2 := (updateTcb_findsKey receiverReady hT1 hFH1 r.toObjId).trans hFH1
  have hR2 : (receiverReady t1).ipcState = .ready := by
    simp only [receiverReady, TCB.ipcState_setIpcState]
  have hA3 := enqueueRunnableOnCore_agree_of_findsKey _
    (determineTargetCore (S1.updateTcb r receiverReady) r) r _ hT2 hR2 hF2
  have h3 : ipcStateHolds (enqueueRunnableOnCore (S1.updateTcb r receiverReady)
      (determineTargetCore (S1.updateTcb r receiverReady) r) r) r (· = .ready) :=
    ipcStateHolds.of_carried (ipcStateCarried_of_agree hA3) ⟨_, hT2, hR2⟩
  generalize enqueueRunnableOnCore (S1.updateTcb r receiverReady)
    (determineTargetCore (S1.updateTcb r receiverReady) r) r = S3 at h3
  have h4 := ipcStateHolds.updateTcb_ne (callCallerTcb endpointId r) hCR h3
  have h5 := ipcStateHolds.of_carried (ipcStateCarried_modifyObject _ rid.toObjId
    (replyWithCaller caller) (fun _ => rfl)) h4
  have h6 := ipcStateHolds.updateTcb_ne
    (fun t => { t with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) }) hCR h5
  have h7 := ipcStateHolds.of_carried (ipcStateCarried_updateTcb _ r
    (fun t => { t with pendingReceiveReplyCode := 0 }) (fun _ => rfl)) h6
  have h8 := ipcStateHolds.of_carried
    (ipcStateCarried_of_agree (removeRunnableOnCore_objectsAgreeOffRunLinks _ caller core)) h7
  exact ipcStateHolds.of_carried
    (ipcStateCarried_of_agree (SystemState.linkReplyWaiter_objectsAgreeOffRunLinks _ caller r)) h8

/-- **The fault's linking Call, delivered in place**: the donating rendezvous
where the handler holds no context and the faulting thread runs on one, the
plain one otherwise, the fault's words written into the handler's frame and
IPC buffer. -/
@[inline] def faultCallLinkDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (k : Nat) (flag : Bool) (w0 w1 : UInt64) (lk : UInt64)
    (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) (core : CoreId) : SystemState :=
  if rt.scBindingScCode == 0 && (callerScId st caller).word != 0 then
    performFaultCallDonatingDelivered st endpointId caller r rt.queueNextCode rid
      (callerScId st caller) (determineTargetCore st caller) (determineTargetCore st r) badgeWord
      badged
      k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 core
  else
    performFaultCallDelivered st endpointId caller r rt.queueNextCode rid badgeWord
      badged
      k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 core

/-- `faultCallLinkDelivered`, handed a fault's words, is the linking Call's
written state (`callLinkWritten`) on the fault's message, staged. -/
theorem faultCallLinkDelivered_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId) (cap : Capability)
    (f : Fault) (ctx : FaultContext) (core : CoreId)
    (hT : st.getTcb? r = some rt) (hRR : r.isReserved = false)
    (hCR : caller.isReserved = false) (hNe : caller ≠ r) :
    faultCallLinkDelivered st endpointId caller r rt rid cap.badgeWord cap.badged
        (ThreadFaultWords.ofFault f ctx).kind (ThreadFaultWords.ofFault f ctx).flag
        (ThreadFaultWords.ofFault f ctx).word0 (ThreadFaultWords.ofFault f ctx).word1
        (ThreadFaultWords.ofFault f ctx).lookup (ThreadFaultWords.ofFault f ctx).ip
        (ThreadFaultWords.ofFault f ctx).sp (ThreadFaultWords.ofFault f ctx).lr
        (ThreadFaultWords.ofFault f ctx).spsr (ThreadFaultWords.ofFault f ctx).x0
        (ThreadFaultWords.ofFault f ctx).x1 (ThreadFaultWords.ofFault f ctx).x2
        (ThreadFaultWords.ofFault f ctx).x3 (ThreadFaultWords.ofFault f ctx).x4
        (ThreadFaultWords.ofFault f ctx).x5 (ThreadFaultWords.ofFault f ctx).x6
        (ThreadFaultWords.ofFault f ctx).x7 core =
      Architecture.stageWokenDelivery
        (callLinkWritten st endpointId caller r rt.queueNext rid
          (faultMessage f ctx cap.badge) core) (some r) 0 := by
  have hRdy := storeCallRendezvousReady_ready_of_tcb st endpointId caller r rt rid core hT hNe
  rw [← TCB.linkCode_queueNext] at hRdy
  unfold faultCallLinkDelivered callLinkWritten
  rw [callDonationSchedContext?_eq_code hT hRR hCR]
  rw [← TCB.linkCode_queueNext]
  split
  · exact performFaultCallDonatingDelivered_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hNe hRdy
      (TCB.queueNext_ne_reserved _)
  · exact performFaultCallDelivered_eq _ _ _ _ _ _ _ _ _ _ hNe hRdy
      (TCB.queueNext_ne_reserved _)

/-- **The admitted delivery, handed words**: the fault's Call to the handler,
every shape written in place, its refusal read off the entry state.  A handler
waiting with no reply to link is woken by the rendezvous that links none, the
faulting thread a thread and the queue's pop writable
(`performFaultCallNoReplyDelivered`); one waiting with a stashed reply, the
link's and the donation's refusal read first (`callDispatchLinkRefusal?`), by
the linking rendezvous and its donation (`faultCallLinkDelivered`); with no
handler waiting, the faulting thread is enqueued and blocked
(`performFaultCallBlock`) where the queue's tail may be written.  Every
refusal suspends the faulting thread, the fault recorded as its words
(`faultDeliverHandledWords_eq`). -/
@[noinline] def faultDeliverHandledWords (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) (epId : SeLe4n.ObjId)
    (badgeWord : SeLe4n.Badge) (badged link : Bool) (k : Nat) (flag : Bool)
    (w0 w1 : UInt64) (lk : UInt64) (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) :
    SystemState :=
  let w := faultWordsOf k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7
  match st.getEndpoint? epId with
  | some ep =>
    match ep.receiveQ.head with
    | some r =>
      match st.getTcb? r with
      | some rt =>
        if callLinksNoReply link rt then
          if (lookupTcb st tid).isSome && !r.isReserved &&
              sendNextWritableCode st rt.queueNextCode then
            recordFaultWords
              (performFaultCallNoReplyDelivered st epId tid r rt.queueNextCode badgeWord badged k flag w0 w1
                lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 c) tid w
          else recordFaultWords (faultSuspendOnCore st tid c) tid w
        else
          match callDispatchLinkRefusal? st tid r rt ⟨rt.pendingReceiveReplyCode⟩ with
          | some _ => recordFaultWords (faultSuspendOnCore st tid c) tid w
          | none =>
            recordFaultWords
              (faultCallLinkDelivered st epId tid r rt ⟨rt.pendingReceiveReplyCode⟩ badgeWord badged k flag
                w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 c) tid w
      | none => recordFaultWords (faultSuspendOnCore st tid c) tid w
    | none =>
      if !tid.isReserved then
        match st.getTcb? tid with
        | some t =>
          if enqueueAdmits t && sendTailWritableCode st ep.sendTailCode then
            recordFaultWords (performFaultCallBlock st epId tid ep.sendTailCode badgeWord badged link
              c) tid w
          else recordFaultWords (faultSuspendOnCore st tid c) tid w
        | none => recordFaultWords (faultSuspendOnCore st tid c) tid w
      else recordFaultWords (faultSuspendOnCore st tid c) tid w
  | none => recordFaultWords (faultSuspendOnCore st tid c) tid w

/-- **The admitted delivery's words are the specification's**: for the handler
the thread's handler resolves to, `faultDeliverHandledWords` handed the words of
a fault and its context commits `faultDeliverOnCore`'s state. -/
theorem faultDeliverHandledWords_eq (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId)
    (f : Fault) (ctx : FaultContext) (tgt : FaultHandlerTarget)
    (hRes : resolveFaultHandler st tid = .ok tgt) :
    faultDeliverHandledWords st tid c tgt.endpoint tgt.cap.badgeWord tgt.cap.badged
        tgt.cap.canLinkReply
        (ThreadFaultWords.ofFault f ctx).kind (ThreadFaultWords.ofFault f ctx).flag
        (ThreadFaultWords.ofFault f ctx).word0 (ThreadFaultWords.ofFault f ctx).word1
        (ThreadFaultWords.ofFault f ctx).lookup (ThreadFaultWords.ofFault f ctx).ip
        (ThreadFaultWords.ofFault f ctx).sp (ThreadFaultWords.ofFault f ctx).lr
        (ThreadFaultWords.ofFault f ctx).spsr (ThreadFaultWords.ofFault f ctx).x0
        (ThreadFaultWords.ofFault f ctx).x1 (ThreadFaultWords.ofFault f ctx).x2
        (ThreadFaultWords.ofFault f ctx).x3 (ThreadFaultWords.ofFault f ctx).x4
        (ThreadFaultWords.ofFault f ctx).x5 (ThreadFaultWords.ofFault f ctx).x6
        (ThreadFaultWords.ofFault f ctx).x7 =
      (faultDeliverOnCore st tid f ctx c).1 := by
  have hReq : sendCapRequest st tgt.endpoint tid
      (.fault f ctx tgt.cap.badge tgt.cap.canLinkReply) = none := by
    unfold sendCapRequest; split <;> (try rfl); split <;> rfl
  have hMsg : sendPayloadMessage st tid (.fault f ctx tgt.cap.badge tgt.cap.canLinkReply) =
      faultMessage f ctx tgt.cap.badge := rfl
  unfold faultDeliverHandledWords faultDeliverOnCore
  simp only [faultWordsOf_fields, hRes]
  cases hE : st.getEndpoint? tgt.endpoint with
  | none =>
    rw [endpointCallCrossCoreDispatch_of_error (endpointCallOnCore_noEndpoint st _ tid _ c hE)]
    rfl
  | some ep =>
    simp only [Option.bind_some]
    cases hH : ep.receiveQ.head with
    | some r =>
      simp only
      cases hT : st.getTcb? r with
      | none =>
        rw [endpointCallCrossCoreDispatch_of_error
          (endpointCallOnCore_noLink_refused st _ ep tid r _ c hE hH
            (by simp [callRendezvousLinks, hT]) (by simp [hT]))]
        rfl
      | some rt =>
        simp only
        by_cases hNL : callLinksNoReply tgt.cap.canLinkReply rt = true
        · rw [if_pos hNL]
          have hLinks := callRendezvousLinks_false_of
            (payload := .fault f ctx tgt.cap.badge tgt.cap.canLinkReply) hT hNL
          cases hW : ((lookupTcb st tid).isSome && !r.isReserved &&
              sendNextWritableCode st rt.queueNextCode) with
          | false =>
            rw [endpointCallCrossCoreDispatch_of_error
              (endpointCallOnCore_noLink_refused st _ ep tid r _ c hE hH hLinks
                (by simpa [hT, sendNextWritableCode_eq, TCB.ofLinkCode_queueNextCode] using hW))]
            rfl
          | true =>
            simp only [↓reduceIte]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW
            obtain ⟨⟨hS, hRsv⟩, hNx⟩ := hW
            rw [sendNextWritableCode_eq, TCB.ofLinkCode_queueNextCode] at hNx
            rw [endpointCallCrossCoreDispatch_noLink_writable st _ ep tid r rt _ c
              hReq hE hH hT hLinks hRsv hNx hS]
            simp only [SendPayload.rewindsCaller]
            rw [recordPendingFault_eq_words, hMsg]
            have hIC : CapTransferSummary.capInfo { results := #[] } = 0 := rfl
            have hRdy := storeCallNoReplyReady_ready_of_tcb st tgt.endpoint tid r rt false c hT
            rw [← TCB.linkCode_queueNext] at hRdy
            rw [hIC, ← performFaultCallNoReplyDelivered_eq st tgt.endpoint tid r rt.queueNext
              tgt.cap f ctx c hRdy (TCB.queueNext_ne_reserved _), TCB.linkCode_queueNext]
        · rw [if_neg hNL]
          have hLR : tgt.cap.canLinkReply = true ∧ rt.pendingReceiveReplyCode ≠ 0 := by
            unfold callLinksNoReply at hNL
            simp only [Bool.not_eq_true', ne_eq, Bool.and_eq_false_iff] at hNL ⊢
            revert hNL; cases tgt.cap.canLinkReply <;> simp
          obtain ⟨hGr, hNz⟩ := hLR
          have hRid : rt.pendingReceiveReply = some ⟨rt.pendingReceiveReplyCode⟩ :=
            (SeLe4n.ReplyId.ofLinkCode_eq_some_iff _ _).mpr ⟨hNz, rfl⟩
          have hLk : callRendezvousLinks st r
              (.fault f ctx tgt.cap.badge tgt.cap.canLinkReply) = true := by
            rw [callRendezvousLinks_of_stash _ hT hRid]; exact hGr
          have hRef := endpointCallCrossCoreDispatch_link_refusal (core := c) hE hH hT hRid hLk
            hReq
          cases hD : endpointCallCrossCoreDispatch tgt.endpoint tid
              (.fault f ctx tgt.cap.badge tgt.cap.canLinkReply) c st with
          | mk S res =>
          rw [hD] at hRef
          cases res with
          | error e =>
            simp only [refusalOf] at hRef
            rw [← hRef]
            rfl
          | ok p =>
            obtain ⟨summary, sgi⟩ := p
            simp only [refusalOf] at hRef
            rw [← hRef]
            obtain ⟨hNe, hRR, hCR, -⟩ := callDispatchLinkRefusal?_none hRef.symm
            obtain ⟨rfl, rfl, -⟩ := endpointCallCrossCoreDispatch_link_ok hE hH hT hRid hLk hReq hD
            simp only
            rw [recordPendingFault_eq_words, hMsg,
              faultCallLinkDelivered_eq _ _ _ _ _ _ _ _ _ _ hT hRR hCR hNe]
            rfl
    | none =>
      simp only
      have hNoRecv : (match st.getEndpoint? tgt.endpoint with
          | some ep => ep.receiveQ.head | none => none) = none := by
        rw [hE]; exact hH
      rw [endpointCallCrossCoreDispatch_no_receiver _ _ _ _ _ hNoRecv,
        endpointCallWithCapsOnCore_no_caps _ _ _ _ _ hReq]
      have hTl : SeLe4n.ThreadId.ofLinkCode ep.sendTailCode = ep.sendQ.tail := rfl
      by_cases hW : sendBlockWritable st tid ep.sendQ.tail = true
      · unfold sendBlockWritable at hW
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW
        obtain ⟨hRsv, hW⟩ := hW
        cases hT : st.getTcb? tid with
        | none => rw [hT] at hW; cases hW
        | some t =>
          rw [hT] at hW
          simp only [Bool.and_eq_true] at hW
          obtain ⟨hA, hTlW⟩ := hW
          rw [← hTl, ← sendTailWritableCode_eq] at hTlW
          simp only [hRsv, Bool.not_false, ↓reduceIte, hA, hTlW, Bool.and_self]
          rw [callBlock_writable_eq _ _ _ _ _ ep t
              ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE) hH
              ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hA hRsv
              (by rw [← hTl, ← sendTailWritableCode_eq]; exact hTlW)]
          simp only [Except.map, Architecture.stageWokenDelivery_none]
          rw [recordPendingFault_eq_words]
          unfold performFaultCallBlock
          rw [recordSendCapWords_eq]
          rfl
      · rw [endpointCallOnCore_block_refused st _ ep tid _ c hE hH (by simpa using hW)]
        simp only [Bool.not_eq_true] at hW
        unfold sendBlockWritable at hW
        cases hRsv : tid.isReserved with
        | true => rfl
        | false =>
          simp only [hRsv, Bool.not_false, Bool.true_and] at hW
          simp only [Bool.not_false, ↓reduceIte]
          cases hT : st.getTcb? tid with
          | none => rfl
          | some t =>
            rw [hT] at hW
            simp only
            rw [← hTl, ← sendTailWritableCode_eq] at hW
            rw [if_neg (by simpa using hW)]
            rfl

/-- **The flow-checked delivery, handed words** (`faultDeliverOnCoreChecked`,
`faultDeliverCheckedWords_eq`): the handler resolved in continuation form, the
flow gate, and on every refusal the suspend with the fault recorded as words. -/
@[noinline] def faultDeliverCheckedWords (lctx : LabelingContext) (st : SystemState)
    (tid : SeLe4n.ThreadId) (c : CoreId) (k : Nat) (flag : Bool) (w0 w1 : UInt64)
    (lk : UInt64) (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) : SystemState :=
  resolveFaultHandlerK st tid
    (fun _ => recordFaultWords (faultSuspendOnCore st tid c) tid
      (faultWordsOf k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7))
    (fun epId cap =>
      if endpointFlowGate lctx epId (lctx.threadLabelOf tid) (lctx.endpointLabelOf epId) then
        faultDeliverHandledWords st tid c epId cap.badgeWord cap.badged cap.canLinkReply k flag
          w0 w1 lk
          ip sp lr spsr
          x0 x1 x2 x3 x4 x5 x6 x7
      else recordFaultWords (faultSuspendOnCore st tid c) tid
        (faultWordsOf k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7))

/-- `faultDeliverCheckedWords` handed the words of a fault and a context. -/
@[inline] def faultDeliverCheckedOf (lctx : LabelingContext) (st : SystemState)
    (tid : SeLe4n.ThreadId) (c : CoreId) (w : ThreadFaultWords) : SystemState :=
  faultDeliverCheckedWords lctx st tid c w.kind w.flag w.word0 w.word1 w.lookup w.ip w.sp w.lr
    w.spsr w.x0 w.x1 w.x2 w.x3 w.x4 w.x5 w.x6 w.x7

/-- **The words' delivery is the specification's** for the words a fault and its
context are stored as. -/
theorem faultDeliverCheckedWords_eq (lctx : LabelingContext) (st : SystemState)
    (tid : SeLe4n.ThreadId) (f : Fault) (ctx : FaultContext) (c : CoreId) :
    faultDeliverCheckedOf lctx st tid c (ThreadFaultWords.ofFault f ctx) =
      (faultDeliverOnCoreChecked lctx st tid f ctx c).1 := by
  unfold faultDeliverCheckedOf faultDeliverCheckedWords
  rw [faultWordsOf_fields, resolveFaultHandlerK_eq]
  unfold faultDeliverOnCoreChecked
  cases hRes : resolveFaultHandler st tid with
  | error _ => rfl
  | ok tgt =>
    simp only
    split
    · exact faultDeliverHandledWords_eq st tid c f ctx tgt hRes
    · rfl

/-- The words of a fault and a context are its own words beside the context's:
the fault's part does not depend on the context. -/
theorem ofFault_eq_words (f : Fault) (ctx : FaultContext) :
    ThreadFaultWords.ofFault f ctx =
      faultWordsOf (ThreadFaultWords.ofFault f {}).kind (ThreadFaultWords.ofFault f {}).flag
        (ThreadFaultWords.ofFault f {}).word0 (ThreadFaultWords.ofFault f {}).word1
        (ThreadFaultWords.ofFault f {}).lookup ctx.faultIP ctx.sp ctx.lr ctx.spsr
        ctx.x0 ctx.x1 ctx.x2 ctx.x3 ctx.x4 ctx.x5 ctx.x6 ctx.x7 := by
  cases f <;> rfl

-- ============================================================================
-- §3  The delivery from a trap's words
-- ============================================================================

/-- **The trap's delivery, handed words** (`faultDeliveredState_eq_words`): the
window spilled into the faulting thread, the context read off the spilled
registers as the specification's `faultContextOfThread` reads it, and the
checked delivery handed the fault's words and the context's. -/
@[inline] def faultDeliveredWords (lctx : LabelingContext) (st : SystemState) (k : Nat)
    (flag : Bool) (w0 w1 : UInt64) (lk : UInt64) (ip spsr : UInt64)
    (w : FaultRegisterWindow) (c : CoreId) (tid : SeLe4n.ThreadId) : SystemState :=
  let stRegs := writeFaultRegistersToTcb st tid w
  match stRegs.getTcb? tid with
  | some t =>
    faultDeliverCheckedWords lctx stRegs tid c k flag w0 w1 lk ip t.registerContext.sp
      t.registerContext.x30 spsr t.registerContext.x0 t.registerContext.x1
      t.registerContext.x2 t.registerContext.x3 t.registerContext.x4 t.registerContext.x5
      t.registerContext.x6 t.registerContext.x7
  | none => faultDeliverCheckedWords lctx stRegs tid c k flag w0 w1 lk ip 0 0 spsr 0 0 0 0 0 0 0 0

theorem faultDeliveredWords_eq (lctx : LabelingContext) (st : SystemState) (f : Fault)
    (ip spsr : UInt64) (w : FaultRegisterWindow) (c : CoreId) (tid : SeLe4n.ThreadId) :
    faultDeliveredWords lctx st (ThreadFaultWords.ofFault f {}).kind
        (ThreadFaultWords.ofFault f {}).flag (ThreadFaultWords.ofFault f {}).word0
        (ThreadFaultWords.ofFault f {}).word1 (ThreadFaultWords.ofFault f {}).lookup ip spsr w c
        tid =
      (faultDeliverOnCoreChecked lctx (writeFaultRegistersToTcb st tid w) tid f
        (faultContextOfThread (writeFaultRegistersToTcb st tid w) tid ip spsr) c).1 := by
  rw [← faultDeliverCheckedWords_eq]
  unfold faultDeliveredWords faultContextOfThread faultDeliverCheckedOf
  dsimp only
  cases (writeFaultRegistersToTcb st tid w).getTcb? tid <;> cases f <;> rfl

end

end SeLe4n.Kernel
