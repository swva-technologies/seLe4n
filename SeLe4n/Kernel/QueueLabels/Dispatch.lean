-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.QueueLabels.Capability

/-! # The checked dispatch keeps the endpoint waiters

WS-SX SX11.2 (D38).  The twin of `KernelRecords/Dispatch.lean` for
`endpointWaitersLabelsEqual`.  The capability table's arms are frames
(`dispatchCapabilityOnly_queueLabelsFrame`); of the IPC arms, the send and
the call block their caller only past their own two-way gate, and the receive
and the reply-receive past the gate the dispatch checks before either runs, so
each new waiter has its endpoint's label (`endpointFlowGate_implies_eq`).  The
store's invariant at each intermediate state is the frames' own.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- The checked send keeps the store's invariant: a gated growth or nothing. -/
theorem endpointSendCrossCoreDispatchChecked_waitersInvExt {ctx : LabelingContext}
    {endpointId : SeLe4n.ObjId} {sender : SeLe4n.ThreadId} {payload : SendPayload} {c : CoreId}
    {st : SystemState} (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[sender.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode) :
    (endpointSendCrossCoreDispatchChecked ctx endpointId sender payload c st).1.objects.invExt := by
  unfold endpointSendCrossCoreDispatchChecked
  split
  · exact (QueueLabelsGrowFrame.endpointSendWithCapsOnCore hInv hRings hRQ hU).invExt
  · exact hInv

/-- The checked call keeps the store's invariant: a gated growth or nothing. -/
theorem endpointCallCrossCoreDispatchChecked_waitersInvExt {ctx : LabelingContext}
    {endpointId : SeLe4n.ObjId} {caller : SeLe4n.ThreadId} {payload : SendPayload} {c : CoreId}
    {st : SystemState} (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[caller.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode) :
    (endpointCallCrossCoreDispatchChecked ctx endpointId caller payload c st).1.objects.invExt := by
  unfold endpointCallCrossCoreDispatchChecked
  split
  · exact (QueueLabelsGrowFrame.endpointCallCrossCoreDispatch hInv hRings hRQ hU).invExt
  · exact hInv

/-- **A step that keeps every record view keeps every endpoint waiter.** -/
theorem EndpointWaitersShrink.of_views {st st' : SystemState}
    (hv : ∀ k : SeLe4n.ObjId, recordViewOf st'.objects[k]? = recordViewOf st.objects[k]?) :
    EndpointWaitersShrink st st' := fun x t' _ hT hW => by
  have hO := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  have h1 := hv x.toObjId
  rw [hO, recordViewOf_tcb] at h1
  obtain ⟨tcb, hT0, hEq⟩ := KernelRecords.tcb_of_view h1.symm
  have hi : tcb.ipcState = _ := congrArg TcbRecordView.ipc hEq
  exact ⟨tcb, (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT0, hi ▸ hW⟩

/-- A `.ready` caller waits on no ring. -/
theorem CallerReady.ringWait_none {st : SystemState} {t : SeLe4n.ThreadId} (h : CallerReady st t) :
    ∀ x, st.objects[t.toObjId]? = some (.tcb x) → x.ipcState.ringWait? = none := fun x hx => by
  obtain ⟨tcb, hT, hR⟩ := h
  rw [hT] at hx; cases hx; rw [hR]; rfl

namespace QueueLabelsFrame

/-- **A busy reply's holder cancelled** (seL4-MCS `receiveIPC`'s
`cancelIPC(replyTCB)`): its IPC cancelled and the
holder made inactive. -/
theorem cancelReplyHolder (st : SystemState) (holder : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) :
    QueueLabelsFrame st (SeLe4n.Kernel.cancelReplyHolder st holder) := by
  rcases cancelReplyHolder_cases st holder with e | ⟨tcb, hL, -, e⟩
  · rw [e]; exact refl hInv
  rw [e]
  have S1 := cancelIpcKeepingContexts st holder tcb hInv hRings
    (cancelVictimWaits.of_getTcb ((SystemState.getTcb?_eq_some_iff _ _ _).mpr
      (lookupTcb_some_objects st holder tcb hL)))
  exact S1.trans (updateTcb _ holder S1.invExt (f := fun t => { t with threadState := .Inactive })
    fun _ => TcbWaitsKept.of_ipc rfl)

theorem cancelRecvBusyReply (ctx : LabelingContext) (tid : SeLe4n.ThreadId) (gate : SyscallGate)
    (decoded : SyscallDecodeResult) (st : SystemState) (hInv : st.objects.invExt)
    (hRings : waitRingsConsistent st) :
    QueueLabelsFrame st (SeLe4n.Kernel.cancelRecvBusyReply ctx tid gate decoded st) := by
  rcases cancelRecvBusyReply_cases ctx tid gate decoded st with e | ⟨hd, -, e⟩ <;> rw [e]
  · exact refl hInv
  · exact cancelReplyHolder st hd hInv hRings

theorem maybeDonateSchedContext (x : SystemState) (n : SeLe4n.ObjId) (t : SeLe4n.ThreadId)
    (hI : x.objects.invExt) (hR : x.runQueueRefined) :
    QueueLabelsFrame x (SeLe4n.Kernel.maybeDonateSchedContext x n t) :=
  of_frame (maybeDonateSchedContext_induct (fun a b => RecordsFrame a b) x n t
    (RecordsFrame.refl hI) (fun vS vT _ _ => RecordsFrame.schedContextBindPerform x vS vT hI hR))

theorem maybeReturnSchedContext (x : SystemState) (n : SeLe4n.ObjId) (t : SeLe4n.ThreadId)
    (hI : x.objects.invExt) : QueueLabelsFrame x (SeLe4n.Kernel.maybeReturnSchedContext x n t) :=
  of_frame (maybeReturnSchedContext_induct (fun a b => RecordsFrame a b) x n t
    (RecordsFrame.refl hI) (fun vS _ _ _ => RecordsFrame.schedContextReturnPerform vS t hI))

theorem receiveReturnSchedContext (blocks : Bool) (x : SystemState) (t : SeLe4n.ThreadId)
    (hI : x.objects.invExt) :
    QueueLabelsFrame x (SeLe4n.Kernel.receiveReturnSchedContext blocks x t) :=
  of_frame (receiveReturnSchedContext_induct (fun a b => RecordsFrame a b) blocks x t
    (RecordsFrame.refl hI) (fun vS _ _ _ => RecordsFrame.schedContextReturnPerform vS t hI))

/-- **A wait that consumes a pending badge parks nobody** (WS-WQ WQ3.3): the
notification's badge cleared and the waiter's IPC state written `.ready`, so
it reads no ring and no run link. -/
theorem notificationWaitOnCore_consumed {nid : SeLe4n.ObjId} {waiter : SeLe4n.ThreadId}
    {c : CoreId} {st st1 : SystemState} {badge : SeLe4n.Badge} (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.notificationWaitOnCore nid waiter c st = (st1, .ok (some badge))) :
    QueueLabelsFrame st st1 := by
  unfold _root_.SeLe4n.Kernel.notificationWaitOnCore at h
  split at h
  · rename_i ntfn hG
    split at h
    · dsimp only at h
      split at h
      · cases h
      · rename_i s hS
        have F1 := RecordsCoreFrame.storeNotificationAt hInv hG hS
        split at h
        · cases h
        · rename_i s2 hT
          cases h
          exact (QueueLabelsFrame.of_coreFrame F1
            (NtfnLabelsKept.storeQueueEmptied hInv hG hS rfl rfl)
            (EndpointQueueLabelsKept.storeNotification hInv hS).linked).trans
            (QueueLabelsFrame.storeTcbIpcState F1.invExt hT)
    · repeat' split at h
      all_goals cases h
  · repeat' split at h
    all_goals cases h

/-- **A completed wait's tail**: the consuming wait, the badge register and the
donation, none of which parks a thread. -/
theorem consumedSignalTail {ctx : LabelingContext} {tid : SeLe4n.ThreadId} {nid : SeLe4n.ObjId}
    {c : CoreId} {st st1 : SystemState} {badge : SeLe4n.Badge} (n : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (hRQ : st.runQueueRefined)
    (hW : _root_.SeLe4n.Kernel.notificationWaitCrossCoreDispatchChecked ctx nid tid c st =
      (st1, .ok (some badge))) :
    QueueLabelsFrame st (SeLe4n.Kernel.maybeDonateSchedContext (Architecture.writeReturnFrameToTcb
      st1 tid (Architecture.badgeReturnFrame st1 tid badge)) n tid) := by
  have hIn := notificationWaitCrossCoreDispatchChecked_ok_inner hW
  have hR1 := (notificationWaitOnCore_consumed_runQueueStage hIn).1.links hInv hRQ
  have hR2 := ((writeReturnFrameToTcb_runQueueStage _ tid
    (Architecture.badgeReturnFrame st1 tid badge)).1.links hR1.1 hR1.2).2
  exact ((notificationWaitOnCore_consumed hInv hIn).andThen fun hI =>
    QueueLabelsFrame.of_frame (RecordsFrame.writeReturnFrameToTcb _ _ _ hI)).andThen
    fun hI => QueueLabelsFrame.maybeDonateSchedContext _ _ _ hI hR2

/-- **A receive that completes its bound notification**: the checked wait's
consumption, the badge register, then the donation or the return. -/
theorem _root_.SeLe4n.Kernel.QueueLabelsGatedFrame.completeSignalArm {ctx : LabelingContext}
    {tid : SeLe4n.ThreadId} {nid : SeLe4n.ObjId} {c : CoreId} {st st' : SystemState}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) (hRQ : st.runQueueRefined)
    (hNB : ∀ x, st.objects[tid.toObjId]? = some (.tcb x) → x.ipcState.ringWait? = none)
    (hU : ∀ x, st.objects[tid.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode)
    (h : SeLe4n.Kernel.completeSignalArm ctx tid nid c st = .ok ((), st')) :
    QueueLabelsGatedFrame ctx st st' := by
  have hW := QueueLabelsGatedFrame.notificationWaitCrossCoreDispatchChecked (ctx := ctx)
    (nid := nid) (waiter := tid) (c := c) hInv hRings hNB hU
  unfold SeLe4n.Kernel.completeSignalArm at h
  split at h
  · rename_i hR
    cases h
    exact .of_frame (QueueLabelsFrame.consumedSignalTail _ hInv hRQ hR)
  · rename_i hR
    cases h
    rw [hR] at hW
    exact hW.andThen fun hI => QueueLabelsFrame.maybeReturnSchedContext _ _ _ hI
  · cases h

/-- **seL4's `sendSignal`**: the wake's step, then the donation's. -/
theorem sendSignalOnCore {n : SeLe4n.ObjId}
    {badge : SeLe4n.Badge} {c : CoreId} {st : SystemState} (E : EntryPremises st) :
    QueueLabelsFrame st (SeLe4n.Kernel.sendSignalOnCore n badge c st).1 :=
  have hW := notificationSignalBoundOnCore (nid := n) (badge := badge) (c := c) E.objInv E.rings
    E.refined
  have hR1 := ((notificationSignalBoundOnCore_runQueueStage n badge c st E.ntfnHeads E.blocked
    E.rings).1.links E.objInv E.refined).2
  sendSignalOnCore_induct (QueueLabelsFrame st) n badge c st hW
    (fun t _ _ _ => hW.trans (maybeDonateSchedContext _ n t hW.invExt hR1))

theorem notificationSignalDeclassifiedCrossCoreDispatch {ctx : GenericLabelingContext}
    {declPolicy : DeclassificationPolicy} {nid : SeLe4n.ObjId} {badge : SeLe4n.Badge}
    {c : CoreId} {st : SystemState} (E : EntryPremises st) :
    QueueLabelsFrame st
      (SeLe4n.Kernel.notificationSignalDeclassifiedCrossCoreDispatch ctx declPolicy nid badge c st).1 :=
  have hS := notificationSignalDeclassifiedOnCore (ctx := ctx) (declPolicy := declPolicy)
    (nid := nid) (badge := badge) (c := c) E.objInv E.rings E.refined
  have hR1 := ((notificationSignalDeclassifiedOnCore_runQueueStage ctx declPolicy nid badge c st
    E.ntfnHeads E.blocked E.rings).1.links E.objInv E.refined).2
  notificationSignalDeclassifiedCrossCoreDispatch_induct (QueueLabelsFrame st) ctx declPolicy nid
    badge c st hS (fun t _ _ _ => hS.trans (maybeDonateSchedContext _ nid t hS.invExt hR1))

theorem notificationSignalBoundCrossCoreDispatchChecked {ctx : LabelingContext}
    {nid : SeLe4n.ObjId} {signaler : SeLe4n.ThreadId} {badge : SeLe4n.Badge}
    {c : CoreId} {st : SystemState} (E : EntryPremises st) :
    QueueLabelsFrame st
      (SeLe4n.Kernel.notificationSignalBoundCrossCoreDispatchChecked ctx nid signaler badge c st).1 :=
  notificationSignalBoundCrossCoreDispatchChecked_induct (QueueLabelsFrame st) ctx nid signaler
    badge c st (refl E.objInv) (sendSignalOnCore E)

/-- **A reply-receive whose receive completes its bound notification**: the
reply leg (its timeout tail may block the answered thread on its timeout
handler's endpoint, at that endpoint's label), then the completion. -/
theorem _root_.SeLe4n.Kernel.QueueLabelsStage.replyRecvCompletesSignalArm {ctx : LabelingContext}
    {tid prevCaller : SeLe4n.ThreadId} {label : Nat} {msg : IpcMessage} {grant : Bool}
    {c : CoreId} {st st' : SystemState} (hInv : st.objects.invExt) (hRQ : st.runQueueRefined)
    (hD : st.currentDequeuedUnique) (hRings : waitRingsConsistent st)
    (h : SeLe4n.Kernel.replyRecvCompletesSignalArm ctx tid prevCaller label msg grant c st
      = .ok ((), st')) : QueueLabelsStage ctx st st' := by
  obtain ⟨st1, hR, hOr⟩ := replyRecvCompletesSignalArm_cases h
  have F := QueueLabelsStage.replyTransferOnCoreChecked (ctx := ctx) hInv hRQ hD hRings hR
  rcases hOr with rfl | ⟨_, _, -, -, hW, -, rfl⟩
  · exact F.1
  · have hR1 := ((replyTransferOnCoreChecked_runQueueEntryStage hInv hRQ hD hRings hR).1.links
      hInv hRQ).2
    exact F.1.trans (consumedSignalTail _ F.2.1 hR1 hW).stage

end QueueLabelsFrame

namespace QueueLabelsStage

variable {ctx : LabelingContext}

/-- **A receive run on its busy-reply-cancelled state**, admitted by the gate
the dispatch checked: the holder's cancel, then the notification's completion,
the non-blocking miss, or the return, the rendezvous (the gate gives the
receiver the endpoint's label) and the handoff. -/
theorem receiveResolvedArm (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (ec : CoreId) (gate : SyscallGate) (epId : SeLe4n.ObjId) (st st' : SystemState)
    (P : SyscallArmPremises st ec tid)
    (hGate : endpointFlowGate ctx epId (ctx.endpointLabelOf epId) (ctx.threadLabelOf tid) = true)
    (h : SeLe4n.Kernel.receiveResolvedArm ctx decoded gate tid epId ec
      (cancelRecvBusyReply ctx tid gate decoded st) = .ok ((), st')) :
    QueueLabelsStage ctx st st' := by
  unfold SeLe4n.Kernel.receiveResolvedArm at h
  have hS := QueueLabelsFrame.cancelRecvBusyReply ctx tid gate decoded st P.objInv P.rings
  have hIC := hS.invExt
  -- the cancel's run-queue stage and the running receiver, as the twin reads them
  have hSC : SystemState.RunQueueEntryStage st (cancelRecvBusyReply ctx tid gate decoded st) ∧
      (cancelRecvBusyReply ctx tid gate decoded st).scheduler.currentOnCore ec = some tid := by
    rcases cancelRecvBusyReply_cases ctx tid gate decoded st with e | ⟨hd, -, e⟩ <;> rw [e]
    · exact ⟨(SystemState.RunQueueStage.refl _).entry, P.current⟩
    · exact ⟨cancelReplyHolder_runQueueEntryStage st hd P.rings,
        by rw [cancelReplyHolder_currentOnCore]; exact P.current⟩
  obtain ⟨hSq, hCurC⟩ := hSC
  have hRC := (hSq.1.links P.objInv P.refined).2
  have hDC := hSq.2 P.objInv P.refined hRC P.dequeued
  have hRingsC := cancelRecvBusyReply_preserves_waitRingsConsistent ctx tid gate decoded st
    P.objInv P.rings
  generalize cancelRecvBusyReply ctx tid gate decoded st = stC at h hS hIC hCurC hRC hDC hRingsC
  by_cases hSig : receiveCompletesSignal ctx stC tid = true
  · cases hRes : resolveRecvReplyId gate decoded stC with
    | error _ => rw [hRes] at h; cases h
    | ok r =>
    rw [hRes] at h
    simp only [hSig, ↓reduceIte] at h
    obtain ⟨st1, badge, hW, _, hPost⟩ := completeSignalArm_consumes hSig h
    subst hPost
    exact (hS.trans (QueueLabelsFrame.consumedSignalTail _ hIC hRC hW)).stage
  simp only [Bool.not_eq_true] at hSig
  by_cases hNb : receiveFindsNothing (Syscall.wordReceiveBlocks (callerSyscallWord stC tid)) stC
      epId = true
  · cases hRes : resolveRecvReplyId gate decoded stC with
    | error _ => rw [hRes] at h; cases h
    | ok r =>
    rw [hRes] at h
    simp only [hSig, Bool.false_eq_true, hNb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq,
      true_and] at h
    subst h
    exact (hS.trans (.of_frame (RecordsFrame.writeReturnFrameToTcb _ _ _ hIC))).stage
  simp only [Bool.not_eq_true] at hNb
  simp only [hSig, hNb, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  rename_i r hRes
  split at h
  · rename_i st1 dequeued summ sgi hRecv
    split at h
    · cases h
    rename_i stDon hHand
    cases h
    have F1 := hS.trans (QueueLabelsFrame.receiveReturnSchedContext
      (Syscall.wordReceiveBlocks (callerSyscallWord stC tid)) stC tid hIC)
    have R := receiveReturnSchedContext_runQueueStage
      (Syscall.wordReceiveBlocks (callerSyscallWord stC tid)) stC tid
    have hRR := (R.1.links hIC hRC).2
    have hDR := R.entry.2 hIC hRC hRR hDC
    have hCurR : (receiveReturnSchedContext (Syscall.wordReceiveBlocks (callerSyscallWord stC tid))
        stC tid).scheduler.currentOnCore ec = some tid := by
      rw [receiveReturnSchedContext_currentOnCore]; exact hCurC
    have hRingsR := receiveReturnSchedContext_preserves_waitRingsConsistent
      (Syscall.wordReceiveBlocks (callerSyscallWord stC tid)) stC tid hIC hRingsC
    have G := QueueLabelsGrowFrame.endpointReceiveWithCapsOnCore (endpointId := epId)
      (receiver := tid) (replyId := r) (c := ec) F1.invExt hRingsR hRR
      (fun _ hx => hDR.unqueued hCurR hx)
    rw [hRecv] at G
    refine QueueLabelsGrowFrame.stage (F1.thenGrow (G.thenFrame ?_))
      (endpointFlowGate_implies_eq ctx epId _ _ hGate).symm
    exact (QueueLabelsFrame.of_frame (RecordsFrame.applyReceiveRendezvousDonation G.invExt
      hHand)).andThen fun hI => .of_frame (RecordsFrame.stageDeliveredMessage _ _ _ hI)
  · cases h

/-- The tail every waking arm ends with: clear the woken receiver's stash, then
stage the delivered frames. -/
theorem clearStashStage {st s st' : SystemState} {woken? : Option SeLe4n.ThreadId}
    {stage : SystemState → SystemState} (hS : QueueLabelsStage ctx st s) (hIs : s.objects.invExt)
    (hStage : ∀ x, x.objects.invExt → QueueLabelsFrame x (stage x))
    (h : (match clearWokenReceiverStash woken? s with
      | .error e => .error e
      | .ok ((), s') => .ok ((), stage s')) =
        (.ok ((), st') : Except KernelError (Unit × SystemState))) :
    QueueLabelsStage ctx st st' := by
  split at h
  · cases h
  · rename_i s3 hClr
    cases h
    exact hS.trans (((QueueLabelsFrame.of_frame
      (RecordsFrame.clearWokenReceiverStash woken? hIs hClr)).andThen fun hI => hStage _ hI).stage)

end QueueLabelsStage

open Architecture.RegisterDecode in
/-- **Every arm `dispatchWithCapChecked` routes keeps the endpoint waiters'
labels**: the capability table's frames, and the IPC arms, each new waiter
admitted by a two-way gate. -/
theorem dispatchWithCapChecked_queueLabelsStage (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId) (executingCore : CoreId)
    (gate : SyscallGate) (cap : Capability) (st st' : SystemState)
    (P : SyscallArmPremises st executingCore tid) (hDel : reachableDeleteBundle st)
    (hCR : CallerReady st tid)
    (h : dispatchWithCapChecked ctx decoded tid executingCore gate cap st = .ok ((), st')) :
    QueueLabelsStage ctx st st' := by
  have hInv := P.objInv
  unfold dispatchWithCapChecked at h
  cases hC : dispatchCapabilityOnly decoded cap tid executingCore with
  | some k =>
    rw [hC] at h
    by_cases hB : decoded.operation = .tcbBindNotification ∧ ∃ o, cap.target = .object o
    · obtain ⟨hSy, o, hT⟩ := hB
      unfold dispatchCapabilityOnlyChecked at h
      simp only [hSy, hT] at h
      exact (QueueLabelsGatedFrame.tcbBindNotificationArmChecked hInv h).stage
    by_cases hAs : decoded.operation = .asidPoolAssign ∧ ∃ pool, cap.target = .asidPool pool
    · obtain ⟨hSy, pool, hT⟩ := hAs
      unfold dispatchCapabilityOnlyChecked at h
      simp only [hSy, hT] at h
      refine (QueueLabelsGatedFrame.asidPoolAssignChecked hInv ?_ h).stage
      unfold dispatchCapabilityOnly at hC
      simp only [hSy, hT, Option.some.injEq] at hC
      rw [← hC]
    by_cases hP : decoded.operation = .tcbSetPriority ∨ decoded.operation = .tcbSetMCPriority
    · exact dispatchCapabilityOnly_priority_queueLabelsStage ctx decoded cap tid executingCore k st
        st' hC hP hInv P.rings P.refined P.dequeued (dispatchCapabilityOnlyChecked_ok hC h)
    · exact (dispatchCapabilityOnly_queueLabelsFrame decoded cap tid executingCore k st st' hC
        (fun o hSy hT => hB ⟨hSy, o, hT⟩) (fun slot hSy hT => hAs ⟨hSy, slot, hT⟩)
        (fun h => hP (.inl h)) (fun h => hP (.inr h)) hDel P.dequeued P.holders P.ready
        (dispatchCapabilityOnlyChecked_ok hC h)).stage
  | none =>
  rw [hC] at h
  dsimp only at h
  cases hId : decoded.operation <;> rw [hId] at h <;> dsimp only at h
  all_goals first | (cases h; done) | skip
  case none.auditRead =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    rename_i hA
    cases h
    exact ((QueueLabelsFrame.of_frame (RecordsFrame.auditReadFromCore hInv hA)).andThen
      fun hI => .of_frame (RecordsFrame.writeCallReturnWord _ _ _ hI)).stage
  case none.auditDrain =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    rename_i hA
    cases h
    exact ((QueueLabelsFrame.of_frame (RecordsFrame.auditDrainVisiblePrefix hInv hA)).andThen
      fun hI => .of_frame (RecordsFrame.writeCallReturnWord _ _ _ hI)).stage
  all_goals
    cases hT : cap.target <;> rw [hT] at h <;> dsimp only at h
  all_goals first | (cases h; done) | skip
  case none.send.object epId =>
    split at h
    · cases h; exact QueueLabelsStage.refl _
    split at h
    · cases h
    rename_i hSend
    have hS := QueueLabelsStage.endpointSendCrossCoreDispatchChecked (ctx := ctx)
      (endpointId := epId) (sender := tid)
      (payload := .frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply))
      (c := executingCore) hInv P.rings P.refined P.unqueued
    have hI := endpointSendCrossCoreDispatchChecked_waitersInvExt (ctx := ctx) (endpointId := epId)
      (sender := tid) (payload := .frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply))
      (c := executingCore) hInv P.rings P.refined P.unqueued
    rw [hSend] at hS hI
    exact QueueLabelsStage.clearStashStage hS hI
      (fun x hx => .of_frame (RecordsFrame.stageWokenDelivery x _ _ hx)) h
  case none.receive.object epId =>
    split at h
    · cases h
    rename_i hG
    exact QueueLabelsStage.receiveResolvedArm decoded tid executingCore gate epId st st' P
      (by simpa using hG) h
  case none.call.object epId =>
    split at h
    · rename_i hCall
      cases h
      have hS := QueueLabelsStage.endpointCallCrossCoreDispatchChecked (ctx := ctx)
        (endpointId := epId) (caller := tid)
        (payload := .frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply))
        (c := executingCore) hInv P.rings P.refined P.unqueued
      have hI := endpointCallCrossCoreDispatchChecked_waitersInvExt (ctx := ctx) (endpointId := epId)
        (caller := tid) (payload := .frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply))
        (c := executingCore) hInv P.rings P.refined P.unqueued
      rw [hCall] at hS hI
      exact hS.trans (QueueLabelsFrame.of_frame (RecordsFrame.stageWokenDelivery _ _ _ hI)).stage
    · cases h
  case none.reply.replyCap rid =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    exact (QueueLabelsStage.replyTransferOnCoreChecked hInv P.refined P.dequeued P.rings h).1
  case none.replyRecv.object epId =>
    split at h
    · cases h
    rename_i hG
    have hGate : endpointFlowGate ctx epId (ctx.endpointLabelOf epId) (ctx.threadLabelOf tid) =
        true := by simpa using hG
    split at h
    · exact QueueLabelsStage.receiveResolvedArm decoded tid executingCore gate epId st st' P
        hGate h
    split at h
    · cases h
    · exact QueueLabelsStage.receiveResolvedArm decoded tid executingCore gate epId st st' P
        hGate h
    repeat' split at h
    -- WS-SX SX33: a refused reply runs the receive alone, as the skip does
    all_goals first | (cases h; done) | (exact QueueLabelsStage.receiveResolvedArm decoded tid executingCore gate epId st st' P hGate h) | skip
    · exact QueueLabelsStage.replyRecvCompletesSignalArm hInv P.refined P.dequeued P.rings h
    rename_i hX
    cases h
    replace hX := (replyRecvTransferOnCore_ok hX).2
    exact (QueueLabelsGrowFrame.stage ((QueueLabelsGrowFrame.endpointReplyRecvAnsweringOnCore
      hInv P.refined P.dequeued P.queueHeads P.rings P.current P.notIdle hX).andThen fun hI => .of_frame (RecordsFrame.stageDeliveredMessage _ _ _ hI))
      (endpointFlowGate_implies_eq ctx epId _ _ hGate).symm)
  case none.cspaceMint.object cnodeId =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    all_goals
      unfold cspaceMintChecked at h
      dsimp only at h
      split at h
      · exact (QueueLabelsFrame.of_frame (RecordsFrame.cspaceMintWithCdt hInv h)).stage
      · cases h
  case none.cspaceCopy.object cnodeId =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    unfold cspaceCopyChecked at h
    dsimp only at h
    split at h
    · exact (QueueLabelsFrame.of_frame (RecordsFrame.cspaceCopy hInv h)).stage
    · cases h
  case none.cspaceMove.object cnodeId =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    unfold cspaceMoveChecked at h
    dsimp only at h
    split at h
    · exact (QueueLabelsFrame.of_frame (RecordsFrame.cspaceMove hInv h)).stage
    · cases h
  case none.notificationSignal.object notifId =>
    try dsimp only at h
    split at h
    · rename_i hSig
      cases h
      exact (QueueLabelsFrame.of_fst_eq
        (QueueLabelsFrame.notificationSignalBoundCrossCoreDispatchChecked P.toEntryPremises) hSig).stage
    · cases h
  case none.notificationWait.object notifId =>
    split at h
    · cases h; exact (QueueLabelsFrame.of_frame (RecordsFrame.writeReturnFrameToTcb _ _ _ hInv)).stage
    exact (QueueLabelsGatedFrame.completeSignalArm hInv P.rings P.refined hCR.ringWait_none
      P.unqueued h).stage
  case none.declassify.auditTrail code =>
    split at h
    · cases h
    exact (QueueLabelsFrame.of_frame (RecordsFrame.declassifyObjectFromCore hInv h)).stage
  case none.declassifySignal.auditTrail code =>
    split at h
    · cases h
    try dsimp only at h
    split at h
    · rename_i hSig
      cases h
      exact (QueueLabelsFrame.of_fst_eq
        (QueueLabelsFrame.notificationSignalDeclassifiedCrossCoreDispatch P.toEntryPremises) hSig).stage
    · cases h

/-- **The checked syscall dispatch keeps the endpoint waiters' labels**: the
yield, the capability resolution (a read), the routed arm, and the taint pass,
which writes the taint words alone. -/
theorem dispatchSyscallChecked_queueLabelsStage (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId) (executingCore : CoreId)
    (st st' : SystemState) (P : SyscallArmPremises st executingCore tid)
    (hDel : reachableDeleteBundle st) (hCR : CallerReady st tid)
    (h : dispatchSyscallChecked ctx decoded tid executingCore st = .ok ((), st')) :
    QueueLabelsStage ctx st st' := by
  unfold dispatchSyscallChecked at h
  split at h
  · cases h
  by_cases hY : decoded.operation = .yield
  · simp only [hY, ↓reduceIte, dispatchYield] at h
    split at h
    · cases h
    · rename_i hYieldOk
      cases h
      exact (QueueLabelsFrame.of_frame (RecordsFrame.yieldOnCore P.objInv P.refined P.dequeued
        (P.placeable executingCore) hYieldOk)).stage
  simp only [hY, ↓reduceIte] at h
  split at h <;> try (cases h; done)
  split at h
  · cases h
  rename_i stPost hD
  cases h
  obtain ⟨-, cap, -, -, -, hD⟩ := dispatchSyscallArmChecked_ok hD
  refine (dispatchWithCapChecked_queueLabelsStage ctx decoded tid executingCore _ cap _ stPost
    P hDel hCR hD).trans (QueueLabelsStage.of_parts (EndpointWaitersShrink.of_views ?_).waiters
      (NtfnLabelsKept.of_views ?_ ctx) (fun _ => EndpointQueueLabelsKept.of_views ?_ ctx)
      ((SystemState.asidBindingsSub.of_pools_eq (checkedArmTaint_asidPools _)
        (SystemState.asidPoolView_congr (checkedArmTaint_asidPools _)
          (SystemState.objectsAgreeOffTaint.asidPoolAt? (checkedArmTaint_objectsAgreeOffTaint _)))).labelled
        ctx)) <;>
    exact RecordsFrame.views_of_erasure RecordsFrame.erasure_taint
      (checkedArmTaint_objectsAgreeOffTaint _)

end SeLe4n.Kernel
