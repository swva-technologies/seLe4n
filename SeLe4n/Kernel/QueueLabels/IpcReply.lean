-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.QueueLabels.Fault

/-! # The reply arms: frames

WS-SX SX11.2.  A reply makes its target `.ready` and edits reply objects and
the run queue, so it moves no thread onto an endpoint; the fault reply's
outcome writes the thread's registers and fault record, not its IPC state.
The proofs follow the records' own (`KernelRecords/IpcReply.lean`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

namespace QueueLabelsFrame

/-- **The per-core reply leg** makes its target `.ready`. -/
theorem endpointReplyOnCore {replier target : SeLe4n.ThreadId} {msg : IpcMessage} {c : CoreId}
    {st : SystemState} (hInv : st.objects.invExt) (hRQ : st.runQueueRefined) :
    QueueLabelsFrame st
      (_root_.SeLe4n.Kernel.endpointReplyOnCore replier target msg c st).1 := by
  have hRefl : QueueLabelsFrame st st := refl hInv
  unfold _root_.SeLe4n.Kernel.endpointReplyOnCore
  split
  · exact hRefl
  split
  · exact hRefl
  · rename_i tcb hL
    have hO := lookupTcb_some_objects _ _ _ hL
    split
    · split
      · exact hRefl
      · rename_i st1 hS
        have R1 := ((storeTcbIpcStateAndMessage_fromTcb_runQueueStage hL hS rfl).1.links hInv hRQ).2
        unfold storeTcbIpcStateAndMessage_fromTcb at hS
        revert hS
        cases hSt : SeLe4n.Model.storeObject target.toObjId
            (.tcb (TCB.setIpcState { tcb with pendingMessage := some msg } .ready)) st with
        | error _ => intro h; cases h
        | ok p =>
          obtain ⟨⟨⟩, s⟩ := p
          intro h
          have he := Except.ok.inj h
          subst he
          have A1 := storeObject_tcb hInv hO hSt (TcbWaitsKept.of_noWait (by simp))
          have F2 := RecordsFrame.wakeThread s target c A1.invExt R1 (fun y hy => by
            rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr
              (storeObject_objects_eq st s _ _ hInv hSt)] at hy
            cases hy; simp)
          have A2 := A1.trans (of_frame F2)
          split
          · exact hRefl
          · split
            · rename_i st2 hR
              have F3 := RecordsFrame.removeCallerReplyFrame F2.invExt hR
              exact (A2.trans (of_frame F3))
            · exact hRefl
    · exact hRefl

theorem endpointReplyCrossCoreDispatch {replier target : SeLe4n.ThreadId} {msg : IpcMessage}
    {c : CoreId} {st : SystemState} (hInv : st.objects.invExt) (hRQ : st.runQueueRefined)
    (hBlk : blockedCurrentNowhere st) (keep : Bool := false) :
    QueueLabelsFrame st
      (_root_.SeLe4n.Kernel.endpointReplyCrossCoreDispatch replier target msg c st keep).1 := by
  have hRefl : QueueLabelsFrame st st := refl hInv
  unfold _root_.SeLe4n.Kernel.endpointReplyCrossCoreDispatch
  have A := endpointReplyOnCore (replier := replier) (target := target) (msg := msg) (c := c)
    hInv hRQ
  have hE := endpointReplyOnCore_runQueueStage replier target msg c st hBlk
  generalize _root_.SeLe4n.Kernel.endpointReplyOnCore replier target msg c st = r at A hE
  obtain ⟨st1, res⟩ := r
  dsimp only at A hE ⊢
  have R1 := (hE.1.links hInv hRQ).2
  cases res with
  | error _ => exact hRefl
  | ok sgi =>
    dsimp only
    repeat' split
    all_goals first
      | exact hRefl
      | exact A
      | exact A
      | (rename_i hD
         have F := RecordsFrame.applyReplyDonationOnCore A.invExt R1 hD
         exact A.trans (of_frame (F)))
      | (rename_i hD
         exact A.trans (of_frame (RecordsFrame.applyReplyDonationOnCore A.invExt R1 hD)))

theorem endpointReplyCrossCoreDispatchChecked {ctx : LabelingContext}
    {replier target : SeLe4n.ThreadId} {msg : IpcMessage} {c : CoreId} {st : SystemState}
    (hInv : st.objects.invExt) (hRQ : st.runQueueRefined) (hBlk : blockedCurrentNowhere st)
    (keep : Bool := false) :
    QueueLabelsFrame st
      (_root_.SeLe4n.Kernel.endpointReplyCrossCoreDispatchChecked ctx replier target msg c st
        keep).1 := by
  unfold _root_.SeLe4n.Kernel.endpointReplyCrossCoreDispatchChecked
  split
  · exact endpointReplyCrossCoreDispatch hInv hRQ hBlk keep
  · exact refl hInv

/-- The decoded fault outcome applied: a restart or an abandon, neither writing
the thread's IPC state. -/
theorem faultReplyApplyOnCore (st : SystemState) (t : SeLe4n.ThreadId)
    (outcome : Architecture.FaultReplyOutcome) (hInv : st.objects.invExt)
    (hRQ : st.runQueueRefined) :
    QueueLabelsFrame st (_root_.SeLe4n.Kernel.faultReplyApplyOnCore st t outcome) := by
  unfold _root_.SeLe4n.Kernel.faultReplyApplyOnCore
  split
  · unfold applyFaultRestart
    exact updateTcb st t hInv fun _ => TcbWaitsKept.of_ipc rfl
  · unfold faultAbandonOnCore
    exact (of_frame (RecordsFrame.removeRunnableOnCore st t (faultAbandonCore st t) hRQ hInv)).andThen
      fun h => updateTcb _ t (f := fun tcb => { tcb.setPendingFault none with threadState := .Inactive })
        h fun _ => TcbWaitsKept.of_ipc rfl

/-- **The fault reply**: the reply chain, then the outcome. -/
theorem faultReplyOnCore {replier faulted : SeLe4n.ThreadId} {mi : MessageInfo}
    {regs : Array SeLe4n.RegValue} {c : CoreId} {st : SystemState} (hInv : st.objects.invExt)
    (hRQ : st.runQueueRefined) (hD : st.currentDequeuedUnique) (keep : Bool := false) :
    QueueLabelsFrame st
      (_root_.SeLe4n.Kernel.faultReplyOnCore replier faulted mi regs c st keep).1 := by
  unfold _root_.SeLe4n.Kernel.faultReplyOnCore
  split
  · exact refl hInv
  · split
    · exact refl hInv
    · dsimp only
      have hBlk := blockedCurrentNowhere_of_currentDequeuedUnique hD
      have A := endpointReplyCrossCoreDispatch (replier := replier) (target := faulted)
        (msg := IpcMessage.empty) (c := c) hInv hRQ hBlk keep
      have hE := endpointReplyCrossCoreDispatch_runQueueStage replier faulted IpcMessage.empty c st
        hBlk keep
      generalize _root_.SeLe4n.Kernel.endpointReplyCrossCoreDispatch replier faulted
        IpcMessage.empty c st keep = r at A hE
      obtain ⟨st1, res⟩ := r
      dsimp only at A hE ⊢
      cases res with
      | error _ => exact refl hInv
      | ok sgi =>
        dsimp only
        exact A.trans (faultReplyApplyOnCore st1 faulted _ A.invExt (hE.1.links hInv hRQ).2)

/-- **The checked reply delivery**: the fault reply, or the checked reply leg,
its capability transfer and its message stage. -/
theorem replyDeliverOnCoreChecked {ctx : LabelingContext} {replier callerTid : SeLe4n.ThreadId}
    {mi : MessageInfo} {regs : Array SeLe4n.RegValue} {msg : IpcMessage} {grant : Bool}
    {c : CoreId} {st st' : SystemState} {keep : Bool} (hInv : st.objects.invExt)
    (hRQ : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (h : _root_.SeLe4n.Kernel.replyDeliverOnCoreChecked ctx replier callerTid mi regs msg grant c
      st keep = .ok ((), st')) : QueueLabelsFrame st st' := by
  unfold _root_.SeLe4n.Kernel.replyDeliverOnCoreChecked at h
  split at h
  · have S := faultReplyOnCore (replier := replier) (faulted := callerTid) (mi := mi)
      (regs := regs) (c := c) hInv hRQ hD keep
    generalize _root_.SeLe4n.Kernel.faultReplyOnCore replier callerTid mi regs c st keep = r at S h
    obtain ⟨st1, res⟩ := r
    cases res with
    | error _ => cases h
    | ok _ => cases h; exact S
  · have S := endpointReplyCrossCoreDispatchChecked (ctx := ctx) (replier := replier)
      (target := callerTid) (msg := msg) (c := c) hInv hRQ
      (blockedCurrentNowhere_of_currentDequeuedUnique hD) keep
    generalize _root_.SeLe4n.Kernel.endpointReplyCrossCoreDispatchChecked ctx replier callerTid
      msg c st keep = r at S h
    obtain ⟨st1, res⟩ := r
    cases res with
    | error _ => cases h
    | ok _ =>
      simp only [] at h
      cases hX : _root_.SeLe4n.Kernel.replyTransferCaps st replier callerTid grant st1 with
      | error _ => rw [hX] at h; cases h
      | ok p =>
        obtain ⟨summary, stX⟩ := p
        rw [hX] at h
        cases h
        have SX := S.trans (of_frame (RecordsFrame.receiveTransferCaps S.invExt hX))
        exact SX.trans (of_frame (RecordsFrame.stageDeliveredMessage _ _ _ SX.invExt))

end QueueLabelsFrame


namespace QueueLabelsStage

open SeLe4n.Model.SystemState

variable {ctx : LabelingContext}

/-- WS-SX SX69.2: **the reply's timeout tail keeps the endpoint waiters'
labels**: the consumed count's restart writes a context, the answered thread's
removal writes run links, and the re-fault's gate, two-way between the thread
and its timeout handler's endpoint (`timeoutHandlerAdmitted`, which
`replyTimeoutOutcome` reads before the restart and the removal, which leave the
resolution alone), gives the thread the endpoint's label before the Call can
block it; the woken handler's frame and the fault record write no wait. -/
theorem replyTimeoutTail {c : CoreId} {st : SystemState} {t : SeLe4n.ThreadId} {a : Bool}
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hRings : waitRingsConsistent st) :
    QueueLabelsStage ctx st (_root_.SeLe4n.Kernel.replyTimeoutTail ctx c st t a) ∧
      (_root_.SeLe4n.Kernel.replyTimeoutTail ctx c st t a).objects.invExt ∧
      (endpointWaitersLabelsEqual ctx st →
        endpointWaitersLabelsEqual ctx (_root_.SeLe4n.Kernel.replyTimeoutTail ctx c st t a)) := by
  rcases _root_.SeLe4n.Kernel.replyTimeoutTail_shape ctx c st t a with
    h | ⟨scId, sc, f, fctx, hO, -, h⟩ <;> rw [h]
  · exact ⟨refl _, hInv, id⟩
  obtain ⟨-, hAdm, -⟩ := replyTimeoutOutcome_refaults hO
  generalize hX1 : st.updateSchedContext scId SchedContext.updateConsumed = X1
  have s1 : RunQueueStage st X1 := hX1 ▸ SystemState.updateConsumed_runQueueStage st scId
  have hA1 : objectsAgreeOffSchedContexts X1 st :=
    hX1 ▸ objectsAgreeOffSchedContexts.updateSchedContext' st scId _ hInv
  have F1 : RecordsFrame st X1 := hX1 ▸ RecordsFrame.updateSchedContext st scId _ hInv
  obtain ⟨i1, r1⟩ := s1.1 hInv hR
  have d1 := s1.2.1 none hInv hR r1 hD
  have F2 := RecordsFrame.descheduleAtPlacement X1 t r1 i1
  have s2 : RunQueueStage X1 (descheduleAtPlacement X1 t) := descheduleAt_runQueueStage X1 t _
  have hRL := descheduleAtPlacement_objectsAgreeOffRunLinks X1 t
  have hP := descheduleAtPlacement_unplaced X1 t (currentDequeuedUnique.placedOnce d1 t)
  have hRings2 : waitRingsConsistent (descheduleAtPlacement X1 t) :=
    waitRingsConsistent_of_objectsAgreeOffRunLinks hRL
      (descheduleAtPlacement_objectsRunStep X1 t r1)
      (waitRingsConsistent_of_agreeOffSchedContexts hRings hA1)
  generalize descheduleAtPlacement X1 t = X2 at s2 F2 hRL hP hRings2
  have hNQ2 : ∀ c, X2.queuedOn c t = false := fun c => ((placedCoreOf?_none_iff X2 t).mp hP c).1
  obtain ⟨i2, r2⟩ := s2.1 i1 r1
  have hGate : ∀ tgt, resolveTimeoutHandler X2 t = .ok tgt →
      endpointFlowGate ctx tgt.endpoint (ctx.threadLabelOf t)
        (ctx.endpointLabelOf tgt.endpoint) = true := by
    intro tgt hT
    unfold timeoutHandlerAdmitted at hAdm
    rw [← hA1.resolveTimeoutHandler, ← resolveTimeoutHandler_of_agreeOffRunLinks hRL, hT] at hAdm
    exact hAdm
  have F12 := (QueueLabelsFrame.of_frame F1).trans (QueueLabelsFrame.of_frame F2)
  rcases timeoutFaultDeliverOnCore_shape X2 t f fctx c with
    hx | ⟨tgt, hRT, ⟨st', er, hc, hx⟩ | ⟨st', sm, sg, hc, hx⟩⟩ <;> rw [hx]
  · exact ⟨F12.stage, F12.invExt, F12.waiters⟩
  · have G := QueueLabelsGrowFrame.endpointCallWithCapsOnCore (endpointId := tgt.endpoint)
      (caller := t) (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply) (c := c) i2
      hRings2 r2 (fun x hx => unqueued_of_queuedNowhere hNQ2 hx)
    rw [hc] at G
    have hL := endpointFlowGate_implies_eq ctx tgt.endpoint _ _ (hGate tgt hRT)
    exact ⟨F12.stage.trans (G.stage hL), G.invExt, fun h => G.waiters hL (F12.waiters h)⟩
  · have G := QueueLabelsGrowFrame.endpointCallWithCapsOnCore (endpointId := tgt.endpoint)
      (caller := t) (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply) (c := c) i2
      hRings2 r2 (fun x hx => unqueued_of_queuedNowhere hNQ2 hx)
    rw [hc] at G
    have G2 := (G.thenFrame (.of_frame (RecordsFrame.stageWokenDelivery st'
      ((X2.getEndpoint? tgt.endpoint).bind (·.recvHead)) sm.capInfo G.invExt))).andThen
      fun h => .updateTcb _ t (f := fun tcb =>
        { tcb.setPendingFault (some { fault := f, context := fctx }) with ipcFaultSend := true }) h
        fun _ => TcbWaitsKept.of_ipc rfl
    have hL := endpointFlowGate_implies_eq ctx tgt.endpoint _ _ (hGate tgt hRT)
    exact ⟨F12.stage.trans (G2.stage hL), G2.invExt, fun h => G2.waiters hL (F12.waiters h)⟩

/-- **The checked reply transfer**: its delivery (the fault reply, or the
checked reply leg, its capability transfer and its message stage), then the
timeout tail. -/
theorem replyTransferOnCoreChecked {replier callerTid : SeLe4n.ThreadId}
    {mi : MessageInfo} {regs : Array SeLe4n.RegValue} {msg : IpcMessage} {grant : Bool}
    {c : CoreId} {st st' : SystemState} {keep : Bool} (hInv : st.objects.invExt)
    (hRQ : st.runQueueRefined) (hD : st.currentDequeuedUnique) (hRings : waitRingsConsistent st)
    (h : _root_.SeLe4n.Kernel.replyTransferOnCoreChecked ctx replier callerTid mi regs msg grant c
      st keep = .ok ((), st')) : QueueLabelsStage ctx st st' ∧ st'.objects.invExt ∧
      (endpointWaitersLabelsEqual ctx st → endpointWaitersLabelsEqual ctx st') := by
  obtain ⟨s1, h1, rfl⟩ := _root_.SeLe4n.Kernel.replyTransferOnCoreChecked_ok_iff.mp h
  have F := QueueLabelsFrame.replyDeliverOnCoreChecked hInv hRQ hD h1
  have S := replyDeliverOnCoreChecked_runQueueEntryStage hInv hD h1
  have r1 := (S.1.links hInv hRQ).2
  have T := replyTimeoutTail (ctx := ctx) (c := c) (t := callerTid)
    (a := answersTimeoutFault st callerTid) F.invExt r1 (S.2 hInv hRQ r1 hD)
    (replyDeliverOnCoreChecked_preserves_waitRingsConsistent hInv hRQ hD hRings h1)
  exact ⟨F.stage.trans T.1, T.2.1, fun h => T.2.2 (F.waiters h)⟩

end QueueLabelsStage

end SeLe4n.Kernel
