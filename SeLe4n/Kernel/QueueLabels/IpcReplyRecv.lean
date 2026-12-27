-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.QueueLabels.IpcReply
import SeLe4n.Kernel.KernelRecords.Dispatch
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Dispatch

/-! # The reply-receive: a creator

WS-SX SX11.2.  The reply-receive answers its caller (a frame: the caller is
made `.ready`, or its fault outcome applied), then receives on its endpoint,
which blocks at most the server on that endpoint.  The `.replyRecv` arm checks
`endpointFlowGate` on the server and the endpoint, two-way, before it runs, so
the new waiter has the endpoint's label.  The proof follows the records' own
(`KernelRecords/Dispatch.lean`, `RecordsStep.endpointReplyRecvAnsweringOnCore`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- **The queue labels hold at the reply step's state** (WS-SX SX32, the state a
refused receive reports, WS-SX SX33): the reply leg, the pop, the transfer and
the caller's answer write no endpoint queue and no waiter's IPC state. -/
theorem QueueLabelsFrame.replyRecvReplyStep {answer : Option Architecture.FaultReplyOutcome}
    {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId}
    {msg : IpcMessage} {grant : Bool} {c : CoreId} {st st1 : SystemState}
    {sgi : Option (CoreId × Concurrency.SgiKind)}
    {r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)} {st1q : SystemState}
    (hInv : st.objects.invExt) (hRf : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hR : _root_.SeLe4n.Kernel.endpointReplyOnCore tid prevCaller msg c st = (st1, .ok sgi))
    (hPop : _root_.SeLe4n.Kernel.replyRecvPopDonation rid prevCaller st1 = .ok (r, st1q)) :
    QueueLabelsFrame st (replyRecvReplyStepState answer st tid grant rid prevCaller st1) := by
  have A := QueueLabelsFrame.endpointReplyOnCore (replier := tid) (target := prevCaller)
    (msg := msg) (c := c) hInv hRf
  have hE := endpointReplyOnCore_runQueueStage tid prevCaller msg c st
    (blockedCurrentNowhere_of_currentDequeuedUnique hD)
  rw [hR] at A hE
  obtain ⟨⟨xs, st1p⟩, hX⟩ := replyRecvReplyTransfer_ok answer st tid prevCaller grant st1q
  rw [replyRecvReplyStepState_eq_of_ok hPop hX]
  rw [replyRecvReplyTransfer_eq_receiveTransferCaps] at hX
  have hPopS := (replyRecvPopDonation_runQueueStage hPop).trans (receiveTransferCaps_runQueueStage hX)
  obtain ⟨hI1, hR1⟩ := hE.1.links hInv hRf
  have hRp := (hPopS.1.links hI1 hR1).2
  have F0 := RecordsFrame.replyRecvPopDonation A.invExt hPop
  have F1 := F0.trans (RecordsFrame.receiveTransferCaps F0.invExt hX)
  have FA : QueueLabelsFrame st1p (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) := by
    cases answer with
    | none => exact .of_frame (RecordsFrame.stageDeliveredMessage _ prevCaller xs.capInfo F1.invExt)
    | some o => exact QueueLabelsFrame.faultReplyApplyOnCore _ prevCaller o F1.invExt hRp
  exact (A.trans (.of_frame F1)).trans FA

namespace QueueLabelsGrowFrame

/-- **The reply-receive blocks at most its server, on its endpoint.**  The
run writes of the reply, the caller's answer, the receive and the hand-off
read the run queues, which the kernel-entry stages keep refined
(`endpointReplyRecvOnCore_runQueueEntryStage`); the receive blocks the server,
which is current and so on no run queue. -/
theorem endpointReplyRecvAnsweringOnCore
    {answer : Option Architecture.FaultReplyOutcome} {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {msg : IpcMessage} {grant : Bool}
    {c : CoreId} {st st' : SystemState} {summary : CapTransferSummary}
    (hInv : st.objects.invExt) (hRf : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hQ : queueHeadBlockedConsistent st) (hRings : waitRingsConsistent st)
    (hCur : st.scheduler.currentOnCore c = some tid) (hNI : isIdleThreadId tid = false)
    (h : _root_.SeLe4n.Kernel.endpointReplyRecvAnsweringOnCore answer epId tid rid prevCaller msg
      grant c st = .ok (summary, st')) :
    QueueLabelsGrowFrame tid epId st st' := by
  have hRings1 := endpointReplyOnCore_preserves_waitRingsConsistent tid prevCaller msg c st
    hRings hInv hRf
  have hPrev : ∀ sgi?, (_root_.SeLe4n.Kernel.endpointReplyOnCore tid prevCaller msg c st).2 =
      .ok sgi? →
      (_root_.SeLe4n.Kernel.endpointReplyOnCore tid prevCaller msg c st).1.readyOrAbsent prevCaller ∧
      prevCaller ≠ tid ∧ isIdleThreadId prevCaller = false := by
    intro sgi hOk
    obtain ⟨-, tcb', ep, ex, hL, hS, -⟩ := endpointReplyOnCore_ok_decompose _ _ _ _ _ hOk
    have hT := getTcb?_of_lookupTcb _ _ _ hL
    refine ⟨fun x hx => endpointReplyOnCore_ok_target_ready _ _ _ _ _ hInv hOk hx, ?_,
      notIdle_of_blocked hD hT (by rw [hS]; exact fun h => by cases h)⟩
    rintro rfl
    obtain ⟨tcb, hT0, hRun, -⟩ := hD.runnable hCur
    rw [hT] at hT0
    cases hT0
    rw [hS] at hRun
    cases hRun
  have hE := endpointReplyOnCore_runQueueStage tid prevCaller msg c st
    (blockedCurrentNowhere_of_currentDequeuedUnique hD)
  have hC1 : (_root_.SeLe4n.Kernel.endpointReplyOnCore tid prevCaller msg c st).1.scheduler.currentOnCore
      c = some tid :=
    (endpointReplyOnCore_currentOnCore tid prevCaller msg c st c).trans hCur
  have hInv1 := endpointReplyOnCore_preserves_objects_invExt tid prevCaller msg c st hInv
  have hEB := endpointReplyOnCore_endpoint_backward tid prevCaller msg c st hInv
  have hCB := endpointReplyOnCore_currentOnCore tid prevCaller msg c st
  have hQ1 : ∀ sgi?, (_root_.SeLe4n.Kernel.endpointReplyOnCore tid prevCaller msg c st).2 =
      .ok sgi? →
      queueHeadBlockedConsistent (_root_.SeLe4n.Kernel.endpointReplyOnCore tid prevCaller msg c st).1 :=
    fun _ hOk => endpointReplyOnCore_preserves_queueHeadBlockedConsistent tid prevCaller msg c st
      hInv hQ hOk
  have A := QueueLabelsFrame.endpointReplyOnCore (replier := tid) (target := prevCaller)
    (msg := msg) (c := c) hInv hRf
  unfold _root_.SeLe4n.Kernel.endpointReplyRecvAnsweringOnCore at h
  generalize _root_.SeLe4n.Kernel.endpointReplyOnCore tid prevCaller msg c st = p
    at hE h hC1 hInv1 hEB hCB hQ1 hPrev hRings1 A
  obtain ⟨st1, r⟩ := p
  dsimp only at hE hC1 hInv1 hEB hCB hQ1 hPrev hRings1 A
  cases r with
  | error => cases h
  | ok sgi =>
  dsimp only at h
  obtain ⟨hRdy1, hNe, hNIp⟩ := hPrev _ rfl
  have hH1 := (endpointHeadsWakeable_of hD hQ).of_frame hEB hCB (hQ1 _ rfl)
  split at h
  · cases h
  rename_i ret st1q hPop
  split at h
  · cases h
  rename_i xs st1p hX
  have hX0 := hX
  rw [replyRecvReplyTransfer_eq_receiveTransferCaps] at hX
  have hPopS := (replyRecvPopDonation_runQueueStage hPop).trans (receiveTransferCaps_runQueueStage hX)
  have hIq : st1q.objects.invExt :=
    let ⟨hI1, hR1⟩ := hE.1.links hInv hRf
    ((replyRecvPopDonation_runQueueStage hPop).1.links hI1 hR1).1
  have hPE : ∀ (oid : SeLe4n.ObjId) (ep : Endpoint), st1p.objects[oid]? = some (.endpoint ep) →
      st1.objects[oid]? = some (.endpoint ep) := by
    obtain ⟨hQE, -, -⟩ := replyRecvPopDonation_frame hInv1 hPop
    obtain ⟨hXE, -, -⟩ := receiveTransferCaps_ipcFrame hIq hX
    exact fun oid ep hE => hQE oid ep (hXE oid ep hE)
  have hPC : ∀ c, st1p.scheduler.currentOnCore c = st1.scheduler.currentOnCore c := by
    obtain ⟨-, hQC, -⟩ := replyRecvPopDonation_frame hInv1 hPop
    intro c
    rw [← hQC c, receiveTransferCaps_scheduler_eq hX]
  have hPT : ∀ (y : SeLe4n.ThreadId) (tcb' : TCB), st1p.objects[y.toObjId]? = some (.tcb tcb') →
      ∃ tcb, st1.objects[y.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState := by
    obtain ⟨-, -, hQT⟩ := replyRecvPopDonation_frame hInv1 hPop
    obtain ⟨-, -, hXT⟩ := receiveTransferCaps_ipcFrame hIq hX
    intro y tcb' hT
    obtain ⟨t1, h1, e1⟩ := hXT y tcb' hT
    obtain ⟨t0, h0, e0⟩ := hQT y t1 h1
    exact ⟨t0, h0, e0.trans e1⟩
  have hA1 : st1.activeAt tid :=
    activeKeptStage.of_stage hE hInv hRf tid (hD.runnable hCur).activeAt
  have hAp : st1p.activeAt tid :=
    let ⟨hI1, hR1⟩ := hE.1.links hInv hRf
    activeKeptStage.of_stage hPopS hI1 hR1 tid hA1
  have hHp := hH1.of_frame hPE hPC (queueHeadBlockedConsistent_of_endpoint_tcb_backward _ _ hPE hPT
      (hQ1 _ rfl))
  obtain ⟨hI1, hR1⟩ := hE.1.links hInv hRf
  obtain ⟨hIp, hRp⟩ := hPopS.1.links hI1 hR1
  have F0 := RecordsFrame.replyRecvPopDonation A.invExt hPop
  have F1 := F0.trans (RecordsFrame.receiveTransferCaps F0.invExt hX)
  have AS := replyRecvAnswerCaller_runQueueEntryStage answer st1p prevCaller xs.capInfo
    ((hPopS.2.2 hI1 hR1).readyOrAbsent hRdy1) hNIp
  obtain ⟨hHa, hCura, hActa⟩ := replyRecvAnswerCaller_receiveEntryFacts answer xs.capInfo hIp hHp
    ((hPC c).trans hC1) hAp hNe
  obtain ⟨hIa, hRa⟩ := AS.1.links hIp hRp
  have hRingsA := (replyRecvAnswerState_waitRingsConsistent answer st tid prevCaller grant rid
    st1 st1q st1p ret xs hRings1 hInv1 hPop hX0 hRp).1
  have FA : QueueLabelsFrame st1p (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) := by
    cases answer with
    | none => exact .of_frame (RecordsFrame.stageDeliveredMessage _ prevCaller xs.capInfo F1.invExt)
    | some o => exact QueueLabelsFrame.faultReplyApplyOnCore _ prevCaller o F1.invExt hRp
  generalize replyRecvAnswerCaller answer st1p prevCaller xs.capInfo = st1a
    at AS hHa hCura hActa hIa hRa hRingsA h FA
  have RR := receiveReturnSchedContext_runQueueStage true st1a tid
  obtain ⟨hHR, hCurR, hActR⟩ := receiveReturnSchedContext_receiveEntryFacts true hIa hHa hCura hActa
  have hPre := (((hE.trans hPopS).entry.trans AS).trans RR.entry)
  have hDR := hPre.2 hInv hRf (hPre.1.links hInv hRf).2 hD
  have FR : RecordsFrame st1a (receiveReturnSchedContext true st1a tid) :=
    receiveReturnSchedContext_induct (fun a b => RecordsFrame a b) true st1a tid
      (RecordsFrame.refl FA.invExt)
      (fun vS _ _ _ => RecordsFrame.schedContextReturnPerform vS tid FA.invExt)
  have hRingsR := receiveReturnSchedContext_preserves_waitRingsConsistent true st1a tid hIa hRingsA
  have S2 := endpointReceiveDualWithCapsOnCore (endpointId := epId) (receiver := tid)
    (replyId := some rid) (c := c) FR.invExt hRingsR (hPre.1.links hInv hRf).2
    (fun _ hx => hDR.unqueued hCurR hx)
  have hR := endpointReceiveDualWithCapsOnCore_runQueueEntryStage epId tid (some rid) c
    (receiveReturnSchedContext true st1a tid) hHR hRingsR
    (fun _ hx => hDR.unqueued hCurR hx) hCurR hNI hActR
  generalize _root_.SeLe4n.Kernel.endpointReceiveDualWithCapsOnCore epId tid (some rid)
    c (receiveReturnSchedContext true st1a tid) = q at hR h S2
  obtain ⟨st2, r2⟩ := q
  dsimp only at hR S2
  rcases r2 with _ | ⟨nt, sm, _⟩ <;> dsimp only at h
  · cases h
  split at h
  · cases h
  rename_i st3 hPost
  cases h
  have hAll := (((hE.trans hPopS).entry.trans AS).trans RR.entry).trans hR
  obtain ⟨hI2, hR2⟩ := hAll.1.links hInv hRf
  have F3 := RecordsFrame.replyRecvPostReceiveDonation S2.invExt hR2 hPost
  exact ((((A.trans (.of_frame F1)).trans FA).trans (.of_frame FR)).thenGrow S2).thenFrame
    (.of_frame F3)

end QueueLabelsGrowFrame

namespace QueueLabelsStage

variable {ctx : LabelingContext}

/-- **A reply-receive admitted by its gate carries the waiters' labels**: the
receive leg's gate, two-way, gives the server the endpoint's label. -/
theorem replyRecvTransferOnCore {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat} {msg : IpcMessage}
    {grant : Bool} {c : CoreId} {st st' : SystemState} {summary : CapTransferSummary}
    (hInv : st.objects.invExt) (hRf : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hQ : queueHeadBlockedConsistent st) (hRings : waitRingsConsistent st)
    (hCur : st.scheduler.currentOnCore c = some tid) (hNI : isIdleThreadId tid = false)
    (hGate : endpointFlowGate ctx epId (ctx.endpointLabelOf epId) (ctx.threadLabelOf tid) = true)
    (h : _root_.SeLe4n.Kernel.replyRecvTransferOnCore epId tid rid prevCaller label msg
      grant c st = .ok (summary, st')) : QueueLabelsStage ctx st st' := by
  replace h := (_root_.SeLe4n.Kernel.replyRecvTransferOnCore_ok h).2
  exact (QueueLabelsGrowFrame.endpointReplyRecvAnsweringOnCore hInv hRf hD hQ hRings hCur hNI h).stage
    (endpointFlowGate_implies_eq ctx epId _ _ hGate).symm

end QueueLabelsStage

end SeLe4n.Kernel
