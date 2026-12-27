-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.QueueLabels.EndpointLinks
import SeLe4n.Kernel.KernelRecords.IpcCall
import SeLe4n.Kernel.IPC.Invariant.EndpointRingPreservation

/-! # The blocking IPC arms: the creators

WS-SX SX11.2.  The send, the call and the receive each block at most their
invoking thread on the endpoint they name (`EndpointWaitersGrowAt`); every other write
they make keeps a thread's IPC state or writes one waiting on no endpoint (the
woken partner made `.ready`, a caller blocked on its reply).  The checked
dispatch that runs the arm checks `endpointFlowGate` on that thread and that
endpoint, two-way, so the new waiter has the endpoint's label and the arm is a
waiters' stage (`endpointFlowGate_implies_eq`).  Each proof follows the records'
own (`KernelRecords/IpcSend.lean`, `IpcReceive.lean`, `IpcCall.lean`), whose
frames it reuses.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

namespace QueueLabelsGrowFrame

/-- **The per-core send blocks at most its sender, on its endpoint.** -/
theorem endpointSendDualOnCore {endpointId : SeLe4n.ObjId} {sender : SeLe4n.ThreadId}
    {payload : SendPayload} {c : CoreId} {st : SystemState} (hInv : st.objects.invExt)
    (hRings : waitRingsConsistent st) (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[sender.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode) :
    QueueLabelsGrowFrame sender endpointId st
      (_root_.SeLe4n.Kernel.endpointSendDualOnCore endpointId sender payload c st).1 := by
  unfold _root_.SeLe4n.Kernel.endpointSendDualOnCore
  split
  · split
    · split
      · exact refl hInv
      · split
        · exact refl hInv
        · rename_i receiver _tcb st1 hPop
          split
          · exact refl hInv
          · rename_i st2 hRecv
            have F1 := QueueLabelsFrame.endpointQueuePopHead hInv hRings hPop
            have S2 := QueueLabelsFrame.storeTcbReceiveComplete F1.invExt hRecv
            obtain ⟨x, -, hx⟩ := modifyTcb_getTcb?_self F1.invExt hRecv
            have R2 := (((endpointQueuePopHead_runQueueStage hPop hRings).trans
              (storeTcbReceiveComplete_runQueueStage hRecv)).1.links hInv hRQ).2
            have F3 := RecordsFrame.wakeThread st2 receiver c S2.invExt R2 (fun y hy => by
              rw [hx] at hy; cases hy; simp)
            exact ((F1.trans S2).trans (.of_frame F3)).growAt _ _
    · split
      · exact refl hInv
      · rename_i st1 hEnq
        split
        · exact refl hInv
        · rename_i st2 hBlk
          have F1 := QueueLabelsGrowFrame.endpointQueueEnqueue hInv hRings hEnq
          have G2 := endpointEnqueueBlock hInv hRings hEnq hBlk
            (fun _ h => ipcWaitsOnEndpoint_blockedOnSend h)
          have R2 := fun c' => storeTcbIpcStateAndMessage_runQueueRefinedOnCore F1.invExt hBlk
            (((endpointQueueEnqueue_runQueueStage hEnq hRings hU).1.links hInv hRQ).2 c')
          have F3 := RecordsFrame.removeRunnableOnCore st2 sender c R2 G2.invExt
          have F4 := RecordsFrame.recordSendCap _ sender payload.badge payload.grant
            payload.grantReply F3.invExt
          exact G2.thenFrame
            ((QueueLabelsFrame.of_frame F3).trans (.of_frame F4))
  · split <;> exact refl hInv

/-- The send with capability transfer. -/
theorem endpointSendDualWithCapsOnCore {endpointId : SeLe4n.ObjId} {sender : SeLe4n.ThreadId}
    {payload : SendPayload} {c : CoreId} {st : SystemState} (hInv : st.objects.invExt)
    (hRings : waitRingsConsistent st)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[sender.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode) :
    QueueLabelsGrowFrame sender endpointId st
      (_root_.SeLe4n.Kernel.endpointSendDualWithCapsOnCore endpointId sender payload c st).1 := by
  unfold _root_.SeLe4n.Kernel.endpointSendDualWithCapsOnCore
  have S := endpointSendDualOnCore (endpointId := endpointId) (sender := sender)
    (payload := payload) (c := c) hInv hRings hRQ hU
  generalize _root_.SeLe4n.Kernel.endpointSendDualOnCore endpointId sender payload c st = r at S
  obtain ⟨st1, res⟩ := r
  dsimp only at S ⊢
  cases res with
  | error _ => exact S
  | ok sgi =>
    dsimp only
    repeat' split
    all_goals first
      | exact S
      | (rename_i hU
         exact S.thenFrame (.of_frame (RecordsFrame.receiveTransferCaps S.invExt hU)))

/-- **The per-core call blocks at most its caller, on its endpoint**: a caller
that meets a receiver blocks on its reply, which waits on no endpoint. -/
theorem endpointCallOnCore {endpointId : SeLe4n.ObjId} {caller : SeLe4n.ThreadId}
    {payload : SendPayload} {c : CoreId} {st : SystemState} (hInv : st.objects.invExt)
    (hRings : waitRingsConsistent st) (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[caller.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode) :
    QueueLabelsGrowFrame caller endpointId st
      (_root_.SeLe4n.Kernel.endpointCallOnCore endpointId caller payload c st).1 := by
  unfold _root_.SeLe4n.Kernel.endpointCallOnCore
  split
  · split
    · split
      · split
        · exact refl hInv
        · rename_i receiver _tcb st1 hPop
          have F1 := QueueLabelsFrame.endpointQueuePopHead hInv hRings hPop
          split
          · exact refl hInv
          · rename_i st2 hRdy
            have S2 := QueueLabelsFrame.storeTcbIpcStateAndMessage F1.invExt hRdy
            obtain ⟨x, -, hx⟩ := modifyTcb_getTcb?_self F1.invExt hRdy
            have R2 := (((endpointQueuePopHead_runQueueStage hPop hRings).trans
              (storeTcbIpcStateAndMessage_runQueueStage hRdy rfl)).1.links hInv hRQ).2
            have R3 := wakeThread_runQueueRefined (r := receiver) c S2.invExt R2
            have F3 := RecordsFrame.wakeThread st2 receiver c S2.invExt R2 (fun y hy => by
              rw [hx] at hy; cases hy; simp)
            split
            · exact refl hInv
            · rename_i st4 hBlk
              have S4 := QueueLabelsFrame.storeTcbIpcStateAndMessage F3.invExt hBlk
              split
              · exact refl hInv
              · rename_i st5 hLink
                have F5 := RecordsFrame.linkServerStashedReply S4.invExt hLink
                have R5 := ((linkServerStashedReply_runQueueStage hLink).1.links S4.invExt
                  fun c' => storeTcbIpcStateAndMessage_runQueueRefinedOnCore F3.invExt hBlk
                    (R3 c')).2
                have F6 := RecordsFrame.removeRunnableOnCore st5 caller c R5 F5.invExt
                exact ((((F1.trans S2).trans (.of_frame F3)).trans
                  S4).trans ((QueueLabelsFrame.of_frame F5).trans
                  (QueueLabelsFrame.of_frame F6))).growAt _ _
      · split
        · exact refl hInv
        · rename_i receiver _tcb st1 hPop
          have F1 := QueueLabelsFrame.endpointQueuePopHead hInv hRings hPop
          split
          · exact refl hInv
          · rename_i st2 hRC
            split
            · exact refl hInv
            have S2 := QueueLabelsFrame.storeTcbReceiveComplete F1.invExt hRC
            obtain ⟨x, -, hx⟩ := modifyTcb_getTcb?_self F1.invExt hRC
            have R2 := (((endpointQueuePopHead_runQueueStage hPop hRings).trans
              (storeTcbReceiveComplete_runQueueStage hRC)).1.links hInv hRQ).2
            have F3 := RecordsFrame.wakeThread st2 receiver c S2.invExt R2 (fun y hy => by
              rw [hx] at hy; cases hy; simp)
            have F4 := RecordsFrame.removeRunnableOnCore _ caller c
              (wakeThread_runQueueRefined c S2.invExt R2) F3.invExt
            exact ((((F1.trans S2).trans (.of_frame F3)).trans
              (.of_frame F4)).trans (QueueLabelsFrame.updateTcb _ caller F4.invExt
                (f := (TCB.inactiveAfterCall payload.rewindsCaller))
                fun _ => TcbWaitsKept.of_ipc rfl)).growAt _ _
    · split
      · exact refl hInv
      · rename_i st1 hEnq
        split
        · exact refl hInv
        · rename_i st2 hBlk
          have F1 := QueueLabelsGrowFrame.endpointQueueEnqueue hInv hRings hEnq
          have G2 := endpointEnqueueBlock hInv hRings hEnq hBlk
            (fun _ h => ipcWaitsOnEndpoint_blockedOnCall h)
          have R2 := fun c' => storeTcbIpcStateAndMessage_runQueueRefinedOnCore F1.invExt hBlk
            (((endpointQueueEnqueue_runQueueStage hEnq hRings hU).1.links hInv hRQ).2 c')
          have F3 := RecordsFrame.removeRunnableOnCore st2 caller c R2 G2.invExt
          have F4 := RecordsFrame.recordSendCap _ caller payload.badge payload.grant
            payload.grantReply F3.invExt
          exact G2.thenFrame
            ((QueueLabelsFrame.of_frame F3).trans (.of_frame F4))
  · split <;> exact refl hInv

theorem endpointCallWithCapsOnCore {endpointId : SeLe4n.ObjId} {caller : SeLe4n.ThreadId}
    {payload : SendPayload} {c : CoreId} {st : SystemState} (hInv : st.objects.invExt)
    (hRings : waitRingsConsistent st)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[caller.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode) :
    QueueLabelsGrowFrame caller endpointId st
      (_root_.SeLe4n.Kernel.endpointCallWithCapsOnCore endpointId caller payload c st).1 := by
  unfold _root_.SeLe4n.Kernel.endpointCallWithCapsOnCore
  have S := endpointCallOnCore (endpointId := endpointId) (caller := caller) (payload := payload)
    (c := c) hInv hRings hRQ hU
  generalize _root_.SeLe4n.Kernel.endpointCallOnCore endpointId caller payload c st = r at S
  obtain ⟨st1, res⟩ := r
  dsimp only at S ⊢
  cases res with
  | error _ => exact S
  | ok sgi =>
    dsimp only
    repeat' split
    all_goals first
      | exact S
      | (rename_i hU
         exact S.thenFrame (.of_frame (RecordsFrame.receiveTransferCaps S.invExt hU)))

theorem endpointCallCrossCoreDispatch {endpointId : SeLe4n.ObjId} {caller : SeLe4n.ThreadId}
    {payload : SendPayload} {c : CoreId} {st : SystemState}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[caller.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode) :
    QueueLabelsGrowFrame caller endpointId st
      (_root_.SeLe4n.Kernel.endpointCallCrossCoreDispatch endpointId caller payload c st).1 := by
  unfold _root_.SeLe4n.Kernel.endpointCallCrossCoreDispatch
  have S := endpointCallWithCapsOnCore (endpointId := endpointId) (caller := caller)
    (payload := payload) (c := c) hInv hRings hRQ hU
  generalize _root_.SeLe4n.Kernel.endpointCallWithCapsOnCore endpointId caller payload
    c st = r at S
  obtain ⟨st1, res⟩ := r
  dsimp only at S ⊢
  cases res with
  | error _ => exact S
  | ok p =>
    obtain ⟨summary, sgi⟩ := p
    dsimp only
    repeat' split
    all_goals first
      | exact S
      | (rename_i hD
         have F := ((RecordsFrame.applyCallDonationOnCore S.invExt) hD)
         exact S.thenFrame (.of_frame (F)))

/-- **The per-core receive blocks at most its receiver, on its endpoint**: the
sender it meets is made `.ready` or blocked on its reply. -/
theorem endpointReceiveDualOnCore {endpointId : SeLe4n.ObjId} {receiver : SeLe4n.ThreadId}
    {replyId : Option SeLe4n.ReplyId} {c : CoreId} {st : SystemState} (hInv : st.objects.invExt)
    (hRings : waitRingsConsistent st)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[receiver.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode) :
    QueueLabelsGrowFrame receiver endpointId st
      (_root_.SeLe4n.Kernel.endpointReceiveDualOnCore endpointId receiver replyId c st).1 := by
  unfold _root_.SeLe4n.Kernel.endpointReceiveDualOnCore
  split
  · split
    · split
      · exact refl hInv
      · rename_i sender senderTcb st1 hPop
        have F1 := QueueLabelsFrame.endpointQueuePopHead hInv hRings hPop
        dsimp only
        split
        · simp only [↓reduceIte]
          split
          · split
            · exact refl hInv
            split
            · exact refl hInv
            · rename_i st2 hBlk
              have S2 := F1.trans (QueueLabelsFrame.storeTcbIpcStateAndMessage F1.invExt hBlk)
              split
              · exact refl hInv
              · split
                · exact refl hInv
                · rename_i stL hL
                  have F3 := S2.trans (.of_frame (RecordsFrame.linkCallerReply S2.invExt hL))
                  split
                  · rename_i st4 hRdy
                    have S4 := F3.trans (QueueLabelsFrame.storeTcbIpcStateAndMessage F3.invExt hRdy)
                    exact (S4).growAt _ _
                  · exact refl hInv
          · split
            · exact refl hInv
            · rename_i st2 hRdy
              have S2 := F1.trans (QueueLabelsFrame.storeTcbIpcStateAndMessage F1.invExt hRdy)
              have S3 := S2.trans (QueueLabelsFrame.updateTcb _ sender S2.invExt
                (f := (TCB.inactiveAfterCall true))
                fun _ => TcbWaitsKept.of_ipc rfl)
              split
              · rename_i st4 hRcvd
                exact (S3.trans (QueueLabelsFrame.storeTcbIpcStateAndMessage S3.invExt hRcvd)).growAt _ _
              · exact refl hInv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · exact refl hInv
          · rename_i st2 hRdy
            have S2 := F1.trans (QueueLabelsFrame.storeTcbIpcStateAndMessage F1.invExt hRdy)
            obtain ⟨x, -, hx⟩ := modifyTcb_getTcb?_self F1.invExt hRdy
            have R2 := (((endpointQueuePopHead_runQueueStage hPop hRings).trans
              (storeTcbIpcStateAndMessage_runQueueStage hRdy rfl)).1.links hInv hRQ).2
            have F3 := S2.trans (.of_frame (RecordsFrame.wakeThread st2 sender c S2.invExt R2
              (fun y hy => by rw [hx] at hy; cases hy; simp)))
            split
            · rename_i st4 hRcvd
              exact (F3.trans (QueueLabelsFrame.storeTcbIpcStateAndMessage F3.invExt hRcvd)).growAt _ _
            · exact refl hInv
    · split
      · exact refl hInv
      · rename_i stClean hClean
        have F0 := RecordsFrame.cleanupPreReceiveDonationMigrated hInv hClean
        split
        · exact refl hInv
        · rename_i st1 hEnq
          have hRC := cleanupPreReceiveDonationMigrated_waitRingsConsistent hInv hRings hClean
          have F1 := QueueLabelsGrowFrame.endpointQueueEnqueue F0.invExt hRC hEnq
          split
          · exact refl hInv
          · rename_i st2 hBlk
            have G2 := (QueueLabelsFrame.of_frame F0).thenGrow
              (endpointEnqueueBlock F0.invExt hRC hEnq hBlk
                (fun _ h => ipcWaitsOnEndpoint_blockedOnReceive h))
            have hU2 : ∀ x, st2.getTcb? receiver = some x →
                Concurrency.numCores ≤ x.runCoreCode := fun x hx => by
              obtain ⟨t1, -, ht1, ht2, -⟩ := modifyTcb_objects F1.invExt hBlk
              rw [SystemState.getTcb?_eq_some_iff, ht2] at hx; cases hx
              obtain ⟨y, hy, e⟩ := (endpointQueueEnqueue_ringWrite hEnq).runCoreCode_back F0.invExt ht1
              obtain ⟨z, hz, e'⟩ := cleanupPreReceiveDonationMigrated_tcb_back hInv hClean _ y hy
              exact (show _ ≤ t1.runCoreCode from by rw [e, e']; exact hU z hz)
            split
            · exact G2.thenFrame (.of_frame
                (RecordsFrame.removeRunnableOnCoreUnqueued _ _ _ G2.invExt hU2))
            · rename_i rTcb hT
              split
              · split
                · exact refl hInv
                · rename_i stS hS
                  have FR := RecordsFrame.recordReplyStasher _ (SeLe4n.ReplyId.linkCode replyId)
                    receiver G2.invExt
                  have hTR : (st2.recordReplyStasher (SeLe4n.ReplyId.linkCode replyId) receiver).objects[receiver.toObjId]?
                      = some (.tcb rTcb) := (SystemState.getTcb?_eq_some_iff _ _ _).mp
                    (by rw [SystemState.recordReplyStasher_getTcb? _ _ _ G2.invExt]; exact hT)
                  have F3 := FR.trans (RecordsFrame.storeObject FR.invExt hS (by rw [hTR]; rfl))
                  exact G2.thenFrame ((QueueLabelsFrame.of_frame F3).trans
                    (.of_frame (RecordsFrame.removeRunnableOnCoreUnqueued _ _ _ F3.invExt
                      fun x hx => by
                        rw [SystemState.getTcb?_eq_some_iff,
                          storeObject_objects_eq _ _ _ _ FR.invExt hS] at hx
                        cases hx; exact hU2 rTcb hT)))
              · exact refl hInv
  · split <;> exact refl hInv

theorem endpointReceiveDualWithCapsOnCore {endpointId : SeLe4n.ObjId} {receiver : SeLe4n.ThreadId}
    {replyId : Option SeLe4n.ReplyId} {c : CoreId} {st : SystemState} (hInv : st.objects.invExt)
    (hRings : waitRingsConsistent st)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[receiver.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode) :
    QueueLabelsGrowFrame receiver endpointId st
      (_root_.SeLe4n.Kernel.endpointReceiveDualWithCapsOnCore endpointId receiver replyId c st).1 := by
  unfold _root_.SeLe4n.Kernel.endpointReceiveDualWithCapsOnCore
  have S := endpointReceiveDualOnCore (endpointId := endpointId) (receiver := receiver)
    (replyId := replyId) (c := c) hInv hRings hRQ hU
  generalize _root_.SeLe4n.Kernel.endpointReceiveDualOnCore endpointId receiver replyId c st = r at S
  obtain ⟨st1, res⟩ := r
  dsimp only at S ⊢
  cases res with
  | error _ => exact S
  | ok p =>
    obtain ⟨senderId, sgi⟩ := p
    dsimp only
    repeat' split
    all_goals first
      | exact S
      | (rename_i hU
         exact S.thenFrame (.of_frame (RecordsFrame.receiveTransferCaps S.invExt hU)))

end QueueLabelsGrowFrame


namespace QueueLabelsStage

variable {ctx : LabelingContext}

/-- **The checked send carries the waiters' labels**: its gate, two-way, gives
the sender the endpoint's label before the send can block it. -/
theorem endpointSendCrossCoreDispatchChecked {endpointId : SeLe4n.ObjId}
    {sender : SeLe4n.ThreadId} {payload : SendPayload} {c : CoreId} {st : SystemState}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[sender.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode) :
    QueueLabelsStage ctx st (_root_.SeLe4n.Kernel.endpointSendCrossCoreDispatchChecked ctx endpointId
      sender payload c st).1 := by
  unfold _root_.SeLe4n.Kernel.endpointSendCrossCoreDispatchChecked
  split
  · rename_i hGate
    exact (QueueLabelsGrowFrame.endpointSendDualWithCapsOnCore hInv hRings hRQ hU).stage
      (endpointFlowGate_implies_eq ctx endpointId _ _ hGate)
  · exact refl _

/-- **The checked call carries the waiters' labels**, from its gate. -/
theorem endpointCallCrossCoreDispatchChecked {endpointId : SeLe4n.ObjId}
    {caller : SeLe4n.ThreadId} {payload : SendPayload} {c : CoreId} {st : SystemState}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[caller.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode) :
    QueueLabelsStage ctx st (_root_.SeLe4n.Kernel.endpointCallCrossCoreDispatchChecked ctx endpointId
      caller payload c st).1 := by
  unfold _root_.SeLe4n.Kernel.endpointCallCrossCoreDispatchChecked
  split
  · rename_i hGate
    exact (QueueLabelsGrowFrame.endpointCallCrossCoreDispatch hInv hRings hRQ hU).stage
      (endpointFlowGate_implies_eq ctx endpointId _ _ hGate)
  · exact refl _

/-- **A receive admitted by its gate carries the waiters' labels**: the gate,
two-way, gives the receiver the endpoint's label. -/
theorem endpointReceiveDualWithCapsOnCore {endpointId : SeLe4n.ObjId}
    {receiver : SeLe4n.ThreadId} {replyId : Option SeLe4n.ReplyId} {c : CoreId} {st : SystemState}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[receiver.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode)
    (hGate : endpointFlowGate ctx endpointId (ctx.endpointLabelOf endpointId)
      (ctx.threadLabelOf receiver) = true) :
    QueueLabelsStage ctx st (_root_.SeLe4n.Kernel.endpointReceiveDualWithCapsOnCore endpointId receiver
      replyId c st).1 :=
  (QueueLabelsGrowFrame.endpointReceiveDualWithCapsOnCore hInv hRings hRQ hU).stage
    (endpointFlowGate_implies_eq ctx endpointId _ _ hGate).symm

end QueueLabelsStage

end SeLe4n.Kernel
