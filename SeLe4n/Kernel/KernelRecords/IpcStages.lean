-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.KernelRecords.IpcSend
import SeLe4n.Kernel.KernelRecords.IpcReceive
import SeLe4n.Kernel.KernelRecords.IpcCall
import SeLe4n.Kernel.KernelRecords.IpcReply
import SeLe4n.Kernel.KernelRecords.Fault
import SeLe4n.Kernel.KernelRecords.IpcNotification
import SeLe4n.Kernel.KernelRecords.Donation
import SeLe4n.Kernel.IPC.Invariant.Reachability

/-!
# The IPC arms keep the records

WS-ZA ZA6.37.  Each IPC arm the capability dispatch routes is a records step
(`Kernel/KernelRecords/Ipc*.lean`), read off the reachable state (`ipcReachable`)
and the running thread: the thread the dispatch runs is `.ready` in IPC
(`CallerReady`), so it is parked on nothing.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- The thread the dispatch runs: a TCB `.ready` in IPC. -/
def CallerReady (st : SystemState) (t : SeLe4n.ThreadId) : Prop :=
  ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = .ready

namespace CallerReady

theorem notParked {st : SystemState} {t : SeLe4n.ThreadId} (h : CallerReady st t) :
    NotParkedAt st t := fun x hx => by
  obtain ⟨tcb, hT, hR⟩ := h
  have hE := hT.symm.trans ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx)
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at hE
  subst hE; rw [hR]; exact ipcParked_ready

end CallerReady

namespace RecordsStep

/-- WS-SX SX69.2: **the reply's timeout tail keeps the records**: the consumed
count's restart writes a context, the answered thread's removal writes run links
and the scheduler, the timeout Call parks the thread, the woken handler's frame
writes registers and the fault record lands on the parked thread. -/
theorem replyTimeoutTail {ctx : LabelingContext} {c : CoreId} {st : SystemState}
    {t : SeLe4n.ThreadId} {a : Bool} (hInv : st.objects.invExt)
    (hQ : queueHeadBlockedConsistent st) :
    RecordsStep st (_root_.SeLe4n.Kernel.replyTimeoutTail ctx c st t a) := by
  rcases _root_.SeLe4n.Kernel.replyTimeoutTail_shape ctx c st t a with
    h | ⟨scId, sc, f, fctx, -, -, h⟩ <;> rw [h]
  · exact refl hInv
  have F1 := RecordsFrame.updateSchedContext st scId SchedContext.updateConsumed hInv
  have F2 : RecordsCoreFrame (st.updateSchedContext scId SchedContext.updateConsumed)
      (descheduleAtPlacement (st.updateSchedContext scId SchedContext.updateConsumed) t) := by
    unfold descheduleAtPlacement; exact RecordsCoreFrame.descheduleAt _ _ _ F1.invExt
  have hQ2 : queueHeadBlockedConsistent
      (descheduleAtPlacement (st.updateSchedContext scId SchedContext.updateConsumed) t) :=
    queueHeadBlockedConsistent_of_agreeOffRunLinks
      (queueHeadBlockedConsistent_of_agreeOffSchedContexts hQ
        (objectsAgreeOffSchedContexts.updateSchedContext' st scId _ hInv))
      (descheduleAtPlacement_objectsAgreeOffRunLinks _ t)
  have S12 := (of_frame F1).trans (of_coreFrame F2)
  generalize descheduleAtPlacement (st.updateSchedContext scId SchedContext.updateConsumed) t
    = X at S12 hQ2
  rcases timeoutFaultDeliverOnCore_shape X t f fctx c with
    e | ⟨tgt, -, ⟨st', er, hc, e⟩ | ⟨st', sm, sg, hc, e⟩⟩ <;> rw [e]
  · exact S12
  · have S := endpointCallWithCapsOnCore (endpointId := tgt.endpoint) (caller := t)
      (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply) (c := c) S12.invExt hQ2
    rw [hc] at S
    exact S12.trans S
  · have S := endpointCallWithCapsOnCore (endpointId := tgt.endpoint) (caller := t)
      (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply) (c := c) S12.invExt hQ2
    have P := endpointCallWithCapsOnCore_callerParked (endpointId := tgt.endpoint) (caller := t)
      (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply) (c := c) S12.invExt hQ2
    rw [hc] at S P
    dsimp only at S P
    have F3 := RecordsFrame.stageWokenDelivery st'
      ((X.getEndpoint? tgt.endpoint).bind (·.recvHead)) sm.capInfo S.invExt
    exact (S12.trans (S.trans (of_frame F3))).trans
      (recordPendingFault _ F3.invExt ((P _ rfl).frame F3))

/-- **The reply transfer keeps the records**: the delivery, then the timeout
tail, whose Call reads the endpoint heads the wait rings place. -/
theorem replyTransferOnCoreChecked {ctx : LabelingContext} {replier callerTid : SeLe4n.ThreadId}
    {mi : MessageInfo} {regs : Array SeLe4n.RegValue} {msg : IpcMessage} {grant : Bool}
    {c : CoreId} {st st' : SystemState} {keep : Bool} (hInv : st.objects.invExt)
    (hRf : st.runQueueRefined) (hD : st.currentDequeuedUnique) (hRings : waitRingsConsistent st)
    (h : _root_.SeLe4n.Kernel.replyTransferOnCoreChecked ctx replier callerTid mi regs msg grant c
      st keep = .ok ((), st')) : RecordsStep st st' := by
  obtain ⟨s1, h1, rfl⟩ := _root_.SeLe4n.Kernel.replyTransferOnCoreChecked_ok_iff.mp h
  have S := replyDeliverOnCoreChecked hInv h1
  exact S.trans (replyTimeoutTail S.invExt
    (replyDeliverOnCoreChecked_preserves_waitRingsConsistent hInv hRf hD hRings
      h1).queueHeadBlockedConsistent)

end RecordsStep

namespace RecordsStage

/-- **The checked send keeps the records**, its sender the running thread. -/
theorem endpointSendCrossCoreDispatchChecked {ctx : LabelingContext} {endpointId : SeLe4n.ObjId}
    {sender : SeLe4n.ThreadId} {payload : SendPayload} {c : CoreId}
    {st : SystemState} (hR : ipcReachable st) (hC : CallerReady st sender) :
    RecordsStage st (_root_.SeLe4n.Kernel.endpointSendCrossCoreDispatchChecked ctx endpointId
      sender payload c st).1 :=
  RecordsStage.of_step (RecordsStep.endpointSendCrossCoreDispatchChecked hR.objects_invExt
    hR.waitRingsConsistent.queueHeadBlockedConsistent hC.notParked)

/-- **The receive keeps the records**, its receiver the running thread.  It
reads the endpoint heads blocked and nothing else of the IPC bundle: the head
it wakes is a sender, which neither is the receiver nor waits on a reply. -/
theorem endpointReceiveWithCapsOnCore {endpointId : SeLe4n.ObjId} {receiver : SeLe4n.ThreadId}
    {replyId : Option SeLe4n.ReplyId} {c : CoreId}
    {st : SystemState} (hInv : st.objects.invExt) (hQ : queueHeadBlockedConsistent st)
    (hC : CallerReady st receiver) :
    RecordsStage st (_root_.SeLe4n.Kernel.endpointReceiveWithCapsOnCore endpointId receiver
      replyId c st).1 :=
  RecordsStage.of_step (RecordsStep.endpointReceiveWithCapsOnCore hInv hQ hC.notParked)

/-- **The checked call keeps the records**, its caller the running thread. -/
theorem endpointCallCrossCoreDispatchChecked {ctx : LabelingContext} {endpointId : SeLe4n.ObjId}
    {caller : SeLe4n.ThreadId} {payload : SendPayload} {c : CoreId}
    {st : SystemState} (hR : ipcReachable st) :
    RecordsStage st (_root_.SeLe4n.Kernel.endpointCallCrossCoreDispatchChecked ctx endpointId
      caller payload c st).1 :=
  RecordsStage.of_step (RecordsStep.endpointCallCrossCoreDispatchChecked hR.objects_invExt
    hR.waitRingsConsistent.queueHeadBlockedConsistent)

/-- **The checked reply keeps the records**: the fault reply, or the reply and
the delivered frame, then the timeout tail. -/
theorem replyTransferOnCoreChecked {ctx : LabelingContext} {replier callerTid : SeLe4n.ThreadId}
    {mi : MessageInfo} {regs : Array SeLe4n.RegValue} {msg : IpcMessage} {grant : Bool}
    {c : CoreId} {st st' : SystemState} {keep : Bool} (hR : ipcReachable st)
    (hD : st.currentDequeuedUnique)
    (h : _root_.SeLe4n.Kernel.replyTransferOnCoreChecked ctx replier callerTid mi regs msg grant c
      st keep = .ok ((), st')) : RecordsStage st st' :=
  RecordsStage.of_step (RecordsStep.replyTransferOnCoreChecked hR.objects_invExt hR.runQueueRefined
    hD hR.waitRingsConsistent h)

/-- **The bound signal keeps the records**: the interrupt's delivery. -/
theorem notificationSignalBoundOnCore {nid : SeLe4n.ObjId} {badge : SeLe4n.Badge} {c : CoreId}
    {st : SystemState} (hR : ipcReachable st) :
    RecordsStage st (_root_.SeLe4n.Kernel.notificationSignalBoundOnCore nid badge c st).1 :=
  RecordsStage.of_step (RecordsStep.notificationSignalBoundOnCore hR.objects_invExt
    hR.waitRingsConsistent)

/-- **The checked wait keeps the records**, its waiter the running thread. -/
theorem notificationWaitCrossCoreDispatchChecked {ctx : LabelingContext} {nid : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} {c : CoreId} {st : SystemState} (hR : ipcReachable st)
    (hC : CallerReady st waiter) :
    RecordsStage st (_root_.SeLe4n.Kernel.notificationWaitCrossCoreDispatchChecked ctx nid waiter
      c st).1 :=
  RecordsStage.of_step (RecordsStep.notificationWaitCrossCoreDispatchChecked hR.objects_invExt
    hC.notParked)

/-- **The declassified signal keeps the records**: the bound signal, then the
audit ledger's hops. -/
theorem notificationSignalDeclassifiedOnCore {ctx : GenericLabelingContext}
    {declPolicy : DeclassificationPolicy} {nid : SeLe4n.ObjId} {badge : SeLe4n.Badge} {c : CoreId}
    {st : SystemState} (hR : ipcReachable st) :
    RecordsStage st (_root_.SeLe4n.Kernel.notificationSignalDeclassifiedOnCore ctx declPolicy nid
      badge c st).1 :=
  RecordsStage.of_step (RecordsStep.notificationSignalDeclassifiedOnCore hR.objects_invExt
    hR.waitRingsConsistent)

end RecordsStage

end SeLe4n.Kernel
