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

namespace RecordsStage

/-- **The checked send keeps the records**, its sender the running thread. -/
theorem endpointSendCrossCoreDispatchChecked {ctx : LabelingContext} {endpointId : SeLe4n.ObjId}
    {sender : SeLe4n.ThreadId} {payload : SendPayload} {c : CoreId}
    {st : SystemState} (hR : ipcReachable st) (hC : CallerReady st sender) :
    RecordsStage st (_root_.SeLe4n.Kernel.endpointSendCrossCoreDispatchChecked ctx endpointId
      sender payload c st).1 :=
  RecordsStage.of_step (RecordsStep.endpointSendCrossCoreDispatchChecked hR.objects_invExt
    hR.ipcInvariantFull.queueHeadBlockedConsistent hC.notParked)

/-- **The receive keeps the records**, its receiver the running thread.  It
reads the endpoint heads blocked and nothing else of the IPC bundle: the head
it wakes is a sender, which neither is the receiver nor waits on a reply. -/
theorem endpointReceiveDualWithCapsOnCore {endpointId : SeLe4n.ObjId} {receiver : SeLe4n.ThreadId}
    {replyId : Option SeLe4n.ReplyId} {c : CoreId}
    {st : SystemState} (hInv : st.objects.invExt) (hQ : queueHeadBlockedConsistent st)
    (hC : CallerReady st receiver) :
    RecordsStage st (_root_.SeLe4n.Kernel.endpointReceiveDualWithCapsOnCore endpointId receiver
      replyId c st).1 :=
  RecordsStage.of_step (RecordsStep.endpointReceiveDualWithCapsOnCore hInv hQ hC.notParked)

/-- **The checked call keeps the records**, its caller the running thread. -/
theorem endpointCallCrossCoreDispatchChecked {ctx : LabelingContext} {endpointId : SeLe4n.ObjId}
    {caller : SeLe4n.ThreadId} {payload : SendPayload} {c : CoreId}
    {st : SystemState} (hR : ipcReachable st) :
    RecordsStage st (_root_.SeLe4n.Kernel.endpointCallCrossCoreDispatchChecked ctx endpointId
      caller payload c st).1 :=
  RecordsStage.of_step (RecordsStep.endpointCallCrossCoreDispatchChecked hR.objects_invExt
    hR.ipcInvariantFull.queueHeadBlockedConsistent)

/-- **The checked reply keeps the records**: the fault reply, or the reply and
the delivered frame. -/
theorem replyTransferOnCoreChecked {ctx : LabelingContext} {replier callerTid : SeLe4n.ThreadId}
    {mi : MessageInfo} {regs : Array SeLe4n.RegValue} {msg : IpcMessage} {grant : Bool}
    {c : CoreId} {st st' : SystemState} {keep : Bool}
    (h : _root_.SeLe4n.Kernel.replyTransferOnCoreChecked ctx replier callerTid mi regs msg grant c
      st keep = .ok ((), st')) : RecordsStage st st' := fun hK =>
  have hI := KernelRecords.objects_invExt hK
  RecordsStage.of_step (RecordsStep.replyTransferOnCoreChecked hI h) hK

/-- **The bound signal keeps the records**: the interrupt's delivery. -/
theorem notificationSignalBoundOnCore {nid : SeLe4n.ObjId} {badge : SeLe4n.Badge} {c : CoreId}
    {st : SystemState} (hR : ipcReachable st) :
    RecordsStage st (_root_.SeLe4n.Kernel.notificationSignalBoundOnCore nid badge c st).1 :=
  RecordsStage.of_step (RecordsStep.notificationSignalBoundOnCore hR.objects_invExt
    hR.notificationWaiterConsistent)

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
    hR.notificationWaiterConsistent)

end RecordsStage

end SeLe4n.Kernel
