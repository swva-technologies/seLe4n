/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.Operations.Fault
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallDispatch
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyDispatch
import SeLe4n.Kernel.InformationFlow.Policy

/-!
# WS-SX SX69.1 — seL4-MCS timeout-fault delivery

seL4-MCS raises a timeout fault when a thread's scheduling context runs out of
budget and the thread has a valid timeout handler (`endTimeslice`,
`thread.c`).  `handleTimeout` sends the fault through the handler in the
thread's timeout-handler slot (`tcbTimeoutHandler`) with
`sendFaultIPC(tptr, handlerCap, can_donate = false)`: the send is call-like,
so the reply is linked, but the thread's context is **never** lent to the
handler.

This file holds the specification of that send: where the handler is found
(`resolveTimeoutHandler`) and the delivery itself (`timeoutFaultDeliverOnCore`),
which is the fault Call **without** the donation step — the cross-core Call's
capability half (`endpointCallWithCapsOnCore`) alone.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId SgiKind)

/-- WS-SX SX69.1 (**timeout-handler resolution**): the handler is the
capability in the thread's timeout-handler slot (seL4-MCS's
`tcbTimeoutHandler`), read as `handleTimeout` reads it.  The gates are those of
`resolveFaultHandler` over the other slot: the slot holds a capability, the
capability carries send and a grant right (`faultHandlerCapAuthorized`), and it
names an endpoint.  Read-only.

seL4's `validTimeoutHandler` asks only that the slot hold an endpoint
capability.  The rights check is seL4's `validFaultHandler`, which seL4 asks
once, when the capability is installed (`decodeSetTimeoutEndpoint`), and which
the install here asks too (`SetSpace`); reading it again at delivery repeats a
check the slot already passed. -/
noncomputable def resolveTimeoutHandler (st : SystemState) (tid : SeLe4n.ThreadId) :
    Except KernelError FaultHandlerTarget :=
  match st.getTcb? tid with
  | none => .error .objectNotFound
  | some tcb =>
      match tcb.timeoutHandlerCap with
      | none => .error (.failedLookup false (.missingCapability 0))
      | some cap =>
          if faultHandlerCapAuthorized cap then
            match cap.target with
            | .object epId =>
                match st.getEndpoint? epId with
                | some _ =>
                    .ok { endpoint := epId, cap := cap, cspaceRoot := tcb.cspaceRoot }
                | none   => .error (.invalidCapability 0)
            | _ => .error (.invalidCapability 0)
          else .error .illegalAuthority

/-- Everything a successful timeout-handler resolution guarantees. -/
theorem resolveTimeoutHandler_ok_inv (st : SystemState) (tid : SeLe4n.ThreadId)
    (tgt : FaultHandlerTarget)
    (hOk : resolveTimeoutHandler st tid = .ok tgt) :
    faultHandlerCapAuthorized tgt.cap = true ∧
    tgt.cap.target = .object tgt.endpoint ∧
    (st.getEndpoint? tgt.endpoint).isSome := by
  unfold resolveTimeoutHandler at hOk
  repeat' split at hOk
  all_goals (try (injection hOk with hEq; subst hEq))
  all_goals simp_all

/-- A thread whose timeout-handler slot is empty has no timeout handler. -/
theorem resolveTimeoutHandler_none_of_noHandler (st : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hTcb : st.getTcb? tid = some tcb) (hNone : tcb.timeoutHandlerCap = none) :
    resolveTimeoutHandler st tid = .error (.failedLookup false (.missingCapability 0)) := by
  simp [resolveTimeoutHandler, hTcb, hNone]

/-- WS-SX SX69.1: **whether a timeout fault is delivered**: the handler
resolves (`resolveTimeoutHandler`: seL4's `validTimeoutHandler`, an endpoint
capability in the slot, with the rights of seL4's install-time
`validFaultHandler` read again), and the information-flow gate every fault
delivery applies admits it (`endpointFlowGate` on the thread's label to the
handler endpoint's).  When the rights check or the flow gate refuses, the
handler counts as no handler: the thread takes seL4's other branch of
`endTimeslice`, its context postponed until its refill, rather than being
suspended, so a label choice never costs the thread its liveness.  seL4 cannot
reach a rights refusal here, since it refuses the capability at install, and it
has no flow gate. -/
noncomputable def timeoutHandlerAdmitted (ctx : LabelingContext) (st : SystemState)
    (tid : SeLe4n.ThreadId) : Bool :=
  match resolveTimeoutHandler st tid with
  | .ok tgt => endpointFlowGate ctx tgt.endpoint (ctx.threadLabelOf tid)
      (ctx.endpointLabelOf tgt.endpoint)
  | .error _ => false

/-- WS-SX SX69.1 (**the delivery**): seL4's `handleTimeout`.  The fault Call to
the timeout handler, **without** the donation: the Call's capability half
(`endpointCallWithCapsOnCore`) is the whole send, so a passive handler is woken
holding no context and the faulting thread keeps its own (seL4's
`can_donate = false`).  On a rendezvous the woken handler's return frame is
staged, and the fault is recorded on the thread, as `faultDeliverOnCore` does.

The thread is not suspended when nothing resolves: the caller decides delivery
first (`timeoutHandlerAdmitted`), and a refused send — which the resolution and
the gate rule out — leaves the state as the Call left it. -/
noncomputable def timeoutFaultDeliverOnCore (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : Fault) (fctx : FaultContext) (executingCore : CoreId) :
    SystemState × FaultDeliveryResult :=
  let tf : ThreadFault := { fault := f, context := fctx }
  match resolveTimeoutHandler st tid with
  | .error _ => (st, { disposition := .suspended })
  | .ok tgt =>
      let wokenReceiver? := (st.getEndpoint? tgt.endpoint).bind (·.recvHead)
      match endpointCallWithCapsOnCore tgt.endpoint tid
          (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) executingCore st with
      | (st', .error _) => (st', { disposition := .suspended })
      | (st', .ok (summary, sgi?)) =>
          (recordPendingFault
             (Architecture.stageWokenDelivery st' wokenReceiver? summary.capInfo)
             tid tf,
           { disposition := .delivered tgt.endpoint, sgi := sgi? })

/-- The timeout delivery never runs the donation: on the arm that delivers, the
state is the capability half's, staged and recorded — there is no
`applyCallDonationOnCore` step in it to rebind the thread's context. -/
theorem timeoutFaultDeliverOnCore_delivered_eq (st : SystemState)
    (tid : SeLe4n.ThreadId) (f : Fault) (fctx : FaultContext) (c : CoreId)
    (tgt : FaultHandlerTarget) (hRes : resolveTimeoutHandler st tid = .ok tgt)
    (st' : SystemState) (summary : CapTransferSummary) (sgi? : Option (CoreId × SgiKind))
    (hCall : endpointCallWithCapsOnCore tgt.endpoint tid
        (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c st = (st', .ok (summary, sgi?))) :
    timeoutFaultDeliverOnCore st tid f fctx c =
      (recordPendingFault
         (Architecture.stageWokenDelivery st'
           ((st.getEndpoint? tgt.endpoint).bind (·.recvHead)) summary.capInfo)
         tid { fault := f, context := fctx },
       { disposition := .delivered tgt.endpoint, sgi := sgi? }) := by
  unfold timeoutFaultDeliverOnCore
  rw [hRes]
  simp only [hCall]

/-- The timeout delivery writes no release queue: the Call's capability half
writes none, and the staging and the fault record are no scheduler writes. -/
theorem timeoutFaultDeliverOnCore_replenishQueueOnCore (st : SystemState)
    (tid : SeLe4n.ThreadId) (f : Fault) (fctx : FaultContext) (c d : CoreId) :
    (timeoutFaultDeliverOnCore st tid f fctx c).1.scheduler.replenishQueueOnCore d =
      st.scheduler.replenishQueueOnCore d := by
  unfold timeoutFaultDeliverOnCore
  split
  · rfl
  · rename_i tgt _
    have hR := endpointCallWithCapsOnCore_replenishQueueOnCore tgt.endpoint tid
      (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c st d
    split
    · rename_i st' _ hCall
      rw [hCall] at hR; exact hR
    · rename_i st' _ hCall
      rw [hCall] at hR
      simp only [recordPendingFault_scheduler_eq, Architecture.stageWokenDelivery_scheduler_eq]
      exact hR

end SeLe4n.Kernel
