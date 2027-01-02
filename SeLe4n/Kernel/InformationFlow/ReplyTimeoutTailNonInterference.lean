-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.CallNonInterference
import SeLe4n.Kernel.InformationFlow.FaultFlow
import SeLe4n.Kernel.InformationFlow.TimeoutTickNonInterference
import SeLe4n.Kernel.InformationFlow.Invariant.FinaliseProjection
import SeLe4n.Kernel.QueueLabels.IpcReply
import SeLe4n.Kernel.MappingRecordStage.Ipc

/-!
# The reply's timeout tail is invisible

WS-SX SX69.2.  seL4's `doReplyTransfer` re-faults an answered thread whose
context's refill is not ready (`replyTimeoutTail`).  Every write it makes is
the hidden thread's or lands where the thread's label lands:

* the consumed-time clear writes the thread's own context, which carries the
  thread's label (`bindingLabelsEqual`);
* the deschedule removes the hidden thread from its run queue;
* the timeout fault's Call blocks the thread on its timeout handler's endpoint
  or wakes the handler, and the re-fault's gate (`timeoutHandlerAdmitted`,
  read before the clear and the deschedule, which leave the resolution alone)
  gives the thread the endpoint's label; a fault payload transfers no
  capability, so the Call is its rendezvous leg alone;
* the woken handler's frame is staged in place, and the fault record is the
  hidden thread's.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Model.SystemState
open SeLe4n.Kernel.Concurrency

section ReplyTimeoutTailProjection

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **The reply's timeout tail is invisible** at a hidden answered thread: the
consumed-time clear of its own context, its deschedule, and the timeout fault's
Call, staged frame and fault record. -/
theorem replyTimeoutTail_preserves_projection {c : CoreId} {st : SystemState}
    {t : SeLe4n.ThreadId} {a : Bool} (hValid : LabelingContextValid ctx)
    (hTH : threadObservable ctx observer t = false)
    (hQ : endpointQueueLabelsAgree ctx st) (hN : notificationLabelsAgree ctx st)
    (hA : endpointWaitersLabelsEqual ctx st) (hB : asidBindingsLabelled ctx st)
    (hLend : lendingLabelsEqual ctx st) (hK : st.bookkeepingAgrees)
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hRings : waitRingsConsistent st) :
    projectState ctx observer (_root_.SeLe4n.Kernel.replyTimeoutTail ctx c st t a) =
      projectState ctx observer st := by
  rcases _root_.SeLe4n.Kernel.replyTimeoutTail_shape ctx c st t a with
    h | ⟨scId, sc, f, fctx, hO, hS, h⟩ <;> rw [h]
  obtain ⟨-, hAdm, tcb, sc0, hT, -, hBd, -, -⟩ := replyTimeoutOutcome_refaults hO
  -- the context is the thread's own, so it carries the thread's label
  have hScHigh : objectObservable ctx observer scId.toObjId = false := by
    have hL := hLend.2.bound ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hBd
    unfold objectObservable
    unfold threadObservable at hTH
    rw [← hL]
    exact hTH
  have hP1 := (hiddenObjectsWrite.updateSchedContext (ctx := ctx) (observer := observer) st scId
    SchedContext.updateConsumed hInv hScHigh).projection
  have M1 : MappingStage True st (st.updateSchedContext scId SchedContext.updateConsumed) := by
    unfold SystemState.updateSchedContext
    split
    · have hRaw := (SystemState.getSchedContext?_eq_some_iff st scId sc).mp hS
      exact MappingStage.rewriteObject _ _ _
        (fun old hOld => by rw [hRaw] at hOld; cases hOld; rfl)
        (fun old hOld => by rw [hRaw] at hOld; cases hOld; rfl)
    · exact MappingStage.refl _
  generalize hX1 : st.updateSchedContext scId SchedContext.updateConsumed = X1 at hP1 M1
  have s1 : RunQueueStage st X1 := hX1 ▸ SystemState.updateConsumed_runQueueStage st scId
  have hA1 : objectsAgreeOffSchedContexts X1 st :=
    hX1 ▸ objectsAgreeOffSchedContexts.updateSchedContext' st scId _ hInv
  have F1 : RecordsFrame st X1 := hX1 ▸ RecordsFrame.updateSchedContext st scId _ hInv
  obtain ⟨i1, r1⟩ := s1.1 hInv hR
  have F2 := RecordsFrame.descheduleAtPlacement X1 t r1 i1
  have hP2 := descheduleAtPlacement_preserves_projection ctx observer X1 t hTH
  have M2 : MappingStage True X1 (descheduleAtPlacement X1 t) :=
    descheduleAtPlacement_mappingStage X1 t
  have hRL := descheduleAtPlacement_objectsAgreeOffRunLinks X1 t
  have hRings2 : waitRingsConsistent (descheduleAtPlacement X1 t) :=
    waitRingsConsistent_of_objectsAgreeOffRunLinks hRL
      (descheduleAtPlacement_objectsRunStep X1 t r1)
      (waitRingsConsistent_of_agreeOffSchedContexts hRings hA1)
  generalize descheduleAtPlacement X1 t = X2 at F2 hRL hRings2 hP2 M2
  have hGate : ∀ tgt, resolveTimeoutHandler X2 t = .ok tgt →
      endpointFlowGate ctx tgt.endpoint (ctx.threadLabelOf t)
        (ctx.endpointLabelOf tgt.endpoint) = true := by
    intro tgt hRT
    unfold timeoutHandlerAdmitted at hAdm
    rw [← hA1.resolveTimeoutHandler, ← resolveTimeoutHandler_of_agreeOffRunLinks hRL, hRT] at hAdm
    exact hAdm
  have F12 := (QueueLabelsFrame.of_frame F1).trans (QueueLabelsFrame.of_frame F2)
  obtain ⟨hA2, hN2, hQ2, -⟩ := F12.stage ⟨hA, hN, hQ, hB⟩
  have M12 := (M1.trans M2) hInv
  have hK2 : X2.bookkeepingAgrees := M12.2.2.1 hK
  have hIdx2 : objectIndexSetComplete X2 := fun oid hx => (hK2.indexSet oid).mpr hx
  have hBase : projectState ctx observer X2 = projectState ctx observer st := hP2.trans hP1
  rcases timeoutFaultDeliverOnCore_shape X2 t f fctx c with hx | ⟨tgt, hRT, hD'⟩
  · rw [hx]; exact hBase
  have hL := endpointFlowGate_implies_eq ctx tgt.endpoint _ _ (hGate tgt hRT)
  have hC := endpointCallWithCapsOnCore_fault_preserves_projection (ec := c)
    (f := f) (fctx := fctx) (badge := tgt.cap.badge) (linkReply := tgt.cap.canLinkReply)
    hValid hTH hL hQ2 hN2 hRings2 F12.invExt hIdx2
  obtain ⟨-, hI1⟩ := endpointCallWithCapsOnCore_stepCovers c (endpointId := tgt.endpoint)
    (caller := t) (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply)
    (executingCore := c) F12.invExt
  rcases hD' with ⟨st', e, hc, hx'⟩ | ⟨st', sm, sg, hc, hx'⟩ <;> rw [hx'] <;>
    rw [hc] at hC hI1 <;> dsimp only at hC hI1
  · exact hC.trans hBase
  -- The woken handler, the receive queue's head, carries the endpoint's label,
  -- which the gate made the thread's: hidden with the thread.
  have hWoken : ∀ w, (X2.getEndpoint? tgt.endpoint).bind (·.recvHead) = some w →
      objectObservable ctx observer w.toObjId = false := by
    intro w hw
    obtain ⟨ep, hEp, hHead⟩ := Option.bind_eq_some_iff.mp hw
    have hEnds := hQ2 tgt.endpoint _ ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp)
    simp only [endpointQueueEntryLabelsAgree] at hEnds
    exact hValid.coherenceImpliesObjectHigh observer w (threadHigh_of_labelEq ((hEnds w (by
      simp only [Endpoint.recvHead] at hHead
      split at hHead <;> first | exact hHead | cases hHead)).trans hL.symm) hTH)
  have hI2 := (stageWokenDelivery_keyFrame st'
    ((X2.getEndpoint? tgt.endpoint).bind (·.recvHead)) sm.capInfo hI1).2.2
  rw [recordPendingFault_preserves_projection ctx observer _ t _
      (hValid.coherenceImpliesObjectHigh observer t hTH) hI2,
    stageWokenDelivery_preserves_projection ctx observer st' _ _ hWoken hI1]
  exact hC.trans hBase

end ReplyTimeoutTailProjection

end SeLe4n.Kernel
