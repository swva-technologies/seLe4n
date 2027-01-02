-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.ReplyTimeoutTail
import SeLe4n.Kernel.IPC.Invariant.FaultPreservation

/-! # The reply's timeout tail keeps the IPC bundle

WS-SX SX69.2.  The re-fault clears the answered thread's context's consumed
time (a context rewrite keeping its bound thread), deschedules the thread (a
run-queue removal) and sends the timeout fault as a Call from a thread that is
`.ready` — the re-fault fires only on a runnable thread, and neither the clear
nor the deschedule writes an IPC state — so the Call's bundle theorem applies,
read with the rings, which the clear and the deschedule keep; the woken
handler's frame and the fault record keep the bundle. -/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Model.SystemState
open SeLe4n.Kernel.Concurrency (CoreId)

/-- **The reply's timeout tail keeps the IPC bundle.** -/
theorem replyTimeoutTail_preserves_ipcInvariantFull (ctx : LabelingContext) (c : CoreId)
    (st : SystemState) (t : SeLe4n.ThreadId) (a : Bool) (hInv : ipcInvariantFull st)
    (hObjInv : st.objects.invExt) (hR : st.runQueueRefined) (hRings : waitRingsConsistent st) :
    ipcInvariantFull (replyTimeoutTail ctx c st t a) := by
  rcases replyTimeoutTail_shape ctx c st t a with h | ⟨scId, sc, f, fctx, hO, -, h⟩ <;> rw [h]
  · exact hInv
  obtain ⟨tcb, hT, hReady, -⟩ := replyTimeoutOutcome_refaults_runnable hO
  have hI1 := updateSchedContext_boundKept_preserves_ipcInvariantFull st scId
    SchedContext.updateConsumed hObjInv hInv (fun _ => rfl)
  generalize hX1 : st.updateSchedContext scId SchedContext.updateConsumed = X1 at hI1
  have s1 : RunQueueStage st X1 := hX1 ▸ SystemState.updateConsumed_runQueueStage st scId
  have hA1 : objectsAgreeOffSchedContexts X1 st :=
    hX1 ▸ objectsAgreeOffSchedContexts.updateSchedContext' st scId _ hObjInv
  obtain ⟨i1, r1⟩ := s1.1 hObjInv hR
  have hI2 : ipcInvariantFull (descheduleAtPlacement X1 t) := by
    unfold descheduleAtPlacement
    exact descheduleAt_preserves_ipcInvariantFull X1 t _ hI1
  have i2 := descheduleAtPlacement_preserves_objects_invExt X1 t i1
  have hRL := descheduleAtPlacement_objectsAgreeOffRunLinks X1 t
  have hRings2 : waitRingsConsistent (descheduleAtPlacement X1 t) :=
    waitRingsConsistent_of_objectsAgreeOffRunLinks hRL
      (descheduleAtPlacement_objectsRunStep X1 t r1)
      (waitRingsConsistent_of_agreeOffSchedContexts hRings hA1)
  have hT1 : X1.getTcb? t = some tcb := by rw [hA1.getTcb?]; exact hT
  obtain ⟨tcb2, hT2, e2⟩ := hRL.getTcb?_some hT1
  have hReady2 : tcb2.ipcState = .ready := by
    rw [TCB.proj_eq_of_withoutRunLinks_eq TCB.ipcState e2]; exact hReady
  generalize descheduleAtPlacement X1 t = X2 at hI2 i2 hRL hRings2 hT2
  have hNotRecv : ∀ (x : TCB), X2.getTcb? t = some x → ∀ ep, x.ipcState ≠ .blockedOnReceive ep := by
    intro x hx ep; rw [hT2] at hx; cases hx; rw [hReady2]; exact fun h => by cases h
  have hNotReply : ∀ (x : TCB), X2.getTcb? t = some x → ∀ ep, x.ipcState ≠ .blockedOnReply ep := by
    intro x hx ep; rw [hT2] at hx; cases hx; rw [hReady2]; exact fun h => by cases h
  rcases timeoutFaultDeliverOnCore_shape X2 t f fctx c with hx | ⟨tgt, -, hD⟩
  · rw [hx]; exact hI2
  have hC := endpointCallWithCapsOnCore_preserves_ipcInvariantFull tgt.endpoint t
    (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c X2 hI2 i2 hRings2 hNotRecv hNotReply
  have hCI := endpointCallWithCapsOnCore_preserves_objects_invExt tgt.endpoint t
    (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c X2 i2
  rcases hD with ⟨st', e, hc, hx⟩ | ⟨st', sm, sg, hc, hx⟩ <;> rw [hx] <;>
    rw [hc] at hC hCI <;> dsimp only at hC hCI
  · exact hC
  exact recordPendingFault_preserves_ipcInvariantFull _ t _
    (stageWokenDelivery_preserves_objects_invExt st' _ _ hCI)
    (stageWokenDelivery_preserves_ipcInvariantFull st' _ _ hCI hC)

end SeLe4n.Kernel
