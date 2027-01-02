-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.ReplyTimeoutTail
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.BlockedNotResident

/-!
# WS-SX SX69.2 — the reply's re-fault blocks only the answered thread

The readiness half of the re-fault's frame: the Call from a thread no core runs
blocks that thread alone, and so does the timeout delivery and the re-fault.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Model.SystemState (RunQueueStage)
open SeLe4n.Kernel.Concurrency (CoreId SgiKind numCores)

/-- **The cross-core call of a thread no core runs blocks only the caller.** -/
theorem endpointCallOnCore_unplaced_readyKeptStage (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload) (c : CoreId)
    (st : SystemState) (hHeads : endpointHeadsWakeable st) (hRings : waitRingsConsistent st)
    (hU : ∀ x, st.objects[caller.toObjId]? = some (.tcb x) → numCores ≤ x.runCoreCode) :
    readyKeptStage (· = caller) st (endpointCallOnCore endpointId caller payload c st).1 := by
  unfold endpointCallOnCore
  split
  · rename_i ep hEp
    split
    · rename_i r hHead
      split
      · split
        · exact .refl _
        · rename_i receiver tcb st1 hPop
          split
          · exact .refl _
          · rename_i st2 hS2
            have hN : st2.currentNowhere receiver := (hHeads.popped hPop).of_scheduler_eq
              (storeTcbIpcStateAndMessage_scheduler_eq _ _ _ _ _ hS2)
            split
            · exact .refl _
            · rename_i st4 hS4
              split
              · exact .refl _
              · rename_i st5 hS5
                have P := ((endpointQueuePopHead_runQueueStage hPop hRings).trans
                  (storeTcbIpcStateAndMessage_runQueueStage hS2 rfl)).then_wake c hN
                  (hHeads.popped_blocked hPop)
                obtain ⟨tcb4, hL4, hSt4⟩ := modifyTcb_ok_decompose hS4
                have hLS := SystemState.RunQueueLinkStage.storeObject_keepsLinks hSt4
                  (getTcb?_of_lookupTcb _ caller tcb4 hL4) (fun _ => rfl) rfl
                have L5 := linkServerStashedReply_runQueueStage hS5
                have R := SystemState.RunQueueStage.runDescheduleOnCore st5 c caller
                exact (readyKeptStage.of_stage P).trans P.1
                  ((storeTcbIpcStateAndMessage_readyKeptStage hS4).trans hLS
                  ((readyKeptStage.of_stage L5).trans L5.1 (readyKeptStage.of_stage R)))
      · split
        · exact .refl _
        · rename_i receiver tcb st1 hPop
          split
          · exact .refl _
          · rename_i st2 hS2
            split
            · exact .refl _
            have hN : st2.currentNowhere receiver := (hHeads.popped hPop).of_scheduler_eq
              (storeTcbReceiveComplete_scheduler_eq _ _ _ _ hS2)
            have P := ((endpointQueuePopHead_runQueueStage hPop hRings).trans
              (storeTcbReceiveComplete_runQueueStage hS2)).then_wake c hN
              (hHeads.popped_blocked hPop)
            have D := SystemState.RunQueueStage.runDescheduleOnCore (wakeThread st2 receiver c).1 c caller
            exact (readyKeptStage.of_stage P).trans P.1
              ((readyKeptStage.of_stage D).trans D.1
                (fun hI _ => readyKeptExcept_updateTcb _ caller _ hI (fun _ h => h)))
    · split
      · exact .refl _
      · rename_i st1 hE
        split
        · exact .refl _
        · rename_i st2 hS2
          have E1 := endpointQueueEnqueue_runQueueStage hE hRings hU
          obtain ⟨tcb2, hL2, hSt2⟩ := modifyTcb_ok_decompose hS2
          have hLS := SystemState.RunQueueLinkStage.storeObject_keepsLinks hSt2
            (getTcb?_of_lookupTcb _ caller tcb2 hL2) (fun _ => rfl) rfl
          have R := SystemState.RunQueueStage.runDescheduleOnCore st2 c caller
          exact (readyKeptStage.of_stage E1).trans E1.1
            ((storeTcbIpcStateAndMessage_readyKeptStage hS2).trans hLS
            ((readyKeptStage.of_stage R).trans R.1
            (readyKeptStage.of_stage (recordSendCap_runQueueStage _ caller _ _ _))))
  · split <;> exact .refl _

/-- ...and with its capability half. -/
theorem endpointCallWithCapsOnCore_unplaced_readyKeptStage (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload) (c : CoreId)
    (st : SystemState) (hHeads : endpointHeadsWakeable st) (hRings : waitRingsConsistent st)
    (hU : ∀ x, st.objects[caller.toObjId]? = some (.tcb x) → numCores ≤ x.runCoreCode)
    (s0 : SystemState.RunQueueEntryStage st (endpointCallOnCore endpointId caller payload c st).1) :
    readyKeptStage (· = caller) st
      (endpointCallWithCapsOnCore endpointId caller payload c st).1 := by
  have r0 := endpointCallOnCore_unplaced_readyKeptStage endpointId caller payload c st
    hHeads hRings hU
  unfold endpointCallWithCapsOnCore
  generalize endpointCallOnCore endpointId caller payload c st = r at s0 r0 ⊢
  obtain ⟨st1, r⟩ := r
  cases r with
  | error e => exact r0
  | ok sgi =>
    dsimp only
    repeat' split
    all_goals first
      | exact r0
      | (rename_i hU; exact r0.trans s0.1 (.of_stage (receiveTransferCaps_runQueueStage hU)))

/-- ...and blocks only what its Call blocks. -/
theorem timeoutFaultDeliverOnCore_readyKeptStage (st : SystemState) (t : SeLe4n.ThreadId)
    (f : Fault) (fctx : FaultContext) (c : CoreId)
    (hCall : ∀ ep payload, SystemState.RunQueueEntryStage st
      (endpointCallWithCapsOnCore ep t payload c st).1 ∧
      readyKeptStage (· = t) st (endpointCallWithCapsOnCore ep t payload c st).1) :
    readyKeptStage (· = t) st (timeoutFaultDeliverOnCore st t f fctx c).1 := by
  unfold timeoutFaultDeliverOnCore
  split
  · exact .refl _
  · rename_i tgt _
    have h := hCall tgt.endpoint (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply)
    generalize endpointCallWithCapsOnCore tgt.endpoint t
      (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c st = r at h ⊢
    obtain ⟨st', r⟩ := r
    cases r with
    | error e => exact h.2
    | ok x =>
      exact h.2.trans h.1.1 (.of_stage ((stageWokenDelivery_runQueueStage _ _ _).trans
        (recordPendingFault_runQueueStage _ _ _)))

/-- **The re-fault blocks only the answered thread.** -/
theorem replyTimeoutRefault_readyKeptStage (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (scId : SchedContextId)
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hHeads : endpointHeadsWakeable st) (hRings : waitRingsConsistent st)
    (hRdy : st.readyOrAbsent t) (hAct : st.activeAt t) (hNI : isIdleThreadId t = false) :
    readyKeptStage (· = t) st (replyTimeoutRefault st c t scId) := by
  unfold replyTimeoutRefault
  split
  · exact .refl _
  · rename_i sc hS
    dsimp only
    generalize hX1 : st.updateSchedContext scId SchedContext.updateConsumed = X1
    have s1 : RunQueueStage st X1 := hX1 ▸ SystemState.updateConsumed_runQueueStage st scId
    have hA1 : objectsAgreeOffSchedContexts X1 st :=
      hX1 ▸ objectsAgreeOffSchedContexts.updateSchedContext' st scId _ hInv
    have hC1 : ∀ d, X1.scheduler.currentOnCore d = st.scheduler.currentOnCore d := fun d => by
      rw [← hX1, SystemState.updateSchedContext_scheduler]
    obtain ⟨i1, r1⟩ := s1.1 hInv hR
    have d1 := s1.2.1 none hInv hR r1 hD
    have s2 : RunQueueStage X1 (descheduleAtPlacement X1 t) := descheduleAt_runQueueStage X1 t _
    generalize hX2 : descheduleAtPlacement X1 t = X2 at s2
    have hP : placedCoreOf? X2 t = none := hX2 ▸ descheduleAtPlacement_unplaced X1 t
      (currentDequeuedUnique.placedOnce d1 t)
    have hNQ2 : ∀ c, X2.queuedOn c t = false := fun c => ((placedCoreOf?_none_iff X2 t).mp hP c).1
    have hNC2 : X2.currentNowhere t := fun c => ((placedCoreOf?_none_iff X2 t).mp hP c).2
    have hHeads2 : endpointHeadsWakeable X2 := hX2 ▸ endpointHeadsWakeable_descheduleAtPlacement t
      (endpointHeadsWakeable_of_agreeOffSchedContexts hHeads hA1 hC1)
    have hRings2 : waitRingsConsistent X2 := hX2 ▸ waitRingsConsistent_of_objectsAgreeOffRunLinks
      (descheduleAtPlacement_objectsAgreeOffRunLinks X1 t)
      (descheduleAtPlacement_objectsRunStep X1 t r1)
      (waitRingsConsistent_of_agreeOffSchedContexts hRings hA1)
    have hM := (s1.trans s2).mono hInv hR
    have hU2 := fun x hx => unqueued_of_queuedNowhere hNQ2 (x := x) hx
    exact (readyKeptStage.of_stage (s1.trans s2)).trans (s1.trans s2).1
      (timeoutFaultDeliverOnCore_readyKeptStage X2 t _ _ c fun ep payload =>
        have e0 := endpointCallOnCore_unplaced_runQueueEntryStage ep t payload c X2 hHeads2
          hRings2 hU2 hNC2 (fun _ _ => hNQ2) (hM.readyOrAbsent hRdy) (hM.activeAt hAct) hNI
        ⟨endpointCallWithCapsOnCore_unplaced_runQueueEntryStage ep t payload c X2 hHeads2
          hRings2 hU2 hNC2 (fun _ _ => hNQ2) (hM.readyOrAbsent hRdy) (hM.activeAt hAct) hNI,
         endpointCallWithCapsOnCore_unplaced_readyKeptStage ep t payload c X2 hHeads2
          hRings2 hU2 e0⟩)

/-- WS-SX SX69.2: **the tail blocks only the answered thread**: a re-fault
blocks it on its timeout handler's endpoint, and otherwise nothing moves. -/
theorem replyTimeoutTail_readyKeptStage (ctx : LabelingContext) (c : CoreId)
    (st : SystemState) (t : SeLe4n.ThreadId) (a : Bool)
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hHeads : endpointHeadsWakeable st) (hRings : waitRingsConsistent st)
    (hNI : isIdleThreadId t = false) :
    readyKeptStage (· = t) st (replyTimeoutTail ctx c st t a) := by
  unfold replyTimeoutTail
  split
  · rename_i scId hO
    obtain ⟨tcb, hT, hRdy, hAct⟩ := replyTimeoutOutcome_refaults_runnable hO
    exact replyTimeoutRefault_readyKeptStage st c t scId hInv hR hD hHeads hRings
      (fun x hx => by rw [hT] at hx; cases hx; exact hRdy) ⟨tcb, hT, hAct⟩ hNI
  · exact .refl _
  · exact .refl _

end SeLe4n.Kernel
