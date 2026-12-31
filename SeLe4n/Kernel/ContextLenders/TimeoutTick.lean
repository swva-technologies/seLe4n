-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.ContextLenders.Timer
import SeLe4n.Kernel.ContextLenders.Fault
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.TimeoutTick

/-! # The timer entry with the timeout fault keeps the lenders' flow

WS-SX SX69.1.  The tick's timeout arm charges the exhausted context and places
it on its release queue, which keeps every stack view; sends the fault to the
handler as a Call that lends nothing (seL4's `handleTimeout` passes
`canDonate = false`), whose rendezvous links one caller on a free reply
(`endpointCallWithCapsOnCore_preserves_lendingLabelsEqual`, reading the chain's
well-formedness at the charged state, which the charge keeps); then the woken
handler's frame and the fault record, which write thread records alone. -/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- The charged context keeps its stack head. -/
theorem timeoutChargedContext_scReply (now : UInt64) (sc : SchedContext) :
    (timeoutChargedContext now sc).scReply = sc.scReply :=
  (SchedContext.fields_of_refillsErased (timeoutChargedContext_refillsErased now sc)).2.2.2.2.2.2.2.1

/-- ...and its thread word. -/
theorem timeoutChargedContext_boundThreadCode (now : UInt64) (sc : SchedContext) :
    (timeoutChargedContext now sc).boundThreadCode = sc.boundThreadCode :=
  (SchedContext.fields_of_refillsErased (timeoutChargedContext_refillsErased now sc)).2.2.2.2.2.2.1

/-- **The timeout charge keeps the stack views**: a context rewritten keeping its
head, then placed on a release queue. -/
theorem LendersFrame.timeoutChargeState (st : SystemState) (c : CoreId) (scId : SchedContextId)
    (hInv : st.objects.invExt) : LendersFrame st (_root_.SeLe4n.Kernel.timeoutChargeState st c scId) := by
  unfold _root_.SeLe4n.Kernel.timeoutChargeState
  split
  · exact LendersFrame.refl hInv
  · rename_i sc hSc
    exact (LendersFrame.rewriteObject_schedContext hSc _ (timeoutChargedContext_scReply _ sc) _ hInv
      (timeoutChargedContext_boundThreadCode _ sc)).andThen fun h => LendersFrame.releasePlace _ c scId h

/-- A release-queue edit frames the donation chain: it writes a context's
release links alone. -/
theorem donationChainFrame_of_releaseLinks {st st' : SystemState}
    (h : st'.objectsAgreeOffReleaseLinks st) : donationChainFrame st st' := by
  have kL : ∀ o : Option KernelObject,
      replyStackLinks? (o.map KernelObject.withoutRelease) = replyStackLinks? o := by
    intro o; cases o with
    | none => rfl
    | some o => cases o <;> rfl
  have kH : ∀ o : Option KernelObject,
      schedContextStackHead? (o.map KernelObject.withoutRelease) = schedContextStackHead? o := by
    intro o; cases o with
    | none => rfl
    | some o => cases o <;> rfl
  refine ⟨fun x => by rw [← kL, ← kL st.objects[x]?, h x],
    fun x => by rw [← kH, ← kH st.objects[x]?, h x], fun x r' hR hC => ?_⟩
  have e := h x
  rw [hR] at e
  cases hP : st.objects[x]? with
  | none => rw [hP] at e; cases e
  | some o =>
    rw [hP] at e
    cases o <;> simp [KernelObject.withoutRelease] at e
    subst e
    exact ⟨_, rfl, hC⟩

/-- A context rewritten keeping its stack head frames the donation chain. -/
theorem donationChainFrame_rewriteObject_schedContext {st : SystemState} {scId : SchedContextId}
    {sc sc' : SchedContext} (hSc : st.getSchedContext? scId = some sc)
    (hR : sc'.scReply = sc.scReply) (hA : st.rewriteAdmissible scId.toObjId (.schedContext sc'))
    (hInv : st.objects.invExt) :
    donationChainFrame st (st.rewriteObject scId.toObjId (.schedContext sc') hA) := by
  have hx := (SystemState.getSchedContext?_eq_some_iff st scId sc).mp hSc
  refine ⟨fun k => ?_, fun k => ?_, fun k r' hR' hC => ?_⟩
  · by_cases e : scId.toObjId = k
    · subst e; rw [SystemState.rewriteObject_objects_self _ _ _ _ hInv, hx]; rfl
    · rw [SystemState.rewriteObject_objects_ne _ _ _ _ _ e hInv]
  · by_cases e : scId.toObjId = k
    · subst e
      rw [SystemState.rewriteObject_objects_self _ _ _ _ hInv, hx]
      simp only [schedContextStackHead?, hR]
    · rw [SystemState.rewriteObject_objects_ne _ _ _ _ _ e hInv]
  · by_cases e : scId.toObjId = k
    · subst e; rw [SystemState.rewriteObject_objects_self _ _ _ _ hInv] at hR'; cases hR'
    · rw [SystemState.rewriteObject_objects_ne _ _ _ _ _ e hInv] at hR'
      exact ⟨r', hR', hC⟩

/-- **The timeout charge frames the donation chain.** -/
theorem timeoutChargeState_donationChainFrame (st : SystemState) (c : CoreId)
    (scId : SchedContextId) (hInv : st.objects.invExt) :
    donationChainFrame st (timeoutChargeState st c scId) := by
  unfold timeoutChargeState
  split
  · exact donationChainFrame.refl _
  · rename_i sc hSc
    exact (donationChainFrame_rewriteObject_schedContext hSc (timeoutChargedContext_scReply _ sc) _
      hInv).trans (donationChainFrame_of_releaseLinks (replenishOnCore_agree _ c scId))

/-- **The timeout fault's delivery keeps the lenders' flow**: the charge, the
Call that lends nothing, the woken handler's frame and the fault record. -/
theorem LendersStage.timeoutTickDelivered {ctx : LabelingContext} {st st2 : SystemState}
    {c : CoreId} {tid : SeLe4n.ThreadId} {scId : SchedContextId}
    (h : timeoutTickDelivered? st c tid scId = some st2) (hInv : st.objects.invExt)
    (hChain : donationChainWellFormed st) : LendersStage ctx st st2 := by
  obtain ⟨f, fctx, tgt, st', summary, sgi?, -, hC, rfl⟩ := timeoutTickDelivered?_some h
  have F0 := LendersFrame.timeoutChargeState st c scId hInv
  have hCh0 := donationChainWellFormed_of_frame (timeoutChargeState_donationChainFrame st c scId hInv)
    hChain
  have h1 := endpointCallWithCapsOnCore_preserves_lendingLabelsEqual (ctx := ctx) tgt.endpoint tid
    (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c _ F0.invExt hCh0
  obtain ⟨-, hI1⟩ := endpointCallWithCapsOnCore_stepCovers c (endpointId := tgt.endpoint)
    (caller := tid) (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply)
    (executingCore := c) F0.invExt
  rw [hC] at h1 hI1
  dsimp only at h1 hI1
  have K2 := chainObjectsKept.stageWokenDelivery st'
    (((timeoutChargeState st c scId).getEndpoint? tgt.endpoint).bind (·.recvHead)) summary.capInfo hI1
  have hI2 := (stageWokenDelivery_keyFrame st'
    (((timeoutChargeState st c scId).getEndpoint? tgt.endpoint).bind (·.recvHead)) summary.capInfo
      hI1).2.2
  exact ((F0.stage.trans fun hF => h1 hF).trans (LendersStage.of_kept K2)).trans
    (LendersStage.of_kept (chainObjectsKept.recordPendingFault _ tid _ hI2))

/-- **The tick with the timeout fault keeps the lenders' flow**: the plain tick
keeps the stack views; the fault arm's delivery, the drain and the core's
successor. -/
theorem LendersStage.timerTickTimeoutOnCore {ctx : LabelingContext} (st : SystemState)
    (c : CoreId) (hInv : st.objects.invExt) (hChain : donationChainWellFormed st) :
    LendersStage ctx st (_root_.SeLe4n.Kernel.timerTickTimeoutOnCore ctx st c) := by
  rcases timerTickTimeoutOnCore_cases ctx st c with hE | ⟨tid, scId, st2, -, hT, hE⟩ <;> rw [hE]
  · exact (LendersFrame.timerTickOnCore st c hInv).stage
  · have hI2 := timeoutTickDelivered?_objects_invExt hT hInv
    have P := LendersFrame.processReplenishmentsDueOnCore st2 c st2.machine.timer hI2
    exact ((LendersStage.timeoutTickDelivered hT hInv hChain).trans P.stage).trans
      (LendersStage.of_kept (chainObjectsKept.scheduleLocalSuccessorFrom _ _ c P.invExt))

/-- **The per-core timer step with the timeout fault keeps the lenders' flow**:
the clock, the tick, the domain accounting. -/
theorem LendersStage.perCoreTimerTickTimeoutStep {ctx : LabelingContext} (st : SystemState)
    (coreId : UInt64) (hInv : st.objects.invExt) (hChain : donationChainWellFormed st) :
    LendersStage ctx st (_root_.SeLe4n.Kernel.perCoreTimerTickTimeoutStep ctx st coreId).1 := by
  by_cases hc : coreId.toNat < Concurrency.numCores
  · rw [perCoreTimerTickTimeoutStep_state ctx st coreId hc]
    have hClk : LendersFrame st (tickClockedState st ⟨coreId.toNat, hc⟩) :=
      LendersFrame.of_kept (chainObjectsKept.of_objects_eq (tickClockedState_objects _ _))
        (RecordsFrame.of_objects_eq hInv (tickClockedState_objects _ _)
          (by unfold tickClockedState; split <;> rfl) (by unfold tickClockedState; split <;> rfl))
    have hKCh : donationChainWellFormed (tickClockedState st ⟨coreId.toNat, hc⟩) :=
      donationChainWellFormed_of_frame
        ⟨fun x => by rw [tickClockedState_objects], fun x => by rw [tickClockedState_objects],
          fun x r' hR hC => ⟨r', by rw [tickClockedState_objects] at hR; exact hR, hC⟩⟩ hChain
    have T := LendersStage.timerTickTimeoutOnCore (ctx := ctx) _ ⟨coreId.toNat, hc⟩ hClk.invExt hKCh
    have hTI := timerTickTimeoutOnCore_objects_invExt ctx _ ⟨coreId.toNat, hc⟩ hClk.invExt
    exact (hClk.stage.trans T).trans
      (LendersFrame.scheduleDomainOnCore hTI (scheduleDomainOnCore_eq_state _ _)).stage
  · rw [perCoreTimerTickTimeoutStep_invalid_core ctx st coreId hc]
    exact LendersStage.refl _

/-- **The timer entry's committed state keeps the lenders' flow**: the trap-frame
save, the tick with its timeout fault, the residency settlement, the activation
and the ledger drains.  The fault's Call reads the chain's well-formedness at
the state the tick runs from, the saved one. -/
theorem perCoreTimerTickEntryState_lendersStage (ctx : LabelingContext) (coreId : UInt64)
    (frame : Option Architecture.InFlightContext) (st : SystemState) (hInv : st.objects.invExt)
    (hChain : donationChainWellFormed (Concurrency.saveCapturedTrapFrameAt st coreId frame)) :
    LendersStage ctx st (timerEntryState ctx coreId frame st) := by
  have F1 := RecordsFrame.saveCapturedTrapFrameAt st coreId frame hInv
  have T := LendersStage.perCoreTimerTickTimeoutStep (ctx := ctx) _ coreId F1.invExt hChain
  have hTI : (perCoreTimerTickTimeoutStep ctx
      (Concurrency.saveCapturedTrapFrameAt st coreId frame) coreId).1.objects.invExt := by
    by_cases hc : coreId.toNat < Concurrency.numCores
    · rw [perCoreTimerTickTimeoutStep_state ctx _ coreId hc]
      exact scheduleDomainOnCore_preserves_objects_invExt _ ⟨coreId.toNat, hc⟩ _
        (timerTickTimeoutOnCore_objects_invExt ctx _ ⟨coreId.toNat, hc⟩
          (by rw [tickClockedState_objects]; exact F1.invExt))
        (scheduleDomainOnCore_eq_state _ _)
    · rw [perCoreTimerTickTimeoutStep_invalid_core ctx _ coreId hc]; exact F1.invExt
  exact ((LendersStage.of_kept (chainObjectsKept.saveCapturedTrapFrameAt st coreId frame hInv)).trans
    T).trans (LendersStage.entryTail _ coreId hTI)

end SeLe4n.Kernel
