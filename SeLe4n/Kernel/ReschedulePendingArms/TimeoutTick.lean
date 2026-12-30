-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.ReschedulePendingArms.Tick
import SeLe4n.Kernel.ReschedulePendingArms.Entry
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.TimeoutTick

/-!
# The timeout-fault tick covers its reschedule flags

WS-SX SX69.1.  The tick's timeout arm (`timerTickTimeoutOnCore`) charges the
used-up context, places it on core `c`'s release queue, sends the fault to the
timeout handler without lending the context, drains core `c`'s due refills and
chooses core `c`'s successor.  Each of these covers (`stepCovers`): the charge
writes one context, which only its bound thread — core `c`'s current thread, on
no run queue — reads; the placement writes release links alone; the Call, the
staged frame and the recorded fault cover as every fault delivery does; the
drain covers under the binding pair, which the arm keeps (the Call writes no
context and moves no binding); the successor is core `c`'s own scheduling point.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId SgiKind numCores)

/-! ### No context is written by the fault Call -/

/-- The receive-completing store writes one thread, no context. -/
theorem storeTcbReceiveComplete_getSchedContext? {st st' : SystemState} {tid : SeLe4n.ThreadId}
    {msg : Option IpcMessage} (hInv : st.objects.invExt)
    (h : storeTcbReceiveComplete st tid msg = .ok st') (s : SchedContextId) :
    st'.getSchedContext? s = st.getSchedContext? s := by
  unfold storeTcbReceiveComplete at h
  obtain ⟨tcb, hL, hS⟩ := modifyTcb_ok_decompose h
  exact storeObject_tcb_getSchedContext?_eq st st' tid tcb _ s
    ((SystemState.getTcb?_eq_some_iff st tid tcb).mpr (lookupTcb_some_objects st tid tcb hL))
    hInv hS

/-- The server-first link stores a reply object and two threads, no context. -/
theorem linkServerStashedReply_getSchedContext? {st st' : SystemState}
    {caller server : SeLe4n.ThreadId} (hInv : st.objects.invExt)
    (h : SystemState.linkServerStashedReply caller server st = .ok ((), st'))
    (s : SchedContextId) : st'.getSchedContext? s = st.getSchedContext? s := by
  replace h := SystemState.linkServerStashedReply_core h
  unfold SystemState.linkServerStashedReplyCore at h
  split at h
  · cases h
  · rename_i rid _
    cases hL : SystemState.linkCallerReply caller rid st with
    | error e => rw [hL] at h; cases h
    | ok p =>
      obtain ⟨_, st1⟩ := p
      rw [hL] at h
      simp only at h
      have h1 := linkCallerReply_getSchedContext?_eq st st1 caller rid s hInv hL
      have hI1 := linkCallerReply_preserves_objects_invExt st st1 caller rid hInv hL
      split at h
      · cases h; exact h1
      · rename_i sTcb hT
        exact (storeObject_tcb_getSchedContext?_eq st1 st' server sTcb _ s hT hI1 h).trans h1

/-- **The Call writes no scheduling context**: its stores are endpoints,
threads and reply objects, and its run-queue moves write run links. -/
theorem endpointCallOnCore_getSchedContext? (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload) (ec : CoreId) (st : SystemState)
    (hInv : st.objects.invExt) (s : SchedContextId) :
    (endpointCallOnCore endpointId caller payload ec st).1.getSchedContext? s =
      st.getSchedContext? s := by
  unfold endpointCallOnCore
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> rfl
  | some ep =>
    simp only
    cases hHead : ep.recvHead with
    | none =>
      simp only
      cases hEnq : endpointQueueEnqueue endpointId false caller st with
      | error e => rfl
      | ok st1 =>
        simp only
        have h1 := endpointQueueEnqueue_getSchedContext?_eq endpointId false caller st st1 s hInv hEnq
        have hI1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st1 hInv hEnq
        cases hMsg : storeTcbIpcStateAndMessage st1 caller (.blockedOnCall endpointId) none with
        | error e => rfl
        | ok st2 =>
          simp only
          have h2 := storeTcbIpcStateAndMessage_getSchedContext?_eq st1 st2 caller _ _ s hI1 hMsg
          rw [((recordSendCap_objectsAgreeOffRunLinks _ caller _ _ _).getSchedContext? s),
            ((removeRunnableOnCore_objectsAgreeOffRunLinks st2 caller ec).getSchedContext? s), h2, h1]
    | some rHd =>
      simp only
      split
      · cases hPop : endpointQueuePopHead endpointId true st with
        | error e => rfl
        | ok pair =>
          obtain ⟨r, rt, st1⟩ := pair
          simp only
          have h1 := endpointQueuePopHead_getSchedContext?_eq endpointId true st st1 r rt s hInv hPop
          have hI1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st st1 r rt hInv hPop
          cases hMsg : storeTcbIpcStateAndMessage st1 r .ready
              (some (sendPayloadMessage st caller payload)) with
          | error e => rfl
          | ok st2 =>
            simp only
            have h2 := storeTcbIpcStateAndMessage_getSchedContext?_eq st1 st2 r _ _ s hI1 hMsg
            have hI2 := storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2 r _ _ hI1 hMsg
            have hW : (wakeThread st2 r ec).1.getSchedContext? s = st2.getSchedContext? s :=
              enqueueRunnableOnCore_getSchedContext? st2 _ r hI2 s
            have hIW := wakeThread_preserves_objects_invExt st2 r ec hI2
            cases hCS : storeTcbIpcStateAndMessage (wakeThread st2 r ec).1 caller
                (.blockedOnReply endpointId) none with
            | error e => rfl
            | ok st4 =>
              simp only
              have h4 := storeTcbIpcStateAndMessage_getSchedContext?_eq _ st4 caller _ _ s hIW hCS
              have hI4 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ st4 caller _ _ hIW hCS
              cases hLink : SystemState.linkServerStashedReply caller r st4 with
              | error e => rfl
              | ok pL =>
                obtain ⟨_, st5⟩ := pL
                simp only
                rw [((removeRunnableOnCore_objectsAgreeOffRunLinks st5 caller ec).getSchedContext? s),
                  linkServerStashedReply_getSchedContext? hI4 hLink, h4, hW, h2, h1]
      · cases hPop : endpointQueuePopHead endpointId true st with
        | error e => rfl
        | ok pair =>
          obtain ⟨r, rt, st1⟩ := pair
          simp only
          have h1 := endpointQueuePopHead_getSchedContext?_eq endpointId true st st1 r rt s hInv hPop
          have hI1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st st1 r rt hInv hPop
          cases hMsg : storeTcbReceiveComplete st1 r (some (sendPayloadMessage st caller payload)) with
          | error e => rfl
          | ok st2 =>
            simp only
            have h2 := storeTcbReceiveComplete_getSchedContext? hI1 hMsg s
            have hI2 := storeTcbReceiveComplete_preserves_objects_invExt _ st2 r _ hI1 hMsg
            cases hCl : lookupTcb st caller with
            | none => rfl
            | some _ =>
              simp only
              have hIW := wakeThread_preserves_objects_invExt st2 r ec hI2
              rw [SystemState.updateTcb_getSchedContext? _ _ _
                  (removeRunnableOnCore_objects_invExt _ _ _ hIW),
                ((removeRunnableOnCore_objectsAgreeOffRunLinks _ caller ec).getSchedContext? s)]
              show (enqueueRunnableOnCore st2 _ r).getSchedContext? s = _
              rw [enqueueRunnableOnCore_getSchedContext? st2 _ r hI2 s, h2, h1]

/-- ...and nor does the capability half after it. -/
theorem endpointCallWithCapsOnCore_getSchedContext? (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload) (ec : CoreId) (st : SystemState)
    (hInv : st.objects.invExt) (s : SchedContextId) :
    (endpointCallWithCapsOnCore endpointId caller payload ec st).1.getSchedContext? s =
      st.getSchedContext? s := by
  have h0 := endpointCallOnCore_getSchedContext? endpointId caller payload ec st hInv s
  have hI0 := endpointCallOnCore_preserves_objects_invExt endpointId caller payload ec st hInv
  unfold endpointCallWithCapsOnCore
  generalize endpointCallOnCore endpointId caller payload ec st = r at h0 hI0
  obtain ⟨st1, res⟩ := r
  cases res with
  | error _ => exact h0
  | ok sgi =>
    dsimp only
    split
    · exact h0
    · split
      · split
        · exact h0
        · rename_i hT
          exact (receiveTransferCaps_getSchedContext?_eq s hI0 hT).trans h0
      · exact h0

/-- The woken handler's staged frame writes one thread's registers. -/
theorem stageWokenDelivery_getSchedContext? (st : SystemState) (w? : Option SeLe4n.ThreadId)
    (n : Nat) (hInv : st.objects.invExt) (s : SchedContextId) :
    (Architecture.stageWokenDelivery st w? n).getSchedContext? s = st.getSchedContext? s := by
  unfold Architecture.stageWokenDelivery
  split
  · unfold Architecture.stageDeliveredMessage
    split
    · split
      · split
        · show (Architecture.writeDeliveredFrameToTcb st _ _).getSchedContext? s = _
          exact SystemState.updateTcb_getSchedContext? _ _ _ hInv s
        · rfl
      · rfl
    · rfl
  · rfl

/-- ...and no binding. -/
theorem stageWokenDelivery_bindingsAgree (st : SystemState) (w? : Option SeLe4n.ThreadId)
    (n : Nat) (hInv : st.objects.invExt) :
    bindingsAgree (Architecture.stageWokenDelivery st w? n) st := by
  unfold Architecture.stageWokenDelivery
  split
  · unfold Architecture.stageDeliveredMessage
    split
    · split
      · split
        · exact bindingsAgree.updateTcb hInv (fun _ => rfl)
        · exact bindingsAgree.refl _
      · exact bindingsAgree.refl _
    · exact bindingsAgree.refl _
  · exact bindingsAgree.refl _

/-- **The binding pair across a step that moves no binding back and writes no
context.** -/
theorem schedContextBindingBidirectional.of_backFrame {pre post : SystemState}
    (h : schedContextBindingBidirectional pre) (hT : sameSchedContextBindings pre post)
    (hS : ∀ s, post.getSchedContext? s = pre.getSchedContext? s) :
    schedContextBindingBidirectional post := by
  intro t tcb' s hT' hb
  obtain ⟨tcb, h0, e⟩ := hT t tcb' hT'
  obtain ⟨sc, hsc, hbt⟩ := h t tcb s h0 (by rw [e]; exact hb)
  have hP := hS s
  rw [(SystemState.getSchedContext?_eq_some_iff pre s sc).mpr hsc] at hP
  exact ⟨sc, (SystemState.getSchedContext?_eq_some_iff post s sc).mp hP, hbt⟩

/-- The binding pair across a step that moves no binding and writes no context. -/
theorem schedContextBindingBidirectional.of_bindingsCtx {pre post : SystemState}
    (h : schedContextBindingBidirectional pre) (hB : bindingsAgree post pre)
    (hS : ∀ s, post.getSchedContext? s = pre.getSchedContext? s) :
    schedContextBindingBidirectional post :=
  h.of_bindings hB (fun s => by rw [hS s])

/-! ### The charge -/

/-- **The charge and placement cover**: the context's rewrite moves only its
bound thread's eligibility, and that thread — core `c`'s current one — is on no
unflagged remote queue (`hAway`); the placement writes release links alone. -/
theorem timeoutChargeState_stepCovers (st : SystemState) (c : CoreId) (scId : SchedContextId)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (hTcb : st.getTcb? tid = some tcb)
    (hBind : tcb.schedContextBinding.scId? = some scId)
    (hInv : st.objects.invExt) (hBi : schedContextBindingBidirectional st)
    (hAway : ∀ c', c' ≠ c → st.scheduler.reschedulePendingOnCore c' = false →
      st.queuedOn c' tid = false) :
    stepCovers c st (timeoutChargeState st c scId) := by
  cases hSc : st.getSchedContext? scId with
  | none => unfold timeoutChargeState; split
            · exact stepCovers_refl c st
            · rename_i h; rw [hSc] at h; cases h
  | some sc =>
    rw [timeoutChargeState_of_some hSc]
    have hTRaw := (SystemState.getTcb?_eq_some_iff st tid tcb).mp hTcb
    have hScRaw := (SystemState.getSchedContext?_eq_some_iff st scId sc).mp hSc
    have hAdm := SystemState.rewriteAdmissible_schedContext hSc
      (timeoutChargedContext st.machine.timer sc)
    have hAt := SystemState.rewriteObject_objects_self st scId.toObjId _ hAdm hInv
    have hNe : ∀ oid, scId.toObjId ≠ oid →
        (st.rewriteObject scId.toObjId _ hAdm).objects[oid]? = st.objects[oid]? :=
      fun oid h => SystemState.rewriteObject_objects_ne st scId.toObjId oid _ hAdm h hInv
    have hNoRead : ∀ t, t ≠ tid → ∀ tcb', st.getTcb? t = some tcb' →
        tcb'.schedContextBinding.scId? ≠ some scId := by
      intro t ht tcb' hT' hB'
      obtain ⟨sc1, h1, hb1⟩ := hBi t tcb' scId ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT') hB'
      obtain ⟨sc2, h2, hb2⟩ := hBi tid tcb scId hTRaw hBind
      rw [hScRaw] at h1 h2
      cases h1; cases h2
      rw [hb1] at hb2
      exact ht (Option.some.inj hb2)
    have hQ : ∀ c' t, (st.rewriteObject scId.toObjId _ hAdm).queuedOn c' t = st.queuedOn c' t :=
      fun c' t => (SystemState.RunCoresAgree.rewriteObject_not_tcb hAdm hInv
        (fun t h => by rw [hScRaw] at h; cases h) (fun t h => by cases h)).queuedOn c' t
    have hKeys : ∀ t, schedKeyView (st.rewriteObject scId.toObjId _ hAdm) t = schedKeyView st t :=
      fun t => schedKeyView_eq_of_scSlotWrite (fun oid h => by rw [hNe oid (Ne.symm h)]) hScRaw hAt
    refine stepCovers_trans ⟨reschedulePendingCovers_of_keysKept hKeys
        (fun c' hc' hFl t ht => ?_) (fun c' _ => Or.inr ⟨fun t ht => by rwa [hQ] at ht, rfl⟩),
      reschedulePendingMonotone_of_scheduler_eq rfl, currentKeptOffCore_of_eq fun _ _ => rfl,
      residentKeptOffCore_of_eq rfl, banksKeptOffCore_of_eq rfl,
      (tcbsKept.of_views hKeys).residentTcbKept, fpOwnerKeptOffCore_of_eq rfl⟩
      (releasePlace_stepCovers c _ c scId)
    rw [hQ] at ht
    by_cases hT : t = tid
    · subst hT; rw [hAway c' hc' hFl] at ht; cases ht
    · exact candidacyNotGained_of_eq (budgetEligibleView_eq_of_scSlotWrite
        (fun oid h => by rw [hNe oid (Ne.symm h)]) hScRaw hAt (hNoRead t hT)).symm

/-- **The charge keeps the binding pair**: the context keeps its bound thread and
no thread's binding moves; the placement writes release links. -/
theorem timeoutChargeState_bidirectional (st : SystemState) (c : CoreId) (scId : SchedContextId)
    (hInv : st.objects.invExt) (hBi : schedContextBindingBidirectional st) :
    schedContextBindingBidirectional (timeoutChargeState st c scId) := by
  cases hSc : st.getSchedContext? scId with
  | none => unfold timeoutChargeState; split
            · exact hBi
            · rename_i h; rw [hSc] at h; cases h
  | some sc =>
    rw [timeoutChargeState_of_some hSc]
    refine schedContextBindingBidirectional_of_agreeOffReleaseLinks
      (SystemState.releasePlace_agree _ c scId) (hBi.of_bindings (fun t => ?_) (fun s => ?_))
    · rw [SystemState.rewriteObject_schedContext_getTcb? _ _ _ _ hInv]
    · by_cases hs : scId = s
      · subst hs
        rw [SystemState.rewriteObject_schedContext_getSchedContext?_self _ _ _ _ hInv, hSc]
        simp only [Option.map_some, timeoutChargedContext_boundThread]
      · rw [SystemState.rewriteObject_getSchedContext?_ne _ _ _ _ hInv _
          (fun h => hs (SeLe4n.SchedContextId.toObjId_injective _ _ h))]

/-! ### The delivery -/

/-- **A delivered timeout fault covers and keeps the binding pair**: the charge
and placement, the Call that lends nothing, the woken handler's frame staged and
the fault recorded. -/
theorem timeoutTickDelivered?_stepCovers {st st2 : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} {scId : SchedContextId} {tcb : TCB}
    (h : timeoutTickDelivered? st c tid scId = some st2)
    (hTcb : st.getTcb? tid = some tcb) (hBind : tcb.schedContextBinding.scId? = some scId)
    (hInv : st.objects.invExt) (hBi : schedContextBindingBidirectional st)
    (hAway : ∀ c', c' ≠ c → st.scheduler.reschedulePendingOnCore c' = false →
      st.queuedOn c' tid = false) :
    stepCovers c st st2 ∧ st2.objects.invExt ∧ schedContextBindingBidirectional st2 := by
  obtain ⟨f, fctx, tgt, st', summary, sgi?, -, hC, rfl⟩ := timeoutTickDelivered?_some h
  have h0 := timeoutChargeState_stepCovers st c scId tid tcb hTcb hBind hInv hBi hAway
  have hI0 := timeoutChargeState_objects_invExt st c scId hInv
  have hB0 := timeoutChargeState_bidirectional st c scId hInv hBi
  obtain ⟨h1, hI1⟩ := endpointCallWithCapsOnCore_stepCovers c (endpointId := tgt.endpoint)
    (caller := tid) (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply)
    (executingCore := c) hI0
  have hS1 := endpointCallWithCapsOnCore_getSchedContext? tgt.endpoint tid
    (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c _ hI0
  have hT1 := endpointCallWithCapsOnCore_sameSchedContextBindings tgt.endpoint tid
    (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c _ hI0
  rw [hC] at h1 hI1 hS1 hT1
  dsimp only at h1 hI1 hS1 hT1
  have hB1 := hB0.of_backFrame hT1 hS1
  generalize hW : ((timeoutChargeState st c scId).getEndpoint? tgt.endpoint).bind (·.recvHead) = w?
  have hS := stageWokenDelivery_keyFrame st' w? summary.capInfo hI1
  have hB2 := hB1.of_bindingsCtx (stageWokenDelivery_bindingsAgree st' w? summary.capInfo hI1)
    (stageWokenDelivery_getSchedContext? st' w? summary.capInfo hI1)
  have hR := recordPendingFault_keyFrame _ tid { fault := f, context := fctx } hS.2.2
  refine ⟨stepCovers_trans (stepCovers_trans (stepCovers_trans h0 h1) hS.stepCovers)
    hR.stepCovers, hR.2.2, hB2.of_bindingsCtx (bindingsAgree.updateTcb hS.2.2 fun _ => rfl)
    (fun s => SystemState.updateTcb_getSchedContext? _ _ _ hS.2.2 s)⟩

/-! ### The tick -/

/-- **The tick with the timeout fault covers** on core `c`: the plain tick
covers (`timerTickOnCore_stepCovers`); the fault arm's delivery covers, then the
drain under the binding pair the delivery kept, then core `c`'s successor. -/
theorem timerTickTimeoutOnCore_stepCovers (ctx : LabelingContext) (st : SystemState)
    (c : CoreId) (hInv : st.objects.invExt) (hBi : schedContextBindingBidirectional st)
    (hD : st.currentDequeuedUnique) :
    stepCovers c st (timerTickTimeoutOnCore ctx st c) ∧
      (timerTickTimeoutOnCore ctx st c).objects.invExt := by
  rcases timerTickTimeoutOnCore_cases ctx st c with h | ⟨tid, scId, st2, hDue, hT, h⟩ <;> rw [h]
  · exact ⟨timerTickOnCore_stepCovers st c hInv hBi hD,
      timerTickOnCore_preserves_objects_invExt st c hInv⟩
  · obtain ⟨hCur, -, tcb, -, hTcb, hB, -⟩ := timeoutFaultDueOnCore_some hDue
    obtain ⟨h2, hI2, hB2⟩ := timeoutTickDelivered?_stepCovers hT hTcb hB hInv hBi
      (fun c' _ _ => hD.not_queued hCur c')
    obtain ⟨hP, -⟩ := timerTickOnCorePrepared_stepCovers st2 c hI2 hB2
    have hPI := timerTickOnCorePrepared_objects_invExt st2 c hI2
    exact ⟨stepCovers_trans (stepCovers_trans h2 hP)
        (scheduleLocalSuccessorFrom_stepCovers c (some tid) _ hPI),
      scheduleLocalSuccessorFrom_preserves_objects_invExt c (some tid) _ hPI⟩

/-- **The run-loop step with the timeout fault covers**: the clock advance
frames every view, slot and flag; the tick covers; the domain step covers. -/
theorem perCoreTimerTickTimeoutStep_stepCovers (ctx : LabelingContext) (st : SystemState)
    (coreId : UInt64) (h : coreId.toNat < numCores) (hInv : st.objects.invExt)
    (hBi : schedContextBindingBidirectional st) (hD : st.currentDequeuedUnique) :
    stepCovers ⟨coreId.toNat, h⟩ st (perCoreTimerTickTimeoutStep ctx st coreId).1 := by
  rw [perCoreTimerTickTimeoutStep_state ctx st coreId h]
  have hC : stepCovers ⟨coreId.toNat, h⟩ st (tickClockedState st ⟨coreId.toNat, h⟩) :=
    stepCovers_of_objects_eq (tickClockedState_objects _ _) (fun _ _ => by simp)
      (fun _ _ hp => by simpa using hp) (tickClockedState_residentCode _ _)
      (banksKeptOffCore_of_eq (tickClockedState_coreRegs _ _))
      (tickClockedState_fpOwnerCode _ _)
  have hCInv : (tickClockedState st ⟨coreId.toNat, h⟩).objects.invExt := by
    rw [tickClockedState_objects]; exact hInv
  have hCBi : schedContextBindingBidirectional (tickClockedState st ⟨coreId.toNat, h⟩) := by
    unfold tickClockedState; split <;> exact hBi
  have hCD : (tickClockedState st ⟨coreId.toNat, h⟩).currentDequeuedUnique :=
    SystemState.currentDequeuedUniqueExcept_of_eq (st := st)
      (by rw [tickClockedState_scheduler])
      (fun c t => by unfold SystemState.runLinkOn SystemState.getTcb?; rw [tickClockedState_objects])
      (SystemState.StateMono.of_objects (tickClockedState_objects _ _)) hD
  obtain ⟨hT, hTI⟩ := timerTickTimeoutOnCore_stepCovers ctx _ _ hCInv hCBi hCD
  exact stepCovers_trans (stepCovers_trans hC hT) (scheduleDomainOnCoreState_stepCovers _ _ hTI)

/-- The step's SGI set: the flags it raised over the pre-state's. -/
theorem perCoreTimerTickTimeoutStep_raised_get (ctx : LabelingContext) (st : SystemState)
    (coreId : UInt64) (d : CoreId) :
    (perCoreTimerTickTimeoutStep ctx st coreId).2.get d =
      (!st.scheduler.reschedulePending.get d &&
        (perCoreTimerTickTimeoutStep ctx st coreId).1.scheduler.reschedulePending.get d) := by
  by_cases h : coreId.toNat < numCores
  · unfold perCoreTimerTickTimeoutStep; rw [dite_eq_left h, PerCoreFlags.get_raised]; rfl
  · rw [perCoreTimerTickTimeoutStep_invalid_core ctx st coreId h]; simp

/-- **The run-loop step's SGIs are complete**: every core other than the ticking
one whose decision the step staled is poked, unless its flag was already up. -/
theorem perCoreTimerTickTimeoutStep_sgis_complete (ctx : LabelingContext) (st : SystemState)
    (coreId : UInt64) (h : coreId.toNat < numCores) (hInv : st.objects.invExt)
    (hBi : schedContextBindingBidirectional st) (hD : st.currentDequeuedUnique)
    (d : CoreId) (hd : d ≠ ⟨coreId.toNat, h⟩)
    (hStaled : ¬ coreDecisionUnstaled st (perCoreTimerTickTimeoutStep ctx st coreId).1 d) :
    (perCoreTimerTickTimeoutStep ctx st coreId).2.get d = true ∨
      st.scheduler.reschedulePendingOnCore d = true := by
  have hF := ((perCoreTimerTickTimeoutStep_stepCovers ctx st coreId h hInv hBi hD).1 d hd).resolve_right
    hStaled
  rw [perCoreTimerTickTimeoutStep_raised_get]
  cases hPre : st.scheduler.reschedulePendingOnCore d
  · left
    have hG : st.scheduler.reschedulePending.get d = false := hPre
    have hF' : (perCoreTimerTickTimeoutStep ctx st coreId).1.scheduler.reschedulePending.get d =
      true := hF
    rw [hG, hF']; rfl
  · exact Or.inr rfl

/-- **The run-loop step fires every SGI the diff names**, unless it was already
outstanding. -/
theorem perCoreTimerTickTimeoutStep_sgis_cover_diff (ctx : LabelingContext) (st : SystemState)
    (coreId : UInt64) (h : coreId.toNat < numCores) (hInv : st.objects.invExt)
    (hBi : schedContextBindingBidirectional st) (hD : st.currentDequeuedUnique)
    (hId : ∀ oid (tcb : TCB),
      (perCoreTimerTickTimeoutStep ctx st coreId).1.getObject? oid = some (.tcb tcb) →
      tcb.tid.toObjId = oid)
    {d : CoreId} {k : SgiKind}
    (hMem : (d, k) ∈ CoreDispatch.computeCrossCoreSgis st
      (perCoreTimerTickTimeoutStep ctx st coreId).1 ⟨coreId.toNat, h⟩) :
    (perCoreTimerTickTimeoutStep ctx st coreId).2.get d = true ∨
      st.scheduler.reschedulePendingOnCore d = true := by
  have hF := computeCrossCoreSgis_core_flagged_of_covers hId
    (perCoreTimerTickTimeoutStep_stepCovers ctx st coreId h hInv hBi hD).1 hMem
  rw [perCoreTimerTickTimeoutStep_raised_get]
  cases hPre : st.scheduler.reschedulePendingOnCore d
  · left
    have hG : st.scheduler.reschedulePending.get d = false := hPre
    have hF' : (perCoreTimerTickTimeoutStep ctx st coreId).1.scheduler.reschedulePending.get d =
      true := hF
    rw [hG, hF']; rfl
  · exact Or.inr rfl

end SeLe4n.Kernel
