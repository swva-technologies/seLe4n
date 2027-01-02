-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.Invariant.EndpointRingPreservation
import SeLe4n.Kernel.IPC.CrossCore.ReplyTimeoutTail
import SeLe4n.Kernel.IPC.Invariant.FinaliseThreadFrames
import SeLe4n.Kernel.SchedContext.YieldLinkFrame
import SeLe4n.Kernel.IPC.CrossCore.TimeoutChargeFrame

/-!
# WS-SX SX69.2 — the reply's re-fault keeps the run queues

The re-fault sends the timeout fault from a thread that runs on no core: the
reply placed it on its home run queue, the re-fault takes it off
(`descheduleAtPlacement`), and its Call blocks a thread no core runs and no
queue holds.  The block is a write to such a thread (`storeObject_offBlock`),
not a scheduling point, so the Call is a kernel entry on its own.
-/

namespace SeLe4n.Model.SystemState
open SeLe4n.Kernel
open SeLe4n.Kernel.Concurrency (CoreId)

/-- **A TCB write that keeps the thread's run-queue links, state field and
yield codes keeps the links in agreement**, whatever it does to the thread's
IPC state. -/
theorem RunQueueLinkStage.storeObject_keepsLinks {st st' : SystemState}
    {t : SeLe4n.ThreadId} {old new : TCB}
    (hS : SeLe4n.Model.storeObject t.toObjId (.tcb new) st = .ok ((), st'))
    (hOld : st.getTcb? t = some old) (h : ∀ c, new.runLinkOn c = old.runLinkOn c)
    (hT : new.threadState = old.threadState)
    (hYc : new.yieldToCode = old.yieldToCode := by first | rfl | simp_all) :
    RunQueueLinkStage st st' := by
  have hO : st'.objects = st.objects.insert t.toObjId (.tcb new) := by
    unfold SeLe4n.Model.storeObject at hS; cases hS; rfl
  have hSc : st'.scheduler = st.scheduler := by
    unfold SeLe4n.Model.storeObject at hS; cases hS; rfl
  have hRaw : st.objects[t.toObjId]? = some (.tcb old) := (getTcb?_eq_some_iff st t old).mp hOld
  have hLk : ∀ c, objRunLinkOn (some (KernelObject.tcb new)) c =
      objRunLinkOn st.objects[t.toObjId]? c := fun c => by rw [hRaw]; exact h c
  exact .of_frames (fun hInv r => ⟨hO ▸ ObjectStore.invExt_insert st.objects _ _ hInv,
    runQueueRefined_of_frame (runLinkOn_insert hInv hO hLk) (by rw [hSc]) (by rw [hSc]) r⟩)
    (fun hInv => ⟨.insert hInv hO (fun _ => by rw [hRaw]; rfl), by rw [hSc]⟩)
    (fun hInv => .insert hInv hO (by rw [hRaw]; simp only [objRefillView, tcbRefillView, hT]))
    (fun hInv => .insert hInv hO (by rw [hRaw]; simp only [objYieldCodes, hYc]))
    (fun hInv => .insert hInv hO (by rw [hRaw]; rfl))
    (by unfold SeLe4n.Model.storeObject at hS; cases hS; rfl)

/-- **A TCB write that blocks a thread no core runs and no queue holds keeps
the placement facts between scheduling points**: it keeps every current slot
and every run link, and the written thread stays active, so coherent. -/
theorem currentDequeuedUnique_storeObject_offBlock {st st' : SystemState}
    {t : SeLe4n.ThreadId} {old new : TCB}
    (hS : SeLe4n.Model.storeObject t.toObjId (.tcb new) st = .ok ((), st'))
    (hOld : st.getTcb? t = some old) (h : ∀ c, new.runLinkOn c = old.runLinkOn c)
    (hT : new.threadState = old.threadState) (hInv : st.objects.invExt)
    (d : st.currentDequeuedUnique)
    (hNC : st.currentNowhere t) (hNQ : ∀ c, st.queuedOn c t = false)
    (hNI : SeLe4n.Kernel.isIdleThreadId t = false) (hA : old.threadState ≠ .Inactive) :
    st'.currentDequeuedUnique := by
  have hO : st'.objects = st.objects.insert t.toObjId (.tcb new) := by
    unfold SeLe4n.Model.storeObject at hS; cases hS; rfl
  have hSc : st'.scheduler = st.scheduler := by
    unfold SeLe4n.Model.storeObject at hS; cases hS; rfl
  have hRaw : st.objects[t.toObjId]? = some (.tcb old) := (getTcb?_eq_some_iff st t old).mp hOld
  have hLk : ∀ c, objRunLinkOn (some (KernelObject.tcb new)) c =
      objRunLinkOn st.objects[t.toObjId]? c := fun c => by rw [hRaw]; exact h c
  have hGet : ∀ u, st'.getTcb? u = if u = t then some new else st.getTcb? u := fun u => by
    rw [getTcb?_eq_objTcb?, getTcb?_eq_objTcb? st u, hO]
    split
    · rename_i hu; subst hu; rw [ObjectStore.getElem?_insert_self st.objects _ _ hInv]; rfl
    · rename_i hu
      rw [ObjectStore.getElem?_insert_ne st.objects _
        (fun h => hu (ThreadId.toObjId_injective _ _ h)) hInv]
  refine currentDequeuedUniqueExcept_of_offWrite d hNC hNQ (by rw [hSc])
    (runLinkOn_insert hInv hO hLk) hNI (fun u hu => ?_) (fun u c' hu hh y hy => ?_) ?_
  · have e : st'.getTcb? u = st.getTcb? u := by rw [hGet, ite_eq_right hu]
    refine ⟨fun ⟨x, hx, hr⟩ => ⟨x, by rw [e]; exact hx, hr⟩,
      fun hc x hx => hc x (by rw [← e]; exact hx),
      fun ⟨x, hx, ha⟩ => ⟨x, by rw [e]; exact hx, ha⟩⟩
  · rw [hGet, ite_eq_right hu] at hy
    exact hh y hy
  · intro x hx
    rw [hGet, ite_eq_left rfl] at hx; cases hx
    exact .inr (by rw [hT]; exact hA)

end SeLe4n.Model.SystemState

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Model.SystemState (RunQueueStage)
open SeLe4n.Kernel.Concurrency (CoreId SgiKind numCores)

/-- **The block of a thread no core runs**: stages, the IPC-state store that
blocks `t`, more stages, then `t`'s removal from core `c` (which finds it on
no queue and in no current slot) — no scheduling point is opened, `t` being
run by no core and queued on none when it is blocked, and active. -/
theorem offBlockThenRemove_runQueueEntryStage {st st1 st2 st3 : SystemState}
    {t : SeLe4n.ThreadId} {s : ThreadIpcState} {m : Option IpcMessage} {c : CoreId}
    (pre : RunQueueStage st st1) (hS : storeTcbIpcStateAndMessage st1 t s m = .ok st2)
    (post : RunQueueStage st2 st3) (hNC : st1.currentNowhere t)
    (hNQ : st.objects.invExt → st.runQueueRefined → ∀ c, st1.queuedOn c t = false)
    (hA : st.objects.invExt → st.runQueueRefined → st.currentDequeuedUnique →
      ∀ x, st1.getTcb? t = some x → x.threadState ≠ .Inactive)
    (hNI : isIdleThreadId t = false) :
    SystemState.RunQueueEntryStage st (removeRunnableOnCore st3 t c) := by
  obtain ⟨tcb, hL, hSt⟩ := modifyTcb_ok_decompose hS
  have hOld := getTcb?_of_lookupTcb st1 t tcb hL
  have hLS := SystemState.RunQueueLinkStage.storeObject_keepsLinks hSt hOld (fun _ => rfl) rfl
  have R := SystemState.RunQueueStage.runDescheduleOnCore st3 c t
  refine ⟨pre.1.trans (hLS.trans (post.1.trans R.1)), fun hInv hR hR' d => ?_⟩
  obtain ⟨i1, r1⟩ := pre.1 hInv hR
  have d1 := pre.2.1 none hInv hR r1 d
  obtain ⟨i2, r2⟩ := hLS i1 r1
  have d2 := SystemState.currentDequeuedUnique_storeObject_offBlock hSt hOld (fun _ => rfl) rfl
    i1 d1 hNC (hNQ hInv hR) hNI (hA hInv hR d tcb hOld)
  obtain ⟨i3, r3⟩ := post.1 i2 r2
  have d3 := post.2.1 none i2 r2 r3 d2
  exact R.2.1 none i3 r3 hR' d3

/-- **A removal from core `c` of a thread no core runs, then a write to it that
may mark it inactive**: the no-reply Call's suspension of a caller placed
nowhere.  The removal finds the thread nowhere, so the write lands on a thread
no core runs and no queue holds, which stays ready, so coherent. -/
theorem offRemoveThenWrite_runQueueEntryStage {st W : SystemState}
    {t : SeLe4n.ThreadId} {c : CoreId} {f : TCB → TCB}
    (pre : RunQueueStage st W) (hNC : W.currentNowhere t)
    (hNQ : st.objects.invExt → st.runQueueRefined → ∀ c, W.queuedOn c t = false)
    (hRdy : st.objects.invExt → st.runQueueRefined → st.currentDequeuedUnique →
      ∀ x, W.getTcb? t = some x → x.ipcState = .ready)
    (hNI : isIdleThreadId t = false) (hf : ∀ x c, (f x).runLinkOn c = x.runLinkOn c)
    (hReady : ∀ x, x.ipcState = .ready → (f x).ipcState = .ready)
    (hYf : ∀ x, (f x).yieldToCode = x.yieldToCode := by yield_code_kept)
    (hAf : ∀ x, (f x).threadState ≠ .Inactive → x.threadState ≠ .Inactive := by
      first | (intro _ h; exact h) | (intro _ h; exact absurd rfl h)) :
    SystemState.RunQueueEntryStage st ((removeRunnableOnCore W t c).updateTcb t f) := by
  have R := SystemState.RunQueueStage.runDescheduleOnCore W c t
  refine ⟨pre.1.trans (R.1.trans (SystemState.RunQueueLinkStage.updateTcb _ t hf hYf hAf)),
    fun hInv hR _ d => ?_⟩
  obtain ⟨i1, r1⟩ := pre.1 hInv hR
  have d1 := pre.2.1 none hInv hR r1 d
  obtain ⟨i2, r2⟩ := R.1 i1 r1
  have d2 := R.2.1 none i1 r1 r2 d1
  refine SystemState.currentDequeuedUniqueExcept_updateTcb_offWrite i2 d2 (fun c' h => ?_)
    (fun c' => ?_) hNI hf (fun x hx => ?_)
  · have h' : (W.runDescheduleOnCore c t).scheduler.currentOnCore c' = some t := h
    rw [SystemState.runDescheduleOnCore_currentOnCore] at h'
    split at h'
    · cases h'
    · exact hNC c' h'
  · show (W.runDescheduleOnCore c t).queuedOn c' t = false
    rw [SystemState.runDescheduleOnCore_queuedOn]
    split
    · rfl
    · exact hNQ hInv hR c'
  · have e := SystemState.runDescheduleOnCore_getTcb?_ipcState W c t t
    have hx' : (W.runDescheduleOnCore c t).getTcb? t = some x := hx
    rw [hx'] at e
    cases hT : W.getTcb? t with
    | none => rw [hT] at e; cases e
    | some y =>
      rw [hT] at e
      simp only [Option.map_some, Option.some.injEq] at e
      exact .inl (hReady x (e.trans (hRdy hInv hR d y hT)))

/-- **The cross-core call of a thread no core runs**: queue operations, IPC
state stores, the receiver's wake and the reply link, then the block of the
caller — which no core runs and no queue holds, and which is ready and active —
and its removal, which finds it nowhere.  No scheduling point is opened.  The
receiver it wakes is the endpoint's receive-queue head (`hHeads`), blocked, so
never the ready caller. -/
theorem endpointCallOnCore_unplaced_runQueueEntryStage (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload) (c : CoreId)
    (st : SystemState) (hHeads : endpointHeadsWakeable st) (hRings : waitRingsConsistent st)
    (hU : ∀ x, st.objects[caller.toObjId]? = some (.tcb x) → numCores ≤ x.runCoreCode)
    (hNC : st.currentNowhere caller)
    (hNQ : st.objects.invExt → st.runQueueRefined → ∀ c, st.queuedOn c caller = false)
    (hRdy : st.readyOrAbsent caller) (hAct : st.activeAt caller)
    (hNI : isIdleThreadId caller = false) :
    SystemState.RunQueueEntryStage st (endpointCallOnCore endpointId caller payload c st).1 := by
  -- The caller is the receiver nowhere: the receiver is blocked, the caller ready.
  have hNe : ∀ r, blockedAt st r → caller ≠ r := fun r ⟨x, hx, hb⟩ e => by
    subst e; exact hb (hRdy x hx)
  -- The caller's facts at a state a stage reaches from `st` keeping the scheduler.
  have keepQ : ∀ {X : SystemState}, RunQueueStage st X → X.scheduler = st.scheduler →
      st.objects.invExt → st.runQueueRefined → ∀ c, X.queuedOn c caller = false :=
    fun {X} P hX hInv hR c' => by
      obtain ⟨_, rX⟩ := P.1 hInv hR
      rw [SystemState.queuedOn_congr_of_refined hR rX c' caller (by rw [hX])]
      exact hNQ hInv hR c'
  have keepC : ∀ {X : SystemState}, X.scheduler = st.scheduler → X.currentNowhere caller :=
    fun {X} hX => hNC.of_scheduler_eq hX
  unfold endpointCallOnCore
  split
  · rename_i ep hEp
    split
    · rename_i r hHead
      split
      · split
        · exact (RunQueueStage.refl _).entry
        · rename_i receiver tcb st1 hPop
          split
          · exact (RunQueueStage.refl _).entry
          · rename_i st2 hS2
            have hSc2 : st2.scheduler = st.scheduler :=
              (storeTcbIpcStateAndMessage_scheduler_eq _ _ _ _ _ hS2).trans
                (endpointQueuePopHead_scheduler_eq _ _ _ _ _ hPop)
            have hN : st2.currentNowhere receiver := (hHeads.popped hPop).of_scheduler_eq
              (storeTcbIpcStateAndMessage_scheduler_eq _ _ _ _ _ hS2)
            have hBr := hHeads.popped_blocked hPop
            have P0 := (endpointQueuePopHead_runQueueStage hPop hRings).trans
              (storeTcbIpcStateAndMessage_runQueueStage hS2 rfl)
            have P := P0.then_wake c hN hBr
            split
            · exact (RunQueueStage.refl _).entry
            · rename_i st4 hS4
              split
              · exact (RunQueueStage.refl _).entry
              · rename_i st5 hS5
                refine offBlockThenRemove_runQueueEntryStage P hS4
                  (linkServerStashedReply_runQueueStage hS5)
                  (fun c' => by
                    show (enqueueRunnableOnCore st2 _ receiver).scheduler.currentOnCore c' ≠ _
                    rw [enqueueRunnableOnCore_currentOnCore]; exact keepC hSc2 c')
                  (fun hInv hR c' => ?_) (fun hInv hR _ x hx => ?_) hNI
                · obtain ⟨i2, _⟩ := P0.1 hInv hR
                  show (enqueueRunnableOnCore st2 _ receiver).queuedOn c' caller = false
                  rw [enqueueRunnableOnCore_queuedOn _ _ _ i2,
                    ite_eq_right (fun h => hNe receiver hBr h.1)]
                  exact keepQ P0 hSc2 hInv hR c'
                · obtain ⟨y, hy, ha⟩ := (P.mono hInv hR).activeAt hAct
                  rw [hx] at hy; cases hy; exact ha
      · split
        · exact (RunQueueStage.refl _).entry
        · rename_i receiver tcb st1 hPop
          split
          · exact (RunQueueStage.refl _).entry
          · rename_i st2 hS2
            split
            · exact (RunQueueStage.refl _).entry
            have hSc2 : st2.scheduler = st.scheduler :=
              (storeTcbReceiveComplete_scheduler_eq _ _ _ _ hS2).trans
                (endpointQueuePopHead_scheduler_eq _ _ _ _ _ hPop)
            have hN : st2.currentNowhere receiver := (hHeads.popped hPop).of_scheduler_eq
              (storeTcbReceiveComplete_scheduler_eq _ _ _ _ hS2)
            have hBr := hHeads.popped_blocked hPop
            have P0 := (endpointQueuePopHead_runQueueStage hPop hRings).trans
              (storeTcbReceiveComplete_runQueueStage hS2)
            have P := P0.then_wake c hN hBr
            dsimp only
            refine offRemoveThenWrite_runQueueEntryStage P
              (fun c' => by
                show (enqueueRunnableOnCore st2 _ receiver).scheduler.currentOnCore c' ≠ _
                rw [enqueueRunnableOnCore_currentOnCore]; exact keepC hSc2 c')
              (fun hInv hR c' => ?_) (fun hInv hR _ => (P.mono hInv hR).readyOrAbsent hRdy)
              hNI (fun _ _ => rfl) (fun _ h => h)
            obtain ⟨i2, _⟩ := P0.1 hInv hR
            show (enqueueRunnableOnCore st2 _ receiver).queuedOn c' caller = false
            rw [enqueueRunnableOnCore_queuedOn _ _ _ i2,
              ite_eq_right (fun h => hNe receiver hBr h.1)]
            exact keepQ P0 hSc2 hInv hR c'
    · split
      · exact (RunQueueStage.refl _).entry
      · rename_i st1 hE
        split
        · exact (RunQueueStage.refl _).entry
        · rename_i st2 hS2
          have hSc1 : st1.scheduler = st.scheduler := endpointQueueEnqueue_scheduler_eq _ _ _ _ _ hE
          have P := endpointQueueEnqueue_runQueueStage hE hRings hU
          exact (offBlockThenRemove_runQueueEntryStage P hS2 (RunQueueStage.refl _)
            (keepC hSc1) (keepQ P hSc1) (fun hInv hR _ x hx => by
              obtain ⟨y, hy, ha⟩ := (P.mono hInv hR).activeAt hAct
              rw [hx] at hy; cases hy; exact ha) hNI).trans
            (recordSendCap_runQueueStage _ caller _ _ _).entry
  · split <;> exact (RunQueueStage.refl _).entry

/-- ...and with its capability half. -/
theorem endpointCallWithCapsOnCore_unplaced_runQueueEntryStage (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload) (c : CoreId)
    (st : SystemState) (hHeads : endpointHeadsWakeable st) (hRings : waitRingsConsistent st)
    (hU : ∀ x, st.objects[caller.toObjId]? = some (.tcb x) → numCores ≤ x.runCoreCode)
    (hNC : st.currentNowhere caller)
    (hNQ : st.objects.invExt → st.runQueueRefined → ∀ c, st.queuedOn c caller = false)
    (hRdy : st.readyOrAbsent caller) (hAct : st.activeAt caller)
    (hNI : isIdleThreadId caller = false) :
    SystemState.RunQueueEntryStage st
      (endpointCallWithCapsOnCore endpointId caller payload c st).1 := by
  have s0 := endpointCallOnCore_unplaced_runQueueEntryStage endpointId caller payload c st
    hHeads hRings hU hNC hNQ hRdy hAct hNI
  unfold endpointCallWithCapsOnCore
  generalize endpointCallOnCore endpointId caller payload c st = r at s0 ⊢
  obtain ⟨st1, r⟩ := r
  cases r with
  | error e => exact s0
  | ok sgi =>
    dsimp only
    repeat' split
    all_goals first
      | exact s0
      | (rename_i hU; exact s0.trans (receiveTransferCaps_runQueueStage hU).entry)

/-- Every endpoint head stays wakeable across a write that keeps every endpoint,
thread and current slot. -/
theorem endpointHeadsWakeable_of_agreeOffSchedContexts {st st' : SystemState}
    (h : endpointHeadsWakeable st) (hA : objectsAgreeOffSchedContexts st' st)
    (hC : ∀ d, st'.scheduler.currentOnCore d = st.scheduler.currentOnCore d) :
    endpointHeadsWakeable st' := by
  intro epId ep hEp r hr
  rw [hA.getEndpoint?] at hEp
  obtain ⟨hN, hB⟩ := h epId ep hEp r hr
  exact ⟨fun d => by rw [hC d]; exact hN d, fun tcb hT => hB tcb (by rw [← hA.getTcb?]; exact hT)⟩

/-- The wait rings read threads, endpoints and notifications alone. -/
theorem waitRingsConsistent_of_agreeOffSchedContexts {st st' : SystemState}
    (h : waitRingsConsistent st) (hA : objectsAgreeOffSchedContexts st' st) :
    waitRingsConsistent st' := by
  have hNot : ∀ o : KernelObject, o.isRingHolder → ∀ sc, o ≠ .schedContext sc := by
    intro o ho sc e; subst e; exact ho
  refine waitRingsConsistent_of_tcbLinkFrame h ?_ ?_ ?_ ?_
  · intro k o hk hH; exact (hA k o (hNot o hH)).mp hk
  · intro k o hk hH; exact (hA k o (hNot o hH)).mpr hk
  · intro k ty hk
    exact ⟨ty, (hA k _ (fun _ e => KernelObject.noConfusion e)).mpr hk, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  · intro k tx hk
    exact ⟨tx, (hA k _ (fun _ e => KernelObject.noConfusion e)).mp hk, rfl, rfl, rfl, rfl⟩

/-- A context write changes no object but contexts. -/
theorem objectsAgreeOffSchedContexts.updateSchedContext' (st : SystemState)
    (scId : SchedContextId) (f : SchedContext → SchedContext) (hInv : st.objects.invExt) :
    objectsAgreeOffSchedContexts (st.updateSchedContext scId f) st := by
  cases hS : st.getSchedContext? scId with
  | none => rw [SystemState.updateSchedContext_eq_self_of_none hS]; exact .refl _
  | some sc =>
    rw [SystemState.updateSchedContext_eq_of_some hS]
    intro k o ho
    have hx := (SystemState.getSchedContext?_eq_some_iff st scId sc).mp hS
    by_cases e : scId.toObjId = k
    · subst e
      show (st.objects.insert scId.toObjId _)[scId.toObjId]? = some o ↔ _
      rw [ObjectStore.getElem?_insert_self _ _ _ hInv, hx]
      exact ⟨fun h => absurd (Option.some.inj h).symm (ho _),
        fun h => absurd (Option.some.inj h).symm (ho sc)⟩
    · show (st.objects.insert scId.toObjId _)[k]? = some o ↔ _
      rw [ObjectStore.getElem?_insert_ne _ _ (Ne.symm e) hInv]

/-- A deschedule keeps every endpoint head wakeable: it empties at most one
current slot and keeps every thread's IPC state. -/
theorem endpointHeadsWakeable_descheduleAtPlacement {st : SystemState} (t : SeLe4n.ThreadId)
    (h : endpointHeadsWakeable st) : endpointHeadsWakeable (descheduleAtPlacement st t) := by
  have hA := descheduleAtPlacement_objectsAgreeOffRunLinks st t
  intro epId ep hEp r hr
  have hE : st.getEndpoint? epId = some ep := by
    unfold SystemState.getEndpoint? at hEp ⊢
    cases e1 : st.objects[epId]? with
    | none => rw [(hA.get_none_iff).mpr e1] at hEp; cases hEp
    | some o =>
      cases o with
      | endpoint ep' => rw [hA.get_endpoint_iff.mpr e1] at hEp; exact hEp
      | tcb x =>
        obtain ⟨x', hx', _⟩ := hA.get_tcb e1
        rw [hx'] at hEp; cases hEp
      | _ => rw [hA.get_of_not_tcb (fun _ e => KernelObject.noConfusion e) e1] at hEp; exact hEp
  obtain ⟨hN, hB⟩ := h epId ep hE r hr
  refine ⟨fun d => ?_, fun x hx => ?_⟩
  · unfold descheduleAtPlacement descheduleAt
    split
    · show (st.runDescheduleOnCore _ t).scheduler.currentOnCore d ≠ _
      rw [SystemState.runDescheduleOnCore_currentOnCore]
      split
      · exact fun e => by cases e
      · exact hN d
    · exact hN d
  · have hT := hA.getTcb? r
    rw [hx] at hT
    cases e : st.getTcb? r with
    | none => rw [e] at hT; cases hT
    | some y =>
      rw [e] at hT
      have hy := TCB.eq_withRunLinks_of_withoutRunLinks_eq (Option.some.inj hT)
      have := hB y e
      rw [hy]; exact this

/-! ### Readiness: the re-fault blocks only the answered thread -/

/-- A thread queued on no core has no run core: its code is past the cores. -/
theorem unqueued_of_queuedNowhere {st : SystemState} {t : SeLe4n.ThreadId}
    (hNQ : ∀ c, st.queuedOn c t = false) {x : TCB}
    (hT : st.objects[t.toObjId]? = some (.tcb x)) : numCores ≤ x.runCoreCode := by
  apply Nat.le_of_not_lt
  intro hq
  have := hNQ ⟨x.runCoreCode, hq⟩
  unfold SystemState.queuedOn SystemState.getTcb? at this
  rw [hT] at this
  simp at this

/-- **The timeout delivery is a kernel entry whenever its Call is**: the
resolution's refusal leaves the state, and the delivered arm stages the woken
handler's frame and records the fault, both stages. -/
theorem timeoutFaultDeliverOnCore_runQueueEntryStage (st : SystemState) (t : SeLe4n.ThreadId)
    (f : Fault) (fctx : FaultContext) (c : CoreId)
    (hCall : ∀ ep payload, SystemState.RunQueueEntryStage st
      (endpointCallWithCapsOnCore ep t payload c st).1) :
    SystemState.RunQueueEntryStage st (timeoutFaultDeliverOnCore st t f fctx c).1 := by
  unfold timeoutFaultDeliverOnCore
  split
  · exact (RunQueueStage.refl _).entry
  · rename_i tgt _
    have h := hCall tgt.endpoint (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply)
    generalize endpointCallWithCapsOnCore tgt.endpoint t
      (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c st = r at h ⊢
    obtain ⟨st', r⟩ := r
    cases r with
    | error e => exact h
    | ok x =>
      exact h.trans ((stageWokenDelivery_runQueueStage _ _ _).trans
        (recordPendingFault_runQueueStage _ _ _)).entry

/-- **The re-fault is a kernel entry**: the consumed count's restart, the
answered thread's removal from where the reply placed it, and the timeout
delivery from a thread no core runs.  The thread is ready and active (the
reply woke it) and no idle thread. -/
theorem replyTimeoutRefault_runQueueEntryStage (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) (scId : SchedContextId)
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hHeads : endpointHeadsWakeable st) (hRings : waitRingsConsistent st)
    (hRdy : st.readyOrAbsent t) (hAct : st.activeAt t) (hNI : isIdleThreadId t = false) :
    SystemState.RunQueueEntryStage st (replyTimeoutRefault st c t scId) := by
  unfold replyTimeoutRefault
  split
  · exact (RunQueueStage.refl _).entry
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
    have hCall : ∀ ep payload, SystemState.RunQueueEntryStage X2
        (endpointCallWithCapsOnCore ep t payload c X2).1 := fun ep payload =>
      endpointCallWithCapsOnCore_unplaced_runQueueEntryStage ep t payload c X2 hHeads2 hRings2
        (fun x hx => unqueued_of_queuedNowhere hNQ2 hx) hNC2 (fun _ _ => hNQ2)
        (hM.readyOrAbsent hRdy) (hM.activeAt hAct) hNI
    exact (s1.trans s2).entry.trans (timeoutFaultDeliverOnCore_runQueueEntryStage X2 t _ _ c hCall)

/-- WS-SX SX69.2: **the whole tail is a kernel entry**: the answered thread
runs or waits where the reply left it, or re-faults — and a re-fault blocks
only a thread the reply left ready and active. -/
theorem replyTimeoutTail_runQueueEntryStage (ctx : LabelingContext) (c : CoreId)
    (st : SystemState) (t : SeLe4n.ThreadId) (a : Bool)
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hHeads : endpointHeadsWakeable st) (hRings : waitRingsConsistent st)
    (hNI : isIdleThreadId t = false) :
    SystemState.RunQueueEntryStage st (replyTimeoutTail ctx c st t a) := by
  unfold replyTimeoutTail
  split
  · rename_i scId hO
    obtain ⟨tcb, hT, hRdy, hAct⟩ := replyTimeoutOutcome_refaults_runnable hO
    exact replyTimeoutRefault_runQueueEntryStage st c t scId hInv hR hD hHeads hRings
      (fun x hx => by rw [hT] at hx; cases hx; exact hRdy) ⟨tcb, hT, hAct⟩ hNI
  · exact (RunQueueStage.refl _).entry
  · exact (RunQueueStage.refl _).entry

/-! ### The wait rings across the re-fault -/

/-- A woken thread's delivered frame staged: no ring field moves. -/
theorem NtfnFrame.stageWokenDelivery (S : SystemState) (w? : Option SeLe4n.ThreadId)
    (capInfo : Nat) (hInv : S.objects.invExt) :
    NtfnFrame S (Architecture.stageWokenDelivery S w? capInfo) := by
  cases w? with
  | none => exact .refl _
  | some p =>
    show NtfnFrame S (Architecture.stageDeliveredMessage S p capInfo)
    unfold Architecture.stageDeliveredMessage
    split
    · split
      · split
        · exact NtfnFrame.ofDeliveredFrame _ _ _ _ hInv
        · exact .refl _
      · exact .refl _
    · exact .refl _

/-- A pending fault recorded: no ring field moves. -/
theorem NtfnFrame.recordPendingFault (S : SystemState) (t : SeLe4n.ThreadId)
    (tf : ThreadFault) (hInv : S.objects.invExt) :
    NtfnFrame S (recordPendingFault S t tf) :=
  NtfnFrame.updateTcbKeeping (tid := t) hInv
    (fun _ => ⟨.refl _, ⟨.of_kept rfl rfl rfl, rfl, rfl⟩, rfl⟩)

/-- **The capability-transferring per-core call keeps the wait rings**: the
call, then the receiver's capability transfer, which moves no ring field.
What the call reads of its caller: off every ring and on no run core. -/
theorem endpointCallWithCapsOnCore_preserves_waitRingsConsistent (ep : SeLe4n.ObjId)
    (t : SeLe4n.ThreadId) (payload : SendPayload) (c : CoreId) (st : SystemState)
    (hRings : waitRingsConsistent st) (hInv : st.objects.invExt)
    (hOff : ∀ x, st.objects[t.toObjId]? = some (.tcb x) → x.ipcState.ringWait? = none)
    (hR : st.runQueueRefined)
    (hU : ∀ x, st.objects[t.toObjId]? = some (.tcb x) → numCores ≤ x.runCoreCode) :
    waitRingsConsistent (endpointCallWithCapsOnCore ep t payload c st).1 := by
  have hC := endpointCallOnCore_preserves_waitRingsConsistent ep t payload c st hRings hInv
    hOff hR hU
  have hI := endpointCallOnCore_preserves_objects_invExt ep t payload c st hInv
  unfold endpointCallWithCapsOnCore
  dsimp only
  generalize endpointCallOnCore ep t payload c st = r at hC hI
  obtain ⟨s1, res⟩ := r
  cases res with
  | error e => exact hC
  | ok sgi =>
    dsimp only
    split
    · exact hC
    · split
      · split
        · exact hC
        · rename_i hX
          exact (NtfnFrame.receiveTransferCaps hI hX).parts hC
      · exact hC

/-- **The timeout delivery keeps the wait rings whenever its Call does**. -/
theorem timeoutFaultDeliverOnCore_preserves_waitRingsConsistent (st : SystemState)
    (t : SeLe4n.ThreadId) (f : Fault) (fctx : FaultContext) (c : CoreId)
    (hRings : waitRingsConsistent st) (hInv : st.objects.invExt)
    (hCall : ∀ ep payload, waitRingsConsistent (endpointCallWithCapsOnCore ep t payload c st).1) :
    waitRingsConsistent (timeoutFaultDeliverOnCore st t f fctx c).1 := by
  unfold timeoutFaultDeliverOnCore
  split
  · exact hRings
  · rename_i tgt _
    have h := hCall tgt.endpoint (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply)
    have hI := endpointCallWithCapsOnCore_preserves_objects_invExt tgt.endpoint t
      (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c st hInv
    generalize endpointCallWithCapsOnCore tgt.endpoint t
      (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c st = r at h hI ⊢
    obtain ⟨st', r⟩ := r
    cases r with
    | error e => exact h
    | ok x =>
      exact ((NtfnFrame.stageWokenDelivery _ _ _ hI).trans (NtfnFrame.recordPendingFault _ _ _
        (stageWokenDelivery_preserves_objects_invExt _ _ _ hI))).parts h

/-- WS-SX SX69.2: **the tail keeps the wait rings**.  A re-fault restarts the
context's consumed count (no thread written), takes the answered thread off its
placement (run links alone), and blocks it on its timeout handler's endpoint:
the thread is ready, so on no ring and queued nowhere after the removal. -/
theorem replyTimeoutTail_preserves_waitRingsConsistent (ctx : LabelingContext) (c : CoreId)
    (st : SystemState) (t : SeLe4n.ThreadId) (a : Bool)
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hRings : waitRingsConsistent st) :
    waitRingsConsistent (replyTimeoutTail ctx c st t a) := by
  unfold replyTimeoutTail
  split
  · rename_i scId hO
    obtain ⟨tcb, hT, hRdy, -⟩ := replyTimeoutOutcome_refaults_runnable hO
    unfold replyTimeoutRefault
    split
    · exact hRings
    · rename_i sc hS
      dsimp only
      generalize hX1 : st.updateSchedContext scId SchedContext.updateConsumed = X1
      have s1 : RunQueueStage st X1 := hX1 ▸ SystemState.updateConsumed_runQueueStage st scId
      have hA1 : objectsAgreeOffSchedContexts X1 st :=
        hX1 ▸ objectsAgreeOffSchedContexts.updateSchedContext' st scId _ hInv
      obtain ⟨i1, r1⟩ := s1.1 hInv hR
      have d1 := s1.2.1 none hInv hR r1 hD
      have s2 : RunQueueStage X1 (descheduleAtPlacement X1 t) := descheduleAt_runQueueStage X1 t _
      generalize hX2 : descheduleAtPlacement X1 t = X2 at s2
      have hP : placedCoreOf? X2 t = none := hX2 ▸ descheduleAtPlacement_unplaced X1 t
        (currentDequeuedUnique.placedOnce d1 t)
      have hNQ2 : ∀ c, X2.queuedOn c t = false := fun c => ((placedCoreOf?_none_iff X2 t).mp hP c).1
      have hRings2 : waitRingsConsistent X2 := hX2 ▸ waitRingsConsistent_of_objectsAgreeOffRunLinks
        (descheduleAtPlacement_objectsAgreeOffRunLinks X1 t)
        (descheduleAtPlacement_objectsRunStep X1 t r1)
        (waitRingsConsistent_of_agreeOffSchedContexts hRings hA1)
      obtain ⟨i2, r2⟩ := s2.1 i1 r1
      have hRdy2 : X2.readyOrAbsent t := ((s1.trans s2).mono hInv hR).readyOrAbsent
        (fun x hx => by rw [hT] at hx; cases hx; exact hRdy)
      exact timeoutFaultDeliverOnCore_preserves_waitRingsConsistent X2 t _ _ c hRings2 i2
        fun ep payload => endpointCallWithCapsOnCore_preserves_waitRingsConsistent ep t payload c
          X2 hRings2 i2
          (fun x hx => by
            rw [hRdy2 x ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hx)]; rfl)
          r2 (fun x hx => unqueued_of_queuedNowhere hNQ2 hx)
  · exact hRings
  · exact hRings

/-! ### The whole reply: its delivery, then the tail -/

/-- **The thread a delivered reply answers was blocked at its start**: the
reply's guard reads it waiting for its reply. -/
theorem replyDeliverOnCoreChecked_caller_blocked {ctx : LabelingContext}
    {replier callerTid : SeLe4n.ThreadId} {mi : MessageInfo} {regs : Array SeLe4n.RegValue}
    {msg : IpcMessage} {grant : Bool} {c : CoreId} {st : SystemState} {x : Unit × SystemState}
    {keep : Bool}
    (h : replyDeliverOnCoreChecked ctx replier callerTid mi regs msg grant c st keep = .ok x) :
    ∃ tcb, st.getTcb? callerTid = some tcb ∧ tcb.ipcState ≠ .ready := by
  have hA := replyRecvCallerAwaitsReply_of_replyDeliverOnCoreChecked_ok h
  unfold replyRecvCallerAwaitsReply at hA
  cases hL : lookupTcb st callerTid with
  | none => rw [hL] at hA; cases hA
  | some tcb =>
    simp only [hL] at hA
    refine ⟨tcb, getTcb?_of_lookupTcb _ _ _ hL, fun e => ?_⟩
    simp [e] at hA

/-- WS-SX SX69.2: **the checked reply transfer is a kernel entry**: its
delivery (`replyDeliverOnCoreChecked_runQueueEntryStage`), then the tail, on
the rings and endpoint heads the delivery leaves, for an answered thread that
was blocked, so no idle thread. -/
theorem replyTransferOnCoreChecked_runQueueEntryStage {ctx : LabelingContext}
    {replier callerTid : SeLe4n.ThreadId} {mi : MessageInfo}
    {regs : Array SeLe4n.RegValue} {msg : IpcMessage} {grant : Bool} {c : CoreId}
    {st st' : SystemState}
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hRings : waitRingsConsistent st) {keep : Bool}
    (h : replyTransferOnCoreChecked ctx replier callerTid mi regs msg grant c st keep = .ok ((), st')) :
    SystemState.RunQueueEntryStage st st' := by
  obtain ⟨s1, hDel, rfl⟩ := replyTransferOnCoreChecked_ok_iff.mp h
  have hS := replyDeliverOnCoreChecked_runQueueEntryStage hInv hD hDel
  obtain ⟨i1, r1⟩ := hS.1 hInv hR
  have d1 := hS.2 hInv hR r1 hD
  have g1 := replyDeliverOnCoreChecked_preserves_waitRingsConsistent hInv hR hD hRings hDel
  obtain ⟨tcb, hT, hB⟩ := replyDeliverOnCoreChecked_caller_blocked hDel
  exact hS.trans (replyTimeoutTail_runQueueEntryStage ctx c s1 callerTid _ i1 r1 d1
    (endpointHeadsWakeable_of d1 g1.queueHeadBlockedConsistent) g1 (notIdle_of_blocked hD hT hB))

/-- WS-SX SX69.2: **the checked reply transfer keeps the wait rings**: its
delivery, then the tail, whose re-fault blocks the answered thread. -/
theorem replyTransferOnCoreChecked_preserves_waitRingsConsistent {ctx : LabelingContext}
    {replier callerTid : SeLe4n.ThreadId} {mi : MessageInfo}
    {regs : Array SeLe4n.RegValue} {msg : IpcMessage} {grant : Bool} {c : CoreId}
    {st st' : SystemState} {keep : Bool} (hInv : st.objects.invExt) (hRf : st.runQueueRefined)
    (hD : st.currentDequeuedUnique) (hC : waitRingsConsistent st)
    (h : replyTransferOnCoreChecked ctx replier callerTid mi regs msg grant c st keep
      = .ok ((), st')) :
    waitRingsConsistent st' := by
  obtain ⟨s1, hDel, rfl⟩ := replyTransferOnCoreChecked_ok_iff.mp h
  have hS := replyDeliverOnCoreChecked_runQueueEntryStage hInv hD hDel
  obtain ⟨i1, r1⟩ := hS.1 hInv hRf
  obtain ⟨tcb, hT, -⟩ := replyDeliverOnCoreChecked_caller_blocked hDel
  exact replyTimeoutTail_preserves_waitRingsConsistent ctx c s1 callerTid _ i1 r1
    (hS.2 hInv hRf r1 hD) (replyDeliverOnCoreChecked_preserves_waitRingsConsistent hInv hRf hD hC hDel)

/-! ### The current threads across the re-fault -/

/-- A deschedule of `t` keeps every core's current thread that is not `t`. -/
theorem removeRunnableOnCore_currentOnCore_kept (st : SystemState) (t : SeLe4n.ThreadId)
    (c d : CoreId) {u : SeLe4n.ThreadId} (hCur : st.scheduler.currentOnCore d = some u)
    (hNe : t ≠ u) : (removeRunnableOnCore st t c).scheduler.currentOnCore d = some u := by
  unfold removeRunnableOnCore
  rw [SystemState.runDescheduleOnCore_currentOnCore, ite_eq_right ?_]
  · exact hCur
  · rintro ⟨rfl, h⟩; rw [hCur] at h; cases h; exact hNe rfl

/-- **The per-core call keeps every core's current thread other than its
caller**: its writes are thread records and endpoints, the receiver's wake
(a run-queue insert) and the caller's removal. -/
theorem endpointCallOnCore_currentOnCore_kept (ep : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload) (c : CoreId) (st : SystemState) {d : CoreId} {u : SeLe4n.ThreadId}
    (hCur : st.scheduler.currentOnCore d = some u) (hNe : caller ≠ u) :
    (endpointCallOnCore ep caller payload c st).1.scheduler.currentOnCore d = some u := by
  have wk : ∀ (s : SystemState) r, s.scheduler.currentOnCore d = some u →
      (wakeThread s r c).1.scheduler.currentOnCore d = some u := fun s r h => by
    unfold wakeThread; dsimp only; rw [enqueueRunnableOnCore_currentOnCore]; exact h
  have pop : ∀ {s : SystemState} {side r tcb}, endpointQueuePopHead ep side st = .ok (r, tcb, s) →
      s.scheduler.currentOnCore d = some u := fun h => by
    rw [endpointQueuePopHead_scheduler_eq _ _ _ _ _ h]; exact hCur
  unfold endpointCallOnCore
  cases hEp : st.getEndpoint? ep with
  | none => simp only; split <;> exact hCur
  | some e =>
    simp only
    cases hH : e.recvHead with
    | some r =>
      simp only
      split
      · cases hP : endpointQueuePopHead ep true st with
        | error => exact hCur
        | ok v =>
          obtain ⟨recv, tcb, s1⟩ := v
          simp only
          cases hS : storeTcbIpcStateAndMessage s1 recv .ready
              (some (sendPayloadMessage st caller payload)) with
          | error => exact hCur
          | ok s2 =>
            simp only
            cases hS2 : storeTcbIpcStateAndMessage (wakeThread s2 recv c).1 caller
                (.blockedOnReply ep) none with
            | error => exact hCur
            | ok s4 =>
              simp only
              cases hL : SystemState.linkServerStashedReply caller recv s4 with
              | error => exact hCur
              | ok w =>
                obtain ⟨⟨⟩, s5⟩ := w
                simp only
                apply removeRunnableOnCore_currentOnCore_kept _ _ _ _ _ hNe
                rw [linkServerStashedReply_scheduler_eq _ _ _ _ hL,
                  storeTcbIpcStateAndMessage_scheduler_eq _ _ _ _ _ hS2]
                apply wk
                rw [storeTcbIpcStateAndMessage_scheduler_eq _ _ _ _ _ hS]
                exact pop hP
      · cases hP : endpointQueuePopHead ep true st with
        | error => exact hCur
        | ok v =>
          obtain ⟨recv, tcb, s1⟩ := v
          simp only
          cases hS : storeTcbReceiveComplete s1 recv
              (some (sendPayloadMessage st caller payload)) with
          | error => exact hCur
          | ok s2 =>
            simp only
            cases lookupTcb st caller with
            | none => exact hCur
            | some _ =>
              simp only
              rw [SystemState.updateTcb_scheduler]
              apply removeRunnableOnCore_currentOnCore_kept _ _ _ _ _ hNe
              apply wk
              rw [storeTcbReceiveComplete_scheduler_eq _ _ _ _ hS]
              exact pop hP
    | none =>
      simp only
      cases hE : endpointQueueEnqueue ep false caller st with
      | error => exact hCur
      | ok s1 =>
        simp only
        cases hS : storeTcbIpcStateAndMessage s1 caller (.blockedOnCall ep) none with
        | error => exact hCur
        | ok s2 =>
          simp only
          rw [recordSendCap_scheduler]
          apply removeRunnableOnCore_currentOnCore_kept _ _ _ _ _ hNe
          rw [storeTcbIpcStateAndMessage_scheduler_eq _ _ _ _ _ hS,
            endpointQueueEnqueue_scheduler_eq _ _ _ _ _ hE]
          exact hCur

/-- **The tail keeps every core's current thread other than the answered
thread**: the consumed count's restart writes a context, the removal takes the
answered thread off its placement alone, and the timeout delivery's Call keeps
every current thread but its caller's, its stage and record none. -/
theorem replyTimeoutTail_currentOnCore_kept (ctx : LabelingContext) (c : CoreId)
    (st : SystemState) (t : SeLe4n.ThreadId) (a : Bool) {d : CoreId} {u : SeLe4n.ThreadId}
    (hCur : st.scheduler.currentOnCore d = some u) (hNe : t ≠ u) :
    (replyTimeoutTail ctx c st t a).scheduler.currentOnCore d = some u := by
  rcases replyTimeoutTail_shape ctx c st t a with h | ⟨scId, sc, f, fctx, -, -, h⟩
  · rw [h]; exact hCur
  · rw [h]
    have h2 : (descheduleAtPlacement (st.updateSchedContext scId SchedContext.updateConsumed)
        t).scheduler.currentOnCore d = some u := by
      unfold descheduleAtPlacement descheduleAt
      split
      · exact removeRunnableOnCore_currentOnCore_kept _ _ _ _
          (by rw [SystemState.updateSchedContext_scheduler]; exact hCur) hNe
      · rw [SystemState.updateSchedContext_scheduler]; exact hCur
    rcases timeoutFaultDeliverOnCore_shape _ t f fctx c with e | ⟨tgt, -, ⟨st', er, hC, e⟩ |
        ⟨st', summary, sgi?, hC, e⟩⟩ <;> rw [e]
    · exact h2
    · have := endpointCallWithCapsOnCore_scheduler_eq tgt.endpoint t
        (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c
        (descheduleAtPlacement (st.updateSchedContext scId SchedContext.updateConsumed) t)
      rw [hC] at this
      rw [this]; exact endpointCallOnCore_currentOnCore_kept _ _ _ _ _ h2 hNe
    · have := endpointCallWithCapsOnCore_scheduler_eq tgt.endpoint t
        (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c
        (descheduleAtPlacement (st.updateSchedContext scId SchedContext.updateConsumed) t)
      rw [hC] at this
      unfold recordPendingFault
      rw [SystemState.updateTcb_scheduler, Architecture.stageWokenDelivery_scheduler_eq, this]
      exact endpointCallOnCore_currentOnCore_kept _ _ _ _ _ h2 hNe

end SeLe4n.Kernel
