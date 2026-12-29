-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.SuspendHolders
import SeLe4n.Kernel.SchedContext.YieldLinkInvariant
import SeLe4n.Kernel.SchedContext.YieldLinkFrame
import SeLe4n.Kernel.IPC.Invariant.EndpointRingPreservation

/-!
# A suspend keeps the wait rings and every context named by its holder

`CopyRegisters` (WS-SX SX74.1) restarts its target on the state its source's
suspend leaves, and the restart's cancel and resume read, on that state, the
wait rings (`waitRingsConsistent`) and every context named by its holder
(`holdersNameTheirContexts`).  This module carries both across every step of
`suspendThreadOnCore`, its scheduling point included: the IPC cancel keeps the
rings and the holders (`cancelIpcBlocking_preserves_waitRingsConsistent`,
`cancelIpcBlocking_holdersNameTheirContexts`); every later step writes run-queue
links, release links, yield links or a saved register file, none of which a
ring or a binding reads, and a run write keeps the rings as a run step
(`objectsRunStep`) whose re-enqueued thread is ready (`currentReadyOn`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Model.SystemState (RunQueueStage)
open SeLe4n.Kernel.Lifecycle.Suspend
open SeLe4n.Kernel.Concurrency (CoreId)

/-- WS-WQ WQ3.3: **the thread core `c` runs, if any, is ready** — what a
preemption reads before it puts that thread back on `c`'s run queue, through the
link pair a wait ring would otherwise hold. -/
def currentReadyOn (st : SystemState) (c : CoreId) : Prop :=
  ∀ t x, st.scheduler.currentOnCore c = some t → st.objects[t.toObjId]? = some (.tcb x) →
    x.ipcState = .ready

theorem currentReadyOn_of_none {st : SystemState} {c : CoreId}
    (h : st.scheduler.currentOnCore c = none) : currentReadyOn st c :=
  fun _ _ ht => by rw [h] at ht; cases ht

/-- Between scheduling points every current thread is runnable. -/
theorem currentReadyOn_of_dequeued {st : SystemState}
    (h : st.currentDequeuedUnique) (c : CoreId) : currentReadyOn st c := fun _ x ht hx => by
  obtain ⟨y, hy, hr⟩ := h.runnable ht
  rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp hy] at hx; cases hx; exact hr.1

-- ============================================================================
-- Two frames for the rings
-- ============================================================================

/-- **Two stores agreeing up to a rewrite `g` that keeps ring holders and what a
ring reads of a thread keep the rings.** -/
theorem waitRingsConsistent_of_mapAgree {st st' : SystemState} (g : KernelObject → KernelObject)
    (hA : ∀ x : SeLe4n.ObjId, (st'.objects[x]?).map g = (st.objects[x]?).map g)
    (hHold : ∀ o o', g o = g o' → o'.isRingHolder → o = o')
    (hTcb : ∀ o t, g o = g (.tcb t) → ∃ t', o = .tcb t' ∧ t'.ipcState = t.ipcState ∧
      WaitRing.SameRingFields t' t ∧ t'.runCoreCode = t.runCoreCode)
    (hC : waitRingsConsistent st) : waitRingsConsistent st' := by
  have back : ∀ (k : SeLe4n.ObjId) (o' : KernelObject), st'.objects[k]? = some o' → ∃ o, st.objects[k]? = some o ∧ g o' = g o := by
    intro k o' h
    have e := hA k
    rw [h] at e
    cases h2 : st.objects[k]? with
    | none => rw [h2] at e; cases e
    | some o => rw [h2] at e; exact ⟨o, rfl, Option.some.inj e⟩
  have fwd : ∀ (k : SeLe4n.ObjId) (o : KernelObject), st.objects[k]? = some o → ∃ o', st'.objects[k]? = some o' ∧ g o' = g o := by
    intro k o h
    have e := hA k
    rw [h] at e
    cases h2 : st'.objects[k]? with
    | none => rw [h2] at e; cases e
    | some o' => rw [h2] at e; exact ⟨o', rfl, Option.some.inj e⟩
  refine waitRingsConsistent_of_tcbLinkFrame hC ?_ ?_ ?_ ?_
  · intro k obj hk hH
    obtain ⟨o, ho, e⟩ := back k obj hk
    rw [hHold o obj e.symm hH] at ho; exact ho
  · intro k obj hk hH
    obtain ⟨o', ho', e⟩ := fwd k obj hk
    rw [hHold o' obj e hH] at ho'; exact ho'
  · intro k ty hk
    obtain ⟨o', ho', e⟩ := fwd k _ hk
    obtain ⟨t', rfl, h1, h2, -⟩ := hTcb o' ty e
    exact ⟨t', ho', h1, h2⟩
  · intro k tx hk
    obtain ⟨o, ho, e⟩ := back k _ hk
    obtain ⟨t', rfl, h1, h2, h3⟩ := hTcb o tx e.symm
    exact ⟨t', ho, h1.symm, h2.2.1.symm, h2.1.symm, h3.symm⟩

/-- A release-link write keeps the rings: it writes contexts alone. -/
theorem waitRingsConsistent_of_objectsAgreeOffReleaseLinks {st st' : SystemState}
    (h : st'.objectsAgreeOffReleaseLinks st) (hC : waitRingsConsistent st) :
    waitRingsConsistent st' :=
  waitRingsConsistent_of_mapAgree KernelObject.withoutRelease h
    (fun o o' e hH => by
      cases o' <;> simp only [KernelObject.isRingHolder] at hH <;>
        cases o <;> first | rfl | (cases e; done) | (simp only [KernelObject.withoutRelease] at e; first | (cases e; rfl) | (cases e; done)))
    (fun o t e => by
      cases o <;> simp only [KernelObject.withoutRelease] at e <;>
        first | (cases e; done) | (cases e; exact ⟨t, rfl, rfl, WaitRing.SameRingFields.refl _, rfl⟩))
    hC

/-- A yield-link write keeps the rings: it writes a thread's yield code and
return registers and a context's yield fields. -/
theorem waitRingsConsistent_of_objectsAgreeOffYield {st st' : SystemState}
    (h : SystemState.objectsAgreeOffYield st' st) (hC : waitRingsConsistent st) :
    waitRingsConsistent st' :=
  waitRingsConsistent_of_mapAgree KernelObject.withoutYield h
    (fun o o' e hH => by
      cases o' <;> simp only [KernelObject.isRingHolder] at hH <;>
        cases o <;> first | rfl | (cases e; done) | (simp only [KernelObject.withoutYield] at e; first | (cases e; rfl) | (cases e; done)))
    (fun o t e => by
      cases o <;> simp only [KernelObject.withoutYield] at e <;> first | (cases e; done) | skip
      rename_i t'
      have e' := congrArg (fun x : TCB => (x.ipcState, x.waitNextCode, x.waitPrevCode,
        x.runLeadNextCode, x.runLeadPrevCode, x.priority, x.runCoreCode)) (KernelObject.tcb.inj e)
      dsimp only [TCB.withoutYieldWrites] at e'
      simp only [Prod.mk.injEq] at e'
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := e'
      exact ⟨t', rfl, h1, ⟨h2, h3, h4, h5, h6⟩, h7⟩)
    hC

/-- A thread rewritten in its slot keeping what a ring reads of it. -/
theorem waitRingsConsistent_rewriteObject_tcb {st : SystemState} {k : SeLe4n.ObjId} {t t' : TCB}
    (h : st.rewriteAdmissible k (.tcb t')) (hInv : st.objects.invExt)
    (hT : st.objects[k]? = some (.tcb t)) (hI : t'.ipcState = t.ipcState)
    (hS : WaitRing.SameRingFields t' t) (hRc : t'.runCoreCode = t.runCoreCode)
    (hC : waitRingsConsistent st) : waitRingsConsistent (st.rewriteObject k (.tcb t') h) := by
  have hSelf := SystemState.rewriteObject_objects_self st _ _ h hInv
  have hO : ∀ j, k ≠ j → (st.rewriteObject k (.tcb t') h).objects[j]? = st.objects[j]? :=
    fun j hj => SystemState.rewriteObject_objects_ne st _ j _ h hj hInv
  refine waitRingsConsistent_of_tcbLinkFrame hC ?_ ?_ ?_ ?_
  · intro j obj hj hH
    by_cases e : k = j
    · subst e; rw [hSelf] at hj; cases hj; exact absurd hH id
    · rwa [hO j e] at hj
  · intro j obj hj hH
    by_cases e : k = j
    · subst e; rw [hT] at hj; cases hj; exact absurd hH id
    · rwa [hO j e]
  · intro j ty hj
    by_cases e : k = j
    · subst e; rw [hT] at hj; cases hj; exact ⟨t', hSelf, hI, hS⟩
    · exact ⟨ty, by rw [hO j e]; exact hj, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro j tx hj
    by_cases e : k = j
    · subst e; rw [hSelf] at hj; cases hj; exact ⟨t, hT, hI, hS.2.1, hS.1, hRc⟩
    · exact ⟨tx, by rw [← hO j e]; exact hj, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- The suspend's steps keep the rings
-- ============================================================================

/-- seL4-MCS's `cancelIPC` as the suspend runs it keeps the rings: the head cut,
then the teardown. -/
theorem cancelIpcKeepingContexts_waitRingsConsistent (st : SystemState) (t : SeLe4n.ThreadId)
    (tcb : TCB) (hInv : st.objects.invExt) (hC : waitRingsConsistent st)
    (hNR : ¬ t.isReserved) (hT0 : st.getTcb? t = some tcb) :
    waitRingsConsistent (cancelIpcKeepingContexts st t tcb) := by
  have hI1 := cutCancelledCallerHead_preserves_objects_invExt st tcb hInv
  have hC1 := cutCancelledCallerHead_waitRingsConsistent st tcb hInv hC
  have hIp := cutCancelledCallerHead_getTcb?_map st tcb TCB.ipcState (fun _ => rfl) hInv t
  rw [hT0] at hIp
  obtain ⟨x, hx, hxI⟩ := Option.map_eq_some_iff.mp hIp
  have hX : tcb.ipcState.ringWait? = none ∨ x = tcb := by
    unfold cutCancelledCallerHead at hx
    split at hx
    · next r hS => exact .inl (by rw [hS]; rfl)
    · rw [hT0] at hx; exact .inr (Option.some.inj hx).symm
  unfold cancelIpcKeepingContexts
  exact cancelIpcBlocking_preserves_waitRingsConsistent _ t tcb x hI1 hC1 hNR hx hX hxI

/-- The removal from a placement keeps the rings: a run step. -/
theorem descheduleAt_waitRingsConsistent (st : SystemState) (t : SeLe4n.ThreadId)
    (p : Option CoreId) (hR : st.runQueueRefined) (hC : waitRingsConsistent st) :
    waitRingsConsistent (descheduleAt st t p) := by
  unfold descheduleAt
  split
  · exact waitRingsConsistent_of_objectsAgreeOffRunLinks
      (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _)
      (SystemState.runDescheduleOnCore_objectsRunStep t (hR _)) hC
  · exact hC

/-- The preemption keeps the rings: a register save, then a run step that
re-enqueues a ready thread. -/
theorem preemptCurrentOnCore_waitRingsConsistent (st : SystemState) (c : CoreId)
    (incoming : SeLe4n.ThreadId) (hInv : st.objects.invExt) (hR : st.runQueueRefined)
    (hCR : currentReadyOn st c) (hC : waitRingsConsistent st) :
    waitRingsConsistent (preemptCurrentOnCore st c incoming) := by
  unfold preemptCurrentOnCore
  split
  · exact hC
  · rename_i prev hCur
    split
    · exact hC
    · split
      · rename_i prevTcb h _
        have hO := (SystemState.getTcb?_eq_some_iff _ _ _).mp h
        have hAdm := SystemState.rewriteAdmissible_tcb h
          { prevTcb with registerContext := st.machine.regsOnCore c }
        have hC1 := waitRingsConsistent_rewriteObject_tcb hAdm hInv hO rfl
          (WaitRing.SameRingFields.refl _) rfl hC
        have hR1 := SystemState.rewriteObject_tcb_runQueueRefined
          (t' := { prevTcb with registerContext := st.machine.regsOnCore c }) hAdm hInv h
          (fun _ => rfl) hR
        refine waitRingsConsistent_of_objectsAgreeOffRunLinks
          (SystemState.runEnqueueOnCore_objectsAgreeOffRunLinks _ c prev _)
          (SystemState.runEnqueueOnCore_objectsRunStep _ (hR1 c) fun x hx => .inr ?_) hC1
        rw [SystemState.rewriteObject_objects_self _ _ _ _ hInv] at hx
        cases hx; exact hCR prev prevTcb hCur hO
      · exact hC

/-- The switch keeps the rings: the preemption, then the incoming thread's
removal, a run step. -/
theorem switchToThreadOnCore_waitRingsConsistent {st st' : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} (hInv : st.objects.invExt) (hR : st.runQueueRefined)
    (hCR : currentReadyOn st c) (hC : waitRingsConsistent st)
    (h : switchToThreadOnCore st c tid = .ok st') : waitRingsConsistent st' := by
  have hC1 := preemptCurrentOnCore_waitRingsConsistent st c tid hInv hR hCR hC
  have hR1 := ((preemptCurrentOnCore_runQueueLinkStage st c tid).links hInv hR).2
  refine waitRingsConsistent_of_objects_eq (switchToThreadOnCore_ok_objects st st' c tid h) ?_
  exact waitRingsConsistent_of_objectsAgreeOffRunLinks
    (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks _ c tid)
    (SystemState.runRemoveOnCore_objectsRunStep tid (hR1 c)) hC1

/-- Parking an unfunded head keeps the rings: a removal, a run step. -/
theorem parkUnfundedHeadOnCore_waitRingsConsistent (st : SystemState) (c : CoreId)
    (hR : st.runQueueRefined) (hC : waitRingsConsistent st) :
    waitRingsConsistent (parkUnfundedHeadOnCore st c) :=
  parkUnfundedHeadOnCore_ind (P := waitRingsConsistent)
    (waitRingsConsistent_of_objects_eq (st := st) rfl hC)
    fun t => waitRingsConsistent_of_objects_eq (st := st.runRemoveOnCore c t) rfl
      (waitRingsConsistent_of_objectsAgreeOffRunLinks
        (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks st c t)
        (SystemState.runRemoveOnCore_objectsRunStep t (hR c)) hC)

/-- **The scheduling point keeps the rings**, when the thread the core runs is
ready. -/
theorem handleRescheduleSgiOnCore_waitRingsConsistent {st st' : SystemState} {c : CoreId}
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hCR : currentReadyOn st c)
    (hC : waitRingsConsistent st) (h : handleRescheduleSgiOnCore st c = .ok st') :
    waitRingsConsistent st' := by
  have hPark : waitRingsConsistent (parkUnfundedHeadOnCore (dropCurrentOnCore st c) c) :=
    parkUnfundedHeadOnCore_waitRingsConsistent _ c
      ((dropCurrentOnCore_runQueueSwitchStage st c).1.links hInv hR).2
      (waitRingsConsistent_of_objects_eq (dropCurrentOnCore_objects st c)
        (preemptCurrentOnCore_waitRingsConsistent st c _ hInv hR hCR hC))
  unfold handleRescheduleSgiOnCore at h
  split at h
  · cases h
  · split at h
    · cases h; exact hPark
    · cases h; exact parkUnfundedHeadOnCore_waitRingsConsistent st c hR hC
  · split at h
    · split at h
      · cases h
        rename_i st₁ hSw
        exact waitRingsConsistent_of_objects_eq (st := st₁) rfl
          (switchToThreadOnCore_waitRingsConsistent hInv hR hCR hC hSw)
      · split at h
        · cases h; exact hPark
        · cases h; exact parkUnfundedHeadOnCore_waitRingsConsistent st c hR hC
    · cases h; exact waitRingsConsistent_of_objects_eq (st := st) rfl hC

/-- **The thread suspend keeps the rings**: seL4-MCS's `cancelIPC`, the removal
from its placement, three writes no ring reads, `tcbReleaseRemove`, the
yield-link cancel and the scheduling point, whose preempted thread is ready
since between scheduling points every current thread is runnable. -/
theorem suspendThreadOnCore_waitRingsConsistent {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {executingCore : CoreId}
    {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt) (hRQ : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hNI : isIdleThreadId vtid.val = false) (hRings : waitRingsConsistent st)
    (hStep : suspendThreadOnCore st vtid executingCore = .ok (st', sgi?)) :
    waitRingsConsistent st' := by
  simp only [suspendThreadOnCore] at hStep
  split at hStep
  case h_2 => exact absurd hStep (by simp)
  case h_1 tcb hT =>
    split at hStep
    case isTrue => cases hStep; exact hRings
    case isFalse hA =>
      revert hStep; generalize SeLe4n.Kernel.Lifecycle.TcbRegisters.suspendKeepsRestartPc _ _ _ _ = keep; intro hStep
      have S1 := cancelIpcKeepingContexts_runQueueStage st vtid.val tcb hRings
        (cancelVictimWaits.of_getTcb hT)
      obtain ⟨hI1, hR1⟩ := S1.1.links hInv hRQ
      have W1 := cancelIpcKeepingContexts_waitRingsConsistent st vtid.val tcb hInv hRings
        (by simp [ValidThreadId.isReserved_false vtid]) hT
      have W2 := descheduleAt_waitRingsConsistent _ vtid.val (placedCoreOf? st vtid.val) hR1 W1
      have hI2 := (FinaliseFrame.descheduleAt _ vtid.val (placedCoreOf? st vtid.val) hI1).invExt
      have W3 : waitRingsConsistent (clearPendingStateValid (descheduleAt
          (cancelIpcKeepingContexts st vtid.val tcb) vtid.val (placedCoreOf? st vtid.val)) vtid) := by
        unfold clearPendingStateValid clearPendingState
        exact waitRingsConsistent_updateTcb_keeping hI2 W2
          fun _ => ⟨rfl, WaitRing.SameRingFields.refl _, rfl⟩
      have hI3 : (clearPendingStateValid (descheduleAt
          (cancelIpcKeepingContexts st vtid.val tcb) vtid.val (placedCoreOf? st vtid.val))
            vtid).objects.invExt := by
        unfold clearPendingStateValid clearPendingState
        exact SystemState.updateTcb_preserves_objects_invExt _ _ _ hI2
      have W4 := waitRingsConsistent_updateTcb_keeping (t := vtid.val)
        (f := (TCB.suspended keep)) hI3 W3
        fun _ => ⟨rfl, WaitRing.SameRingFields.refl _, rfl⟩
      have hI4 := SystemState.updateTcb_preserves_objects_invExt _ vtid.val
        (TCB.suspended keep) hI3
      have W5 := waitRingsConsistent_of_objectsAgreeOffReleaseLinks
        (releaseRemoveThread_agree _ vtid.val) W4
      have hI5 := releaseRemoveThread_objects_invExt _ vtid.val hI4
      have W6 := waitRingsConsistent_of_objectsAgreeOffYield
        (SystemState.cancelYieldTo_objectsAgreeOffYield _ vtid.val hI5) W5
      have hS7 := suspendThreadOnCore_cancelled_runQueueEntryStage keep hNI hRings hT hA
      obtain ⟨hI7, hR7⟩ := hS7.1.links hInv hRQ
      have hD7 := hS7.2 hInv hRQ hR7 hD
      unfold suspendRescheduleOnCore at hStep
      repeat' split at hStep
      all_goals first
        | (cases hStep; done)
        | (rename_i hH; rw [Except.ok.injEq, Prod.mk.injEq] at hStep; rw [← hStep.1]
           exact handleRescheduleSgiOnCore_waitRingsConsistent hI7 hR7
             (currentReadyOn_of_dequeued hD7 _) W6 hH)
        | (rw [Except.ok.injEq, Prod.mk.injEq] at hStep; rw [← hStep.1]; exact W6)

-- ============================================================================
-- The suspend's steps keep every context named by its holder
-- ============================================================================

/-- A release-link write keeps every binding code. -/
theorem bindingLinksAgree.of_agreeOffReleaseLinks {st st' : SystemState}
    (h : st'.objectsAgreeOffReleaseLinks st) : bindingLinksAgree st st' :=
  fun o => proj_eq_of_map_eq _ _ (fun o => by cases o <;> rfl) (h o)

/-- A yield-link write keeps every binding code. -/
theorem bindingLinksAgree.of_agreeOffYield {st st' : SystemState}
    (h : SystemState.objectsAgreeOffYield st' st) : bindingLinksAgree st st' :=
  fun o => proj_eq_of_map_eq _ _ (fun o => by cases o <;> rfl) (h o)

/-- A thread rewritten in its slot keeping its binding codes. -/
theorem bindingLinksAgree.rewriteObject_tcb {st : SystemState} {k : SeLe4n.ObjId} {t t' : TCB}
    (h : st.rewriteAdmissible k (.tcb t')) (hInv : st.objects.invExt)
    (hT : st.objects[k]? = some (.tcb t)) (h1 : t'.scBindingScCode = t.scBindingScCode)
    (h2 : t'.scBindingOwnerCode = t.scBindingOwnerCode) :
    bindingLinksAgree st (st.rewriteObject k (.tcb t') h) := fun o => by
  rw [SystemState.rewriteObject_objects]
  exact proj_insert_eq _ hInv (by rw [hT]; simp [schedBindingLinksOf, h1, h2]) o

/-- The preemption keeps every binding code: a register save and a run write. -/
theorem preemptCurrentOnCore_bindingLinksAgree (st : SystemState) (c : CoreId)
    (incoming : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    bindingLinksAgree st (preemptCurrentOnCore st c incoming) := by
  unfold preemptCurrentOnCore
  split
  · exact fun _ => rfl
  · split
    · exact fun _ => rfl
    · split
      · rename_i prevTcb h _
        have hO := (SystemState.getTcb?_eq_some_iff _ _ _).mp h
        exact (bindingLinksAgree.rewriteObject_tcb
          (t' := { prevTcb with registerContext := st.machine.regsOnCore c })
          (SystemState.rewriteAdmissible_tcb h _) hInv hO rfl rfl).trans (bindingLinksAgree.of_agreeOffRunLinks
            (SystemState.runEnqueueOnCore_objectsAgreeOffRunLinks _ c _ _))
      · exact fun _ => rfl

/-- **The scheduling point keeps every binding code.** -/
theorem handleRescheduleSgiOnCore_bindingLinksAgree {st st' : SystemState} {c : CoreId}
    (hInv : st.objects.invExt) (h : handleRescheduleSgiOnCore st c = .ok st') :
    bindingLinksAgree st st' := by
  have hPark : ∀ s, bindingLinksAgree st s →
      bindingLinksAgree st (parkUnfundedHeadOnCore s c) := fun s hs =>
    hs.trans (bindingLinksAgree.of_agreeOffRunLinks (parkUnfundedHeadOnCore_objectsAgreeOffRunLinks s c))
  have hDrop : bindingLinksAgree st (dropCurrentOnCore st c) :=
    (preemptCurrentOnCore_bindingLinksAgree st c _ hInv).trans
      (bindingLinksAgree.of_objects_eq (dropCurrentOnCore_objects st c))
  unfold handleRescheduleSgiOnCore at h
  split at h
  · cases h
  · split at h
    · cases h; exact hPark _ hDrop
    · cases h; exact hPark _ fun _ => rfl
  · split at h
    · split at h
      · cases h
        rename_i st₁ hSw
        exact (((preemptCurrentOnCore_bindingLinksAgree st c _ hInv).trans
          (bindingLinksAgree.of_agreeOffRunLinks
            (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks _ c _))).trans
          (bindingLinksAgree.of_objects_eq (switchToThreadOnCore_ok_objects st st₁ c _ hSw))).trans
          (bindingLinksAgree.of_objects_eq rfl)
      · split at h
        · cases h; exact hPark _ hDrop
        · cases h; exact hPark _ fun _ => rfl
    · cases h; exact bindingLinksAgree.of_objects_eq rfl

/-- **The thread suspend keeps every context named by its holder**: the IPC
cancel keeps it (`cancelIpcBlocking_holdersNameTheirContexts`), and every later
step keeps every binding code. -/
theorem suspendThreadOnCore_holdersNameTheirContexts {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {executingCore : CoreId}
    {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt) (hH : holdersNameTheirContexts st)
    (hStep : suspendThreadOnCore st vtid executingCore = .ok (st', sgi?)) :
    holdersNameTheirContexts st' := by
  simp only [suspendThreadOnCore] at hStep
  split at hStep
  case h_2 => exact absurd hStep (by simp)
  case h_1 tcb hT =>
    split at hStep
    case isTrue => cases hStep; exact hH
    case isFalse hA =>
      revert hStep; generalize SeLe4n.Kernel.Lifecycle.TcbRegisters.suspendKeepsRestartPc _ _ _ _ = keep; intro hStep
      have hI0 := cutCancelledCallerHead_preserves_objects_invExt st tcb hInv
      have hI1 := cancelIpcKeepingContexts_preserves_objects_invExt st vtid.val tcb hInv
      have H1 : holdersNameTheirContexts (cancelIpcKeepingContexts st vtid.val tcb) :=
        cancelIpcBlocking_holdersNameTheirContexts _ vtid.val tcb hI0
          (cutCancelledCallerHead_holdersNameTheirContexts st tcb hInv hH)
      have hI2 := (FinaliseFrame.descheduleAt _ vtid.val (placedCoreOf? st vtid.val) hI1).invExt
      have A2 : bindingLinksAgree (cancelIpcKeepingContexts st vtid.val tcb)
          (descheduleAt (cancelIpcKeepingContexts st vtid.val tcb) vtid.val
            (placedCoreOf? st vtid.val)) := by
        unfold descheduleAt
        split
        · exact bindingLinksAgree.of_agreeOffRunLinks
            (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _)
        · exact fun _ => rfl
      have A3 : bindingLinksAgree (descheduleAt (cancelIpcKeepingContexts st vtid.val tcb)
          vtid.val (placedCoreOf? st vtid.val))
          (clearPendingStateValid (descheduleAt (cancelIpcKeepingContexts st vtid.val tcb)
            vtid.val (placedCoreOf? st vtid.val)) vtid) := by
        unfold clearPendingStateValid clearPendingState
        exact bindingLinksAgree.updateTcb _ _ _ hI2 fun _ => ⟨rfl, rfl⟩
      have hI3 : (clearPendingStateValid (descheduleAt
          (cancelIpcKeepingContexts st vtid.val tcb) vtid.val (placedCoreOf? st vtid.val))
            vtid).objects.invExt := by
        unfold clearPendingStateValid clearPendingState
        exact SystemState.updateTcb_preserves_objects_invExt _ _ _ hI2
      have A4 := bindingLinksAgree.updateTcb _ vtid.val
        (TCB.suspended keep) hI3 fun _ => ⟨rfl, rfl⟩
      have hI4 := SystemState.updateTcb_preserves_objects_invExt _ vtid.val
        (TCB.suspended keep) hI3
      have A5 := bindingLinksAgree.of_agreeOffReleaseLinks (releaseRemoveThread_agree
        ((clearPendingStateValid (descheduleAt (cancelIpcKeepingContexts st vtid.val tcb)
          vtid.val (placedCoreOf? st vtid.val)) vtid).updateTcb vtid.val
            (TCB.suspended keep)) vtid.val)
      have hI5 := releaseRemoveThread_objects_invExt _ vtid.val hI4
      have A6 := bindingLinksAgree.of_agreeOffYield
        (SystemState.cancelYieldTo_objectsAgreeOffYield _ vtid.val hI5)
      have hI6 := SystemState.cancelYieldTo_preserves_objects_invExt _ vtid.val hI5
      have H6 := holdersNameTheirContexts.of_binding
        ((((A2.trans A3).trans A4).trans A5).trans A6) H1
      unfold suspendRescheduleOnCore at hStep
      repeat' split at hStep
      all_goals first
        | (cases hStep; done)
        | (rename_i hS; rw [Except.ok.injEq, Prod.mk.injEq] at hStep; rw [← hStep.1]
           exact holdersNameTheirContexts.of_binding
             (handleRescheduleSgiOnCore_bindingLinksAgree hI6 hS) H6)
        | (rw [Except.ok.injEq, Prod.mk.injEq] at hStep; rw [← hStep.1]; exact H6)

end SeLe4n.Kernel
