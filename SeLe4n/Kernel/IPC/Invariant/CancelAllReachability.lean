/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
-- STATUS: staged for WS-ZA ZA5.4 part 23 — the finalisation keeps `ipcReachable`, staged with `IPC.Invariant.Reachability`, whose staged pack it extends.
import SeLe4n.Kernel.IPC.Invariant.Reachability
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Capability
import SeLe4n.Kernel.Scheduler.Operations.PerCoreWake

/-!
# The finalisation keeps the reachable state

WS-ZA ZA5.4 part 23: the finalisation a final delete runs before its retire
(`finaliseFinalObject`: seL4's `cancelAllIPC`, `unbindMaybeNotification` and
`cancelAllSignals`) keeps `ipcReachable`, so the finalising delete's retire
(`retireFinalisedObject`) does.  Each conjunct is carried one walk step at a
time (`finaliseFinalObject_closed`), except the run queues' agreement with the
threads' links, which is the finalisation's run-queue stage
(`finaliseFinalObject_runQueueEntryStage`).

WS-ZA ZA5.4 part 25: a busy reply's finalisation cancels its caller, and a scheduling context's unlinks the head of its
reply stack, so two steps write reply stack links.  The donation chains are
therefore carried step by step too (`finaliseStepInvariant`): a step that writes
no reply keeps them by its write frame, the unstack by
`finaliseUnstack_preserves_donationChainWellFormed`, and the caller's cancel by
the splice's and the consume's own carriage.  The caller made
`.ready` keeps what the notification queues read of it (`NtfnFrame`): the queues
name only "blocked on this notification".

* **The notification queues** (`waitRingsConsistent`).  An endpoint
  waiter's pop writes the endpoint and two threads' endpoint-queue links; its
  cancel makes a thread blocked on no notification `.ready`; its wake writes run
  links.  A notification waiter's cancel takes it out of the ring wherever it
  waits — the rings closed over it and its own links cleared
  (`WaitRing.removeLinks`), the notification given the ring's new first waiter —
  and makes it `.ready`.
  The unbind writes the thread's binding and the notification's.
* **The timeout budgets**: no step writes a budget.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- §1  Primitive writes
-- ============================================================================

/-- An object rewritten in its slot, read key by key. -/
theorem modifyObject_objects_getElem {st : SystemState} {k : SeLe4n.ObjId}
    {f : KernelObject → KernelObject} (hInv : st.objects.invExt) (x : SeLe4n.ObjId) :
    (st.modifyObject k f).objects[x]? = if k = x then (st.objects[k]?).map f else st.objects[x]? := by
  unfold SystemState.modifyObject
  cases hG : st.objects[k]? with
  | none =>
    have e : st.objects.modify k f = st.objects := by
      exact ObjectStore.modify_of_getElem?_none hG _
    show (st.objects.modify k f)[x]? = _
    rw [e]; split
    · next h => subst h; exact hG
    · rfl
  | some o =>
    show (st.objects.modify k f)[x]? = _
    rw [ObjectStore.modify_of_getElem? hG]
    split
    · next h => subst h; exact ObjectStore.getElem?_insert_self st.objects k (f o) hInv
    · next h =>
      exact ObjectStore.getElem?_insert_ne st.objects (f o) (Ne.symm h) hInv

/-- A ring read through a write that touches no thread is the same ring. -/
theorem waitRing.modifyObject_nonTcb {s : SystemState} {oid k : SeLe4n.ObjId} {h : UInt64}
    {q : List WaitRing.Word} (hq : waitRing s oid h q) {f : KernelObject → KernelObject}
    (hInv : s.objects.invExt) (hf : ∀ o, (∀ t, o ≠ .tcb t) → ∀ t, f o ≠ .tcb t)
    (hk : ∀ t, s.objects[k]? ≠ some (.tcb t)) :
    waitRing (s.modifyObject k f) oid h q := by
  have hTcb : ∀ (x : SeLe4n.ObjId) (t : TCB), (s.modifyObject k f).objects[x]? = some (.tcb t) ∨
      s.objects[x]? = some (.tcb t) → (s.modifyObject k f).objects[x]? = s.objects[x]? := by
    intro x t hx
    rw [modifyObject_objects_getElem hInv]
    split
    · next e =>
      subst e
      exfalso
      rcases hx with hx | hx
      · rw [modifyObject_objects_getElem hInv, ite_eq_left rfl] at hx
        cases hG : s.objects[k]? with
        | none => rw [hG] at hx; cases hx
        | some o =>
          rw [hG] at hx
          exact hf o (fun t ht => hk t (by rw [hG, ht])) t (Option.some.inj hx)
      · exact hk t hx
    · rfl
  refine hq.transfer rfl (fun x _ ty hy => ⟨ty, (hTcb _ ty (.inr hy)).trans hy, rfl,
    WaitRing.SameRingFields.refl ty⟩) (fun x tx hx hb => ⟨tx, (hTcb _ tx (.inl hx)).symm.trans hx, hb⟩)

/-- A thread rewritten keeping its timeout budget frames every budget. -/
theorem timeoutBudgetFrame_updateTcb (st : SystemState) (t : SeLe4n.ThreadId) {f : TCB → TCB}
    (hInv : st.objects.invExt) (hf : ∀ x, (f x).timeoutBudget = x.timeoutBudget) :
    timeoutBudgetFrame st (st.updateTcb t f) := by
  intro tid tcb' h
  by_cases e : t.toObjId = tid.toObjId
  · cases hG : st.getTcb? t with
    | none => rw [SystemState.updateTcb_eq_self_of_none hG] at h; exact ⟨tcb', h, rfl⟩
    | some x =>
      have hT := (SystemState.getTcb?_eq_some_iff st t x).mp hG
      rw [← e, updateTcb_objects_self_of_tcb f hInv hT] at h
      cases h
      exact ⟨x, e ▸ hT, (hf x).symm⟩
  · rw [SystemState.updateTcb_objects_ne _ _ _ _ e hInv] at h
    exact ⟨tcb', h, rfl⟩

/-- An object rewritten in its slot by an update that writes no thread, over
an object that is no thread, frames every budget. -/
theorem timeoutBudgetFrame_modifyObject_nonTcb (st : SystemState) (k : SeLe4n.ObjId)
    {f : KernelObject → KernelObject} (hInv : st.objects.invExt)
    (hf : ∀ o, (∀ t, o ≠ .tcb t) → ∀ t, f o ≠ .tcb t)
    (hk : ∀ t, st.objects[k]? ≠ some (.tcb t)) :
    timeoutBudgetFrame st (st.modifyObject k f) := by
  intro tid tcb' h
  rw [modifyObject_objects_getElem hInv] at h
  split at h
  · next e =>
    cases hG : st.objects[k]? with
    | none => rw [hG] at h; cases h
    | some o =>
      rw [hG] at h
      exact absurd (Option.some.inj h) (hf o (fun t ht => hk t (by rw [hG, ht])) tcb')
  · exact ⟨tcb', h, rfl⟩

-- ============================================================================
-- §2  An endpoint waiter's cancel
-- ============================================================================

/-- WS-WQ: the endpoint word's rewrite is blind to the rings. -/
theorem popEndpoint_ringBlind (w : UInt64) : WaitRing.RingBlind (popEndpoint w) id := by
  refine ⟨fun _ => rfl, fun o ho t h => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  cases o <;> simp_all [popEndpoint]

/-- A rewrite of ring links alone frames every budget. -/
theorem timeoutBudgetFrame_of_linkRewrite {st : SystemState} {o' : ObjectStore}
    (hR : WaitRing.LinkRewrite st.objects o') : timeoutBudgetFrame st { st with objects := o' } := by
  intro tid tcb' h
  change o'[tid.toObjId]? = _ at h
  rcases hR.2.2 tid.toObjId with e | ⟨t, t', h0, h1, np, nn, lp, ln, rfl⟩
  · exact ⟨tcb', e.symm.trans h, rfl⟩
  · rw [h1] at h; cases h; exact ⟨t, h0, rfl⟩

/-- **The endpoint ring's in-place removal frames every budget**: an endpoint
rewritten, then ring links. -/
theorem timeoutBudgetFrame_storeQueueRemoveWords {st : SystemState} {e : SeLe4n.ObjId}
    {ep : Endpoint} (t : SeLe4n.ThreadId) (h c : UInt64) (hInv : st.objects.invExt)
    (hE : st.objects[e]? = some (.endpoint ep)) :
    timeoutBudgetFrame st (storeQueueRemoveWords st e t h c) := by
  unfold storeQueueRemoveWords
  have h1 := timeoutBudgetFrame_modifyObject_nonTcb st e (f := popEndpoint c) hInv
    (fun o ho t' => by cases o <;> simp_all [popEndpoint]) (fun t' h' => by rw [hE] at h'; cases h')
  exact h1.trans (timeoutBudgetFrame_of_linkRewrite (WaitRing.LinkRewrite.removeLinks _ _ _))

/-- The removed waiter is still a thread after the endpoint ring's in-place
removal. -/
theorem storeQueueRemoveWords_tcb {st : SystemState} {e : SeLe4n.ObjId} {ep : Endpoint}
    {t : SeLe4n.ThreadId} {tcb : TCB} (h c : UInt64) (hInv : st.objects.invExt)
    (hE : st.objects[e]? = some (.endpoint ep)) (hTo : st.objects[t.toObjId]? = some (.tcb tcb)) :
    ∃ t1, (storeQueueRemoveWords st e t h c).objects[t.toObjId]? = some (.tcb t1) := by
  have hte : t.toObjId ≠ e := fun h => by rw [h, hE] at hTo; cases hTo
  have hT1 : (st.modifyObject e (popEndpoint c)).objects[t.toObjId]? = some (.tcb tcb) := by
    rw [modifyObject_objects_getElem hInv, ite_eq_right (Ne.symm hte)]; exact hTo
  obtain ⟨t1, hT2, -⟩ := (WaitRing.LinkRewrite.removeLinks _ h t.word).tcb_fwd hT1
  exact ⟨t1, hT2⟩

/-- **WS-WQ: an endpoint waiter leaves its ring, its IPC ended**: the endpoint
takes the ring's new first waiter, the rings close over the waiter and clear its
links (`storeQueueRemoveWords`), and the waiter is left waiting on nothing (`g`)
— one ring removal (`waitRingsConsistent_of_ringRemove`). -/
theorem waitRingsConsistent_endpointRemoveEnded {st : SystemState} {e : SeLe4n.ObjId}
    {ep : Endpoint} {t : SeLe4n.ThreadId} {tcb : TCB} (g : TCB → TCB)
    (hInv : st.objects.invExt) (hC : waitRingsConsistent st)
    (hE : st.objects[e]? = some (.endpoint ep)) (hTo : st.objects[t.toObjId]? = some (.tcb tcb))
    (hB : tcb.ipcState.ringWait? = some e)
    (hg : ∀ x, (g x).ipcState.ringWait? = none ∧ (g x).waitPrevCode = x.waitPrevCode ∧
      (g x).waitNextCode = x.waitNextCode) :
    waitRingsConsistent ((storeQueueRemoveWords st e t ep.waitHeadCode
      (WaitRing.removeHead st.objects ep.waitHeadCode t.word)).updateTcb t g) := by
  obtain ⟨q, hq⟩ := hC.epRing hE
  have h0 : t.word ≠ 0 := fun h => hq.1.nonzero (h ▸ hq.mem_of_waits hTo hB)
  have hte : t.toObjId ≠ e := fun h => by rw [h, hE] at hTo; cases hTo
  generalize hc : WaitRing.removeHead st.objects ep.waitHeadCode t.word = c
  unfold storeQueueRemoveWords
  dsimp only
  have hI1 := modifyObject_preserves_objects_invExt (f := popEndpoint c) (k := e) hInv
  have hG1 := modifyObject_objects_getElem (f := popEndpoint c) (k := e) hInv
  have hComm : WaitRing.removeLinks (st.modifyObject e (popEndpoint c)).objects ep.waitHeadCode
      t.word = (WaitRing.removeLinks st.objects ep.waitHeadCode t.word).mapValueAt e
        (popEndpoint c) := by
    rw [SystemState.modifyObject_eq_mapValueAt st e (popEndpoint c)]
    exact WaitRing.removeLinks_mapValueAt (popEndpoint_ringBlind c) _ _ _ _
  generalize st.modifyObject e (popEndpoint c) = s1 at hI1 hG1 hComm ⊢
  have hL := WaitRing.LinkRewrite.removeLinks s1.objects ep.waitHeadCode t.word
  have hT1 : s1.objects[t.toObjId]? = some (.tcb tcb) := by
    rw [hG1, ite_eq_right (Ne.symm hte)]; exact hTo
  have hE1 : s1.objects[e]? = some (.endpoint { ep with waitHeadCode := c }) := by
    rw [hG1, ite_eq_left rfl, hE]; rfl
  obtain ⟨t1, hT2, -⟩ := hL.tcb_fwd hT1
  obtain ⟨hNx0, hPv0, -, -⟩ := WaitRing.clearOwnO_links _ h0 hT2
  have hI2 := hL.1 hI1
  generalize hs2 : ({ s1 with objects := WaitRing.removeLinks s1.objects ep.waitHeadCode t.word } :
    SystemState) = s2
  have hO2 : s2.objects = WaitRing.removeLinks s1.objects ep.waitHeadCode t.word := by rw [← hs2]
  rw [← hO2] at hI2 hT2 hComm
  have hO3 : ∀ x, t.toObjId ≠ x → (s2.updateTcb t g).objects[x]? = s2.objects[x]? :=
    fun x hx => SystemState.updateTcb_objects_ne _ _ _ x hx hI2
  refine waitRingsConsistent_of_ringRemove (obj' := .endpoint { ep with waitHeadCode := c })
    hC hE trivial hTo hB ?_ trivial (by rw [← hc]; rfl) (fun s _ h => by cases s <;> exact h) ?_ ?_ ?_
  · rw [hO3 _ hte, hO2]
    exact (hL.non_tcb fun x h => by rw [hE1] at h; cases h).trans hE1
  · refine ⟨_, updateTcb_objects_self_of_tcb _ hI2 hT2, (hg t1).1, ?_, ?_⟩
    · rw [(hg t1).2.1]; exact hPv0
    · rw [(hg t1).2.2]; exact hNx0
  · intro x hx hxt
    have hne : ¬ ((e == x) = true) := fun h => hx (beq_iff_eq.mp h).symm
    rw [hO3 _ (Ne.symm hxt), hComm, ObjectStore.getElem?_mapValueAt, ite_eq_right hne]
    rfl
  · intro x hx hxt tx ty h1 h2
    have hne : ¬ ((e == x) = true) := fun h => hx (beq_iff_eq.mp h).symm
    rw [hO3 _ (Ne.symm hxt), hComm, ObjectStore.getElem?_mapValueAt, ite_eq_right hne] at h1
    have e := h1.symm.trans h2
    cases e; exact TCB.RunPairStep.refl _

/-- A cancelled endpoint waiter waits on nothing and keeps its ring links. -/
theorem cancelledEndpointWaiterTcb_ended (x : TCB) :
    (cancelledEndpointWaiterTcb x).ipcState.ringWait? = none ∧
      (cancelledEndpointWaiterTcb x).waitPrevCode = x.waitPrevCode ∧
      (cancelledEndpointWaiterTcb x).waitNextCode = x.waitNextCode := by
  refine ⟨?_, rfl, rfl⟩
  rw [show (cancelledEndpointWaiterTcb x).ipcState = .ready from TCB.ipcState_setIpcState _ .ready]
  rfl

/-- A faulted endpoint waiter, left `Inactive`, waits on nothing and keeps its
ring links. -/
theorem faultedEndpointWaiterTcb_ended (x : TCB) :
    (faultedEndpointWaiterTcb x).ipcState.ringWait? = none ∧
      (faultedEndpointWaiterTcb x).waitPrevCode = x.waitPrevCode ∧
      (faultedEndpointWaiterTcb x).waitNextCode = x.waitNextCode := by
  refine ⟨?_, rfl, rfl⟩
  rw [faultedEndpointWaiterTcb_ipcState]
  rfl

/-- **What an endpoint waiter's cancel keeps of the reachable state**: the
rings, the first waiter taken off its endpoint's ring
(`waitRingsConsistent_endpointRemoveEnded`), and every timeout budget. -/
theorem storeEndpointWaiterCancelled_preserves_reachableParts (st : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (t : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt) (hE : st.getEndpoint? endpointId = some ep)
    (hH : ep.waitHead = some t) (hT : st.getTcb? t = some tcb)
    (hC : endpointWaiterCancellable st endpointId t tcb = true)
    (hN : waitRingsConsistent st) (hR : st.runQueueRefined) (faulted : Bool) :
    waitRingsConsistent (storeEndpointWaiterCancelled st endpointId t faulted) ∧
      timeoutBudgetFrame st (storeEndpointWaiterCancelled st endpointId t faulted) := by
  have hEo := (SystemState.getEndpoint?_eq_some_iff st endpointId ep).mp hE
  have hTo := (SystemState.getTcb?_eq_some_iff st t tcb).mp hT
  obtain ⟨hne, hCode⟩ : ep.waitHeadCode ≠ 0 ∧ ep.waitHeadCode = t.word := by
    unfold Endpoint.waitHead SeLe4n.ThreadId.ofLinkCode at hH
    split at hH
    · cases hH
    · rename_i h0; cases hH; exact ⟨h0, rfl⟩
  obtain ⟨q, hq⟩ := hN.epRing hEo
  have hW : tcb.ipcState.ringWait? = some endpointId := by
    have hm : t.word ∈ q := hCode ▸ hq.word_mem hne
    obtain ⟨t', hT', hB'⟩ := (hq.2 t.word).mp hm
    rw [show WaitRing.keyOf t.word = t.toObjId from rfl, hTo] at hT'
    cases hT'; exact hB'
  have hPop : storePopHead st endpointId t = storeQueueRemoveWords st endpointId t ep.waitHeadCode
      (WaitRing.removeHead st.objects ep.waitHeadCode t.word) := by
    unfold storePopHead detachNtfnHead storeQueueRemoveWords; rw [hCode]
  have hI1 : (storeQueueRemoveWords st endpointId t ep.waitHeadCode
      (WaitRing.removeHead st.objects ep.waitHeadCode t.word)).objects.invExt := by
    unfold storeQueueRemoveWords
    exact (WaitRing.LinkRewrite.removeLinks _ _ _).1 (modifyObject_preserves_objects_invExt hInv)
  have hB1 := timeoutBudgetFrame_storeQueueRemoveWords t ep.waitHeadCode
    (WaitRing.removeHead st.objects ep.waitHeadCode t.word) hInv hEo
  obtain ⟨t1, hT1⟩ := storeQueueRemoveWords_tcb (t := t) ep.waitHeadCode
    (WaitRing.removeHead st.objects ep.waitHeadCode t.word) hInv hEo hTo
  have hN2 := waitRingsConsistent_endpointRemoveEnded cancelledEndpointWaiterTcb hInv hN hEo hTo hW
    cancelledEndpointWaiterTcb_ended
  have hRq := ((storeEndpointWaiterReadied_runQueueStage st endpointId ep t tcb hE hH hT hC
    hN).1.links hInv hR).2
  rw [hPop] at hRq
  unfold storeEndpointWaiterCancelled storeEndpointWaiterFaulted storeEndpointWaiterRestarted
    wakeCancelledWaiter
  rw [hPop]
  split
  · exact ⟨waitRingsConsistent_endpointRemoveEnded faultedEndpointWaiterTcb hInv hN hEo hTo hW
      faultedEndpointWaiterTcb_ended,
      hB1.trans (timeoutBudgetFrame_updateTcb _ t (f := faultedEndpointWaiterTcb) hI1 (fun _ => rfl))⟩
  generalize storeQueueRemoveWords st endpointId t ep.waitHeadCode
    (WaitRing.removeHead st.objects ep.waitHeadCode t.word) = s1 at hI1 hB1 hT1 hN2 hRq ⊢
  have hS2 := updateTcb_objects_self_of_tcb cancelledEndpointWaiterTcb hI1 hT1
  have hI2 := SystemState.updateTcb_preserves_objects_invExt s1 t cancelledEndpointWaiterTcb hI1
  have hReady : (cancelledEndpointWaiterTcb t1).ipcState = .ready :=
    TCB.ipcState_setIpcState _ .ready
  have hB2 := timeoutBudgetFrame_updateTcb s1 t (f := cancelledEndpointWaiterTcb) hI1 (fun _ => rfl)
  have hG2 : (s1.updateTcb t cancelledEndpointWaiterTcb).getTcb? t =
      some (cancelledEndpointWaiterTcb t1) :=
    (SystemState.getTcb?_eq_some_iff _ _ _).mpr hS2
  have hAg := enqueueRunnableOnCore_objectsAgreeOffRunLinks_of_ready _
    (determineTargetCore (s1.updateTcb t cancelledEndpointWaiterTcb) t) t _ hG2 hReady hI2
  exact ⟨waitRingsConsistent_of_objectsAgreeOffRunLinks hAg
      (enqueueRunnableOnCore_objectsRunStep_of_ready _ _ t _ hG2 hReady (hRq _)) hN2,
    (hB1.trans hB2).trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks hAg)⟩

/-- **What a thread's endpoint cancel keeps of the reachable state**: the
thread, blocked sending, calling or receiving on the side the cancel names, is
taken off its endpoint's ring and made `.ready`
(`waitRingsConsistent_endpointRemoveEnded`), and every budget is framed. -/
theorem storeEndpointBlockedCancelled_preserves_reachableParts (st : SystemState)
    (e : SeLe4n.ObjId) (q : Bool) (t : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB)
    (hInv : st.objects.invExt) (hT : st.getTcb? t = some tcb) (hE : st.getEndpoint? e = some ep)
    (hC : endpointBlockedCancellable st e q t ep tcb = true)
    (hN : waitRingsConsistent st) :
    waitRingsConsistent (storeEndpointBlockedCancelled st e q t ep) ∧
      timeoutBudgetFrame st (storeEndpointBlockedCancelled st e q t ep) := by
  obtain ⟨hSide, -, -⟩ := endpointBlockedCancellable_parts hC
  have hEo := (SystemState.getEndpoint?_eq_some_iff st e ep).mp hE
  have hTo := (SystemState.getTcb?_eq_some_iff st t tcb).mp hT
  have hS := blockedOnQueueSide_ipcState hSide
  have hW : tcb.ipcState.ringWait? = some e := by
    cases q
    · rcases hS.2 rfl with h | h <;> rw [h] <;> rfl
    · rw [hS.1 rfl]; rfl
  have hSideW : ep.receiversWait = q := by
    rcases hN.epWaiter hEo hTo hW with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases q
      · rcases hS.2 rfl with h | h <;> rw [h] at h1 <;> cases h1
      · exact h2
    · cases q
      · exact h2
      · rcases h1 with h | h <;> rw [hS.1 rfl] at h <;> cases h
  have hHC : ep.headCodeOf q = ep.waitHeadCode := by
    simp [Endpoint.headCodeOf, hSideW]
  unfold storeEndpointBlockedCancelled
  rw [storeQueueRemove_eq_words, hHC]
  have hI1 : (storeQueueRemoveWords st e t ep.waitHeadCode
      (WaitRing.removeHead st.objects ep.waitHeadCode t.word)).objects.invExt := by
    unfold storeQueueRemoveWords
    exact (WaitRing.LinkRewrite.removeLinks _ _ _).1 (modifyObject_preserves_objects_invExt hInv)
  exact ⟨waitRingsConsistent_endpointRemoveEnded cancelledEndpointWaiterTcb hInv hN hEo hTo hW
      cancelledEndpointWaiterTcb_ended,
    (timeoutBudgetFrame_storeQueueRemoveWords t _ _ hInv hEo).trans
      (timeoutBudgetFrame_updateTcb _ t (f := cancelledEndpointWaiterTcb) hI1 (fun _ => rfl))⟩

-- ============================================================================
-- §3  A notification waiter's cancel
-- ============================================================================

/-- WS-WQ: **a notification waiter's cancel keeps the queues, wherever it
waits** (seL4's `cancelSignal`, `tcbEPDequeue`): the rings closed over the waiter
and its own four links cleared (`WaitRing.removeLinks`), the notification given
the ring's new first waiter (`cancelledNotificationObject`), and the waiter
restored `.ready` — one ring removal (`waitRingsConsistent_of_ringRemove`). -/
theorem storeNotificationBlockedCancelled_preserves_waitRingsConsistent
    {st : SystemState} {n : SeLe4n.ObjId} {ntfn : Notification} {t : SeLe4n.ThreadId} {tcb : TCB}
    (hInv : st.objects.invExt) (hC : waitRingsConsistent st)
    (hNo : st.objects[n]? = some (.notification ntfn))
    (hTo : st.objects[t.toObjId]? = some (.tcb tcb))
    (hB : tcb.ipcState = .blockedOnNotification n) :
    waitRingsConsistent (storeNotificationBlockedCancelled st n t ntfn.waitHeadCode) := by
  have hL := WaitRing.LinkRewrite.removeLinks st.objects ntfn.waitHeadCode t.word
  obtain ⟨q, hq⟩ := hC.1 n ntfn hNo
  have h0 : t.word ≠ 0 := fun e => hq.1.nonzero (e ▸ hq.mem_of_blocked hTo hB)
  have hnt : n ≠ t.toObjId := fun e => by rw [e, hTo] at hNo; cases hNo
  have hN1 : (WaitRing.removeLinks st.objects ntfn.waitHeadCode t.word)[n]? =
      some (.notification ntfn) :=
    (hL.non_tcb fun x e => by rw [hNo] at e; cases e).trans hNo
  obtain ⟨t1, hT1, hR1⟩ := hL.tcb_fwd hTo
  obtain ⟨hNx0, hPv0, -, -⟩ := WaitRing.clearOwnO_links _ h0 hT1
  unfold storeNotificationBlockedCancelled Lifecycle.Suspend.restoreToReadyCancelled
    Lifecycle.Suspend.restoreToReadyStaging
  simp only [↓reduceIte]
  generalize hS1 : ({ st with objects := WaitRing.removeLinks st.objects ntfn.waitHeadCode t.word } :
    SystemState) = s1
  have hO1 : s1.objects = WaitRing.removeLinks st.objects ntfn.waitHeadCode t.word := by
    rw [← hS1]
  have hI1 : s1.objects.invExt := hO1 ▸ hL.1 hInv
  have hI2 := modifyObject_preserves_objects_invExt
    (f := cancelledNotificationObject (WaitRing.removeHead st.objects ntfn.waitHeadCode t.word))
    (k := n) hI1
  have hG2 := modifyObject_objects_getElem
    (f := cancelledNotificationObject (WaitRing.removeHead st.objects ntfn.waitHeadCode t.word))
    (k := n) hI1
  generalize hS2 : s1.modifyObject n (cancelledNotificationObject
    (WaitRing.removeHead st.objects ntfn.waitHeadCode t.word)) = s2 at hI2 hG2
  have hT2 : s2.objects[t.toObjId]? = some (.tcb t1) := by
    rw [hG2, ite_eq_right hnt, hO1]; exact hT1
  have hO3 : ∀ x, t.toObjId ≠ x → (s2.updateTcb t (fun x => x.restoredToRestart)).objects[x]? =
      s2.objects[x]? := fun x hx => SystemState.updateTcb_objects_ne _ _ _ x hx hI2
  refine waitRingsConsistent_of_ringRemove
    (obj' := .notification { ntfn with
      waitHeadCode := WaitRing.removeHead st.objects ntfn.waitHeadCode t.word
      state := if ntfn.state = .waiting ∧
          WaitRing.removeHead st.objects ntfn.waitHeadCode t.word = 0 then .idle else ntfn.state })
    hC hNo trivial hTo (by rw [hB]; rfl) ?_ trivial rfl (fun s _ h => by cases s <;> exact h) ?_ ?_ ?_
  · rw [hO3 _ (Ne.symm hnt), hG2, ite_eq_left rfl, hO1, hN1]; rfl
  · refine ⟨_, updateTcb_objects_self_of_tcb _ hI2 hT2, ?_, ?_, ?_⟩
    · simp [TCB.restoredToRestart, ThreadIpcState.ringWait?]
    · simpa [TCB.restoredToRestart, TCB.waitPrevCode] using hPv0
    · simpa [TCB.restoredToRestart, TCB.waitNextCode] using hNx0
  · intro x hx hxt
    rw [hO3 _ (Ne.symm hxt), hG2, ite_eq_right (Ne.symm hx), hO1]; rfl
  · intro x hx hxt tx ty h1 h2
    rw [hO3 _ (Ne.symm hxt), hG2, ite_eq_right (Ne.symm hx), hO1] at h1
    have e := h1.symm.trans h2
    cases e; exact TCB.RunPairStep.refl _

/-- A notification queue's unlink frames every budget: it rewrites a
notification and threads' notification links. -/
theorem timeoutBudgetFrame_of_ntfnUnlinkReach {st s : SystemState} (h : ntfnUnlinkReach st s) :
    timeoutBudgetFrame st s := by
  intro tid tcb' hT
  rcases h.2 tid.toObjId with e | ⟨_, _, _, e, _⟩ | ⟨t0, t1, h0, h1, hR⟩
  · exact ⟨tcb', e.symm.trans hT, rfl⟩
  · rw [hT] at e; cases e
  · rw [hT] at h1; cases h1
    obtain ⟨np, nn, lp, ln, hEq⟩ := hR
    exact ⟨t0, h0, by rw [hEq]⟩

/-- **What a notification waiter's cancel keeps of the reachable state**,
before any wake, wherever the waiter waits in the queue: the queue it leaves,
one ring removal
(`storeNotificationBlockedCancelled_preserves_waitRingsConsistent`),
and every timeout budget. -/
theorem notificationCancel_preserves_reachableParts (st : SystemState)
    (notificationId : SeLe4n.ObjId) (ntfn : Notification) (t : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt) (hN : st.getNotification? notificationId = some ntfn)
    (hT : st.getTcb? t = some tcb)
    (hB : tcb.ipcState = .blockedOnNotification notificationId)
    (hNC : waitRingsConsistent st) :
    waitRingsConsistent (Lifecycle.Suspend.cancelIpcBlocking st t tcb) ∧
      timeoutBudgetFrame st (Lifecycle.Suspend.cancelIpcBlocking st t tcb)  := by
  have hTo := (SystemState.getTcb?_eq_some_iff st t tcb).mp hT
  have hNo := (SystemState.getNotification?_eq_some_iff st notificationId ntfn).mp hN
  refine ⟨?_, ?_⟩
  · rw [cancelIpcBlocking_notification_inPlace hN hT hB]
    exact storeNotificationBlockedCancelled_preserves_waitRingsConsistent hInv hNC hNo
      hTo hB
  · have hEq : Lifecycle.Suspend.cancelIpcBlocking st t tcb =
        Lifecycle.Suspend.restoreToReadyCancelled (removeFromNotificationWaitQueue st t) t := by
      unfold Lifecycle.Suspend.cancelIpcBlocking; rw [hB]
    have hReach := removeFromNotificationWaitQueue_reach st t hInv
    rw [hEq]
    exact (timeoutBudgetFrame_of_ntfnUnlinkReach hReach).trans
      (timeoutBudgetFrame_updateTcb _ t hReach.1 (fun _ => rfl))

/-- **What a notification waiter's cancel keeps of the reachable state**: the
cancel's (`notificationCancel_preserves_reachableParts`), then the wake of the
`.ready` thread, which writes run links alone. -/
theorem notificationWaiterCancel_preserves_reachableParts (st : SystemState)
    (notificationId : SeLe4n.ObjId) (ntfn : Notification) (t : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt) (hN : st.getNotification? notificationId = some ntfn)
    (hT : st.getTcb? t = some tcb)
    (hC : notificationWaiterCancellable st notificationId t tcb = true)
    (hNC : waitRingsConsistent st) (hR : st.runQueueRefined) :
    waitRingsConsistent
        (wakeCancelledWaiter (Lifecycle.Suspend.cancelIpcBlocking st t tcb) t) ∧
      timeoutBudgetFrame st
        (wakeCancelledWaiter (Lifecycle.Suspend.cancelIpcBlocking st t tcb) t)  := by
  obtain ⟨hNotRes, hB, -⟩ := notificationWaiterCancellable_parts hC
  have hTo := (SystemState.getTcb?_eq_some_iff st t tcb).mp hT
  have hLookup : lookupTcb st t = some tcb :=
    lookupTcb_of_objects_of_not_reserved st t tcb hTo hNotRes
  obtain ⟨hNC1, hB1⟩ :=
    notificationCancel_preserves_reachableParts st notificationId ntfn t tcb hInv hN hT hB hNC
  have hFr := FinaliseFrame.notificationCancel st t tcb notificationId hInv hB
  have hI1 := hFr.invExt
  -- The victim, `.ready`, where it stands.
  obtain ⟨x, hX⟩ : ∃ x, (Lifecycle.Suspend.cancelIpcBlocking st t tcb).objects[t.toObjId]? =
      some (.tcb x) := by
    rcases hFr.kind t.toObjId with e | ⟨pre, post, hPre, hPost, hTy, -⟩
    · exact ⟨tcb, e.trans hTo⟩
    · rw [hTo] at hPre; cases hPre
      cases post <;> simp [KernelObject.objectType] at hTy
      exact ⟨_, hPost⟩
  have hXr := cancelIpcBlocking_victim_ready st t tcb hInv hLookup x hX
  have hAg := enqueueRunnableOnCore_objectsAgreeOffRunLinks_of_ready _
    (determineTargetCore (Lifecycle.Suspend.cancelIpcBlocking st t tcb) t) t x
    ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hX) hXr hI1
  have hRq := ((cancelIpcBlocking_runQueueStage st t tcb hNC (cancelVictimWaits.of_getTcb hT)
    (by unfold Lifecycle.Suspend.cancelledCallerDonation?; rw [hB])).1.links hInv hR).2
  unfold wakeCancelledWaiter
  refine ⟨waitRingsConsistent_of_objectsAgreeOffRunLinks hAg
    (enqueueRunnableOnCore_objectsRunStep_of_ready _ _ t x
      ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hX) hXr (hRq _)) hNC1,
    hB1.trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks hAg)⟩

-- ============================================================================
-- §4  The unbind
-- ============================================================================

/-- **What the unbind keeps of the reachable state**: it clears the thread's
binding, which no queue reads, and the notification's, which leaves its queue
ends alone; it writes no budget. -/
theorem storeUnbindNotification_preserves_reachableParts (st : SystemState)
    (notificationId : SeLe4n.ObjId) (ntfn : Notification) (t : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (hN : st.getNotification? notificationId = some ntfn)
    (hNC : waitRingsConsistent st) :
    waitRingsConsistent (storeUnbindNotification st t notificationId) ∧
      timeoutBudgetFrame st (storeUnbindNotification st t notificationId)  := by
  have hNo := (SystemState.getNotification?_eq_some_iff st notificationId ntfn).mp hN
  have hN1 := waitRingsConsistent_updateTcb_keeping (t := t)
    (f := fun x => { x with boundNotificationCode := 0 }) hInv hNC
    (fun _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
  have hI1 := SystemState.updateTcb_preserves_objects_invExt st t
    (fun x => { x with boundNotificationCode := 0 }) hInv
  have hB1 := timeoutBudgetFrame_updateTcb st t
    (f := fun x => { x with boundNotificationCode := 0 }) hInv (fun _ => rfl)
  have hK1 : (st.updateTcb t (fun x => { x with boundNotificationCode := 0 })).objects[notificationId]? =
      some (.notification ntfn) := by
    by_cases e : t.toObjId = notificationId
    · cases hG : st.getTcb? t with
      | none => rw [SystemState.updateTcb_eq_self_of_none hG]; exact hNo
      | some x =>
        have := (SystemState.getTcb?_eq_some_iff st t x).mp hG
        rw [e, hNo] at this; cases this
    · rw [SystemState.updateTcb_objects_ne _ _ _ _ e hInv]; exact hNo
  unfold storeUnbindNotification
  generalize st.updateTcb t (fun x => { x with boundNotificationCode := 0 }) = s1
    at hN1 hI1 hB1 hK1
  have hG := modifyObject_objects_getElem
    (f := mapNotificationObject fun n => { n with boundTCBCode := 0 }) (k := notificationId) hI1
  refine ⟨waitRingsConsistent_of_queueEnds_write hN1 hK1
    (n' := { ntfn with boundTCBCode := 0 }) (by rw [hG, ite_eq_left rfl, hK1]; rfl) rfl
    (fun x hx => by rw [hG, ite_eq_right (Ne.symm hx)]), ?_⟩
  · refine hB1.trans (timeoutBudgetFrame_modifyObject_nonTcb s1 notificationId hI1 ?_ ?_)
    · intro o ho u
      cases o with
      | notification m => exact fun h => KernelObject.noConfusion h
      | _ => exact ho u
    · intro u h; rw [hK1] at h; cases h

-- ============================================================================
-- §4a  A step that writes only fields the reachable parts do not read
-- ============================================================================

/-- **What the notification rings, and the budgets read of a
thread**, kept by a step: its IPC state, its four ring links up to a run write
(`TCB.RingLinksStep`: WS-WQ WQ3.3, the run queue shares the wait pair), its
priority (the ring's order) and its timeout budget. -/
def tcbReachFieldsKept (tx ty : TCB) : Prop :=
  tx.ipcState = ty.ipcState ∧ tx.RingLinksStep ty ∧ tx.priority = ty.priority ∧
    tx.timeoutBudget = ty.timeoutBudget

theorem tcbReachFieldsKept.refl (t : TCB) : tcbReachFieldsKept t t := ⟨rfl, .refl t, rfl, rfl⟩

theorem tcbReachFieldsKept.trans {x y z : TCB} (h₂ : tcbReachFieldsKept x y)
    (h₁ : tcbReachFieldsKept y z) : tcbReachFieldsKept x z :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1 (by rw [h₁.1]), h₂.2.2.1.trans h₁.2.2.1,
    h₂.2.2.2.trans h₁.2.2.2⟩

/-- Two objects neither of which holds a ring stand alike against one that
does. -/
theorem some_iff_of_not_ringHolder {a b o : KernelObject} (ha : ¬ a.isRingHolder)
    (hb : ¬ b.isRingHolder) (hH : o.isRingHolder) : some a = some o ↔ some b = some o :=
  ⟨fun e => by cases e; exact absurd hH ha, fun e => by cases e; exact absurd hH hb⟩

/-- **A step that keeps every ring holder (notification and endpoint), and every thread up to fields the
reachable parts do not read** (a scheduling binding, the thread state), with
any other object free to change: what a reservation unbind and a suspend
write. -/
structure ReachFieldFrame (st st' : SystemState) : Prop where
  holder : ∀ (k : SeLe4n.ObjId) (o : KernelObject), o.isRingHolder →
    (st'.objects[k]? = some o ↔ st.objects[k]? = some o)
  fwd : ∀ (k : SeLe4n.ObjId) (ty : TCB), st.objects[k]? = some (.tcb ty) →
    ∃ tx, st'.objects[k]? = some (.tcb tx) ∧ tcbReachFieldsKept tx ty
  bwd : ∀ (k : SeLe4n.ObjId) (tx : TCB), st'.objects[k]? = some (.tcb tx) →
    ∃ ty, st.objects[k]? = some (.tcb ty) ∧ tcbReachFieldsKept tx ty

namespace ReachFieldFrame

theorem of_objects_eq {st st' : SystemState} (h : st'.objects = st.objects) :
    ReachFieldFrame st st' :=
  ⟨fun _ _ _ => by rw [h], fun _ ty hy => ⟨ty, by rw [h]; exact hy, rfl, .refl _, rfl, rfl⟩,
    fun _ tx hx => ⟨tx, by rw [← h]; exact hx, rfl, .refl _, rfl, rfl⟩⟩

theorem trans {a b c : SystemState} (h₁ : ReachFieldFrame a b) (h₂ : ReachFieldFrame b c) :
    ReachFieldFrame a c := by
  refine ⟨fun k o hH => (h₂.holder k o hH).trans (h₁.holder k o hH), fun k ty hy => ?_,
    fun k tx hx => ?_⟩
  · obtain ⟨tm, hm, r₁⟩ := h₁.fwd k ty hy
    obtain ⟨tx, hx, r₂⟩ := h₂.fwd k tm hm
    exact ⟨tx, hx, r₂.trans r₁⟩
  · obtain ⟨tm, hm, r₂⟩ := h₂.bwd k tx hx
    obtain ⟨ty, hy, r₁⟩ := h₁.bwd k tm hm
    exact ⟨ty, hy, r₂.trans r₁⟩

/-- A thread rewritten in its slot keeping what the reachable parts read. -/
theorem updateTcb (st : SystemState) (t : SeLe4n.ThreadId) {f : TCB → TCB}
    (hInv : st.objects.invExt) (hf : ∀ x, tcbReachFieldsKept (f x) x) :
    ReachFieldFrame st (st.updateTcb t f) := by
  cases hG : st.getTcb? t with
  | none => rw [SystemState.updateTcb_eq_self_of_none hG]; exact of_objects_eq rfl
  | some x =>
    have hT := (SystemState.getTcb?_eq_some_iff st t x).mp hG
    have hS := updateTcb_objects_self_of_tcb f hInv hT
    have hO : ∀ k, t.toObjId ≠ k → (st.updateTcb t f).objects[k]? = st.objects[k]? :=
      fun k hk => SystemState.updateTcb_objects_ne _ _ _ k hk hInv
    refine ⟨fun k o hH => ?_, fun k ty hy => ?_, fun k tx hx => ?_⟩
    · by_cases e : t.toObjId = k
      · subst e; rw [hS, hT]; exact some_iff_of_not_ringHolder (fun h => h) (fun h => h) hH
      · rw [hO k e]
    · by_cases e : t.toObjId = k
      · subst e; rw [hT] at hy; cases hy; exact ⟨f x, hS, hf x⟩
      · exact ⟨ty, by rw [hO k e]; exact hy, rfl, .refl _, rfl, rfl⟩
    · by_cases e : t.toObjId = k
      · subst e; rw [hS] at hx; cases hx; exact ⟨x, hT, hf x⟩
      · exact ⟨tx, by rw [← hO k e]; exact hx, rfl, .refl _, rfl, rfl⟩

/-- A scheduling context rewritten in its slot. -/
theorem updateSchedContext (st : SystemState) (s : SeLe4n.SchedContextId)
    (f : SchedContext → SchedContext) (hInv : st.objects.invExt) :
    ReachFieldFrame st (st.updateSchedContext s f) := by
  cases hG : st.getSchedContext? s with
  | none => rw [SystemState.updateSchedContext_eq_self_of_none hG]; exact of_objects_eq rfl
  | some x =>
    have hT := (SystemState.getSchedContext?_eq_some_iff st s x).mp hG
    rw [SystemState.updateSchedContext_eq_of_some hG]
    have hS : (st.objects.insert s.toObjId (.schedContext (f x)))[s.toObjId]? =
        some (.schedContext (f x)) := ObjectStore.getElem?_insert_self _ _ _ hInv
    have hO : ∀ k, s.toObjId ≠ k →
        (st.objects.insert s.toObjId (.schedContext (f x)))[k]? = st.objects[k]? :=
      fun k hk => ObjectStore.getElem?_insert_ne _ _ (Ne.symm hk) hInv
    refine ⟨fun k o hH => ?_, fun k ty hy => ?_, fun k tx hx => ?_⟩
    · show (st.objects.insert s.toObjId _)[k]? = _ ↔ _
      by_cases e : s.toObjId = k
      · subst e; rw [hS, hT]; exact some_iff_of_not_ringHolder (fun h => h) (fun h => h) hH
      · rw [hO k e]
    · show ∃ tx, (st.objects.insert s.toObjId _)[k]? = _ ∧ _
      by_cases e : s.toObjId = k
      · subst e; rw [hT] at hy; cases hy
      · exact ⟨ty, by rw [hO k e]; exact hy, rfl, .refl _, rfl, rfl⟩
    · change (st.objects.insert s.toObjId _)[k]? = _ at hx
      by_cases e : s.toObjId = k
      · subst e; rw [hS] at hx; cases hx
      · exact ⟨tx, by rw [← hO k e]; exact hx, rfl, .refl _, rfl, rfl⟩

/-- WS-ZA ZA6.6: a thread's yield link cancelled. -/
theorem cancelYieldTo (st : SystemState) (t : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    ReachFieldFrame st (SeLe4n.Kernel.cancelYieldTo st t) := by
  unfold SeLe4n.Kernel.cancelYieldTo
  split
  · split
    · exact of_objects_eq rfl
    · exact (updateSchedContext st _ _ hInv).trans (updateTcb _ t
        (SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hInv)
        (fun _ => ⟨rfl, .refl _, rfl, rfl⟩))
  · exact of_objects_eq rfl

/-- WS-ZA ZA6.6: a context's consumed time handed to a thread's registers. -/
theorem setConsumed (st : SystemState) (s : SeLe4n.SchedContextId) (t : SeLe4n.ThreadId) {callOnly : Bool}
    (hInv : st.objects.invExt) : ReachFieldFrame st (SeLe4n.Kernel.setConsumed st s t callOnly) := by
  unfold SeLe4n.Kernel.setConsumed
  split
  · exact (updateSchedContext st s _ hInv).trans (updateTcb _ t
      (SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hInv)
      (by intro; exact ⟨rfl, .refl _, rfl, rfl⟩))
  · exact of_objects_eq rfl

/-- WS-ZA ZA6.6: a context's yield link cancelled. -/
theorem cancelYieldFrom (st : SystemState) (s : SeLe4n.SchedContextId)
    (hInv : st.objects.invExt) : ReachFieldFrame st (SeLe4n.Kernel.cancelYieldFrom st s) := by
  unfold SeLe4n.Kernel.cancelYieldFrom
  split
  · split
    · exact of_objects_eq rfl
    · exact (updateSchedContext st s _ hInv).trans (updateTcb _ _
        (SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hInv)
        (by intro; exact ⟨rfl, .refl _, rfl, rfl⟩))
  · exact of_objects_eq rfl

/-- WS-ZA ZA6.6: the completion of a context's recorded yield. -/
theorem completeYieldFrom (st : SystemState) (s : SeLe4n.SchedContextId)
    (hInv : st.objects.invExt) : ReachFieldFrame st (SeLe4n.Kernel.completeYieldFrom st s) := by
  unfold SeLe4n.Kernel.completeYieldFrom
  split
  · split
    · exact of_objects_eq rfl
    · exact (setConsumed st s _ hInv).trans
        (cancelYieldFrom _ s (SystemState.setConsumed_preserves_objects_invExt _ _ _ hInv))
  · exact of_objects_eq rfl

/-- **The reachable parts a frame keeps**: the notification queues, every
budget. -/
theorem parts {st st' : SystemState} (h : ReachFieldFrame st st')
    (hC : waitRingsConsistent st) :
    waitRingsConsistent st' ∧ timeoutBudgetFrame st st' := by
  refine ⟨waitRingsConsistent_of_ringStepFrame hC (fun k o hk hH => (h.holder k o hH).mp hk)
    (fun k o hk hH => (h.holder k o hH).mpr hk)
    (fun k ty hy => ?_) (fun k tx hx => ?_), fun tid tcb' hx => ?_⟩
  · obtain ⟨tx, hx, r⟩ := h.fwd k ty hy
    exact ⟨tx, hx, .of_eq r.1, r.2.1, r.2.2.1⟩
  · obtain ⟨ty, hy, r⟩ := h.bwd k tx hx
    exact ⟨ty, hy, .of_eq r.1, r.2.1⟩
  · obtain ⟨ty, hy, r⟩ := h.bwd _ tcb' hx; exact ⟨ty, hy, r.2.2.2.symm⟩

/-- **A step that changes only run-queue links**, as a run write
(`objectsRunStep`), keeps what the reachable parts read: the run-queue fields
are no IPC state and no budget, and a run write leaves a waiter's pair. -/
theorem of_agreeOffRunLinks {st st' : SystemState} (h : st'.objectsAgreeOffRunLinks st)
    (hS : st'.objectsRunStep st) : ReachFieldFrame st st' := by
  have hKept : ∀ (k : SeLe4n.ObjId) (tx ty : TCB), st'.objects[k]? = some (.tcb tx) →
      st.objects[k]? = some (.tcb ty) → tx.withoutRunLinks = ty.withoutRunLinks →
      tcbReachFieldsKept tx ty := fun k tx ty hx hy e =>
    ⟨TCB.proj_eq_of_withoutRunLinks_eq TCB.ipcState e,
      .of_runPairStep (hS k tx ty hx hy) (TCB.proj_eq_of_withoutRunLinks_eq TCB.runLeadPrevWord e)
        (TCB.proj_eq_of_withoutRunLinks_eq TCB.runLeadNextWord e),
      TCB.proj_eq_of_withoutRunLinks_eq TCB.priority e,
      TCB.proj_eq_of_withoutRunLinks_eq TCB.timeoutBudget e⟩
  refine ⟨fun k o hH => ⟨fun hk => ?_, fun hk => ?_⟩, fun k ty hy => ?_, fun k tx hx => ?_⟩
  · exact KernelObject.map_withoutRunLinks_of_not_tcb (h k).symm hk hH.ne_tcb
  · exact KernelObject.map_withoutRunLinks_of_not_tcb (h k) hk hH.ne_tcb
  · obtain ⟨tx, hx, e⟩ := KernelObject.map_withoutRunLinks_tcb (h k) hy
    exact ⟨tx, hx, hKept k tx ty hx hy e⟩
  · obtain ⟨ty, hy, e⟩ := KernelObject.map_withoutRunLinks_tcb (h k).symm hx
    exact ⟨ty, hy, hKept k tx ty hx hy e.symm⟩

/-- **A step that writes contexts' release fields alone** keeps what the
reachable parts read: those fields are no thread's and no notification's. -/
theorem of_agreeOffReleaseLinks {st st' : SystemState} (h : st'.objectsAgreeOffReleaseLinks st) :
    ReachFieldFrame st st' :=
  ⟨fun _ _ hH => ⟨fun hk => h.symm.get_of_not_sc (fun _ e => by subst e; exact hH) hk,
      fun hk => h.get_of_not_sc (fun _ e => by subst e; exact hH) hk⟩,
    fun _ ty hy => ⟨ty, h.get_of_not_sc (fun _ e => KernelObject.noConfusion e) hy,
      rfl, .refl _, rfl, rfl⟩,
    fun _ tx hx => ⟨tx, h.symm.get_of_not_sc (fun _ e => KernelObject.noConfusion e) hx,
      rfl, .refl _, rfl, rfl⟩⟩

/-- The deschedule at a thread's placement: it rewrites run-queue links alone,
as a run write. -/
theorem descheduleAtPlacement (st : SystemState) (t : SeLe4n.ThreadId)
    (hR : st.runQueueRefined) :
    ReachFieldFrame st (SeLe4n.Kernel.descheduleAtPlacement st t) :=
  of_agreeOffRunLinks (descheduleAtPlacement_objectsAgreeOffRunLinks st t)
    (descheduleAtPlacement_objectsRunStep st t hR)

end ReachFieldFrame

/-- **The reservation unbind keeps the reachable parts' fields**: a context
rewritten, the scheduler, the thread's binding codes, the key hook. -/
theorem cancelBoundDonationOnCore_reachFieldFrame {st st' : SystemState} {t : SeLe4n.ThreadId}
    {tcb : TCB} (hInv : st.objects.invExt)
    (h : cancelBoundDonationOnCore st t tcb = .ok st') : ReachFieldFrame st st' := by
  cases hBind : tcb.schedContextBinding with
  | bound scId =>
    let g : SchedContext → SchedContext := fun sc =>
      { sc with boundThreadCode := 0, isActive := false }
    have h1 := ReachFieldFrame.updateSchedContext st scId g hInv
    have hI1 : (st.updateSchedContext scId g).objects.invExt :=
      (FinaliseFrame.updateSchedContext st scId g hInv (fun _ => rfl)).invExt
    have h2 := h1.trans (ReachFieldFrame.updateTcb (st.updateSchedContext scId g) t
      (f := fun tcb' => { tcb' with scBindingScCode := 0, scBindingOwnerCode := 0 }) hI1
      (fun _ => ⟨rfl, .refl _, rfl, rfl⟩))
    exact h2.trans (ReachFieldFrame.of_agreeOffReleaseLinks
      (cancelBoundDonationOnCore_objects st st' t tcb scId hBind hInv h))
  | _ => unfold cancelBoundDonationOnCore at h; rw [hBind] at h; cases h

-- ============================================================================
-- §4b  A step that keeps what the notification queues and the budgets read
-- ============================================================================

namespace ReachFieldFrame

/-- A reply stored over a reply: no thread and no notification written. -/
theorem storeReplyOver {st st' : SystemState} {k : SeLe4n.ObjId} {o o' : Reply}
    (hInv : st.objects.invExt) (hPre : st.objects[k]? = some (.reply o))
    (hS : storeObject k (.reply o') st = .ok ((), st')) : ReachFieldFrame st st' := by
  have hAt := storeObject_objects_eq st st' _ _ hInv hS
  have hNe : ∀ j, j ≠ k → st'.objects[j]? = st.objects[j]? :=
    fun j e => storeObject_objects_ne st st' k j _ e hInv hS
  refine ⟨fun j o hH => ?_, fun j ty hy => ?_, fun j tx hx => ?_⟩
  · by_cases e : j = k
    · subst e; rw [hAt, hPre]; exact some_iff_of_not_ringHolder (fun h => h) (fun h => h) hH
    · rw [hNe j e]
  · by_cases e : j = k
    · subst e; rw [hPre] at hy; cases hy
    · exact ⟨ty, by rw [hNe j e]; exact hy, rfl, .refl _, rfl, rfl⟩
  · by_cases e : j = k
    · subst e; rw [hAt] at hx; cases hx
    · exact ⟨tx, by rw [← hNe j e]; exact hx, rfl, .refl _, rfl, rfl⟩

end ReachFieldFrame

/-- **What the wait rings and the budgets read of a thread**, kept by a step:
the same IPC state while it waits on a ring, its four ring links, its priority
and the timeout budget.  Weaker than `tcbReachFieldsKept`: a reply-blocked caller
made `.ready` keeps it, since no ring names either state. -/
def tcbNtfnFieldsKept (tx ty : TCB) : Prop :=
  ringStateAgree tx.ipcState ty.ipcState ∧
    tx.RingLinksStep ty ∧ tx.priority = ty.priority ∧ tx.timeoutBudget = ty.timeoutBudget

namespace tcbNtfnFieldsKept

theorem refl (t : TCB) : tcbNtfnFieldsKept t t := ⟨.refl _, .refl _, rfl, rfl⟩

theorem trans {a b c : TCB} (h₁ : tcbNtfnFieldsKept a b) (h₂ : tcbNtfnFieldsKept b c) :
    tcbNtfnFieldsKept a c :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1 h₂.1.ringWait?, h₁.2.2.1.trans h₂.2.2.1,
    h₁.2.2.2.trans h₂.2.2.2⟩

theorem of_reach {tx ty : TCB} (h : tcbReachFieldsKept tx ty) : tcbNtfnFieldsKept tx ty :=
  ⟨.of_eq h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Two threads agreeing off their run-queue fields, one a run write of the
other, keep the fields. -/
theorem of_withoutRunLinks {tx ty : TCB} (h : tx.withoutRunLinks = ty.withoutRunLinks)
    (hS : tx.RunPairStep ty) : tcbNtfnFieldsKept tx ty :=
  ⟨.of_eq (TCB.proj_eq_of_withoutRunLinks_eq TCB.ipcState h),
    .of_runPairStep hS (TCB.proj_eq_of_withoutRunLinks_eq TCB.runLeadPrevWord h)
      (TCB.proj_eq_of_withoutRunLinks_eq TCB.runLeadNextWord h),
    TCB.proj_eq_of_withoutRunLinks_eq TCB.priority h,
    TCB.proj_eq_of_withoutRunLinks_eq TCB.timeoutBudget h⟩

end tcbNtfnFieldsKept

/-- **A step that keeps every ring holder, and every thread up to fields the
wait rings and the budgets do not read**, with any other object free
to change. -/
structure NtfnFrame (st st' : SystemState) : Prop where
  holder : ∀ (k : SeLe4n.ObjId) (o : KernelObject), o.isRingHolder →
    (st'.objects[k]? = some o ↔ st.objects[k]? = some o)
  fwd : ∀ (k : SeLe4n.ObjId) (ty : TCB), st.objects[k]? = some (.tcb ty) →
    ∃ tx, st'.objects[k]? = some (.tcb tx) ∧ tcbNtfnFieldsKept tx ty
  bwd : ∀ (k : SeLe4n.ObjId) (tx : TCB), st'.objects[k]? = some (.tcb tx) →
    ∃ ty, st.objects[k]? = some (.tcb ty) ∧ tcbNtfnFieldsKept tx ty

namespace NtfnFrame

theorem refl (st : SystemState) : NtfnFrame st st :=
  ⟨fun _ _ _ => Iff.rfl, fun _ ty hy => ⟨ty, hy, .refl ty⟩, fun _ tx hx => ⟨tx, hx, .refl tx⟩⟩

/-- A frame stores a thread only at a key that held one, so the codes still fit. -/
theorem tcbCodesFit {st st' : SystemState} (F : NtfnFrame st st') (h : _root_.SeLe4n.Kernel.tcbCodesFit st) :
    _root_.SeLe4n.Kernel.tcbCodesFit st' := fun k _ hk => by
  obtain ⟨ty, hy, -⟩ := F.bwd k _ hk
  exact h k ty hy

theorem trans {a b c : SystemState} (h₁ : NtfnFrame a b) (h₂ : NtfnFrame b c) : NtfnFrame a c :=
  ⟨fun k o hH => (h₂.holder k o hH).trans (h₁.holder k o hH),
    fun k ty hy => let ⟨tm, hm, r₁⟩ := h₁.fwd k ty hy
      let ⟨tx, hx, r₂⟩ := h₂.fwd k tm hm; ⟨tx, hx, r₂.trans r₁⟩,
    fun k tx hx => let ⟨tm, hm, r₂⟩ := h₂.bwd k tx hx
      let ⟨ty, hy, r₁⟩ := h₁.bwd k tm hm; ⟨ty, hy, r₂.trans r₁⟩⟩

theorem of_reach {st st' : SystemState} (h : ReachFieldFrame st st') : NtfnFrame st st' :=
  ⟨h.holder, fun k ty hy => let ⟨tx, hx, r⟩ := h.fwd k ty hy; ⟨tx, hx, .of_reach r⟩,
    fun k tx hx => let ⟨ty, hy, r⟩ := h.bwd k tx hx; ⟨ty, hy, .of_reach r⟩⟩

/-- A step agreeing off the run-queue fields, as a run write (a deschedule). -/
theorem of_agreeOffRunLinks {st st' : SystemState} (h : st'.objectsAgreeOffRunLinks st)
    (hS : st'.objectsRunStep st) : NtfnFrame st st' :=
  of_reach (ReachFieldFrame.of_agreeOffRunLinks h hS)

/-- A reply stored over a reply. -/
theorem storeReplyOver {st st' : SystemState} {k : SeLe4n.ObjId} {o o' : Reply}
    (hInv : st.objects.invExt) (hPre : st.objects[k]? = some (.reply o))
    (hS : storeObject k (.reply o') st = .ok ((), st')) : NtfnFrame st st' :=
  of_reach (ReachFieldFrame.storeReplyOver hInv hPre hS)

/-- A thread stored over a thread, keeping the fields. -/
theorem storeTcbOver {st st' : SystemState} {k : SeLe4n.ObjId} {t t' : TCB}
    (hInv : st.objects.invExt) (hPre : st.objects[k]? = some (.tcb t))
    (hS : storeObject k (.tcb t') st = .ok ((), st')) (hK : tcbNtfnFieldsKept t' t) :
    NtfnFrame st st' := by
  have hAt := storeObject_objects_eq st st' _ _ hInv hS
  have hNe : ∀ j, j ≠ k → st'.objects[j]? = st.objects[j]? :=
    fun j e => storeObject_objects_ne st st' k j _ e hInv hS
  refine ⟨fun j o hH => ?_, fun j ty hy => ?_, fun j tx hx => ?_⟩
  · by_cases e : j = k
    · subst e; rw [hAt, hPre]; exact some_iff_of_not_ringHolder (fun h => h) (fun h => h) hH
    · rw [hNe j e]
  · by_cases e : j = k
    · subst e; rw [hPre] at hy; cases hy; exact ⟨t', hAt, hK⟩
    · exact ⟨ty, by rw [hNe j e]; exact hy, .refl ty⟩
  · by_cases e : j = k
    · subst e; rw [hAt] at hx; cases hx; exact ⟨t, hPre, hK⟩
    · exact ⟨tx, by rw [← hNe j e]; exact hx, .refl tx⟩

/-- **The parts a frame keeps**: the notification queues and every budget. -/
theorem parts {st st' : SystemState} (h : NtfnFrame st st') (hC : waitRingsConsistent st) :
    waitRingsConsistent st' ∧ timeoutBudgetFrame st st' :=
  ⟨waitRingsConsistent_of_ringStepFrame hC (fun k o hk hH => (h.holder k o hH).mp hk)
    (fun k o hk hH => (h.holder k o hH).mpr hk)
    (fun k ty hy => let ⟨tx, hx, r⟩ := h.fwd k ty hy; ⟨tx, hx, r.1, r.2.1, r.2.2.1⟩)
    (fun k tx hx => let ⟨ty, hy, r⟩ := h.bwd k tx hx; ⟨ty, hy, r.1, r.2.1⟩),
    fun _ tcb' hx => let ⟨ty, hy, r⟩ := h.bwd _ tcb' hx; ⟨ty, hy, r.2.2.2.symm⟩⟩

end NtfnFrame

namespace NtfnFrame

/-- A thread's reply frame cut off its stack: at most three replies
rewritten. -/
theorem cutThreadReplyFrameOut (st : SystemState) (t : TCB) (hInv : st.objects.invExt) :
    NtfnFrame st (SeLe4n.Kernel.cutThreadReplyFrameOut st t) := by
  unfold SeLe4n.Kernel.cutThreadReplyFrameOut
  cases t.replyObject with
  | none => exact .refl st
  | some rid =>
    obtain ⟨m1, m2, h1, h2, h3⟩ := cutReplyFrameOutOrSelf_store_cases st rid hInv
    have step : ∀ {a b : SystemState}, a.objects.invExt →
        (b = a ∨ ∃ (k : SeLe4n.ReplyId) (o o' : Reply), a.objects[k.toObjId]? = some (.reply o) ∧
          storeObject k.toObjId (.reply o') a = .ok ((), b)) →
        NtfnFrame a b ∧ b.objects.invExt := by
      intro a b hA h
      rcases h with rfl | ⟨k, o, o', hO, hS⟩
      · exact ⟨.refl _, hA⟩
      · exact ⟨storeReplyOver hA hO hS, storeObject_preserves_objects_invExt _ _ _ _ hA hS⟩
    have f1 := step hInv h1
    have f2 := step f1.2 h2
    exact f1.1.trans (f2.1.trans (step f2.2 h3).1)

/-- The restore of a thread waiting on no ring: its own TCB rewritten, made
`.ready`, its ring links and budget kept. -/
theorem restoreToReadyStaging (st : SystemState) (v : SeLe4n.ThreadId)
    (restart : Bool) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV)
    (hNotN : tcbV.ipcState.ringWait? = none) :
    NtfnFrame st (Lifecycle.Suspend.restoreToReadyStaging st v restart) := by
  have hV := lookupTcb_some_objects st v tcbV hLookup
  have hGet : st.getTcb? v = some tcbV := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hV
  have hK : tcbNtfnFieldsKept (restoredTcb tcbV restart) tcbV := by
    refine ⟨.inr ⟨by rw [restoredTcb_ipcState]; rfl, hNotN⟩, ⟨.of_kept ?_ ?_ ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      (unfold restoredTcb; cases restart <;> rfl)
  refine ⟨fun k o hH => restoreToReadyStaging_nonTcb st v restart tcbV hInv hV k o hH.ne_tcb,
    fun k ty hy => ?_, fun k tx hx => ?_⟩
  · by_cases hk : k = v.toObjId
    · subst hk; rw [hV] at hy; cases hy
      exact ⟨_, restoreToReadyStaging_objects_self st v restart _ hInv hGet, hK⟩
    · exact ⟨ty, restoreToReadyStaging_tcb_forward st v restart hInv k ty hk hy, .refl ty⟩
  · rcases restoreToReadyStaging_tcb_pullback st v restart tcbV hInv hV k tx hx with
      ⟨_, h0⟩ | ⟨hk, rfl⟩
    · exact ⟨tx, h0, .refl tx⟩
    · exact ⟨tcbV, by rw [hk]; exact hV, hK⟩

/-- The consume of a caller's reply link: the reply consumed, the caller's link
cleared. -/
theorem consumeCallerReply {st st' : SystemState} {c : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId}
    (hInv : st.objects.invExt) (h : SystemState.consumeCallerReply c rid st = .ok ((), st')) :
    NtfnFrame st st' := by
  unfold SystemState.consumeCallerReply at h
  cases hC : SystemState.consumeReply rid st with
  | error e => rw [hC] at h; cases h
  | ok p =>
    obtain ⟨⟨⟩, st1⟩ := p
    rw [hC] at h
    have f1 : NtfnFrame st st1 ∧ st1.objects.invExt := by
      unfold SystemState.consumeReply at hC
      cases hR : st.getReply? rid with
      | none => rw [hR] at hC; cases hC; exact ⟨.refl _, hInv⟩
      | some r =>
        rw [hR] at hC
        exact ⟨storeReplyOver hInv ((SystemState.getReply?_eq_some_iff _ _ _).mp hR) hC,
          storeObject_preserves_objects_invExt _ _ _ _ hInv hC⟩
    simp only at h
    cases hT : st1.getTcb? c with
    | none => rw [hT] at h; cases h; exact f1.1
    | some tcb =>
      rw [hT] at h
      exact f1.1.trans (storeTcbOver f1.2 ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) h
        ⟨.refl _, ⟨.of_kept rfl rfl rfl, rfl, rfl⟩, rfl, rfl⟩)

theorem consumeReplyLink (st : SystemState) (c : SeLe4n.ThreadId) (t : TCB)
    (hInv : st.objects.invExt) :
    NtfnFrame st (Lifecycle.Suspend.consumeReplyLink st c t) := by
  unfold Lifecycle.Suspend.consumeReplyLink
  split
  · exact .refl st
  · rename_i rid _
    exact consumeCallerReply hInv (SystemState.consumeCallerReply_eq_link st c rid)

end NtfnFrame

-- ============================================================================
-- §5  The finalisation
-- ============================================================================

/-- **A finalisation write frames the donation chains**: it writes no reply, and
no scheduling context's reply-stack head. -/
theorem finaliseWrite.donationChainFrame {st st' : SystemState} (h : finaliseWrite st st') :
    donationChainFrame st st' := by
  have hNot : ∀ o : KernelObject, finaliseWritable o → replyStackLinks? (some o) = none ∧
      ∀ r, o ≠ .reply r := by
    intro o hw
    cases o <;> simp_all [finaliseWritable, KernelObject.objectType, replyStackLinks?]
  have hPost : ∀ {pre post : KernelObject}, post.objectType = pre.objectType →
      finaliseWritable pre → finaliseWritable post := by
    intro pre post ht hw; unfold finaliseWritable; rw [ht]; exact hw
  refine ⟨fun oid => ?_, fun oid => ?_, fun oid r' hR hC => ?_⟩
  · rcases h oid with e | ⟨pre, post, hp, hq, ht, -, -, hw⟩
    · rw [e]
    · rw [hp, hq, (hNot _ hw).1, (hNot _ (hPost ht hw)).1]
  · rcases h oid with e | ⟨pre, post, hp, hq, -, -, hh, -⟩
    · rw [e]
    · rw [hp, hq, hh]
  · rcases h oid with e | ⟨pre, post, hp, hq, ht, -, -, hw⟩
    · exact ⟨r', e.symm.trans hR, hC⟩
    · rw [hq] at hR; cases hR; exact absurd rfl ((hNot _ (hPost ht hw)).2 r')

/-- **The unstack's object table**: the context's head cleared, the head reply's
upward link cleared, every other object as it was. -/
theorem finaliseUnstack_objects {s s1 : SystemState} {x : SeLe4n.ObjId} {sc : SchedContext}
    {rid : SeLe4n.ReplyId} {r : Reply} (hInv : s.objects.invExt)
    (hSc : s.getSchedContext? ⟨x.word⟩ = some sc) (hR : s.getReply? rid = some r)
    (hS : storeObject rid.toObjId (.reply { r with nextFrameCode := 0, headOfCode := 0 }) s = .ok ((), s1))
    (k : SeLe4n.ObjId) :
    (s1.updateSchedContext ⟨x.word⟩ fun sc => { sc with scReplyCode := 0 }).objects[k]? =
      if k = (⟨x.word⟩ : SeLe4n.SchedContextId).toObjId then
        some (.schedContext { sc with scReplyCode := 0 })
      else if k = rid.toObjId then some (.reply { r with nextFrameCode := 0, headOfCode := 0 }) else s.objects[k]? := by
  have hScO := (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
  have hRO := (SystemState.getReply?_eq_some_iff _ _ _).mp hR
  have hNe : rid.toObjId ≠ (⟨x.word⟩ : SeLe4n.SchedContextId).toObjId := fun h => by
    rw [h, hScO] at hRO; cases hRO
  have hI1 := storeObject_preserves_objects_invExt s s1 _ _ hInv hS
  have hSc1 : s1.getSchedContext? ⟨x.word⟩ = some sc :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr
      (by rw [storeObject_objects_ne s s1 _ _ _ (Ne.symm hNe) hInv hS]; exact hScO)
  rw [SystemState.updateSchedContext_eq_of_some hSc1]
  show (s1.objects.insert _ _)[k]? = _
  by_cases e1 : k = (⟨x.word⟩ : SeLe4n.SchedContextId).toObjId
  · subst e1; rw [ite_eq_left rfl]
    exact ObjectStore.getElem?_insert_self _ _ _ hI1
  · rw [ite_eq_right e1, ObjectStore.getElem?_insert_ne _ _ e1 hI1]
    by_cases e2 : k = rid.toObjId
    · subst e2; rw [ite_eq_left rfl]; exact storeObject_objects_eq s s1 _ _ hInv hS
    · rw [ite_eq_right e2]; exact storeObject_objects_ne s s1 _ _ _ e2 hInv hS

/-- **The unstack keeps the donation chains** — seL4's `finaliseCap` on a
scheduling context: `sc->scReply->replyNext = 0; sc->scReply = NULL`.  The head
reply keeps its downward link, which its frame below still answers, so every
`prev` stays answered; the context's stack is empty; and no other context's
walk passes the old head, whose upward link named this context only. -/
theorem finaliseUnstack_preserves_donationChainWellFormed {s s1 : SystemState}
    {x : SeLe4n.ObjId} {sc : SchedContext} {rid : SeLe4n.ReplyId} {r : Reply}
    (hInv : s.objects.invExt) (hC : donationChainWellFormed s)
    (hSc : s.getSchedContext? ⟨x.word⟩ = some sc) (hR : s.getReply? rid = some r)
    (hNext : r.next = some (.head ⟨x.word⟩))
    (hS : storeObject rid.toObjId (.reply { r with nextFrameCode := 0, headOfCode := 0 }) s = .ok ((), s1)) :
    donationChainWellFormed
      (s1.updateSchedContext ⟨x.word⟩ fun sc => { sc with scReplyCode := 0 }) := by
  have hO := finaliseUnstack_objects hInv hSc hR hS
  have hScO := (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
  have hRO := (SystemState.getReply?_eq_some_iff _ _ _).mp hR
  -- A key holding a reply in the pre-state is not the context's.
  have hRX : ∀ {q : SeLe4n.ObjId} {rq : Reply}, s.objects[q]? = some (.reply rq) →
      q ≠ (⟨x.word⟩ : SeLe4n.SchedContextId).toObjId := fun h e => by rw [e, hScO] at h; cases h
  -- A key holding a context in the pre-state is not the reply's.
  have hSR : ∀ {q : SeLe4n.ObjId} {sq : SchedContext}, s.objects[q]? = some (.schedContext sq) →
      q ≠ rid.toObjId := fun h e => by rw [e, hRO] at h; cases h
  -- A reply other than the head answering a frame or another head is not `rid`.
  have hNotRid : ∀ {q : SeLe4n.ReplyId} {rq : Reply} {l : ReplyStackLink},
      s.objects[q.toObjId]? = some (.reply rq) → rq.next = some l → l ≠ ReplyStackLink.head ⟨x.word⟩ → q ≠ rid :=
    fun h hn hl e => by subst e; rw [hRO] at h; cases h; rw [hNext] at hn; cases hn; exact hl rfl
  refine ⟨fun q rq hq => ?_, fun scId sc2 hsc q hq => ?_, fun q rq scId hq hn => ?_,
    fun q rq below hq hp => ?_, fun scId sc2 hsc => ?_, fun q rq above hq hn => ?_⟩
  · -- replyWellFormed
    rw [hO] at hq
    split at hq
    · cases hq
    · split at hq
      · cases hq
        intro hc
        obtain ⟨hp, -⟩ := hC.replyWellFormed rid r hRO hc
        exact ⟨hp, rfl⟩
      · exact hC.replyWellFormed q rq hq
  · -- headLinkReciprocal
    rw [hO] at hsc
    split at hsc
    · cases hsc; cases hq
    · split at hsc
      · cases hsc
      · next e1 e2 =>
        obtain ⟨r2, h2, hn2⟩ := hC.headLinkReciprocal scId sc2 hsc q hq
        refine ⟨r2, ?_, hn2⟩
        have hq1 : q ≠ rid := hNotRid h2 hn2 (fun e => e1 (by cases e; rfl))
        rw [hO, ite_eq_right (hRX h2), ite_eq_right (fun e => hq1 (SeLe4n.ReplyId.toObjId_injective _ _ e))]
        exact h2
  · -- headLinkResolves
    rw [hO] at hq
    split at hq
    · cases hq
    · split at hq
      · cases hq; cases hn
      · next e1 e2 =>
        obtain ⟨sc2, h2, hr2⟩ := hC.headLinkResolves q rq scId hq hn
        refine ⟨sc2, ?_, hr2⟩
        rw [hO, ite_eq_right (hSR h2)]
        split
        · next e3 =>
          have hX := SeLe4n.SchedContextId.toObjId_injective _ _ e3
          subst hX
          obtain ⟨sc3, h3, hr3⟩ := hC.headLinkResolves rid r _ hRO hNext
          rw [h2] at h3; cases h3
          rw [hr2] at hr3; cases hr3
          exact absurd rfl e2
        · exact h2
  · -- prevLinkReciprocal
    have hKeep : ∀ {b : Reply}, s.objects[below.toObjId]? = some (.reply b) →
        b.next = some (.frame q) →
        (s1.updateSchedContext ⟨x.word⟩ fun sc => { sc with scReplyCode := 0 }).objects[
          below.toObjId]? = some (.reply b) := fun hb hbn => by
      rw [hO, ite_eq_right (hRX hb), ite_eq_right (fun e => hNotRid hb hbn (by intro h; cases h)
        (SeLe4n.ReplyId.toObjId_injective _ _ e))]
      exact hb
    rw [hO] at hq
    split at hq
    · cases hq
    · split at hq
      · next e2 =>
        cases hq
        obtain rfl := SeLe4n.ReplyId.toObjId_injective _ _ e2
        obtain ⟨b, hb, hbn⟩ := hC.prevLinkReciprocal q r below hRO hp
        exact ⟨b, hKeep hb hbn, hbn⟩
      · obtain ⟨b, hb, hbn⟩ := hC.prevLinkReciprocal q rq below hq hp
        exact ⟨b, hKeep hb hbn, hbn⟩
  · -- headTerminates
    rw [hO] at hsc
    split at hsc
    · cases hsc; exact ⟨0, [], by simp [SchedContext.scReply]⟩
    · split at hsc
      · cases hsc
      · next e1 _ =>
        obtain ⟨fuel, chain, hW⟩ := hC.headTerminates scId sc2 hsc
        have hAg : ∀ q ∈ chain, replyStackLinksAt?
            (s1.updateSchedContext ⟨x.word⟩ fun sc => { sc with scReplyCode := 0 }) q =
            replyStackLinksAt? s q := by
          intro q hq
          obtain ⟨rq, hrq, hnx⟩ := donationChainWalk_mem_next s fuel _ _ chain hW q hq
          have hq1 : q ≠ rid := by
            rcases hnx with hn | ⟨p, -, hn⟩
            · exact hNotRid hrq hn (fun e => e1 (by cases e; rfl))
            · exact hNotRid hrq hn (by intro h; cases h)
          unfold replyStackLinksAt? SystemState.getObject?
          rw [hO, ite_eq_right (hRX hrq), ite_eq_right (fun e => hq1 (SeLe4n.ReplyId.toObjId_injective _ _ e))]
        obtain ⟨chain', h'⟩ := donationChainWalk_exists_of_agree_or_cut fuel (.head scId)
          sc2.scReply chain hW (fun q hq => Or.inl (hAg q hq))
        exact ⟨fuel, chain', h'⟩
  · -- nextLinkReciprocal: the head's cleared `next` names nothing, and the head
    -- keeps its `prev`, so a frame below it is still answered.
    rw [hO] at hq
    split at hq
    · cases hq
    · split at hq
      · cases hq; simp [Reply.next] at hn
      · obtain ⟨a, ha, hap⟩ := hC.nextLinkReciprocal q rq above hq hn
        by_cases e3 : above.toObjId = rid.toObjId
        · refine ⟨{ r with nextFrameCode := 0, headOfCode := 0 }, ?_, ?_⟩
          · rw [hO, ite_eq_right (hRX ha), ite_eq_left e3]
          · rw [e3, hRO] at ha; cases ha; exact hap
        · exact ⟨a, by rw [hO, ite_eq_right (hRX ha), ite_eq_right e3]; exact ha, hap⟩

/-- WS-ZA ZA6.33: two rewrites of one context that leave it the same stack head
frame each other: the chain reads a context's `scReply` and nothing else of it. -/
theorem donationChainFrame_updateSchedContext_sameHead (s : SystemState)
    (scId : SeLe4n.SchedContextId) (f g : SchedContext → SchedContext)
    (hInv : s.objects.invExt) (hfg : ∀ sc, (g sc).scReply = (f sc).scReply) :
    donationChainFrame (s.updateSchedContext scId f) (s.updateSchedContext scId g) := by
  cases hG : s.getSchedContext? scId with
  | none =>
    rw [SystemState.updateSchedContext_eq_self_of_none hG,
      SystemState.updateSchedContext_eq_self_of_none hG]
    exact donationChainFrame.refl _
  | some sc =>
    rw [SystemState.updateSchedContext_eq_of_some hG f, SystemState.updateSchedContext_eq_of_some hG g]
    have hPt : ∀ (o : KernelObject) (k : SeLe4n.ObjId),
        (s.objects.insert scId.toObjId o)[k]? =
          if k = scId.toObjId then some o else s.objects[k]? := by
      intro o k
      by_cases hk : k = scId.toObjId
      · subst hk; rw [ite_eq_left rfl]
        exact ObjectStore.getElem?_insert_self s.objects _ o hInv
      · rw [ite_eq_right hk]
        exact ObjectStore.getElem?_insert_ne s.objects o hk hInv
    refine ⟨fun k => ?_, fun k => ?_, fun k r' hR hC => ?_⟩
    · show replyStackLinks? ((s.objects.insert _ _)[k]?) =
        replyStackLinks? ((s.objects.insert _ _)[k]?)
      rw [hPt, hPt]; split <;> rfl
    · show schedContextStackHead? ((s.objects.insert _ _)[k]?) =
        schedContextStackHead? ((s.objects.insert _ _)[k]?)
      rw [hPt, hPt]; split
      · simp only [schedContextStackHead?, hfg]
      · rfl
    · have hR' : (s.objects.insert scId.toObjId (.schedContext (g sc)))[k]? = some (.reply r') := hR
      rw [hPt] at hR'
      split at hR'
      · cases hR'
      · rename_i hk
        refine ⟨r', ?_, hC⟩
        show (s.objects.insert _ _)[k]? = _
        rw [hPt, ite_eq_right hk]; exact hR'

/-- WS-ZA ZA6.33: **the head cut keeps the donation chains** — seL4-MCS's
`reply_remove_tcb` on a head frame: `sc->scReply = NULL` and the frame's upward
link cleared, the frame keeping its downward link (the finalisation's unstack,
`finaliseUnstack_preserves_donationChainWellFormed`), the context's origin
cleared beside its head, and the holder's binding made its own, which writes a
thread and no chain field. -/
theorem cutHeadFrameKeepingContext_preserves_donationChainWellFormed (st : SystemState)
    (rid : SeLe4n.ReplyId) (hInv : st.objects.invExt) (hC : donationChainWellFormed st) :
    donationChainWellFormed (Lifecycle.Suspend.cutHeadFrameKeepingContext st rid) := by
  refine (Lifecycle.Suspend.cutHeadFrameKeepingContext_closed
    (fun s => s.objects.invExt ∧ donationChainWellFormed s) ?_ ?_ st rid ⟨hInv, hC⟩).2
  · intro s s1 rid' r scId ⟨h, hCs⟩ hH hR hS
    obtain ⟨r0, sc, hR0, hNext, hSc, -⟩ := replyFrameHeadContext?_eq_some hH
    rw [hR] at hR0; cases hR0
    have hI1 := storeObject_preserves_objects_invExt s s1 _ _ h hS
    refine ⟨SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hI1, ?_⟩
    have hU := finaliseUnstack_preserves_donationChainWellFormed (x := scId.toObjId)
      h hCs hSc hR hNext hS
    exact donationChainWellFormed_of_frame
      (donationChainFrame_updateSchedContext_sameHead s1 ⟨scId.toObjId.word⟩
        (fun sc => { sc with scReplyCode := 0 })
        (fun sc => { sc with scReplyCode := 0 }) hI1 (fun _ => rfl)) hU
  · intro s _ holder ht _ ⟨h, hCs⟩ _ hT _
    have hI := SystemState.updateTcb_preserves_objects_invExt s holder
      (fun t => { t with scBindingOwnerCode := 0 }) h
    refine ⟨by rw [markKeyChangeFrom_objects]; exact hI, ?_⟩
    refine donationChainWellFormed_of_frame ?_ hCs
    have hFr : donationChainFrame s
        (s.updateTcb holder fun t => { t with scBindingOwnerCode := 0 }) := by
      rw [SystemState.updateTcb_eq_of_some hT]
      have hPre := (SystemState.getTcb?_eq_some_iff s holder ht).mp hT
      exact donationChainFrame_of_objects_insert h (by rw [hPre]; rfl) (by rw [hPre]; rfl)
        (fun _ e => by cases e)
    exact ⟨fun k => by rw [markKeyChangeFrom_objects]; exact hFr.replyLinks k,
      fun k => by rw [markKeyChangeFrom_objects]; exact hFr.stackHeads k,
      fun k r' hR hc => hFr.callerKept k r' (by rw [markKeyChangeFrom_objects] at hR; exact hR) hc⟩

/-- The compiled head cut, each object written in its slot, keeps the donation
chains: it is the specification's cut (`cutHeadFrameKeepingContext_eq_impl`). -/
theorem cutHeadFrameKeepingContextImpl_preserves_donationChainWellFormed (st : SystemState)
    (rid : SeLe4n.ReplyId) (hInv : st.objects.invExt) (hC : donationChainWellFormed st) :
    donationChainWellFormed (Lifecycle.Suspend.cutHeadFrameKeepingContextImpl st rid) := by
  rw [← Lifecycle.Suspend.cutHeadFrameKeepingContext_eq_impl]
  exact cutHeadFrameKeepingContext_preserves_donationChainWellFormed st rid hInv hC

/-- **A scheduling context's unstack keeps the donation chains** (seL4's
`schedContext_unbindReply`): the stack it let go of is no context's, so every
remaining context's walk reads what it read before. -/
theorem schedContextUnbindReply_preserves_donationChainWellFormed {s : SystemState}
    (x : SeLe4n.ObjId) (hInv : s.objects.invExt) (hC : donationChainWellFormed s) :
    donationChainWellFormed (schedContextUnbindReply s x) := by
  unfold schedContextUnbindReply
  split
  · next sc hSc =>
    split
    · next rid _ =>
      split
      · next r hR =>
        split
        · next hH =>
          split
          · next s1 hS =>
            have hNext : r.next = some (.head ⟨x.word⟩) := by
              unfold replyStackLinkHeads at hH
              split at hH
              · next sId hn =>
                have : sId = ⟨x.word⟩ := by
                  cases sId; simp only [beq_iff_eq] at hH; subst hH; rfl
                rw [hn, this]
              · cases hH
            exact finaliseUnstack_preserves_donationChainWellFormed hInv hC hSc hR hNext hS
          · exact hC
        · exact hC
      · exact hC
    · exact hC
  · exact hC

/-- A binding rewrite keeps what the notification queues and the budgets read. -/
theorem tcbNtfnFieldsKept.of_bindingRewrite {tx ty : TCB} (h : tcbBindingRewrite tx ty) :
    tcbNtfnFieldsKept tx ty := by
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨.refl _, ⟨.of_kept rfl rfl rfl, rfl, rfl⟩, rfl, rfl⟩

/-- **A pop frame** — the donation return or the held pop — keeps every ring
holder and rewrites thread bindings only. -/
theorem NtfnFrame.of_donationPopFrame {st st' : SystemState} (h : donationPopFrame st st') :
    NtfnFrame st st' :=
  ⟨fun k o hH => by
      cases o with
      | notification n => exact ⟨h.notification_backward k n, h.notification_forward k n⟩
      | endpoint e => exact ⟨h.endpoint_backward k e, h.endpoint_forward k e⟩
      | _ => exact absurd hH id,
    fun k ty hy => let ⟨tx, hx, hR⟩ := h.tcbFwd k ty hy; ⟨tx, hx, .of_bindingRewrite hR⟩,
    fun k tx hx => let ⟨ty, hy, hR⟩ := h.tcbBack k tx hx; ⟨ty, hy, .of_bindingRewrite hR⟩⟩

/-- **A cancelled caller's donation return**: the return when it commits, the
state itself when there is none to make. -/
theorem NtfnFrame.returnDonationToCancelledCaller (st : SystemState) (c : SeLe4n.ThreadId)
    (t : TCB) (hInv : st.objects.invExt) :
    NtfnFrame st (Lifecycle.Suspend.returnDonationToCancelledCaller st c t) :=
  Lifecycle.Suspend.returnDonationToCancelledCaller_elimFrame hInv (.refl st)
    fun _ hF => .of_donationPopFrame hF

/-- **A cancelled caller's donation return keeps the donation chains**
(`returnDonatedSchedContext_preserves_donationChainWellFormed`, unconditional in
the outer caller). -/
theorem returnDonationToCancelledCaller_preserves_donationChainWellFormed (st : SystemState)
    (c : SeLe4n.ThreadId) (t : TCB) (hInv : st.objects.invExt)
    (hChain : donationChainWellFormed st) :
    donationChainWellFormed (Lifecycle.Suspend.returnDonationToCancelledCaller st c t) :=
  Lifecycle.Suspend.returnDonationToCancelledCaller_elimPops hChain
    (fun _ _ n _ _ hPop =>
      returnDonatedSchedContext_preserves_donationChainWellFormed _ _ _ _ _ n hInv hChain hPop)
    (fun _ _ _ _ _ hK => keepDonatedSchedContext_preserves_donationChainWellFormed hInv hChain hK)

/-- **A reply's pop off a context no thread holds, and its settle, keep the wait
rings and frame every budget**: the pop rewrites one thread's binding, which the
notification queues do not read, and the settle writes release fields and queues
alone; the sever writes no thread. -/
theorem finaliseReplyUnheldPop_rings {s : SystemState} {r : Reply} {c : SeLe4n.ThreadId}
    (hInv : s.objects.invExt) (hR : waitRingsConsistent s) :
    waitRingsConsistent (finaliseReplyUnheldPop s r c) ∧
      timeoutBudgetFrame s (finaliseReplyUnheldPop s r c) := by
  rcases finaliseReplyUnheldPop_cases s r c with e | ⟨sId, _, st', -, -, hPop, e⟩ |
      ⟨_, _, st', -, -, -, hPop, e⟩
  · rw [e]; exact ⟨hR, fun _ tcb' hx => ⟨tcb', hx, rfl⟩⟩
  rotate_left
  · rw [e]
    obtain ⟨-, -, -, -, -, -, tBwd, tFwd, -, -⟩ := severUnheldSchedContext_objects hInv hPop
    exact NtfnFrame.parts
      ⟨fun k o hH => severUnheldSchedContext_holder_iff hInv hPop k o hH,
        fun k ty hy => ⟨ty, tFwd k ty hy, .refl ty⟩, fun k tx hx => ⟨tx, tBwd k tx hx, .refl tx⟩⟩
      hR
  · rw [e]
    obtain ⟨tF, tB⟩ := returnUnheldSchedContext_tcb_rewrite hInv hPop
    have N : NtfnFrame s st' :=
      ⟨fun k o hH => returnUnheldSchedContext_holder_iff hInv hPop k o hH,
        fun k ty hy => let ⟨tx, hx, hRw⟩ := tF k ty hy; ⟨tx, hx, .of_bindingRewrite hRw⟩,
        fun k tx hx => let ⟨ty, hy, hRw⟩ := tB k tx hx; ⟨ty, hy, .of_bindingRewrite hRw⟩⟩
    have q1 := N.parts hR
    have q2 := (ReachFieldFrame.of_agreeOffReleaseLinks
      (SchedContextOps.settleReturnedContext_agree st' (determineTargetCore st' c) sId)).parts q1.1
    exact ⟨q2.1, q1.2.trans q2.2⟩

/-- **The notification unbind read from a context's end keeps the wait rings and
frames every budget**: the context's write is a reach-field frame, and the
notification's keeps its queue ends and is no thread. -/
theorem unbindSchedContextNotification_rings {s : SystemState} (c : SeLe4n.SchedContextId)
    (hInv : s.objects.invExt) (hR : waitRingsConsistent s) :
    waitRingsConsistent (unbindSchedContextNotification s c) ∧
      timeoutBudgetFrame s (unbindSchedContextNotification s c) := by
  have q := (ReachFieldFrame.updateSchedContext s c
    (fun c => { c with notificationCode := 0 }) hInv).parts hR
  rcases unbindSchedContextNotification_shape s c hInv with e | ⟨sc, -, e | ⟨n, ntfn, h1, e⟩⟩
  · rw [e]; exact ⟨hR, fun _ tcb' hx => ⟨tcb', hx, rfl⟩⟩
  · rw [e]; exact q
  · rw [e]
    have hInv1 := SystemState.updateSchedContext_preserves_objects_invExt s c
      (fun c => { c with notificationCode := 0 }) hInv
    generalize s.updateSchedContext c (fun c => { c with notificationCode := 0 }) = s1 at hInv1 h1 q
    have hSelf : (s1.objects.insert n (.notification { ntfn with schedContextCode := 0 }))[n]? =
        some (.notification { ntfn with schedContextCode := 0 }) :=
      ObjectStore.getElem?_insert_self _ _ _ hInv1
    have hNe : ∀ x, x ≠ n →
        (s1.objects.insert n (.notification { ntfn with schedContextCode := 0 }))[x]? = s1.objects[x]? :=
      fun x hx => ObjectStore.getElem?_insert_ne _ _ hx hInv1
    refine ⟨waitRingsConsistent_of_queueEnds_write q.1 h1 hSelf rfl hNe,
      fun tid tcb' hx => ?_⟩
    by_cases hk : tid.toObjId = n
    · rw [hk, hSelf] at hx; cases hx
    · rw [hNe _ hk] at hx; exact q.2 tid tcb' hx

/-- **What each step of a finalisation carries**: the IPC bundle, the object
table's well-formedness, the notification queues, the
donation chains, the delete's stated lent-context fact and the run queues'
refinement (WS-WQ WQ3.3: the run queue shares the wait pair, so a step's wake
or deschedule keeps the rings as a run write, which reads the run queues). -/
def finaliseStepInvariant (s : SystemState) : Prop :=
  ipcInvariantFull s ∧ s.objects.invExt ∧ waitRingsConsistent s ∧
    donationChainWellFormed s ∧ lentContextHeadsLenderFrame s ∧ s.runQueueRefined

namespace finaliseStepInvariant

theorem of_ipcReachable {st : SystemState} (h : ipcReachable st)
    (hW : lentContextHeadsLenderFrame st) : finaliseStepInvariant st :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, hW, h.2.2.2.2.2⟩

/-- The lent-context fact it carries. -/
theorem lent {s : SystemState} (h : finaliseStepInvariant s) : lentContextHeadsLenderFrame s :=
  h.2.2.2.2.1

/-- The run queues' refinement it carries. -/
theorem refined {s : SystemState} (h : finaliseStepInvariant s) : s.runQueueRefined :=
  h.2.2.2.2.2

/-- A step that is a kernel entry's worth of run-queue steps keeps the refinement. -/
theorem refined_of_entry {s s' : SystemState} (h : finaliseStepInvariant s)
    (S : SystemState.RunQueueEntryStage s s') : s'.runQueueRefined :=
  (S.1.links h.2.1 h.refined).2

/-- ...and so does a run-queue stage. -/
theorem refined_of_stage {s s' : SystemState} (h : finaliseStepInvariant s)
    (S : SystemState.RunQueueStage s s') : s'.runQueueRefined :=
  (S.1.links h.2.1 h.refined).2

/-- A state is a kernel entry's worth of run-queue steps from itself. -/
theorem entryRefl (s : SystemState) : SystemState.RunQueueEntryStage s s :=
  (SystemState.RunQueueStage.refl s).entry

/-- A step whose write frame keeps the donation chains outright. -/
theorem chain_of_frame {s s' : SystemState} (h : finaliseStepInvariant s) (F : FinaliseFrame s s') :
    donationChainWellFormed s' :=
  donationChainWellFormed_of_frame (finaliseWrite.donationChainFrame F.write) h.2.2.2.1

/-- ...and the lent-context fact. -/
theorem loan_of_frame {s s' : SystemState} (h : finaliseStepInvariant s) (F : FinaliseFrame s s') :
    lentContextHeadsLenderFrame s' :=
  h.lent.of_loanWrite F.loan

/-- An endpoint waiter's cancel carries it, and frames every budget. -/
theorem endpointCancel {s : SystemState} {e : SeLe4n.ObjId} {ep : Endpoint}
    {t : SeLe4n.ThreadId} {tcb : TCB} (h : finaliseStepInvariant s)
    (hE : s.getEndpoint? e = some ep) (hH : ep.waitHead = some t)
    (hT : s.getTcb? t = some tcb) (hC : endpointWaiterCancellable s e t tcb = true) :
    finaliseStepInvariant (storeEndpointWaiterCancelled s e t tcb.pendingFault.isSome) ∧
      timeoutBudgetFrame s (storeEndpointWaiterCancelled s e t tcb.pendingFault.isSome) :=
  have r := storeEndpointWaiterCancelled_preserves_reachableParts s e ep t tcb h.2.1
    hE hH hT hC h.2.2.1 h.refined _
  have F := FinaliseFrame.storeEndpointWaiterCancelled s e t _ h.2.1
  ⟨⟨storeEndpointWaiterCancelled_preserves_ipcInvariantFull s e ep t tcb h.2.1 h.1 hE hT hC _,
    F.invExt, r.1, h.chain_of_frame F, h.loan_of_frame F,
    h.refined_of_entry (storeEndpointWaiterCancelled_runQueueEntryStage s e ep t tcb hE hH hT hC
      h.2.2.1 _)⟩, r.2⟩

/-- A notification waiter's cancel carries it, and frames every budget. -/
theorem notificationCancel {s : SystemState} {n : SeLe4n.ObjId} {ntfn : Notification}
    {t : SeLe4n.ThreadId} {tcb : TCB} (h : finaliseStepInvariant s)
    (hN : s.getNotification? n = some ntfn)
    (hT : s.getTcb? t = some tcb) (hC : notificationWaiterCancellable s n t tcb = true) :
    finaliseStepInvariant (wakeCancelledWaiter (Lifecycle.Suspend.cancelIpcBlocking s t tcb) t) ∧
      timeoutBudgetFrame s (wakeCancelledWaiter (Lifecycle.Suspend.cancelIpcBlocking s t tcb) t) :=
  have r := notificationWaiterCancel_preserves_reachableParts s n ntfn t tcb h.2.1 hN hT hC
    h.2.2.1 h.refined
  have hF := FinaliseFrame.notificationCancel s t tcb n h.2.1
    (notificationWaiterCancellable_blocked hC)
  have F := hF.trans (FinaliseFrame.wakeCancelledWaiter _ t hF.invExt)
  ⟨⟨notificationWaiterCancel_preserves_ipcInvariantFull s n t tcb h.2.1 h.1 hT hC,
    F.invExt, r.1, h.chain_of_frame F, h.loan_of_frame F,
    h.refined_of_stage (notificationWaiterCancel_runQueueStage s n t tcb hT hC h.2.2.1)⟩, r.2⟩

/-- The unbind carries it, and frames every budget. -/
theorem unbind {s : SystemState} {n : SeLe4n.ObjId} {ntfn : Notification} {t : SeLe4n.ThreadId}
    (h : finaliseStepInvariant s) (hN : s.getNotification? n = some ntfn)
    (hBt : ntfn.boundTCB = some t)
    (hCode : boundNotificationCodeOf s t = n.word) (hIn : unbindNotificationInPlace s t = true) :
    finaliseStepInvariant (storeUnbindNotification s t n) ∧
      timeoutBudgetFrame s (storeUnbindNotification s t n) :=
  have r := storeUnbindNotification_preserves_reachableParts s n ntfn t h.2.1 hN h.2.2.1
  have F := FinaliseFrame.storeUnbindNotification s t n h.2.1
  ⟨⟨storeUnbindNotification_preserves_ipcInvariantFull s n t h.2.1 h.1 hCode hIn,
    F.invExt, r.1, h.chain_of_frame F, h.loan_of_frame F,
    h.refined_of_entry (finaliseUnbindStep_runQueueEntryStage s n s ntfn t (entryRefl s) hN hBt
      hCode hIn)⟩, r.2⟩

/-- A context's release of its holder — the thread's own unbind among them —
carries it, and frames every budget. -/
theorem release {s s' : SystemState} {t : SeLe4n.ThreadId} {tcb : TCB} {sc : SchedContext}
    {x : SeLe4n.ObjId} (h : finaliseStepInvariant s) (hT : s.getTcb? t = some tcb)
    (hS : SeLe4n.SchedContextId.linkIs tcb.scBindingScCode ⟨x.word⟩ = true)
    (hSc : s.getSchedContext? ⟨x.word⟩ = some sc) (hB : SeLe4n.ThreadId.linkIs sc.boundThreadCode t = true)
    (hOk : cancelBoundDonationOnCore s t { tcb with scBindingOwnerCode := 0 }
      = .ok s') :
    finaliseStepInvariant s' ∧ timeoutBudgetFrame s s' :=
  have hI := finaliseScReleaseStep_keepsIpcInvariantFull s s' t tcb sc x ⟨h.1, h.2.1⟩ hT hS
    hSc hB hOk
  have r := (cancelBoundDonationOnCore_reachFieldFrame h.2.1 hOk).parts h.2.2.1
  ⟨⟨hI.1, hI.2, r.1, h.chain_of_frame (FinaliseFrame.cancelBoundDonationOnCore h.2.1 hOk),
    h.loan_of_frame (FinaliseFrame.cancelBoundDonationOnCore h.2.1 hOk),
    h.refined_of_stage (cancelBoundDonationOnCore_runQueueStage hOk)⟩, r.2⟩

/-- A context's deschedule of its holder carries it, and frames every budget:
the dequeue wherever the holder is placed. -/
theorem deschedule {s : SystemState} {t : SeLe4n.ThreadId} {tcb : TCB}
    (h : finaliseStepInvariant s) (hT : s.getTcb? t = some tcb) (hS : tcb.ipcStateCode = 0)
    (hId : isIdleThreadId t = false) :
    finaliseStepInvariant (descheduleAtPlacement s t) ∧
      timeoutBudgetFrame s (descheduleAtPlacement s t) :=
  have hF := finaliseScDescheduleStep_keepsIpcInvariantFull s t tcb ⟨h.1, h.2.1⟩ hT hS hId
  have r := (ReachFieldFrame.descheduleAtPlacement s t h.refined).parts h.2.2.1
  ⟨⟨hF.1, hF.2, r.1, h.chain_of_frame (FinaliseFrame.descheduleAt s t (placedCoreOf? s t) h.2.1),
    h.loan_of_frame (FinaliseFrame.descheduleAt s t (placedCoreOf? s t) h.2.1),
    h.refined_of_stage (descheduleAt_runQueueStage s t _)⟩, r.2⟩

/-- A thread's notification cancel, before any wake, carries it, and frames
every budget. -/
theorem cancel {s : SystemState} {n : SeLe4n.ObjId} {t : SeLe4n.ThreadId} {tcb : TCB}
    {ntfn : Notification} (h : finaliseStepInvariant s) (hT : s.getTcb? t = some tcb)
    (hI : tcb.ipcState = .blockedOnNotification n) (hN : s.getNotification? n = some ntfn)
    (hC : notificationWaiterCancellable s n t tcb = true) :
    finaliseStepInvariant (Lifecycle.Suspend.cancelIpcBlocking s t tcb) ∧
      timeoutBudgetFrame s (Lifecycle.Suspend.cancelIpcBlocking s t tcb) :=
  have hF := finaliseNotificationCancelStep_keepsIpcInvariantFull s n t tcb ntfn ⟨h.1, h.2.1⟩
    hT hI hN hC
  have r := notificationCancel_preserves_reachableParts s n ntfn t tcb h.2.1 hN hT hI
    h.2.2.1
  ⟨⟨hF.1, hF.2, r.1, h.chain_of_frame (FinaliseFrame.notificationCancel s t tcb n h.2.1 hI),
    h.loan_of_frame (FinaliseFrame.notificationCancel s t tcb n h.2.1 hI),
    h.refined_of_entry (finaliseNotificationCancelStep_runQueueEntryStage s s n t tcb (entryRefl s)
      h.2.2.1 hT hI)⟩, r.2⟩

/-- A thread's endpoint cancel, before any wake, carries it, and frames every
budget. -/
theorem endpointBlockedCancel {s : SystemState} {e : SeLe4n.ObjId} {q : Bool}
    {t : SeLe4n.ThreadId} {ep : Endpoint} {tcb : TCB} (h : finaliseStepInvariant s)
    (hT : s.getTcb? t = some tcb) (hE : s.getEndpoint? e = some ep)
    (hC : endpointBlockedCancellable s e q t ep tcb = true) :
    finaliseStepInvariant (storeEndpointBlockedCancelled s e q t ep) ∧
      timeoutBudgetFrame s (storeEndpointBlockedCancelled s e q t ep) :=
  have hF := finaliseEndpointCancelStep_keepsIpcInvariantFull s e q t ep tcb ⟨h.1, h.2.1⟩ hT hE hC
  have r := storeEndpointBlockedCancelled_preserves_reachableParts s e q t ep tcb h.2.1 hT hE hC
    h.2.2.1
  have F := FinaliseFrame.storeEndpointBlockedCancelled s e q t ep h.2.1
  ⟨⟨hF.1, hF.2, r.1, h.chain_of_frame F, h.loan_of_frame F,
    h.refined_of_entry (finaliseEndpointCancelStep_runQueueEntryStage s s e q t ep tcb (entryRefl s)
      h.2.2.1 hT hE hC)⟩, r.2⟩

/-- A finalised thread's suspend carries it, and frames every budget: the
deschedule wherever it is placed, then the inactive mark. -/
theorem suspend {s : SystemState} {t : SeLe4n.ThreadId} {tcb : TCB}
    (h : finaliseStepInvariant s) (hT : s.getTcb? t = some tcb) (hS : tcb.ipcStateCode = 0)
    (hI : tcb.threadState ≠ .Inactive ∨ tcb.pendingMessage.isSome = true)
    (hId : isIdleThreadId t = false) :
    finaliseStepInvariant ((descheduleAtPlacement s t).updateTcb t finalisedSuspendMark) ∧
      timeoutBudgetFrame s ((descheduleAtPlacement s t).updateTcb t finalisedSuspendMark) :=
  have hF := finaliseSuspendStep_keepsIpcInvariantFull s t tcb ⟨h.1, h.2.1⟩ hT hS hI hId
  have hD := (FinaliseFrame.descheduleAt s t (placedCoreOf? s t) h.2.1).invExt
  have r := ((ReachFieldFrame.descheduleAtPlacement s t h.refined).trans
    (ReachFieldFrame.updateTcb (descheduleAtPlacement s t) t
      (f := finalisedSuspendMark) hD
      (fun _ => ⟨rfl, .refl _, rfl, rfl⟩))).parts h.2.2.1
  ⟨⟨hF.1, hF.2, r.1, h.chain_of_frame (FinaliseFrame.suspend s t h.2.1),
    h.loan_of_frame (FinaliseFrame.suspend s t h.2.1),
    h.refined_of_entry (finaliseSuspend_runQueueEntryStage s t tcb hT hS hId)⟩, r.2⟩

/-- The release of every core's hold on a thread carries it, and frames every
budget: it writes no object. -/
theorem releaseCores {s : SystemState} (t : SeLe4n.ThreadId) (h : finaliseStepInvariant s) :
    finaliseStepInvariant (finaliseThreadReleaseCores s t) ∧
      timeoutBudgetFrame s (finaliseThreadReleaseCores s t) :=
  have hF := finaliseReleaseStep_keepsIpcInvariantFull s t ⟨h.1, h.2.1⟩
  have r := (ReachFieldFrame.of_objects_eq (st := s) (st' := finaliseThreadReleaseCores s t)
    (finaliseThreadReleaseCores_objects s t)).parts h.2.2.1
  ⟨⟨hF.1, hF.2, r.1, h.chain_of_frame (FinaliseFrame.releaseCores s t h.2.1),
    h.loan_of_frame (FinaliseFrame.releaseCores s t h.2.1),
    h.refined_of_entry (finaliseReleaseStep_runQueueEntryStage s s t (entryRefl s))⟩, r.2⟩

/-- A context's reply-stack unlink carries it, and frames every budget: a reply
and a context rewritten, neither read by the queues or the budgets; the chains
by `finaliseUnstack_preserves_donationChainWellFormed`. -/
theorem unstack {s s1 : SystemState} {x : SeLe4n.ObjId} {sc : SchedContext}
    {rid : SeLe4n.ReplyId} {r : Reply} (h : finaliseStepInvariant s)
    (hSc : s.getSchedContext? ⟨x.word⟩ = some sc) (hRep : sc.scReply = some rid)
    (hR : s.getReply? rid = some r) (hN : r.next = some (.head ⟨x.word⟩))
    (hS : storeObject rid.toObjId (.reply { r with nextFrameCode := 0, headOfCode := 0 }) s = .ok ((), s1))
    {s₀ : SystemState} (h₀ : finaliseStepInvariant s₀) (hA : schedContextFinaliseAdmitted s₀ x = true)
    (hS₀ : s = finaliseSchedContextUnbind (finaliseSchedContextDeschedule s₀ x) x) :
    finaliseStepInvariant (s1.updateSchedContext ⟨x.word⟩ fun sc => { sc with scReplyCode := 0 }) ∧
      timeoutBudgetFrame s (s1.updateSchedContext ⟨x.word⟩ fun sc => { sc with scReplyCode := 0 }) :=
  have hI := finaliseUnstackStep_keepsIpcInvariantFull s s1 x sc rid r ⟨h.1, h.2.1⟩ hSc hRep hR hN
    hS s₀ ⟨h₀.1, h₀.2.1⟩ hA hS₀
  have hI1 := storeObject_preserves_objects_invExt s s1 _ _ h.2.1 hS
  have q := ((ReachFieldFrame.storeReplyOver h.2.1
    ((SystemState.getReply?_eq_some_iff _ _ _).mp hR) hS).trans
    (ReachFieldFrame.updateSchedContext s1 ⟨x.word⟩ _ hI1)).parts h.2.2.1
  ⟨⟨hI.1, hI.2, q.1, finaliseUnstack_preserves_donationChainWellFormed h.2.1 h.2.2.2.1 hSc hR hN hS,
    finaliseUnstack_keepsLentContextHeads h.2.1 h.1.donationOwnerValid h.lent hSc
      (finaliseSchedContextUnbind_released h₀.2.1 hA (hS₀ ▸ hSc)) hR hN hS,
    h.refined_of_stage ((storeObject_replyOver_runQueueStage hR hS).trans
      (updateSchedContext_runQueueStage s1 ⟨x.word⟩ _))⟩, q.2⟩

/-- WS-WQ WQ3.3: **a reply cancel's deschedule of the holder it unbound is a run
write**: from a state whose run queues are refined, the deschedule rewrites the
shared pair of queued threads alone. -/
theorem _root_.SeLe4n.Kernel.cancelIpcBlockingReclaimed_objectsRunStep (c : SeLe4n.ThreadId) (t : TCB)
    (s : SystemState) (hR : (cancelIpcBlockingMigrated c t s).runQueueRefined) :
    (cancelIpcBlockingReclaimed c t s).objectsRunStep (cancelIpcBlockingMigrated c t s) := by
  unfold cancelIpcBlockingReclaimed descheduleUnboundHolder
  split
  · exact .refl _
  · exact descheduleAtPlacement_objectsRunStep _ _ hR

/-- **A reply's caller cancel keeps what the notification queues read**
(`NtfnFrame`): the donation return, the splice, the restore, the consume, the
unlink, the replenishment migration and the holder's deschedule.  It reads the
store's well-formedness alone, so a walk that carries only the wait rings carries
them across it. -/
theorem _root_.SeLe4n.Kernel.NtfnFrame.cancelIpcBlockingReclaimed_of_finalisable {s : SystemState} {x : SeLe4n.ObjId}
    {r : Reply} {c : SeLe4n.ThreadId} {t : TCB} (hInv : s.objects.invExt)
    (hRings : waitRingsConsistent s) (hR : s.runQueueRefined)
    (hT : s.getTcb? c = some t) (hF : replyCallerFinalisable s x r c t = true) :
    NtfnFrame s (cancelIpcBlockingReclaimed c t s) := by
  obtain ⟨-, hNotRes, -, -, ⟨ep, hB⟩, -, -, -, -⟩ := replyCallerFinalisable_parts hF
  have hTo := (SystemState.getTcb?_eq_some_iff s c t).mp hT
  have hLk : lookupTcb s c = some t := lookupTcb_of_objects_of_not_reserved s c t hTo hNotRes
  have g0 := FinaliseFrameAny.returnDonationToCancelledCaller s c t hInv
  have n0 := NtfnFrame.returnDonationToCancelledCaller s c t hInv
  obtain ⟨tR, hAtR, hRw⟩ := returnDonationToCancelledCaller_victim_tcb_rewrite s c t hInv hLk
  have hIpcR : tR.ipcState = t.ipcState := by obtain ⟨_, _, e⟩ := hRw; rw [e]
  have hEq := cancelIpcBlocking_replyArm_unfold s c t hB
  generalize hR0 : Lifecycle.Suspend.returnDonationToCancelledCaller s c t = R at *
  have g1 := FinaliseFrameAny.cutThreadReplyFrameOut R t g0.invExt
  generalize hS1 : cutThreadReplyFrameOut R t = s1 at g1
  have hAt1 : s1.objects[c.toObjId]? = some (.tcb tR) := by
    rw [← hS1]; exact cutThreadReplyFrameOut_tcb_eq R t g0.invExt c.toObjId tR hAtR
  have hLk1 : lookupTcb s1 c = some tR := lookupTcb_of_objects_of_not_reserved _ c tR hAt1 hNotRes
  have hR2 : FinaliseFrameAny s1 (Lifecycle.Suspend.restoreToReadyCancelled s1 c) := by
    unfold Lifecycle.Suspend.restoreToReadyCancelled Lifecycle.Suspend.restoreToReadyStaging
    exact (FinaliseFrame.updateTcb _ c _ g1.invExt).any
  rw [hS1] at hEq
  have n1 : NtfnFrame R s1 := hS1 ▸ NtfnFrame.cutThreadReplyFrameOut R t g0.invExt
  have n2 : NtfnFrame s1 (Lifecycle.Suspend.restoreToReadyCancelled s1 c) :=
    NtfnFrame.restoreToReadyStaging s1 c _ tR g1.invExt hLk1
      (by rw [hIpcR, hB]; rfl)
  have n3 := NtfnFrame.consumeReplyLink (Lifecycle.Suspend.restoreToReadyCancelled s1 c) c t
    hR2.invExt
  have nC : NtfnFrame s (Lifecycle.Suspend.cancelIpcBlocking s c t) := by
    rw [hEq]; exact n0.trans (n1.trans (n2.trans n3))
  exact (nC.trans (NtfnFrame.of_reach (ReachFieldFrame.of_agreeOffReleaseLinks
    (cancelIpcBlockingMigrated_agree c t s)))).trans
    (NtfnFrame.of_agreeOffRunLinks (cancelIpcBlockingReclaimed_objectsAgreeOffRunLinks c t s)
      (cancelIpcBlockingReclaimed_objectsRunStep c t s
        ((cancelIpcBlockingMigrated_runQueueStage s c t hRings
          (cancelVictimWaits.of_getTcb hT)).1.links hInv hR).2))

/-- A reply's caller cancel carries it, and frames
every budget.  A head reply's cancel first hands the caller's reservation back
(seL4 MCS's `reply_pop`): a context, the stack's replies and two threads'
binding codes written (`NtfnFrame.returnDonationToCancelledCaller`), the chains
kept (`returnDonationToCancelledCaller_preserves_donationChainWellFormed`) and
the reply left heading no stack (`finaliseReplyReturn_replyUnheaded`).  Then the
splice, the restore, the consume, the unlink, the replenishment migration and the
holder's deschedule keep every notification and what the queues and budgets
read of every thread (`NtfnFrame`); the
chains by the splice's, the consume's (on a frame heading no context, which no
`prev` names once spliced), the run-link frame's and the walk's. -/
theorem reply {s : SystemState} {x : SeLe4n.ObjId} {r : Reply} {c : SeLe4n.ThreadId} {t : TCB}
    (h : finaliseStepInvariant s) (hX : s.getObject? x = some (.reply r))
    (hC : SeLe4n.ThreadId.linkIs r.callerCode c = true) (hT : s.getTcb? c = some t)
    (hF : replyCallerFinalisable s x r c t = true) :
    finaliseStepInvariant
        (cancelIpcBlockingReclaimed c t s) ∧
      timeoutBudgetFrame s
        (cancelIpcBlockingReclaimed c t s) := by
  have hI := finaliseReplyStep_keepsIpcInvariantFull s x r c t ⟨h.1, h.2.1, h.lent⟩ hX hC hT hF
  obtain ⟨-, hNotRes, -, -, ⟨ep, hB⟩, hRO, -, -, -⟩ := replyCallerFinalisable_parts hF
  have hTo := (SystemState.getTcb?_eq_some_iff s c t).mp hT
  have hLk : lookupTcb s c = some t := lookupTcb_of_objects_of_not_reserved s c t hTo hNotRes
  have q := (NtfnFrame.cancelIpcBlockingReclaimed_of_finalisable h.2.1 h.2.2.1 h.refined hT
    hF).parts h.2.2.1
  -- The donation return.
  have g0 := FinaliseFrameAny.returnDonationToCancelledCaller s c t h.2.1
  have hC0 := returnDonationToCancelledCaller_preserves_donationChainWellFormed s c t h.2.1
    h.2.2.2.1
  obtain ⟨rR, hPreR, hNotHeadPre⟩ := finaliseReplyReturn_replyUnheaded h.2.1 hX hT hF hC
  obtain ⟨tR, hAtR, -⟩ := returnDonationToCancelledCaller_victim_tcb_rewrite s c t h.2.1 hLk
  have hEq := cancelIpcBlocking_replyArm_unfold s c t hB
  generalize hR0 : Lifecycle.Suspend.returnDonationToCancelledCaller s c t = R at *
  -- The cancel, step by step.
  have g1 := FinaliseFrameAny.cutThreadReplyFrameOut R t g0.invExt
  generalize hS1 : cutThreadReplyFrameOut R t = s1 at g1
  have hAt1 : s1.objects[c.toObjId]? = some (.tcb tR) := by
    rw [← hS1]; exact cutThreadReplyFrameOut_tcb_eq R t g0.invExt c.toObjId tR hAtR
  have hR2 : FinaliseFrameAny s1 (Lifecycle.Suspend.restoreToReadyCancelled s1 c) := by
    unfold Lifecycle.Suspend.restoreToReadyCancelled Lifecycle.Suspend.restoreToReadyStaging
    exact (FinaliseFrame.updateTcb _ c _ g1.invExt).any
  rw [hS1] at hEq
  -- The replenishment migration writes release fields alone, and the holder's
  -- deschedule run links alone.
  have hAgM := cancelIpcBlockingReclaimed_objectsAgreeOffRunLinks c t s
  -- The donation chains.
  have hC1 : donationChainWellFormed s1 := by
    rw [← hS1]; exact cutThreadReplyFrameOut_preserves_donationChainWellFormed R t g0.invExt hC0
  have hC2 : donationChainWellFormed (Lifecycle.Suspend.restoreToReadyCancelled s1 c) := by
    unfold Lifecycle.Suspend.restoreToReadyCancelled Lifecycle.Suspend.restoreToReadyStaging
    exact donationChainWellFormed_of_frame
      (finaliseWrite.donationChainFrame (FinaliseFrame.updateTcb _ c _ g1.invExt).write) hC1
  have hRid : (⟨x.word⟩ : SeLe4n.ReplyId).toObjId = x := rfl
  -- The restore writes no reply, so a reply reads the same in the spliced state.
  have hRestR : ∀ (k : SeLe4n.ObjId) (rq : Reply),
      (Lifecycle.Suspend.restoreToReadyCancelled s1 c).objects[k]? = some (.reply rq) →
      s1.objects[k]? = some (.reply rq) := fun k rq hk =>
    (restoreToReadyStaging_nonTcb s1 c _ tR g1.invExt hAt1 k _ (fun _ e => by cases e)).mp hk
  have hC3 : donationChainWellFormed
      (Lifecycle.Suspend.consumeReplyLink (Lifecycle.Suspend.restoreToReadyCancelled s1 c) c t) := by
    have hNH : ∀ (rid : SeLe4n.ReplyId) (rq : Reply) (sc : SeLe4n.SchedContextId),
        t.replyObject = some rid →
        (Lifecycle.Suspend.restoreToReadyCancelled s1 c).getReply? rid = some rq →
        rq.next ≠ some (.head sc) := by
      intro rid rq sc hr hq e
      rw [hRO] at hr; cases hr
      have hq1 := hRestR _ rq ((SystemState.getReply?_eq_some_iff _ _ _).mp hq)
      -- The spliced frame's upward link is its pre-state one, or a frame link.
      rcases cutThreadReplyFrameOut_cases R t with e1 | ⟨rid0, hr0, e1⟩
      · rw [← hS1, e1, hRid, hPreR] at hq1
        have hrq : rq = rR := by cases hq1; rfl
        exact hNotHeadPre sc (by rw [← hrq]; exact e)
      · rw [hRO] at hr0; cases hr0
        rw [← hS1] at hq1
        rcases cutReplyFrameOut_cases e1 with e2 | ⟨r1, above, a1, hR1, hN1, hA1, hP1, hSt⟩ |
            ⟨r1, below, b1, hR1, hN1, _, hB1, hBn1, hSt⟩
        · rw [e2, hRid, hPreR] at hq1
          have hrq : rq = rR := by cases hq1; rfl
          exact hNotHeadPre sc (by rw [← hrq]; exact e)
        rotate_left
        · -- The cut from below keeps the cut frame's `next`, which is `none`.
          obtain ⟨-, hRv, -⟩ := severReplyFrameBelowStores_values g0.invExt hR1 hN1 hB1 hBn1 hSt
          rw [(SystemState.getReply?_eq_some_iff _ _ _).mpr hq1] at hRv
          cases hRv
          exact absurd e (by simp [hN1])
        · obtain ⟨rp, hrp, -, hnx⟩ := cutReplyFrameStores_reply_caller_and_headLink g0.invExt
            hR1 hN1 hA1 hP1 hSt _ rq ((SystemState.getReply?_eq_some_iff _ _ _).mpr hq1)
          rw [(SystemState.getReply?_eq_some_iff _ _ _).mpr hPreR] at hrp
          have hrp' : rp = rR := by cases hrp; rfl
          subst hrp'
          rcases hnx with hn | ⟨_, -, hy⟩
          · exact hNotHeadPre sc (hn.symm.trans e)
          · exact hy sc e
    refine consumeReplyLink_preserves_donationChainWellFormed _ c t hR2.invExt hC2
      hNH (fun rid a ra hr ha => ?_) (fun rid rq hr hq => ?_)
    · rw [hRO] at hr; cases hr
      exact cutThreadReplyFrameOut_unreferenced R t _ g0.invExt hC0 hRO a ra
        (by rw [hS1]; exact hRestR _ ra ha)
    · have hq1 := hRestR _ rq ((SystemState.getReply?_eq_some_iff _ _ _).mp hq)
      have hRid' := hr
      rw [hRO] at hRid'; cases hRid'
      exact cutThreadReplyFrameOut_cut_prev_none R t _ g0.invExt hC0 hRO rq
        (by rw [hS1]; exact (SystemState.getReply?_eq_some_iff _ _ _).mpr hq1)
        (fun sc => hNH _ rq sc hr hq)
  have hC4 : donationChainWellFormed (Lifecycle.Suspend.cancelIpcBlocking s c t) := by
    rw [hEq]; exact hC3
  have hCM : donationChainWellFormed (cancelIpcBlockingReclaimed c t s) :=
    donationChainWellFormed_of_frame (finaliseWrite.donationChainFrame (.of_agreeOffRunLinks hAgM))
      (donationChainWellFormed_of_frame (finaliseWrite.donationChainFrame
        (.of_agreeOffReleaseLinks (cancelIpcBlockingMigrated_agree c t s))) hC4)
  exact ⟨⟨hI.1, hI.2.1, q.1, hCM, hI.2.2,
    h.refined_of_entry (finaliseReplyStep_runQueueEntryStage s s c t (entryRefl s) h.2.2.1 hT)⟩, q.2⟩

/-- A stashed reply's unlink carries it, and frames every budget: the
receiver's stash, a field neither the queues nor the budgets read, rewritten in
its slot. -/
theorem unstash {s s1 : SystemState} {tid : SeLe4n.ThreadId} {t : TCB} (x : SeLe4n.ObjId)
    (h : finaliseStepInvariant s) (hT : s.getTcb? tid = some t)
    (hC : SeLe4n.ReplyId.linkIs t.pendingReceiveReplyCode ⟨x.word⟩ = true)
    (e : s1 = s.updateTcb tid TCB.stashCleared) :
    finaliseStepInvariant s1 ∧ timeoutBudgetFrame s s1 := by
  subst e
  have hI := finaliseUnstashStep_keepsIpcInvariantFull s _ x tid t ⟨h.1, h.2.1⟩ hT hC rfl
  have q := (ReachFieldFrame.updateTcb s tid (f := TCB.stashCleared) h.2.1
    (fun _ => ⟨rfl, .refl _, rfl, rfl⟩)).parts h.2.2.1
  exact ⟨⟨hI.1, hI.2, q.1, h.chain_of_frame (FinaliseFrame.updateTcb s tid _ h.2.1),
    h.loan_of_frame (FinaliseFrame.updateTcb s tid _ h.2.1),
    h.refined_of_stage (SystemState.RunQueueStage.updateTcb s tid (f := TCB.stashCleared)
      (fun _ _ => rfl))⟩, q.2⟩

/-- **A reply's pop off a context no thread holds, and its settle, carry it**
(WS-ZA ZA6.34): the bundle and the lent-context fact by the loan bundle's step
(`finaliseUnheldStep_keepsFinaliseLoanBundle`, which reads the scheduling links);
the pop rewrites one thread's binding, which neither the notification queues
nor the budgets read; the chains by the head pop's chain
writes (`returnUnheldSchedContext_preserves_donationChainWellFormed`); the
settle writes release fields and queues alone.  The sever, where the caller
holds a context of its own, writes no thread and the head pop's chain writes
alone (`severUnheldSchedContext_preserves_donationChainWellFormed`). -/
theorem unheld {s : SystemState} {x : SeLe4n.ObjId} {r : Reply} {c : SeLe4n.ThreadId} {t : TCB}
    (h : finaliseStepInvariant s) (hL : schedContextLinkInvariant s)
    (hX : s.getObject? x = some (.reply r)) (hT : s.getTcb? c = some t)
    (hA : replyUnheldPopAdmitted s x r c t = true) :
    finaliseStepInvariant (finaliseReplyUnheldPop s r c) ∧
      timeoutBudgetFrame s (finaliseReplyUnheldPop s r c) := by
  have hB := finaliseUnheldStep_keepsFinaliseLoanBundle s x r c t ⟨h.1, h.2.1, h.lent⟩ hL hX hT hA
  have q := finaliseReplyUnheldPop_rings (r := r) (c := c) h.2.1 h.2.2.1
  have hRq := h.refined_of_stage (finaliseReplyUnheldPop_runQueueStage s r c)
  rcases finaliseReplyUnheldPop_cases s r c with e | ⟨sId, _, st', -, -, hPop, e⟩ |
      ⟨_, _, st', -, -, -, hPop, e⟩
  · rw [e]; exact ⟨h, fun _ tcb' hx => ⟨tcb', hx, rfl⟩⟩
  rotate_left
  · rw [e] at hB q hRq ⊢
    exact ⟨⟨hB.1, hB.2.1, q.1,
      severUnheldSchedContext_preserves_donationChainWellFormed h.2.1 h.2.2.2.1 hPop, hB.2.2, hRq⟩,
      q.2⟩
  · rw [e] at hB q hRq ⊢
    have hInv1 := (FinaliseFrameAny.returnUnheldSchedContext h.2.1 hPop).invExt
    have hCh1 := returnUnheldSchedContext_preserves_donationChainWellFormed h.2.1 h.2.2.2.1 hPop
    have F := FinaliseFrame.of_releaseOnlyWrite
      (SchedContextOps.settleReturnedContext_releaseOnlyWrite st' (determineTargetCore st' c) sId)
      (SchedContextOps.settleReturnedContext_agree _ _ _)
      (SchedContextOps.settleReturnedContext_objects_invExt _ _ _ hInv1)
    exact ⟨⟨hB.1, hB.2.1, q.1,
      donationChainWellFormed_of_frame (finaliseWrite.donationChainFrame F.write) hCh1, hB.2.2,
      hRq⟩, q.2⟩

/-- **The thread-side cut keeps what the reachable parts read of every thread**
(WS-ZA ZA6.34): the reply stored over itself, the context's head, a
holder's owner code, and the key hook's flags. -/
theorem _root_.SeLe4n.Kernel.ReachFieldFrame.cutCancelledCallerHead (s : SystemState) (t : TCB)
    (hInv : s.objects.invExt) :
    ReachFieldFrame s (Lifecycle.Suspend.cutCancelledCallerHead s t) :=
  (Lifecycle.Suspend.cutCancelledCallerHead_closed
    (fun s' => s'.objects.invExt ∧ ReachFieldFrame s s')
    (fun s0 s1 _ _ scId h0 _ hR hS =>
      have hI1 := storeObject_preserves_objects_invExt s0 s1 _ _ h0.1 hS
      ⟨SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hI1,
        (h0.2.trans (ReachFieldFrame.storeReplyOver h0.1
          ((SystemState.getReply?_eq_some_iff _ _ _).mp hR) hS)).trans
          (ReachFieldFrame.updateSchedContext s1 scId _ hI1)⟩)
    (fun s0 _ holder _ _ h0 _ _ _ =>
      have hI1 := SystemState.updateTcb_preserves_objects_invExt s0 holder
        (fun t => { t with scBindingOwnerCode := 0 }) h0.1
      ⟨by rw [markKeyChangeFrom_objects]; exact hI1,
        (h0.2.trans (ReachFieldFrame.updateTcb s0 holder
          (f := fun t => { t with scBindingOwnerCode := 0 }) h0.1
          (fun _ => ⟨rfl, .refl _, rfl, rfl⟩))).trans
          (ReachFieldFrame.of_objects_eq (markKeyChangeFrom_objects _ _ _))⟩)
    s t ⟨hInv, ReachFieldFrame.of_objects_eq rfl⟩).2

/-- **The thread-side cut carries it, and frames every budget** (WS-ZA ZA6.34):
the bundle and the lent-context fact by the loan bundle's cut
(`cutCancelledCallerHead_preserves_finaliseLoanBundle`), the notification
queues and the budgets by its reach frame, and the
chains by the head cut's (`cutHeadFrameKeepingContext_preserves_donationChainWellFormed`). -/
theorem cut {s : SystemState} (t : TCB) (h : finaliseStepInvariant s) :
    finaliseStepInvariant (Lifecycle.Suspend.cutCancelledCallerHead s t) ∧
      timeoutBudgetFrame s (Lifecycle.Suspend.cutCancelledCallerHead s t) :=
  have B := cutCancelledCallerHead_preserves_finaliseLoanBundle s t ⟨h.1, h.2.1, h.lent⟩
  have q := (ReachFieldFrame.cutCancelledCallerHead s t h.2.1).parts h.2.2.1
  have hCh : donationChainWellFormed (Lifecycle.Suspend.cutCancelledCallerHead s t) := by
    unfold Lifecycle.Suspend.cutCancelledCallerHead
    split
    · unfold Lifecycle.Suspend.cutThreadHeadFrameKeepingContext
      split
      · exact h.2.2.2.1
      · exact cutHeadFrameKeepingContext_preserves_donationChainWellFormed _ _ h.2.1 h.2.2.2.1
    · exact h.2.2.2.1
  ⟨⟨B.1, B.2.1, q.1, hCh, B.2.2, h.refined_of_stage (cutCancelledCallerHead_runQueueStage s t)⟩,
    q.2⟩

/-- WS-ZA ZA6.6: a yield step carries it, and frames every budget: the yield
codes, a context's consumed count and a yielder's three return registers. -/
theorem yieldStep {s s' : SystemState} (h : finaliseStepInvariant s)
    (hI : ipcInvariantFull s') (R : ReachFieldFrame s s') (F : FinaliseFrame s s')
    (S : SystemState.RunQueueStage s s') :
    finaliseStepInvariant s' ∧ timeoutBudgetFrame s s' :=
  have q := R.parts h.2.2.1
  ⟨⟨hI, F.invExt, q.1, h.chain_of_frame F, h.loan_of_frame F, h.refined_of_stage S⟩, q.2⟩

/-- The notification unbind read from a context's end carries it, and frames
every budget: the context's write is a reach-field frame, and the
notification's keeps its queue ends and is no thread. -/
theorem notificationLink {s : SystemState} (h : finaliseStepInvariant s)
    (c : SeLe4n.SchedContextId) :
    finaliseStepInvariant (unbindSchedContextNotification s c) ∧
      timeoutBudgetFrame s (unbindSchedContextNotification s c) :=
  have F := FinaliseFrame.unbindSchedContextNotification s c h.2.1
  have hP := unbindSchedContextNotification_rings c h.2.1 h.2.2.1
  ⟨⟨unbindSchedContextNotification_preserves_ipcInvariantFull s c h.2.1 h.1, F.invExt, hP.1,
    h.chain_of_frame F, h.loan_of_frame F,
    h.refined_of_stage (unbindSchedContextNotification_runQueueStage s c)⟩, hP.2⟩

end finaliseStepInvariant

/-- **The finalisation's timeout-budget checks refuse no reachable thread**: no
reachable thread holds a timeout budget (`allTimeoutBudgetsNone`, a conjunct of
`ipcReachable`, since no transition writes one), so the clause of
`threadFinaliseAdmitted` and of `endpointBlockedCancellable` that reads it holds
of every thread a reachable state stores. -/
theorem timeoutBudget_isNone_of_ipcReachable {st : SystemState} (h : ipcReachable st)
    {tid : SeLe4n.ThreadId} {t : TCB} (hT : st.getTcb? tid = some t) :
    t.timeoutBudget.isNone = true := by
  rw [h.2.2.1 tid t ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)]; rfl

/-- WS-WQ WQ3.3: the wait rings and the run-queue stage from `st`, carried
together through a finalisation's walk. -/
abbrev FinaliseRingsStage (st s : SystemState) : Prop :=
  waitRingsConsistent s ∧ SystemState.RunQueueEntryStage st s

/-- WS-WQ WQ3.3: **every step of a finalisation's walk keeps the rings and the
run-queue stage** (`FinaliseRingsStage`), one case per step kind of
`finaliseFinalObject_closed`, so a walk that carries another property can carry
these beside it. -/
theorem finaliseRingsStage_cases (st : SystemState) (hInv : st.objects.invExt)
    (hR : st.runQueueRefined) :
    (∀ (endpointId : SeLe4n.ObjId) (s : SystemState) (ep : Endpoint) (t : SeLe4n.ThreadId)
      (tcb : TCB), FinaliseRingsStage st s →
      s.getEndpoint? endpointId = some ep → ep.waitHead = some t →
      s.getTcb? t = some tcb → endpointWaiterCancellable s endpointId t tcb = true →
      FinaliseRingsStage st (storeEndpointWaiterCancelled s endpointId t tcb.pendingFault.isSome)) ∧
    (∀ (notificationId : SeLe4n.ObjId) (s : SystemState) (n : Notification) (t : SeLe4n.ThreadId)
      (tcb : TCB), FinaliseRingsStage st s →
      s.getNotification? notificationId = some n → n.waitHead = some t →
      s.getTcb? t = some tcb → notificationWaiterCancellable s notificationId t tcb = true →
      FinaliseRingsStage st (wakeCancelledWaiter (Lifecycle.Suspend.cancelIpcBlocking s t tcb) t)) ∧
    FinaliseUnbindStep (FinaliseRingsStage st) ∧ FinaliseScDescheduleStep (FinaliseRingsStage st) ∧
    FinaliseScReleaseStep (FinaliseRingsStage st) ∧
    FinaliseNotificationCancelStep (FinaliseRingsStage st) ∧
    FinaliseEndpointCancelStep (FinaliseRingsStage st) ∧ FinaliseSuspendStep (FinaliseRingsStage st) ∧
    FinaliseReleaseStep (FinaliseRingsStage st) ∧ FinaliseUnstackStep (FinaliseRingsStage st) ∧
    FinaliseReplyStep (FinaliseRingsStage st) ∧ FinaliseUnstashStep (FinaliseRingsStage st) ∧
    FinaliseYieldStep (FinaliseRingsStage st) ∧ FinaliseUnheldStep (FinaliseRingsStage st) ∧
    FinaliseCutStep (FinaliseRingsStage st) ∧ FinaliseNotificationLinkStep (FinaliseRingsStage st) := by
  have inv : ∀ s, SystemState.RunQueueEntryStage st s → s.objects.invExt :=
    fun _ h => (h.1.links hInv hR).1
  have rq : ∀ s, SystemState.RunQueueEntryStage st s → s.runQueueRefined :=
    fun _ h => (h.1.links hInv hR).2
  exact ⟨(fun e s ep t tcb h hE hH hT hC =>
      ⟨(storeEndpointWaiterCancelled_preserves_reachableParts s e ep t tcb (inv s h.2) hE hH hT
          hC h.1 (rq s h.2) _).1,
        h.2.trans (storeEndpointWaiterCancelled_runQueueEntryStage s e ep t tcb hE hH hT hC h.1 _)⟩),
    (fun n s ntfn t tcb h hN _ hT hC =>
      ⟨(notificationWaiterCancel_preserves_reachableParts s n ntfn t tcb (inv s h.2) hN hT hC
          h.1 (rq s h.2)).1,
        h.2.trans (notificationWaiterCancel_runQueueStage s n t tcb hT hC h.1).entry⟩),
    (fun n s ntfn t h hN hBt hCode hIn =>
      ⟨(storeUnbindNotification_preserves_reachableParts s n ntfn t (inv s h.2) hN h.1).1,
        finaliseUnbindStep_runQueueEntryStage st n s ntfn t h.2 hN hBt hCode hIn⟩),
    (fun s t _ h _ _ _ =>
      ⟨((ReachFieldFrame.descheduleAtPlacement s t (rq s h.2)).parts h.1).1,
        h.2.trans (descheduleAt_runQueueStage s t _).entry⟩),
    (fun s s' t tcb sc x h hT hS hSc hB hOk =>
      ⟨((cancelBoundDonationOnCore_reachFieldFrame (inv s h.2) hOk).parts h.1).1,
        finaliseScReleaseStep_runQueueEntryStage st s s' t tcb sc x h.2 hT hS hSc hB hOk⟩),
    (fun s n t tcb ntfn h hT hI hN _ =>
      ⟨(notificationCancel_preserves_reachableParts s n ntfn t tcb (inv s h.2) hN hT hI h.1).1,
        finaliseNotificationCancelStep_runQueueEntryStage st s n t tcb h.2 h.1 hT hI⟩),
    (fun s e q t ep tcb h hT hE hC =>
      ⟨(storeEndpointBlockedCancelled_preserves_reachableParts s e q t ep tcb (inv s h.2) hT hE hC
          h.1).1,
        finaliseEndpointCancelStep_runQueueEntryStage st s e q t ep tcb h.2 h.1 hT hE hC⟩),
    (fun s t tcb h hT hS hI hId =>
      ⟨(((ReachFieldFrame.descheduleAtPlacement s t (rq s h.2)).trans
          (ReachFieldFrame.updateTcb (descheduleAtPlacement s t) t (f := finalisedSuspendMark)
            (FinaliseFrame.descheduleAt s t (placedCoreOf? s t) (inv s h.2)).invExt
            (fun _ => ⟨rfl, .refl _, rfl, rfl⟩))).parts h.1).1,
        finaliseSuspendStep_runQueueEntryStage st s t tcb h.2 hT hS hI hId⟩),
    (fun s t h =>
      ⟨((ReachFieldFrame.of_objects_eq (st := s) (st' := finaliseThreadReleaseCores s t)
          (finaliseThreadReleaseCores_objects s t)).parts h.1).1,
        finaliseReleaseStep_runQueueEntryStage st s t h.2⟩),
    (fun s s1 x _ _ _ h _ _ hR' _ hS _ _ _ _ =>
      ⟨(((ReachFieldFrame.storeReplyOver (inv s h.2)
          ((SystemState.getReply?_eq_some_iff _ _ _).mp hR') hS).trans
          (ReachFieldFrame.updateSchedContext s1 ⟨x.word⟩ _
            (storeObject_preserves_objects_invExt s s1 _ _ (inv s h.2) hS))).parts h.1).1,
        h.2.trans ((storeObject_replyOver_runQueueStage hR' hS).trans
          (updateSchedContext_runQueueStage s1 ⟨x.word⟩ _)).entry⟩),
    (fun s _ _ c t h _ _ hT hF =>
      ⟨((NtfnFrame.cancelIpcBlockingReclaimed_of_finalisable (inv s h.2) h.1 (rq s h.2) hT
          hF).parts h.1).1,
        finaliseReplyStep_runQueueEntryStage st s c t h.2 h.1 hT⟩),
    (fun s _ _ tid _ h _ _ e => e ▸
      ⟨((ReachFieldFrame.updateTcb s tid (f := TCB.stashCleared) (inv s h.2)
          (fun _ => ⟨rfl, .refl _, rfl, rfl⟩)).parts h.1).1,
        h.2.trans (SystemState.RunQueueStage.updateTcb s tid (f := TCB.stashCleared)
          (fun _ _ => rfl)).entry⟩),
    ⟨fun s t h =>
      ⟨((ReachFieldFrame.cancelYieldTo s t (inv s h.2)).parts h.1).1,
        h.2.trans (SystemState.cancelYieldTo_runQueueStage s t).entry⟩,
     fun s c h =>
      ⟨((ReachFieldFrame.completeYieldFrom s c (inv s h.2)).parts h.1).1,
        h.2.trans (SystemState.completeYieldFrom_runQueueStage s c).entry⟩⟩,
    (fun s _ r c _ h _ _ _ _ =>
      ⟨(finaliseReplyUnheldPop_rings (r := r) (c := c) (inv s h.2) h.1).1,
        h.2.trans (finaliseReplyUnheldPop_runQueueStage s r c).entry⟩),
    (fun s _ _ _ t h _ _ _ _ =>
      ⟨((ReachFieldFrame.cutCancelledCallerHead s t (inv s h.2)).parts h.1).1,
        h.2.trans (cutCancelledCallerHead_runQueueStage s t).entry⟩),
    (fun s c h =>
      ⟨(unbindSchedContextNotification_rings c (inv s h.2) h.1).1,
        h.2.trans (unbindSchedContextNotification_runQueueStage s c).entry⟩)⟩

/-- **The finalisation is a kernel entry's worth of run-queue steps, and keeps the
wait rings**, every step of it (`finaliseFinalObject_closed`): each cancel's and
each unbind's stage, a context's dequeue of its holder (`descheduleAt_runQueueStage`),
a finalised thread's suspend (`finaliseSuspend_runQueueEntryStage`), the release
of the cores' holds on it, which writes no object and no queue, a context's
reply-stack unlink (a reply and a context rewritten), a reply's caller cancel (a
head reply's with its loan returned and its holder descheduled:
`cancelIpcBlockingReclaimed_runQueueStage`), a stashed reply's unlink (a stash
field rewritten, off the run links), the yield steps (the yield-link codes, a
context's consumed count and a yielder's return registers), a reply's pop off an
unheld context with its settle (`finaliseReplyUnheldPop_runQueueStage`), and the
notification unbind, two link words off every run-queue view
(`unbindSchedContextNotification_runQueueStage`).  WS-WQ WQ3.3: a cancel's
removal from a wait ring rewrites its ring neighbours' shared link pair, which
is safe because a ring waiter is on no run queue — what `waitRingsConsistent`
says — so the walk carries the rings beside the stage, each step keeping them by
its write frame. -/
theorem finaliseFinalObject_rings_runQueueEntryStage (target : UInt64) (st : SystemState)
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hRings : waitRingsConsistent st) :
    waitRingsConsistent (finaliseFinalObject target st) ∧
      SystemState.RunQueueEntryStage st (finaliseFinalObject target st) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩ :=
    finaliseRingsStage_cases st hInv hR
  exact finaliseFinalObject_closed (FinaliseRingsStage st) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
    c13 c14 c15 c16 target st ⟨hRings, SystemState.RunQueueLinkStage.refl st, fun _ _ _ d => d⟩

/-- **The finalisation is a kernel entry's worth of run-queue steps** from a state
whose wait rings are consistent (`finaliseFinalObject_rings_runQueueEntryStage`). -/
theorem finaliseFinalObject_runQueueEntryStage (target : UInt64) (st : SystemState)
    (hRings : waitRingsConsistent st) :
    SystemState.RunQueueEntryStage st (finaliseFinalObject target st) :=
  SystemState.RunQueueEntryStage.of_refined fun hInv hR =>
    (finaliseFinalObject_rings_runQueueEntryStage target st hInv hR hRings).2

/-- **The finalisation keeps the reachable state**: the bundle, the notification
queues, the budgets and the donation chains carried one
walk step at a time (`finaliseFinalObject_closed_linked`, `finaliseStepInvariant`;
the pop off an unheld context reads the scheduling links); the run queues'
agreement by its run-queue stage. -/
theorem finaliseFinalObject_preserves_ipcReachable (target : UInt64) {st : SystemState}
    (h : ipcReachable st) (hW : lentContextHeadsLenderFrame st)
    (hL : schedContextLinkInvariant st) :
    ipcReachable (finaliseFinalObject target st) := by
  obtain ⟨⟨⟨hFull', hInv', hNC', hCh', -⟩, hB'⟩, -, -⟩ := finaliseFinalObject_closed_linked
    (fun s => finaliseStepInvariant s ∧ timeoutBudgetFrame st s)
    (fun _ _ _ _ _ h hE hH hT hC =>
      have r := h.1.endpointCancel hE hH hT hC
      ⟨r.1, h.2.trans r.2⟩)
    (fun _ _ _ _ _ h hN _ hT hC =>
      have r := h.1.notificationCancel hN hT hC
      ⟨r.1, h.2.trans r.2⟩)
    (fun _ _ _ _ h hN hBt hCode hIn =>
      have r := h.1.unbind hN hBt hCode hIn
      ⟨r.1, h.2.trans r.2⟩)
    (fun _ _ _ h hT hS hId =>
      have r := h.1.deschedule hT hS hId
      ⟨r.1, h.2.trans r.2⟩)
    (fun _ _ _ _ _ _ h hT hS hSc hB hOk =>
      have r := h.1.release hT hS hSc hB hOk
      ⟨r.1, h.2.trans r.2⟩)
    (fun _ _ _ _ _ h hT hI hN hC =>
      have r := h.1.cancel hT hI hN hC
      ⟨r.1, h.2.trans r.2⟩)
    (fun _ _ _ _ _ _ h hT hE hC =>
      have r := h.1.endpointBlockedCancel hT hE hC
      ⟨r.1, h.2.trans r.2⟩)
    (fun _ _ _ h hT hS hI hId =>
      have r := h.1.suspend hT hS hI hId
      ⟨r.1, h.2.trans r.2⟩)
    (fun _ t h =>
      have r := h.1.releaseCores t
      ⟨r.1, h.2.trans r.2⟩)
    (fun _ _ _ _ _ _ h hSc hRep hR hN hS _ h₀ hA hS₀ =>
      have r := h.1.unstack hSc hRep hR hN hS h₀.1 hA hS₀
      ⟨r.1, h.2.trans r.2⟩)
    (fun _ _ _ _ _ h hX hC hT hF =>
      have r := h.1.reply hX hC hT hF
      ⟨r.1, h.2.trans r.2⟩)
    (fun _ _ x _ _ h hT hC hS =>
      have r := h.1.unstash x hT hC hS
      ⟨r.1, h.2.trans r.2⟩)
    ⟨fun s t h =>
      have r := h.1.yieldStep (cancelYieldTo_preserves_ipcInvariantFull s t h.1.2.1 h.1.1)
        (ReachFieldFrame.cancelYieldTo s t h.1.2.1) (FinaliseFrame.cancelYieldTo s t h.1.2.1)
        (SystemState.cancelYieldTo_runQueueStage s t)
      ⟨r.1, h.2.trans r.2⟩,
     fun s c h =>
      have r := h.1.yieldStep (completeYieldFrom_preserves_ipcInvariantFull s c h.1.2.1 h.1.1)
        (ReachFieldFrame.completeYieldFrom s c h.1.2.1) (FinaliseFrame.completeYieldFrom s c h.1.2.1)
        (SystemState.completeYieldFrom_runQueueStage s c)
      ⟨r.1, h.2.trans r.2⟩⟩
    (fun _ _ _ _ _ h _ hLk hX _ hT hA =>
      have r := h.1.unheld hLk hX hT hA
      ⟨r.1, h.2.trans r.2⟩)
    (fun _ _ _ _ t h _ _ _ _ =>
      have r := h.1.cut t
      ⟨r.1, h.2.trans r.2⟩)
    (fun _ c h =>
      have r := h.1.notificationLink c
      ⟨r.1, h.2.trans r.2⟩)
    target st ⟨.of_ipcReachable h hW, .refl st⟩ h.2.1 hL
  exact ⟨hFull', hInv', allTimeoutBudgetsNone_of_frame hB' h.2.2.1, hNC', hCh',
    ((finaliseFinalObject_runQueueEntryStage target st h.2.2.2.1).1 h.2.1 h.2.2.2.2.2).2⟩

/-- WS-ZA ZA6.32: **a line's state change keeps the reachable state**: it writes
the tree's issued lines and the mask, no object and no scheduler state. -/
theorem setIrqLineSignal_preserves_ipcReachable (st : SystemState) (line : Nat)
    (signal : Bool) (h : ipcReachable st) :
    ipcReachable (Architecture.setIrqLineSignal st line signal) := by
  have hO : (Architecture.setIrqLineSignal st line signal).objects = st.objects :=
    Architecture.setIrqLineSignal_objects st _ _
  exact ⟨ipcInvariantFull_of_getElem_eq (fun o => by rw [hO]) h.ipcInvariantFull,
    by rw [hO]; exact h.objects_invExt, h.allTimeoutBudgetsNone,
    waitRingsConsistent_of_objects_eq hO h.waitRingsConsistent,
    donationChainWellFormed_of_frame ⟨fun o => by rw [hO], fun o => by rw [hO],
      fun o r' hr hc => ⟨r', by rw [← hO]; exact hr, hc⟩⟩ h.donationChainWellFormed,
    h.runQueueRefined⟩

/-- **The retire after the finalisation keeps the reachable state**: the
finalisation's (`finaliseFinalObject_preserves_ipcReachable`), then the retire's
(`retireFinalObject_preserves_ipcReachable`). -/
theorem retireFinalisedObject_preserves_ipcReachable (ec : Concurrency.CoreId)
    (target finalWord : UInt64) {st : SystemState} (h : ipcReachable st)
    (hB : finalisingDeleteBundle st) :
    ipcReachable (retireFinalisedObject ec target finalWord st) := by
  rcases retireFinalisedObject_cases ec target finalWord st with ⟨-, hE⟩ | ⟨-, hE⟩
  · exact hE ▸ setIrqLineSignal_preserves_ipcReachable st _ false h
  rw [hE]
  exact retireFinalObject_preserves_ipcReachable ec target finalWord
    (finaliseFinalObject_preserves_ipcReachable target h hB.1.2.2 hB.2)

/-- **The compiled splice keeps the donation chain.**  The in-place form a final
delete runs is `cutReplyFrameOutOrSelf` (`cutReplyFrameOutOrSelfInPlace_eq`),
so it keeps `donationChainWellFormed` for the same reason. -/
theorem cutReplyFrameOutOrSelfInPlace_preserves_donationChainWellFormed (st : SystemState)
    (rid : SeLe4n.ReplyId) (hInv : st.objects.invExt) (hChain : donationChainWellFormed st) :
    donationChainWellFormed (cutReplyFrameOutOrSelfInPlace st rid) := by
  rw [cutReplyFrameOutOrSelfInPlace_eq]
  exact cutReplyFrameOutOrSelf_preserves_donationChainWellFormed st rid hInv hChain

/-- **The compiled consume keeps the donation chain** under the premises the
link form needs: the reply heads no stack, no frame's `prev` names it, and its own `prev` is clear.  It is
`consumeCallerReplyLink` (`consumeCallerReplyInPlace_eq`). -/
theorem consumeCallerReplyInPlace_preserves_donationChainWellFormed (st : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (hInv : st.objects.invExt)
    (hChain : donationChainWellFormed st)
    (hNotHead : ∀ (r : Reply) (sc : SeLe4n.SchedContextId),
      st.getReply? rid = some r → r.next ≠ some (.head sc))
    (hUnreferenced : ∀ (a : SeLe4n.ReplyId) (ra : Reply),
      st.objects[a.toObjId]? = some (.reply ra) → ra.prev ≠ some rid)
    (hPrevNone : ∀ r : Reply, st.getReply? rid = some r → r.prev = none) :
    donationChainWellFormed (consumeCallerReplyInPlace st caller rid) := by
  rw [consumeCallerReplyInPlace_eq]
  exact consumeCallerReplyLink_preserves_donationChainWellFormed st caller rid hInv hChain
    hNotHead hUnreferenced hPrevNone

end SeLe4n.Kernel
