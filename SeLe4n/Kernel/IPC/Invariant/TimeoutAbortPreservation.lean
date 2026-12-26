import SeLe4n.Kernel.IPC.Invariant.QueueSplicePreservation
import SeLe4n.Kernel.IPC.Operations.Timeout

/-!
# WS-OD OD1.3 — the timeout abort's bundle carriage

`abortPendingIpcOnEndpoint` (`IPC/Operations/Timeout.lean`) is the object-only
prefix of `timeoutThread`: an endpoint-queue splice followed by one TCB rewrite.
This module is its `ipcInvariantFull` carriage, and it is a *composition* rather
than a fresh conjunct-by-conjunct proof:

* the removal's half is `endpointQueueRemove_preserves_ipcInvariantFull`
  (`QueueSplicePreservation`), one instance of the endpoint ring write's
  carriage;
* the rewrite's half is `storeTcbReceiveComplete_preserves_ipcInvariantFull`
  with the timeout increment staged on top.

The module lives apart from both because it is the first place in the tree that
needs the IPC invariant surface *and* the timeout operation: `Timeout.lean` sits
below the invariant modules and must stay there.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- WS-OD OD1.3: what a successful abort **is** — the splice, the thread it
leaves behind, and the one TCB store that rewrites it.

A consumer never unfolds `abortPendingIpcOnEndpoint` again: the two halves'
carriage is stated against these three equations. -/
theorem abortPendingIpcOnEndpoint_shape
    {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool} {tid : SeLe4n.ThreadId}
    {st st' : SystemState}
    (hStep : abortPendingIpcOnEndpoint endpointId isReceiveQ tid st = .ok st') :
    ∃ (st1 : SystemState) (tcb1 : TCB),
      endpointQueueRemove endpointId isReceiveQ tid st = .ok st1 ∧
      lookupTcb st1 tid = some tcb1 ∧
      storeObject tid.toObjId
        (.tcb (TCB.withReturnFrame
          ((TCB.setIpcState (TCB.setPendingFault { tcb1 with
             pendingMessage := none
             timeoutBudget := none
             timedOut := true
             pendingReceiveReplyCode := 0 } none) .ready)) Architecture.timeoutFrame)) st1
        = .ok ((), st') := by
  unfold abortPendingIpcOnEndpoint at hStep
  cases hRem : endpointQueueRemove endpointId isReceiveQ tid st with
  | error e => rw [hRem] at hStep; cases hStep
  | ok st1 =>
    rw [hRem] at hStep
    simp only [] at hStep
    cases hT : lookupTcb st1 tid with
    | none => rw [hT] at hStep; cases hStep
    | some tcb1 =>
      rw [hT] at hStep
      simp only [] at hStep
      refine ⟨st1, tcb1, rfl, hT, ?_⟩
      unfold storeObject at hStep ⊢
      simp only [Except.ok.injEq] at hStep ⊢
      exact hStep.symm ▸ rfl

/-- WS-OD OD1.5: **the abort succeeds whenever its endpoint is one.**

Its two steps each fail only where the hypotheses rule it out:
`endpointQueueRemove` refuses a key that does not hold an endpoint, a thread that
is not a TCB, an empty side or a thread on no ring, and the timeout rewrite
refuses a thread the removal lost, which it does not, since the removal writes
ring links.

A caller supplies the endpoint and the ring facts from `waitRingsConsistent`: a
thread blocked sending, calling or receiving waits on its endpoint's ring, so a
well-formed state never sees the abort refuse. -/
theorem abortPendingIpcOnEndpoint_ok
    {st : SystemState} {epId : SeLe4n.ObjId} {isReceiveQ : Bool} {tid : SeLe4n.ThreadId}
    {ep : Endpoint} {tcb : TCB}
    (hInv : st.objects.invExt)
    (hEp : st.objects[epId]? = some (.endpoint ep))
    (hLk : lookupTcb st tid = some tcb)
    (hSide : ep.headCodeOf isReceiveQ ≠ 0) (hOn : tcb.waitNextCode ≠ 0) :
    ∃ st', abortPendingIpcOnEndpoint epId isReceiveQ tid st = .ok st' := by
  have hRem : ∃ st1, endpointQueueRemove epId isReceiveQ tid st = .ok st1 := by
    unfold endpointQueueRemove SystemState.getObject?
    rw [hEp, hLk]
    simp only [hSide, hOn, or_self, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨st1, hRem1⟩ := hRem
  have hInv1 := endpointQueueRemove_preserves_objects_invExt epId isReceiveQ tid st st1 hInv hRem1
  obtain ⟨t1, hT1, _⟩ :=
    endpointQueueRemove_getTcb_upToField (fun t => t.ipcState) (fun _ _ _ _ _ => rfl)
      epId isReceiveQ tid st st1 hInv hRem1 tid.toObjId tcb
      (by exact lookupTcb_some_objects st tid tcb hLk)
  have hLk1 : lookupTcb st1 tid = some t1 :=
    lookupTcb_of_objects_of_not_reserved st1 tid t1 hT1 (lookupTcb_some_not_reserved st tid tcb hLk)
  unfold abortPendingIpcOnEndpoint
  rw [hRem1]
  simp only []
  rw [hLk1]
  exact ⟨_, rfl⟩

open SeLe4n.Model.SystemState in
/-- **WS-RR RR8.7: the endpoint-queue removal frames `timeoutBudget`.**

`timeoutBudget` is a *link-free* field — the removal's only TCB writes are the
neighbour link patches — so this is one instance of
`endpointQueueRemove_getTcb_backward_upToField` and needs nothing but
`objects.invExt`.

Named because the bundle proof below reads it. -/
theorem endpointQueueRemove_timeoutBudgetFrame
    {epId : SeLe4n.ObjId} {isReceiveQ : Bool} {tid : SeLe4n.ThreadId} {st st' : SystemState}
    (hObjInv : st.objects.invExt)
    (h : endpointQueueRemove epId isReceiveQ tid st = .ok st') :
    timeoutBudgetFrame st st' :=
  fun t tcb' hT =>
    endpointQueueRemove_getTcb_backward_upToField (fun x => x.timeoutBudget)
      (fun _ _ _ _ _ => rfl) epId isReceiveQ tid st st' hObjInv h t.toObjId tcb' hT

/-- **WS-OD OD1.3 — the abort's object-only prefix carries the whole bundle.**

`abortPendingIpcOnEndpoint` is the removal followed by one TCB rewrite, and this
composes the two halves rather than re-proving each conjunct:

* the removal keeps the bundle (`endpointQueueRemove_preserves_ipcInvariantFull`);
* the rewrite is the receive-completing store
  (`storeTcbReceiveComplete_preserves_ipcInvariantFull`) with the timeout increment
  staged on top (`abortStagedTcb_eq`,
  `timeoutStaging_preserves_ipcInvariantFull`).

The single store the operation performs and the two-step composition the proof
reasons about write the same object to the same key, so they agree pointwise and
the bundle transfers between them.  That is why the operation is *not* rewritten
to perform two stores: the split is a way of reading one record update, not a
second one. -/
theorem abortPendingIpcOnEndpoint_preserves_ipcInvariantFull
    {st st' : SystemState} {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {tid : SeLe4n.ThreadId}
    (hObjInv : st.objects.invExt)
    (hInv : ipcInvariantFull st)
    (hAllNone : allTimeoutBudgetsNone st)
    (hNotReply : ∀ (tcb : TCB), st.getTcb? tid = some tcb →
      ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : abortPendingIpcOnEndpoint endpointId isReceiveQ tid st = .ok st') :
    ipcInvariantFull st' := by
  obtain ⟨st1, tcb1, hRem, hT1, hStore⟩ := abortPendingIpcOnEndpoint_shape hStep
  have hI1 : st1.objects.invExt :=
    endpointQueueRemove_preserves_objects_invExt endpointId isReceiveQ tid st st1 hObjInv hRem
  have hFull1 : ipcInvariantFull st1 :=
    endpointQueueRemove_preserves_ipcInvariantFull hObjInv hInv hRem
  have hAllNone1 : allTimeoutBudgetsNone st1 :=
    allTimeoutBudgetsNone_of_frame (endpointQueueRemove_timeoutBudgetFrame hObjInv hRem) hAllNone
  have hNotReply1 : ∀ (tcbX : TCB), st1.getTcb? tid = some tcbX →
      ∀ ep, tcbX.ipcState ≠ .blockedOnReply ep := by
    intro tcbX hX ep hc
    obtain ⟨tcb0, h0, hEq⟩ := (endpointQueueRemove_ringWrite hRem).ipcStateFrame hObjInv
      tid tcbX ((SystemState.getTcb?_eq_some_iff st1 tid tcbX).mp hX)
    exact hNotReply tcb0 ((SystemState.getTcb?_eq_some_iff st tid tcb0).mpr h0) ep
      (hEq.trans hc)
  -- Step 1 of the two-step reading: the receive-completing store.
  obtain ⟨sRc, hStoreRc⟩ : ∃ s, storeObject tid.toObjId
      (.tcb ((TCB.setIpcState { tcb1 with
               pendingMessage := none
               pendingReceiveReplyCode := 0 } .ready))) st1 = .ok ((), s) := ⟨_, rfl⟩
  have hRc : storeTcbReceiveComplete st1 tid none = .ok sRc := by
    unfold storeTcbReceiveComplete modifyTcb
    rw [hT1]
    simp only []
    rw [hStoreRc]
  have hFullRc : ipcInvariantFull sRc :=
    storeTcbReceiveComplete_preserves_ipcInvariantFull st1 sRc tid none hI1
      (fun _ hm => by cases hm) (fun tcbX hX => hAllNone1 tid tcbX hX)
      (fun tcbX hX => hNotReply1 tcbX ((SystemState.getTcb?_eq_some_iff st1 tid tcbX).mpr hX))
      hFull1 hRc
  have hIRc : sRc.objects.invExt :=
    storeObject_preserves_objects_invExt st1 sRc tid.toObjId _ hI1 hStoreRc
  have hRcTcb : sRc.getTcb? tid = some ((TCB.setIpcState { tcb1 with
      pendingMessage := none
      pendingReceiveReplyCode := 0 } .ready)) :=
    (SystemState.getTcb?_eq_some_iff sRc tid _).mpr
      (storeObject_objects_eq st1 sRc tid.toObjId _ hI1 hStoreRc)
  have hAllNoneRc : allTimeoutBudgetsNone sRc := by
    intro t tcbT hT
    by_cases hk : t.toObjId = tid.toObjId
    · rw [hk, storeObject_objects_eq st1 sRc tid.toObjId _ hI1 hStoreRc] at hT
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hT)
      exact hAllNone1 tid tcb1 (lookupTcb_some_objects st1 tid tcb1 hT1)
    · rw [storeObject_objects_ne st1 sRc tid.toObjId t.toObjId _ hk hI1 hStoreRc] at hT
      exact hAllNone1 t tcbT hT
  -- Step 2: the timeout increment, staged on top.
  obtain ⟨sStage, hStage⟩ : ∃ s, storeObject tid.toObjId
      (.tcb (timeoutStagedTcb ((TCB.setIpcState { tcb1 with
              pendingMessage := none
              pendingReceiveReplyCode := 0 } .ready)))) sRc = .ok ((), s) := ⟨_, rfl⟩
  have hFullStage : ipcInvariantFull sStage :=
    timeoutStaging_preserves_ipcInvariantFull hIRc hRcTcb rfl hAllNoneRc hStage hFullRc
  -- The two-step reading and the operation's single store agree pointwise.
  have hAgree2 : objectStoreAgrees sStage st' := by
    intro k
    by_cases hk : k = tid.toObjId
    · subst hk
      rw [storeObject_objects_eq st1 st' tid.toObjId _ hI1 hStore,
        storeObject_objects_eq sRc sStage tid.toObjId _ hIRc hStage, abortStagedTcb_eq]
    · rw [storeObject_objects_ne st1 st' tid.toObjId k _ hk hI1 hStore,
        storeObject_objects_ne sRc sStage tid.toObjId k _ hk hIRc hStage,
        storeObject_objects_ne st1 sRc tid.toObjId k _ hk hI1 hStoreRc]
  exact ipcInvariantFull_of_storeAgrees hAgree2 hFullStage

open SeLe4n.Model.SystemState in
/-- **WS-RR RR8.7: the abort keeps every timeout budget `none`.**

`allTimeoutBudgetsNone` is the discipline all three cancellation arms' bundle
keystones take, and the reply arm reaches its restore *through* this abort — so the
fact has to cross it.  It is not a frame: the abort's own store writes
`timeoutBudget := none` at the aborted thread, which is a change unless the
pre-state was already `none`.  So the two halves are read differently — the splice
through `endpointQueueRemove_timeoutBudgetFrame`, the store through
`storeObject_modifiedTcb_timeoutBudgetFrame` at an equality the *removal's* own
conclusion supplies — and the composite needs only `objects.invExt` beside the
discipline itself. -/
theorem abortPendingIpcOnEndpoint_preserves_allTimeoutBudgetsNone
    {st st' : SystemState} {epId : SeLe4n.ObjId} {isReceiveQ : Bool} {tid : SeLe4n.ThreadId}
    (hObjInv : st.objects.invExt) (hAll : allTimeoutBudgetsNone st)
    (hStep : abortPendingIpcOnEndpoint epId isReceiveQ tid st = .ok st') :
    allTimeoutBudgetsNone st' := by
  obtain ⟨st1, tcb1, hRem, hT1, hStore⟩ := abortPendingIpcOnEndpoint_shape hStep
  have hAll1 : allTimeoutBudgetsNone st1 :=
    allTimeoutBudgetsNone_of_frame (endpointQueueRemove_timeoutBudgetFrame hObjInv hRem) hAll
  have hAt1 : st1.objects[tid.toObjId]? = some (.tcb tcb1) :=
    lookupTcb_some_objects st1 tid tcb1 hT1
  have hB1 : tcb1.timeoutBudget = none := hAll1 tid tcb1 hAt1
  have hI1 :=
    endpointQueueRemove_preserves_objects_invExt epId isReceiveQ tid st st1 hObjInv hRem
  exact allTimeoutBudgetsNone_of_frame
    (storeObject_modifiedTcb_timeoutBudgetFrame st1 st' tid.toObjId tcb1 _ hAt1
      (by rw [hB1]; rfl) hI1 hStore) hAll1

/-- WS-OD OD1.4: the abort preserves the identity registry's completeness.

The splice half creates no key and leaves the registry unchanged; the store half
registers the one key it writes. -/
theorem abortPendingIpcOnEndpoint_preserves_objectIndexSetComplete
    (epId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState) (hInv : st.objects.invExt)
    (hComplete : SeLe4n.Model.objectIndexSetComplete st)
    (h : abortPendingIpcOnEndpoint epId isReceiveQ tid st = .ok st') :
    SeLe4n.Model.objectIndexSetComplete st' := by
  obtain ⟨st1, _, hRem, _, hStore⟩ := abortPendingIpcOnEndpoint_shape h
  have hInv1 := endpointQueueRemove_preserves_objects_invExt _ _ _ _ _ hInv hRem
  have hC1 : SeLe4n.Model.objectIndexSetComplete st1 :=
    endpointQueueRemove_preserves_objectIndexSetComplete epId isReceiveQ tid st st1 hInv
      hComplete hRem
  exact SeLe4n.Model.storeObject_preserves_objectIndexSetComplete st1 st' _ _ hInv1
    hC1 hStore

/-- WS-OD OD1.5: the aborted thread ends `.ready`.

The operation's whole point, stated at the one key it rewrites: the thread is
taken off its endpoint queue and its blocking state is cleared, so nothing about
it is `.blockedOnSend` or `.blockedOnCall` any more. -/
theorem abortPendingIpcOnEndpoint_aborted_ipcState
    {st st' : SystemState} {epId : SeLe4n.ObjId} {isReceiveQ : Bool} {tid : SeLe4n.ThreadId}
    (hInv : st.objects.invExt)
    (hStep : abortPendingIpcOnEndpoint epId isReceiveQ tid st = .ok st')
    (t' : TCB) (h : st'.getTcb? tid = some t') :
    t'.ipcState = .ready := by
  obtain ⟨st1, tcb1, hRem, _, hStore⟩ := abortPendingIpcOnEndpoint_shape hStep
  have hI1 : st1.objects.invExt :=
    endpointQueueRemove_preserves_objects_invExt epId isReceiveQ tid st st1 hInv hRem
  rw [SystemState.getTcb?_eq_some_iff,
    storeObject_objects_eq st1 st' tid.toObjId _ hI1 hStore] at h
  have hEqT : _ = t' := KernelObject.tcb.inj (Option.some.inj h)
  rw [← hEqT]
  simp [TCB.withReturnFrame]

/-- WS-OD OD1.4: **the abort carries `donationOwnerValid`**, given that the
aborted thread is not itself the owner of any donation.

The side condition is exactly what the abort can break and nothing else can: the
conjunct requires a donation's owner to be `.blockedOnReply`, and the abort's one
substantive write moves the aborted thread to `.ready`.  Every other thread's
`ipcState` and every thread's `schedContextBinding` are untouched
(`_tcb_forward_of_ne`, `_binding_backward`), and no SchedContext is written in
either direction (`_schedContext_forward`).

It is stated as "the aborted thread is not waiting on a reply" rather than as
"the aborted thread owns no donation" because the first implies the second:
`donationOwnerValid`'s own second clause puts every owner on a reply wait, and the
aborted thread waits on an endpoint queue. -/
theorem abortPendingIpcOnEndpoint_preserves_donationOwnerValid
    (epId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState) (hInv : st.objects.invExt)
    (h : abortPendingIpcOnEndpoint epId isReceiveQ tid st = .ok st')
    (hNotReplyWait : ∀ t, st.getTcb? tid = some t →
      ∀ epId, t.ipcState ≠ .blockedOnReply epId)
    (hOwner : donationOwnerValid st) :
    donationOwnerValid st' := by
  intro donee doneeTcb scId owner hDoneeAt hBind
  obtain ⟨doneeTcb0, hDoneeAt0, hBind0⟩ :=
    abortPendingIpcOnEndpoint_binding_backward epId isReceiveQ tid st st' hInv h
      donee.toObjId doneeTcb hDoneeAt
  obtain ⟨⟨sc, hScAt, hScBound⟩, ownerTcb, hOwnerAt, hOwnerUnbound, hOwnerBlocked⟩ :=
    hOwner donee doneeTcb0 scId owner hDoneeAt0 (hBind0.trans hBind)
  -- The owner is not the aborted thread: owners wait on a reply, and the aborted
  -- thread does not by hypothesis.
  have hOwnerNe : owner.toObjId ≠ tid.toObjId := by
    intro hEq
    obtain ⟨e, hR⟩ := hOwnerBlocked
    exact hNotReplyWait ownerTcb ((SystemState.getTcb?_eq_some_iff st tid ownerTcb).mpr
      (hEq ▸ hOwnerAt)) e hR
  obtain ⟨ownerTcb', hOwnerAt', hIpc', hBind'⟩ :=
    abortPendingIpcOnEndpoint_tcb_forward_of_ne epId isReceiveQ tid st st' hInv h
      owner.toObjId hOwnerNe ownerTcb hOwnerAt
  exact ⟨⟨sc, abortPendingIpcOnEndpoint_schedContext_forward epId isReceiveQ tid st st'
      hInv h scId.toObjId sc hScAt, hScBound⟩,
    ownerTcb', hOwnerAt', by rw [hBind']; exact hOwnerUnbound, by rw [hIpc']; exact hOwnerBlocked⟩

end SeLe4n.Kernel
