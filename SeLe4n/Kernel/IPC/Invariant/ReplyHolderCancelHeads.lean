-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Invariant.ReplyHolderCancelFrame
import SeLe4n.Kernel.IPC.Invariant.BlockedSenderPreservation
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement
import SeLe4n.Kernel.Lifecycle.Invariant.CancellationQueueShape
import SeLe4n.Kernel.Lifecycle.Invariant.CancellationNotificationShape
import SeLe4n.Kernel.Lifecycle.Invariant.CancellationReplyShape

/-!
# A reply holder's cancel keeps every endpoint head blocked

WS-SX SX4: the receive that follows a busy reply's cancel (`cancelReplyHolder`,
seL4-MCS `receiveIPC`'s `cancelIPC(replyTCB)`) wakes the head of the endpoint
queue it reads, so its proofs read `queueHeadBlockedConsistent` on the
cancelled state.  That fact needs no more than five conjuncts of
`ipcInvariantFull` on the state the cancel is handed (`QueueHeadCancelFacts`):
the queue-connectivity facts `cancelIpcBlockingArmPremises` names are what the
cancel owes for the *whole* bundle (`cancelReplyHolder_preserves_ipcInvariantFull`),
not for its heads.

A head is blocked on its endpoint, so a holder that waits on a reply or a
notification heads no endpoint queue: on those arms every endpoint keeps its
heads and every other thread its IPC state (`HeadFrameExcept`).  On an endpoint
arm the dequeue promotes the holder's successor, which `queueNextTargetBlocked`
says waits as the holder did (`sweptAndRestored_queueHeadBlockedConsistent`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- What a reply holder's cancel reads to keep the endpoint heads blocked: the
wait rings, whose first waiters wait on their side
(`waitRingsConsistent.queueHeadBlockedConsistent`) and whose every member waits
on the ring's object (`waitRingsConsistent.link_waits`). -/
structure QueueHeadCancelFacts (st : SystemState) : Prop where
  rings : waitRingsConsistent st

/-- The facts the wait rings carry. -/
theorem QueueHeadCancelFacts.of_waitRingsConsistent {st : SystemState}
    (h : waitRingsConsistent st) : QueueHeadCancelFacts st :=
  ⟨h⟩

/-- Every endpoint's first waiter waits there, on its side. -/
theorem QueueHeadCancelFacts.heads {st : SystemState} (F : QueueHeadCancelFacts st) :
    queueHeadBlockedConsistent st :=
  F.rings.queueHeadBlockedConsistent

/-- **A step that keeps every endpoint head and every thread's IPC state but
`v`'s**: each endpoint it leaves stood where it does with the same two heads,
and each thread but `v` it leaves stood where it does in the same IPC state. -/
def HeadFrameExcept (v : SeLe4n.ThreadId) (st st' : SystemState) : Prop :=
  (∀ (k : SeLe4n.ObjId) (ep' : Endpoint), st'.objects[k]? = some (.endpoint ep') →
    ∃ ep, st.objects[k]? = some (.endpoint ep) ∧ ep.sendHead = ep'.sendHead ∧
      ep.recvHead = ep'.recvHead) ∧
  (∀ (y : SeLe4n.ThreadId) (t' : TCB), y ≠ v → st'.objects[y.toObjId]? = some (.tcb t') →
    ∃ t, st.objects[y.toObjId]? = some (.tcb t) ∧ t.ipcState = t'.ipcState)

namespace HeadFrameExcept

variable {v : SeLe4n.ThreadId} {st st' st'' : SystemState}

theorem refl (v : SeLe4n.ThreadId) (st : SystemState) : HeadFrameExcept v st st :=
  ⟨fun _ ep h => ⟨ep, h, rfl, rfl⟩, fun _ t _ h => ⟨t, h, rfl⟩⟩

theorem trans (h1 : HeadFrameExcept v st st') (h2 : HeadFrameExcept v st' st'') :
    HeadFrameExcept v st st'' :=
  ⟨fun k ep'' h => by
    obtain ⟨ep', h', s2, r2⟩ := h2.1 k ep'' h
    obtain ⟨ep, h0, s1, r1⟩ := h1.1 k ep' h'
    exact ⟨ep, h0, s1.trans s2, r1.trans r2⟩,
   fun y t'' hy h => by
    obtain ⟨t', h', e2⟩ := h2.2 y t'' hy h
    obtain ⟨t, h0, e1⟩ := h1.2 y t' hy h'
    exact ⟨t, h0, e1.trans e2⟩⟩

/-- A frame that keeps every endpoint and every thread's IPC state. -/
theorem of_frames (hE : ∀ (k : SeLe4n.ObjId) (ep : Endpoint), st'.objects[k]? = some (.endpoint ep) →
      st.objects[k]? = some (.endpoint ep))
    (hT : ipcStateFrame st st') : HeadFrameExcept v st st' :=
  ⟨fun k ep h => ⟨ep, hE k ep h, rfl, rfl⟩, fun y t' _ h => hT y t' h⟩

/-- **The payoff**: a step that keeps the heads and every IPC state but a
thread's that heads no endpoint queue keeps every head blocked. -/
theorem heads (hF : HeadFrameExcept v st st') (hQ : queueHeadBlockedConsistent st)
    (hNot : ∀ (k : SeLe4n.ObjId) (ep : Endpoint), st.objects[k]? = some (.endpoint ep) →
      ep.sendHead ≠ some v ∧ ep.recvHead ≠ some v) :
    queueHeadBlockedConsistent st' := by
  intro k ep' hd t' hE hT
  obtain ⟨ep, hE0, hs, hr⟩ := hF.1 k ep' hE
  obtain ⟨hNs, hNr⟩ := hNot k ep hE0
  have hdv : ∀ o : Option SeLe4n.ThreadId, o = some hd → o ≠ some v → hd ≠ v :=
    fun _ h1 h2 e => h2 (e ▸ h1)
  constructor
  · intro hh
    obtain ⟨t, hT0, he⟩ := hF.2 hd t' (hdv _ (hr.trans hh) hNr) hT
    rw [← he]; exact (hQ k ep hd t hE0 hT0).1 (hr.trans hh)
  · intro hh
    obtain ⟨t, hT0, he⟩ := hF.2 hd t' (hdv _ (hs.trans hh) hNs) hT
    rw [← he]; exact (hQ k ep hd t hE0 hT0).2 (hs.trans hh)

end HeadFrameExcept

/-- A thread that waits on no endpoint heads no endpoint queue. -/
theorem notEndpointHead_of_notQueueBlocked {st : SystemState} {v : SeLe4n.ThreadId} {t : TCB}
    (hQ : queueHeadBlockedConsistent st) (hT : st.objects[v.toObjId]? = some (.tcb t))
    (hNE : ∀ e, t.ipcState ≠ .blockedOnSend e ∧ t.ipcState ≠ .blockedOnReceive e ∧
      t.ipcState ≠ .blockedOnCall e) :
    ∀ (k : SeLe4n.ObjId) (ep : Endpoint), st.objects[k]? = some (.endpoint ep) →
      ep.sendHead ≠ some v ∧ ep.recvHead ≠ some v := fun k ep hE =>
  ⟨fun h => by
    rcases (hQ k ep v t hE hT).2 h with h' | h'
    · exact (hNE k).1 h'
    · exact (hNE k).2.2 h',
   fun h => (hNE k).2.1 ((hQ k ep v t hE hT).1 h)⟩

/-- A map frame on the IPC state is an `ipcStateFrame`. -/
theorem ipcStateFrame_of_map {st st' : SystemState}
    (h : ∀ x, (st'.getTcb? x).map TCB.ipcState = (st.getTcb? x).map TCB.ipcState) :
    ipcStateFrame st st' := fun t tcb' ht => by
  have e := h t
  rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr ht] at e
  cases hs : st.getTcb? t with
  | none => rw [hs] at e; cases e
  | some x =>
    rw [hs] at e
    exact ⟨x, (SystemState.getTcb?_eq_some_iff _ _ _).mp hs, (Option.some.inj e).symm⟩

/-- A sched-context update leaves every object that is not a sched context
where it found it. -/
theorem updateSchedContext_objects_back_nonSc {st : SystemState}
    {scId : SeLe4n.SchedContextId} {f : SchedContext → SchedContext}
    (hInv : st.objects.invExt) {k : SeLe4n.ObjId} {o : KernelObject}
    (ho : ∀ sc, o ≠ .schedContext sc) (h : (st.updateSchedContext scId f).objects[k]? = some o) :
    st.objects[k]? = some o := by
  by_cases hk : scId.toObjId = k
  · subst hk
    cases hS : st.getSchedContext? scId with
    | none => rwa [SystemState.updateSchedContext_eq_self_of_none hS] at h
    | some sc =>
      rw [SystemState.updateSchedContext_eq_of_some hS] at h
      have e : (st.objects.insert scId.toObjId (.schedContext (f sc)))[scId.toObjId]? =
          some (.schedContext (f sc)) :=
        ObjectStore.getElem?_insert_self _ _ _ hInv
      simp only at h
      rw [e] at h
      exact absurd (Option.some.inj h).symm (ho _)
  · rwa [SystemState.updateSchedContext_objects_ne _ _ _ _ hk hInv] at h

namespace HeadFrameExcept

/-- A write to `v`'s own TCB. -/
theorem updateTcb_self (st : SystemState) (v : SeLe4n.ThreadId) (f : TCB → TCB)
    (hInv : st.objects.invExt) : HeadFrameExcept v st (st.updateTcb v f) :=
  ⟨fun _ ep h => ⟨ep, updateTcb_objects_back_nonTcb hInv (fun _ h => by cases h) h, rfl, rfl⟩,
   fun y t' hy h => ⟨t', by
      rwa [SystemState.updateTcb_objects_ne st v f _
        (fun e => hy (SeLe4n.ThreadId.toObjId_injective _ _ e).symm) hInv] at h, rfl⟩⟩

/-- The cancelled thread's restore writes its TCB alone. -/
theorem restoreToReadyCancelled (st : SystemState) (v : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) :
    HeadFrameExcept v st (Lifecycle.Suspend.restoreToReadyCancelled st v) := by
  unfold Lifecycle.Suspend.restoreToReadyCancelled Lifecycle.Suspend.restoreToReadyStaging
  exact updateTcb_self st v _ hInv

/-- The cut of the caller's frame off the context it heads writes a reply, a
sched context and a binding. -/
theorem cutCancelledCallerHead (v : SeLe4n.ThreadId) (st : SystemState) (tcb : TCB)
    (hInv : st.objects.invExt) :
    HeadFrameExcept v st (Lifecycle.Suspend.cutCancelledCallerHead st tcb) := by
  refine of_frames ?_ (ipcStateFrame_of_map fun x =>
    cutCancelledCallerHead_getTcb?_map st tcb TCB.ipcState (fun _ => rfl) hInv x)
  exact (Lifecycle.Suspend.cutCancelledCallerHead_closed
    (fun s => s.objects.invExt ∧ ∀ (k : SeLe4n.ObjId) (ep : Endpoint),
      s.objects[k]? = some (.endpoint ep) → st.objects[k]? = some (.endpoint ep))
    (fun s s1 rid r scId ⟨hI, hP⟩ _ _ hS => by
      have hI1 := storeObject_preserves_objects_invExt s _ _ _ hI hS
      refine ⟨SystemState.updateSchedContext_preserves_objects_invExt _ scId _ hI1,
        fun k ep h => hP k ep ?_⟩
      have h1 := updateSchedContext_objects_back_nonSc hI1 (fun _ h => by cases h) h
      by_cases hk : k = rid.toObjId
      · subst hk; rw [storeObject_objects_eq s s1 _ _ hI hS] at h1; cases h1
      · rwa [storeObject_objects_ne s s1 rid.toObjId k _ hk hI hS] at h1)
    (fun s _ holder _ _ ⟨hI, hP⟩ _ _ _ => by
      refine ⟨by
        rw [markKeyChangeFrom_objects]
        exact SystemState.updateTcb_preserves_objects_invExt _ _ _ hI, fun k ep h => ?_⟩
      rw [markKeyChangeFrom_objects] at h
      exact hP k ep (updateTcb_objects_back_nonTcb hI (fun _ h => by cases h) h))
    st tcb ⟨hInv, fun _ _ h => h⟩).2

/-- Taking a frame off its reply stack writes replies alone. -/
theorem cutThreadReplyFrameOut (v : SeLe4n.ThreadId) (st : SystemState) (tcb : TCB)
    (hInv : st.objects.invExt) : HeadFrameExcept v st (cutThreadReplyFrameOut st tcb) :=
  of_frames (fun k ep h => by
      rcases cutThreadReplyFrameOut_cases st tcb with e | ⟨rid, _, e⟩
      · rwa [e] at h
      · rcases cutReplyFrameOut_objects_rewrite hInv e k with e2 | ⟨_, _, _, h2, _⟩
        · rwa [e2] at h
        · rw [h2] at h; cases h)
    (fun _ tcb' h => ⟨tcb', cutThreadReplyFrameOut_tcb_backward st tcb hInv _ _ h, rfl⟩)

/-- Consuming the caller's reply link writes the reply and the link codes. -/
theorem consumeReplyLink (v : SeLe4n.ThreadId) (st : SystemState) (c : SeLe4n.ThreadId)
    (tcb : TCB) (hInv : st.objects.invExt) :
    HeadFrameExcept v st (Lifecycle.Suspend.consumeReplyLink st c tcb) :=
  of_frames (fun k ep h => by
      cases hR : tcb.replyObject with
      | none => rwa [Lifecycle.Suspend.consumeReplyLink_none _ _ _ hR] at h
      | some rid =>
        rw [Lifecycle.Suspend.consumeReplyLink_some _ _ _ _ hR] at h
        exact (SystemState.consumeCallerReply_nonTcbNonReply_agree st _ c rid hInv
          (SystemState.consumeCallerReply_eq_link st c rid) k _ (fun _ h => by cases h)
          (fun _ h => by cases h)).mp h)
    (ipcStateFrame_of_map fun x =>
      consumeReplyLink_map_frame TCB.ipcState (fun _ => rfl) st c tcb hInv x)

/-- The notification arm writes the notification, the holder and its two
notification-queue neighbours' notification links. -/
theorem purgedAndRestored (st : SystemState) (v : SeLe4n.ThreadId) (tcbV : TCB)
    (hInv : st.objects.invExt) (hLookup : lookupTcb st v = some tcbV) :
    HeadFrameExcept v st (SeLe4n.Kernel.purgedAndRestored st v true) :=
  ⟨fun k ep h => ⟨ep, (purgedAndRestored_nonNotification st v true tcbV hInv hLookup k _
      (fun _ h => by cases h) (fun _ h => by cases h)).mp h, rfl, rfl⟩,
   fun y t' hy h => by
    obtain ⟨t0, h0, np, nn, lp, ln, rfl⟩ := purgedAndRestored_tcb_backward st v true hInv _ t'
      (fun e => hy (SeLe4n.ThreadId.toObjId_injective _ _ e)) h
    exact ⟨t0, h0, rfl⟩⟩

end HeadFrameExcept

/-- A step that keeps every endpoint head and every thread's IPC state keeps
every head blocked. -/
theorem HeadFrameExcept.heads_of_ipcStateFrame {v : SeLe4n.ThreadId} {st st' : SystemState}
    (hF : HeadFrameExcept v st st') (hT : ipcStateFrame st st')
    (hQ : queueHeadBlockedConsistent st) : queueHeadBlockedConsistent st' := by
  intro k ep' hd t' hE hTd
  obtain ⟨ep, hE0, hs, hr⟩ := hF.1 k ep' hE
  obtain ⟨t, hT0, he⟩ := hT hd t' hTd
  rw [← he]
  exact ⟨fun hh => (hQ k ep hd t hE0 hT0).1 (hr.trans hh),
    fun hh => (hQ k ep hd t hE0 hT0).2 (hs.trans hh)⟩

/-- A TCB write that keeps the IPC state frames every IPC state. -/
theorem ipcStateFrame_updateTcb {st : SystemState} {tid : SeLe4n.ThreadId} {f : TCB → TCB}
    (hInv : st.objects.invExt) (hf : ∀ x, (f x).ipcState = x.ipcState) :
    ipcStateFrame st (st.updateTcb tid f) := fun w t' h => by
  obtain ⟨t, ht, he⟩ := updateTcb_getTcb?_back hInv hf
    ((SystemState.getTcb?_eq_some_iff _ _ _).mpr h)
  exact ⟨t, (SystemState.getTcb?_eq_some_iff _ _ _).mp ht, he⟩

/-- **WS-WQ: the ring's new first waiter waits on its object.**  Removing a
waiter `v` of `e` leaves the ring's word `0`, the old first waiter (when `v` was
not it) or `v`'s successor, and each of the last two waits on `e`; neither is
`v`. -/
theorem removeHead_waits {st : SystemState} (hR : waitRingsConsistent st) {e : SeLe4n.ObjId}
    {ep : Endpoint} (hE : st.objects[e]? = some (.endpoint ep)) {v : SeLe4n.ThreadId} {tv : TCB}
    (hV : st.objects[v.toObjId]? = some (.tcb tv)) (hW : tv.ipcState.ringWait? = some e) :
    let c := WaitRing.removeHead st.objects ep.waitHeadCode v.word
    c ≠ v.word ∧ (c = 0 ∨ ∃ t, st.objects[WaitRing.keyOf c]? = some (.tcb t) ∧
      t.ipcState.ringWait? = some e) := by
  obtain ⟨q, hq⟩ := hR.epRing hE
  have hV' : st.objects[WaitRing.keyOf v.word]? = some (.tcb tv) := hV
  have hn : WaitRing.tcbWordAt st.objects TCB.waitNextCode v.word = tv.waitNextCode := by
    simp only [WaitRing.tcbWordAt, hV']
  have hNm := (hq.links_mem hV hW).1
  intro c
  simp only [c, WaitRing.removeHead, hn]
  split
  · exact ⟨fun h => hq.1.nonzero (h ▸ hq.mem_of_waits hV hW), .inl rfl⟩
  · rename_i h0
    split
    · split
      · exact ⟨fun h => hq.1.nonzero (h ▸ hq.mem_of_waits hV hW), .inl rfl⟩
      · rename_i hnv
        exact ⟨hnv, .inr ((hq.2 _).mp hNm)⟩
    · rename_i hvh
      exact ⟨fun h => hvh h.symm, .inr ((hq.2 _).mp (hq.word_mem h0))⟩

/-- **WS-WQ: the endpoint dequeue keeps every endpoint head blocked, and the
dequeued thread heads nothing after it.**  It writes ring links and the
endpoint's word (`removeFromBlockingEndpoint_ringWrite`), so every thread keeps
its IPC state, and the ring's new first waiter waits on the endpoint
(`removeHead_waits`), on the ring's side (`waitRingsConsistent.epWaiter`). -/
theorem removeFromBlockingEndpoint_heads (st : SystemState) (v : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) (tv : TCB) (ep : Endpoint) (hInv : st.objects.invExt)
    (hR : waitRingsConsistent st) (hO : st.objects[e]? = some (.endpoint ep))
    (hV : st.objects[v.toObjId]? = some (.tcb tv)) (hW : tv.ipcState.ringWait? = some e) :
    queueHeadBlockedConsistent (removeFromBlockingEndpoint st v e) ∧
      ∀ (k : SeLe4n.ObjId) (ep : Endpoint),
        (removeFromBlockingEndpoint st v e).objects[k]? = some (.endpoint ep) →
          ep.sendHead ≠ some v ∧ ep.recvHead ≠ some v := by
  have hQ := hR.queueHeadBlockedConsistent
  have hEg : st.getEndpoint? e = some ep := (SystemState.getEndpoint?_eq_some_iff st e ep).mpr hO
  have RW := removeFromBlockingEndpoint_ringWrite st v e hO
  obtain ⟨-, -, hOff⟩ := RW.objects hInv
  have hReach := removeFromBlockingEndpoint_reach st v e hInv
  obtain ⟨hcv, hc⟩ := removeHead_waits hR hO hV hW
  have hSelf : (removeFromBlockingEndpoint st v e).objects[e]? = some (.endpoint
      { ep with waitHeadCode := WaitRing.removeHead st.objects ep.waitHeadCode v.word }) := by
    unfold removeFromBlockingEndpoint
    rw [SystemState.getEndpointWitnessed?_eq_some hEg]
    exact SystemState.rewriteObject_objects_self _ _ _ _
      ((WaitRing.LinkRewrite.removeLinks st.objects ep.waitHeadCode v.word).1 hInv)
  -- every endpoint off `e` is untouched
  have hEoff : ∀ k ep', k ≠ e → (removeFromBlockingEndpoint st v e).objects[k]? = some (.endpoint ep') →
      st.objects[k]? = some (.endpoint ep') := fun k ep' hk h => by
    rcases hOff k hk with h' | ⟨_, _, _, h1, _⟩
    · rwa [h'] at h
    · rw [h1] at h; cases h
  have hHeadOf : ∀ (b : Bool) (hd : SeLe4n.ThreadId), ep.receiversWait = b →
      ({ ep with waitHeadCode := WaitRing.removeHead st.objects ep.waitHeadCode v.word } :
        Endpoint).headOf b = some hd →
      hd ≠ v ∧ ∃ t, st.objects[hd.toObjId]? = some (.tcb t) ∧ t.ipcState.ringWait? = some e := by
    intro b hd hb hh
    have hb' : ({ ep with waitHeadCode := WaitRing.removeHead st.objects ep.waitHeadCode v.word } :
        Endpoint).receiversWait = b := hb
    rw [Endpoint.headOf_of_code hb'] at hh
    unfold SeLe4n.ThreadId.ofLinkCode at hh
    split at hh
    · cases hh
    · rename_i h0
      cases hh
      rcases hc with h0' | ⟨t, hT, hTw⟩
      · exact absurd h0' h0
      · exact ⟨fun h => hcv (congrArg SeLe4n.ThreadId.word h), t, hT, hTw⟩
  refine ⟨fun k ep' hd t' hE' hT' => ?_, fun k ep' hE' => ?_⟩
  · obtain ⟨t0, hT0, hRw⟩ := hReach.tcb_backward hT'
    have hIpc : t'.ipcState = t0.ipcState := by obtain ⟨_, _, _, _, rfl⟩ := hRw; rfl
    rw [hIpc]
    by_cases hk : k = e
    · subst hk
      rw [hSelf] at hE'; cases hE'
      refine ⟨fun hh => ?_, fun hh => ?_⟩
      · obtain ⟨-, t, hT, hTw⟩ := hHeadOf true hd (by
          cases hr : ep.receiversWait <;> simp_all [Endpoint.recvHead]) (by
            simpa [Endpoint.headOf] using hh)
        rw [hT0] at hT; cases hT
        rcases hR.epWaiter hO hT0 hTw with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact h1
        · simp [Endpoint.recvHead, h2] at hh
      · obtain ⟨-, t, hT, hTw⟩ := hHeadOf false hd (by
          cases hr : ep.receiversWait <;> simp_all [Endpoint.sendHead]) (by
            simpa [Endpoint.headOf] using hh)
        rw [hT0] at hT; cases hT
        rcases hR.epWaiter hO hT0 hTw with ⟨-, h1⟩ | ⟨h2, -⟩
        · simp [Endpoint.sendHead, h1] at hh
        · exact h2
    · exact hQ k ep' hd t0 (hEoff k ep' hk hE') hT0
  · by_cases hk : k = e
    · subst hk
      rw [hSelf] at hE'; cases hE'
      refine ⟨fun hh => ?_, fun hh => ?_⟩
      · exact (hHeadOf false v (by cases hr : ep.receiversWait <;> simp_all [Endpoint.sendHead])
          (by simpa [Endpoint.headOf] using hh)).1 rfl
      · exact (hHeadOf true v (by cases hr : ep.receiversWait <;> simp_all [Endpoint.recvHead])
          (by simpa [Endpoint.headOf] using hh)).1 rfl
    · have hE0 := hEoff k ep' hk hE'
      have hQv := hQ k ep' v tv hE0 hV
      have hne : ∀ s : ThreadIpcState, s.ringWait? = some e →
          s ≠ .blockedOnReceive k ∧ s ≠ .blockedOnSend k ∧ s ≠ .blockedOnCall k := by
        intro s hs
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;>
          simp [ThreadIpcState.ringWait?] at hs <;> exact hk hs
      obtain ⟨n1, n2, n3⟩ := hne _ hW
      exact ⟨fun hh => by rcases hQv.2 hh with h | h <;> contradiction,
        fun hh => n1 (hQv.1 hh)⟩

/-- **A reply holder's cancel teardown keeps every endpoint head blocked**: on
the endpoint arm the dequeue (`removeFromBlockingEndpoint_heads`) and the
restore of the thread it took off every ring; on the notification and reply
arms every endpoint keeps its heads and every other thread its IPC state. -/
theorem cancelIpcKeepingContexts_queueHeadBlockedConsistent (st : SystemState)
    (v : SeLe4n.ThreadId) (tcb : TCB) (hInv : st.objects.invExt)
    (hLookup : lookupTcb st v = some tcb) (F : QueueHeadCancelFacts st) :
    queueHeadBlockedConsistent (Lifecycle.Suspend.cancelIpcKeepingContexts st v tcb) := by
  have hT := lookupTcb_some_objects st v tcb hLookup
  have hCutId : (∀ e, tcb.ipcState ≠ .blockedOnReply e) →
      Lifecycle.Suspend.cutCancelledCallerHead st tcb = st := fun hN => by
    unfold Lifecycle.Suspend.cutCancelledCallerHead
    split
    · rename_i e h; exact absurd h (hN e)
    · rfl
  have hEpArm : ∀ e, (tcb.ipcState = .blockedOnSend e ∨ tcb.ipcState = .blockedOnReceive e ∨
      tcb.ipcState = .blockedOnCall e) →
      queueHeadBlockedConsistent (Lifecycle.Suspend.cancelIpcKeepingContexts st v tcb) := by
    intro e hB
    unfold Lifecycle.Suspend.cancelIpcKeepingContexts
    rw [hCutId (fun e' h => by rcases hB with h' | h' | h' <;> rw [h'] at h <;> cases h),
      cancelIpcBlocking_endpoint_arm_eq st v tcb e hB]
    have hW : tcb.ipcState.ringWait? = some e := by
      rcases hB with h | h | h <;> rw [h] <;> rfl
    obtain ⟨obj, hO, hFit⟩ := F.rings.holder hT hW
    obtain ⟨ep, rfl⟩ : ∃ ep, obj = .endpoint ep := by
      cases obj <;> first | exact ⟨_, rfl⟩ | (rcases hB with h | h | h <;> rw [h] at hFit <;>
        simp [ThreadIpcState.ringHolderFits] at hFit)
    obtain ⟨hQ1, hNot⟩ := removeFromBlockingEndpoint_heads st v e tcb ep hInv F.rings hO hT hW
    have hI1 := (removeFromBlockingEndpoint_reach st v e hInv).1
    exact (HeadFrameExcept.restoreToReadyCancelled _ v hI1).heads hQ1 hNot
  cases hIp : tcb.ipcState with
  | ready =>
    unfold Lifecycle.Suspend.cancelIpcKeepingContexts Lifecycle.Suspend.cancelIpcBlocking
    rw [hCutId (fun e h => by rw [hIp] at h; cases h), hIp]
    exact F.heads
  | blockedOnSend e => exact hEpArm e (Or.inl hIp)
  | blockedOnReceive e => exact hEpArm e (Or.inr (Or.inl hIp))
  | blockedOnCall e => exact hEpArm e (Or.inr (Or.inr hIp))
  | blockedOnNotification n =>
    unfold Lifecycle.Suspend.cancelIpcKeepingContexts
    rw [hCutId (fun e h => by rw [hIp] at h; cases h),
      cancelIpcBlocking_notification_arm_eq st v tcb n hIp]
    exact (HeadFrameExcept.purgedAndRestored st v tcb hInv hLookup).heads F.heads
      (notEndpointHead_of_notQueueBlocked F.heads hT fun _ => by
        rw [hIp]; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h)
  | blockedOnReply e =>
    rw [Lifecycle.Suspend.cancelIpcKeepingContexts_reply_arm st v tcb e hIp hInv]
    have hC : Lifecycle.Suspend.cutCancelledCallerHead st tcb =
        Lifecycle.Suspend.cutThreadHeadFrameKeepingContext st tcb := by
      unfold Lifecycle.Suspend.cutCancelledCallerHead; rw [hIp]
    have h1 := HeadFrameExcept.cutCancelledCallerHead v st tcb hInv
    rw [hC] at h1
    have hI1 : (Lifecycle.Suspend.cutThreadHeadFrameKeepingContext st tcb).objects.invExt := by
      rw [← hC]; exact Lifecycle.Suspend.cutCancelledCallerHead_preserves_objects_invExt st tcb hInv
    have hI2 := cutThreadReplyFrameOut_preserves_objects_invExt _ tcb hI1
    have hI3 := Lifecycle.Suspend.restoreToReadyCancelled_invExt _ v hI2
    refine ((((h1.trans (HeadFrameExcept.cutThreadReplyFrameOut v _ tcb hI1)).trans
      (HeadFrameExcept.restoreToReadyCancelled _ v hI2)).trans
      (HeadFrameExcept.consumeReplyLink v _ v tcb hI3))).heads F.heads
      (notEndpointHead_of_notQueueBlocked F.heads hT fun _ => by
        rw [hIp]; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h)

/-- **A reply holder's cancel keeps every endpoint head blocked** (WS-SX SX4):
the IPC teardown (`cancelIpcKeepingContexts_queueHeadBlockedConsistent`), then
the `Inactive` write, which moves no endpoint and no IPC state. -/
theorem cancelReplyHolder_queueHeadBlockedConsistent (st : SystemState)
    (holder : SeLe4n.ThreadId) (hInv : st.objects.invExt)
    (F : QueueHeadCancelFacts st) :
    queueHeadBlockedConsistent (cancelReplyHolder st holder) := by
  rcases cancelReplyHolder_cases st holder with h | ⟨tcb, hL, -, h⟩
  · rw [h]; exact F.heads
  rw [h]
  have hQ1 := cancelIpcKeepingContexts_queueHeadBlockedConsistent st holder tcb hInv hL F
  have hI1 := Lifecycle.Suspend.cancelIpcKeepingContexts_preserves_objects_invExt st holder tcb hInv
  exact (HeadFrameExcept.updateTcb_self _ holder _ hI1).heads_of_ipcStateFrame
    (ipcStateFrame_updateTcb hI1 fun _ => rfl) hQ1

/-! ### Every other thread keeps what the cancel does not write -/

/-- **A TCB reading a reply holder's cancel cannot move on another thread**: on
every thread but the holder the cancel writes the endpoint and notification
queue links (the dequeue), the binding's owner code (the head cut), the
run-queue links (the suspend's deschedule); a reading blind to all of them reads every other thread alike across
it (`cancelReplyHolder_tcbReadingKeptExcept`). -/
structure TcbReadingCancelBlind {β : Type} (g : TCB → β) : Prop where
  ringLinks : ∀ (t t' : TCB), tcbNtfnLinkRewrite t' t → g t' = g t
  ownerCode : ∀ t : TCB, g { t with scBindingOwnerCode := 0 } = g t
  runLinks : ∀ t : TCB, g t.withoutRunLinks = g t

/-- **A step after which every thread but `v` reads `g` as it did before**, a
TCB standing for a TCB in both directions. -/
def TcbReadingKeptExcept {β : Type} (g : TCB → β) (v : SeLe4n.ThreadId)
    (st st' : SystemState) : Prop :=
  ∀ y, y ≠ v → (st'.getTcb? y).map g = (st.getTcb? y).map g

/-- **A step after which every thread but `v` reads the IPC state it read
before.** -/
abbrev IpcStateKeptExcept (v : SeLe4n.ThreadId) (st st' : SystemState) : Prop :=
  TcbReadingKeptExcept TCB.ipcState v st st'

/-- The IPC state is a reading the cancel cannot move on another thread. -/
theorem ipcState_cancelBlind : TcbReadingCancelBlind TCB.ipcState :=
  ⟨fun _ _ ⟨_, _, _, _, e⟩ => by rw [e], fun _ => rfl, fun _ => rfl⟩

namespace TcbReadingKeptExcept

variable {β : Type} {g : TCB → β} {v : SeLe4n.ThreadId} {st st' st'' : SystemState}

theorem trans (h1 : TcbReadingKeptExcept g v st st') (h2 : TcbReadingKeptExcept g v st' st'') :
    TcbReadingKeptExcept g v st st'' := fun y hy => (h2 y hy).trans (h1 y hy)

theorem of_all (h : ∀ y, (st'.getTcb? y).map g = (st.getTcb? y).map g) :
    TcbReadingKeptExcept g v st st' := fun y _ => h y

/-- A write to `v`'s own TCB. -/
theorem updateTcb_self (st : SystemState) (v : SeLe4n.ThreadId) (f : TCB → TCB)
    (hInv : st.objects.invExt) : TcbReadingKeptExcept g v st (st.updateTcb v f) := fun y hy => by
  rw [SystemState.updateTcb_getTcb?_ne st v f hInv y
    (fun e => hy (SeLe4n.ThreadId.toObjId_injective _ _ e).symm)]

/-- A step that writes no TCB but `v`'s. -/
theorem of_ne (h : ∀ y, y ≠ v → st'.getTcb? y = st.getTcb? y) :
    TcbReadingKeptExcept g v st st' := fun y hy => by rw [h y hy]

/-- From a TCB-for-TCB correspondence both ways that keeps the reading. -/
theorem of_back_fwd
    (hB : ∀ (y : SeLe4n.ThreadId) (t' : TCB), st'.objects[y.toObjId]? = some (.tcb t') →
      ∃ t : TCB, st.objects[y.toObjId]? = some (.tcb t) ∧ g t = g t')
    (hF : ∀ (y : SeLe4n.ThreadId) (t : TCB), st.objects[y.toObjId]? = some (.tcb t) →
      ∃ t' : TCB, st'.objects[y.toObjId]? = some (.tcb t')) :
    TcbReadingKeptExcept g v st st' := of_all fun y => by
  cases h' : st'.getTcb? y with
  | some t' =>
    obtain ⟨t, ht, he⟩ := hB y t' ((SystemState.getTcb?_eq_some_iff _ _ _).mp h')
    rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr ht]
    exact congrArg some he.symm
  | none =>
    cases h : st.getTcb? y with
    | none => rfl
    | some t =>
      obtain ⟨t', ht'⟩ := hF y t ((SystemState.getTcb?_eq_some_iff _ _ _).mp h)
      rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr ht'] at h'
      cases h'

/-- The notification arm. -/
theorem purgedAndRestored (hg : TcbReadingCancelBlind g) (st : SystemState) (v : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) :
    TcbReadingKeptExcept g v st (SeLe4n.Kernel.purgedAndRestored st v true) := by
  have hI := removeFromNotificationWaitQueue_preserves_objects_invExt st v hInv
  unfold SeLe4n.Kernel.purgedAndRestored Lifecycle.Suspend.restoreToReadyStaging
  refine TcbReadingKeptExcept.trans (of_back_fwd (fun y t' h => ?_) (fun y t h => ?_))
    (updateTcb_self _ v _ hI)
  · obtain ⟨t0, h0, np, nn, lp, ln, rfl⟩ := removeFromNotificationWaitQueue_tcb_backward st v _ t' hInv h
    exact ⟨t0, h0, (hg.ringLinks t0 _ ⟨np, nn, lp, ln, rfl⟩).symm⟩
  · obtain ⟨t', h', -⟩ := removeFromNotificationWaitQueue_tcb_forward st v _ t hInv h
    exact ⟨t', h'⟩

end TcbReadingKeptExcept

/-- **seL4-MCS `cancelIPC`'s teardown moves no blind reading but the holder's.** -/
theorem cancelIpcKeepingContexts_tcbReadingKeptExcept {β : Type} {g : TCB → β}
    (hg : TcbReadingCancelBlind g) (st : SystemState) (v : SeLe4n.ThreadId)
    (tcb : TCB) (hInv : st.objects.invExt) :
    TcbReadingKeptExcept g v st (Lifecycle.Suspend.cancelIpcKeepingContexts st v tcb) := by
  have hCutId : (∀ e, tcb.ipcState ≠ .blockedOnReply e) →
      Lifecycle.Suspend.cutCancelledCallerHead st tcb = st := fun hN => by
    unfold Lifecycle.Suspend.cutCancelledCallerHead
    split
    · rename_i e h; exact absurd h (hN e)
    · rfl
  have hEp : ∀ e, (tcb.ipcState = .blockedOnSend e ∨ tcb.ipcState = .blockedOnReceive e ∨
      tcb.ipcState = .blockedOnCall e) →
      TcbReadingKeptExcept g v st (Lifecycle.Suspend.cancelIpcKeepingContexts st v tcb) := by
    intro e hB
    have hI2 := removeFromBlockingEndpoint_preserves_objects_invExt st v e hInv
    unfold Lifecycle.Suspend.cancelIpcKeepingContexts
    rw [hCutId (fun e' h => by rcases hB with h' | h' | h' <;> rw [h'] at h <;> cases h)]
    have hEq : Lifecycle.Suspend.cancelIpcBlocking st v tcb =
        Lifecycle.Suspend.restoreToReadyCancelled (removeFromBlockingEndpoint st v e) v := by
      unfold Lifecycle.Suspend.cancelIpcBlocking
      rcases hB with h' | h' | h' <;> rw [h']
    rw [hEq]
    refine TcbReadingKeptExcept.trans (st' := removeFromBlockingEndpoint st v e)
      (.of_all fun y => ?_) ?_
    · have hR := (removeFromBlockingEndpoint_reach st v e hInv).2 y.toObjId
      unfold SystemState.getTcb?
      rcases hR with h | ⟨_, _, h1, h2⟩ | ⟨t, t', h1, h2, hr⟩
      · rw [h]
      · rw [h1, h2]
      · rw [h1, h2]; exact congrArg some (hg.ringLinks t t' hr)
    · unfold Lifecycle.Suspend.restoreToReadyCancelled Lifecycle.Suspend.restoreToReadyStaging
      exact TcbReadingKeptExcept.updateTcb_self _ v _ hI2
  cases hIp : tcb.ipcState with
  | ready =>
    unfold Lifecycle.Suspend.cancelIpcKeepingContexts Lifecycle.Suspend.cancelIpcBlocking
    rw [hCutId (fun e h => by rw [hIp] at h; cases h), hIp]
    exact fun _ _ => rfl
  | blockedOnSend e => exact hEp e (Or.inl hIp)
  | blockedOnReceive e => exact hEp e (Or.inr (Or.inl hIp))
  | blockedOnCall e => exact hEp e (Or.inr (Or.inr hIp))
  | blockedOnNotification n =>
    unfold Lifecycle.Suspend.cancelIpcKeepingContexts
    rw [hCutId (fun e h => by rw [hIp] at h; cases h),
      cancelIpcBlocking_notification_arm_eq st v tcb n hIp]
    exact TcbReadingKeptExcept.purgedAndRestored hg st v hInv
  | blockedOnReply e =>
    rw [Lifecycle.Suspend.cancelIpcKeepingContexts_reply_arm st v tcb e hIp hInv]
    have hC : Lifecycle.Suspend.cutCancelledCallerHead st tcb =
        Lifecycle.Suspend.cutThreadHeadFrameKeepingContext st tcb := by
      unfold Lifecycle.Suspend.cutCancelledCallerHead; rw [hIp]
    have h1 : TcbReadingKeptExcept g v st
        (Lifecycle.Suspend.cutThreadHeadFrameKeepingContext st tcb) := by
      rw [← hC]
      exact .of_all fun y => cutCancelledCallerHead_getTcb?_map st tcb g hg.ownerCode hInv y
    have hI1 : (Lifecycle.Suspend.cutThreadHeadFrameKeepingContext st tcb).objects.invExt := by
      rw [← hC]; exact Lifecycle.Suspend.cutCancelledCallerHead_preserves_objects_invExt st tcb hInv
    have hI2 := cutThreadReplyFrameOut_preserves_objects_invExt _ tcb hI1
    have hI3 := Lifecycle.Suspend.restoreToReadyCancelled_invExt _ v hI2
    refine (((h1.trans (.of_all fun y => by rw [cutThreadReplyFrameOut_getTcb?_eq _ tcb hI1 y])).trans
      ?_).trans (.of_ne fun y hy => consumeReplyLink_getTcb?_ne _ v tcb hI3 y hy))
    unfold Lifecycle.Suspend.restoreToReadyCancelled Lifecycle.Suspend.restoreToReadyStaging
    exact TcbReadingKeptExcept.updateTcb_self _ v _ hI2

/-- **A reply holder's cancel moves no blind reading but the holder's**: the
teardown, the revert and the `Inactive` write, which is the holder's own. -/
theorem cancelReplyHolder_tcbReadingKeptExcept {β : Type} {g : TCB → β}
    (hg : TcbReadingCancelBlind g) (st : SystemState) (holder : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) :
    TcbReadingKeptExcept g holder st (cancelReplyHolder st holder) := by
  rcases cancelReplyHolder_cases st holder with h | ⟨tcb, -, -, h⟩
  · rw [h]; exact fun _ _ => rfl
  rw [h]
  have hK := cancelIpcKeepingContexts_tcbReadingKeptExcept hg st holder tcb hInv
  have hI1 := Lifecycle.Suspend.cancelIpcKeepingContexts_preserves_objects_invExt st holder tcb hInv
  exact hK.trans (TcbReadingKeptExcept.updateTcb_self _ holder _ hI1)

/-- **A reply holder's cancel moves no IPC state but the holder's.** -/
theorem cancelReplyHolder_ipcStateKeptExcept (st : SystemState) (holder : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) :
    IpcStateKeptExcept holder st (cancelReplyHolder st holder) :=
  cancelReplyHolder_tcbReadingKeptExcept ipcState_cancelBlind st holder hInv

end SeLe4n.Kernel
