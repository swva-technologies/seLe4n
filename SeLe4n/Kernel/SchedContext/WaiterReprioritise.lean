-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

-- WS-WQ: PRODUCTION.  The priority write of `.tcbSetPriority` /
-- `.tcbSetMCPriority`, re-sorting a waiter on its notification's or endpoint's
-- ring.

import SeLe4n.Kernel.SchedContext.PriorityManagement
import SeLe4n.Kernel.Lifecycle.Operations.CleanupPreservation

/-!
# WS-WQ — a priority change re-sorts a waiting thread

A notification's or an endpoint's waiters are kept highest priority first,
first come within a priority (`WaitRing.insertPoint`), and the order is read
off the waiters' own priorities.  A priority write on a waiter would leave it
where its old priority put it, so the write is made off the ring: the thread
leaves the ring it waits on (`removeFromNotificationWaitQueue`,
`removeFromBlockingEndpoint`, which read the old priority to keep the run
leaders right), the priority is written (`updatePrioritySource`), and the
thread rejoins behind every waiter of its new priority or higher
(`requeueNtfnWaiter`, `requeueEpWaiter`).  These are seL4-MCS's `reorderNTFN`
and `reorderEP`, called from `setPriority` for a thread in
`ThreadState_BlockedOnNotification`, `ThreadState_BlockedOnSend` or
`ThreadState_BlockedOnReceive`.

A thread waiting on nothing gets the priority write alone.
-/

namespace SeLe4n.Kernel.SchedContext.PriorityManagement

open SeLe4n.Model

/-- WS-WQ: notification `n` once a waiter has rejoined its ring and `h'` names
the ring's first waiter: the word and the state it derives (`.waiting` over a
nonempty ring), every other field kept. -/
@[inline] def notificationRejoined (n : Notification) (h' : UInt64) : Notification :=
  { n with waitHeadCode := h', state := if h' != 0 then .waiting else .idle }

/-- WS-WQ: put a thread back on the ring of notification `n`, by its current
priority: the notification's word names the ring's first waiter once the
thread has joined (`WaitRing.headAfterInsert`), and the thread is spliced in
behind every waiter of its priority or higher (`linkNtfnWaiter`).  The thread's
own state is not written: it is still waiting on `n`.  Nothing is written when
`n` is not a stored notification, or holds a pending badge (a notification with
waiters holds none, `notificationQueueWellFormed`). -/
noncomputable def requeueNtfnWaiter (st : SystemState) (tid : SeLe4n.ThreadId) (n : SeLe4n.ObjId) :
    SystemState :=
  match st.getNotificationWitnessed? n with
  | some ⟨notif, hN⟩ =>
      if notif.hasPendingBadge then st
      else
        let h := notif.waitHeadCode
        let notif' := notificationRejoined notif (WaitRing.headAfterInsert st.objects h tid.word)
        linkNtfnWaiter (st.rewriteObject n (.notification notif')
          (SystemState.rewriteAdmissible_notification hN notif')) tid h
  | none => st

/-- WS-WQ: the re-join as an update of the notification's cell
(`notificationRejoined`).  `ObjectStore.modify` hands the update the cell
exclusively, so it is rewritten where it stands. -/
@[inline] def rejoinedNotificationObject (h' : UInt64) : KernelObject → KernelObject
  | .notification n => .notification (notificationRejoined n h')
  | o => o

/-- The writes of `requeueNtfnWaiter`, each in its slot, with the queue's new
first waiter `headCode` already read.  Out of line, so the read is an argument:
it is made before the store is written. -/
@[noinline] def requeueNtfnWaiterWrites (st : SystemState) (tid : SeLe4n.ThreadId)
    (n : SeLe4n.ObjId) (h headCode : UInt64) : SystemState :=
  linkNtfnWaiter (st.modifyObject n (rejoinedNotificationObject headCode)) tid h

/-- The compiled re-join: the new first waiter read off the store before any
write, and the notification rewritten in its cell. -/
def requeueNtfnWaiterCode (st : SystemState) (tid : SeLe4n.ThreadId) (n : SeLe4n.ObjId) :
    SystemState :=
  match st.getNotificationWitnessed? n with
  | some ⟨notif, _⟩ =>
      if notif.hasPendingBadge then st
      else requeueNtfnWaiterWrites st tid n notif.waitHeadCode
        (WaitRing.headAfterInsert st.objects notif.waitHeadCode tid.word)
  | none => st

/-- The compiled re-join is the re-join: the notification's rewrite is the
table's `insert` on a key that is present, which is `modify`. -/
@[csimp] theorem requeueNtfnWaiter_eq_code : @requeueNtfnWaiter = @requeueNtfnWaiterCode := by
  funext st tid n
  unfold requeueNtfnWaiter requeueNtfnWaiterCode
  split
  · next notif hN _ =>
    cases hb : notif.hasPendingBadge
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold requeueNtfnWaiterWrites SystemState.rewriteObject SystemState.modifyObject
      have hNo := (SystemState.getNotification?_eq_some_iff _ _ _).mp hN
      rw [ObjectStore.modify_of_getElem? hNo]
      rfl
    · rfl
  · rfl

/-- WS-WQ: put a thread back on the ring of endpoint `e`, by its current
priority, on the side the endpoint already waits: the endpoint's word names the
ring's first waiter once the thread has joined (`WaitRing.headAfterInsert`),
and the thread is spliced in behind every waiter of its priority or higher
(`linkNtfnWaiter`).  The endpoint's side and the thread's own state are not
written: it is still waiting there.  Nothing is written when `e` is not a
stored endpoint. -/
noncomputable def requeueEpWaiter (st : SystemState) (tid : SeLe4n.ThreadId) (e : SeLe4n.ObjId) :
    SystemState :=
  match st.getEndpointWitnessed? e with
  | some ⟨ep, hE⟩ =>
      let h := ep.waitHeadCode
      let ep' : Endpoint := { ep with waitHeadCode := WaitRing.headAfterInsert st.objects h tid.word }
      linkNtfnWaiter (st.rewriteObject e (.endpoint ep')
        (SystemState.rewriteAdmissible_endpoint hE ep')) tid h
  | none => st

/-- The writes of `requeueEpWaiter`, each in its slot, with the ring's new
first waiter `headCode` already read: the endpoint's word rewritten in its cell
(`popEndpoint`), then the splice.  Out of line, so the read is an argument: it
is made before the store is written. -/
@[noinline] def requeueEpWaiterWrites (st : SystemState) (tid : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) (h headCode : UInt64) : SystemState :=
  linkNtfnWaiter (st.modifyObject e (popEndpoint headCode)) tid h

/-- The compiled endpoint re-join: the new first waiter read off the store
before any write, and the endpoint rewritten in its cell. -/
def requeueEpWaiterCode (st : SystemState) (tid : SeLe4n.ThreadId) (e : SeLe4n.ObjId) :
    SystemState :=
  match st.getEndpointWitnessed? e with
  | some ⟨ep, _⟩ =>
      requeueEpWaiterWrites st tid e ep.waitHeadCode
        (WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word)
  | none => st

/-- The compiled endpoint re-join is the re-join: the endpoint's rewrite is the
table's `insert` on a key that is present, which is `modify`. -/
@[csimp] theorem requeueEpWaiter_eq_code : @requeueEpWaiter = @requeueEpWaiterCode := by
  funext st tid e
  unfold requeueEpWaiter requeueEpWaiterCode
  split
  · next ep hE _ =>
    unfold requeueEpWaiterWrites SystemState.rewriteObject SystemState.modifyObject
    have hEo := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
    rw [ObjectStore.modify_of_getElem? hEo]
    rfl
  · rfl

/-- WS-WQ: the priority write of the priority operations, as seL4-MCS's
`setPriority` makes it: a thread blocked on a notification or an endpoint
leaves the ring, takes its new priority and rejoins by it (`reorderNTFN`,
`reorderEP`); any other thread takes the priority write alone.  The thread's
state is read from the store, as the write reads the record it rewrites. -/
def reprioritiseThread (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (newPriority : SeLe4n.Priority) : SystemState :=
  match st.getTcb? tid with
  | some t =>
      match t.ipcState with
      | .blockedOnNotification n =>
          requeueNtfnWaiter
            (updatePrioritySource (removeFromNotificationWaitQueue st tid) tid tcb newPriority)
            tid n
      | .blockedOnSend e | .blockedOnReceive e | .blockedOnCall e =>
          requeueEpWaiter
            (updatePrioritySource (removeFromBlockingEndpoint st tid e) tid tcb newPriority)
            tid e
      | _ => updatePrioritySource st tid tcb newPriority
  | none => updatePrioritySource st tid tcb newPriority

/-- The re-queue rewrites the object store alone. -/
theorem requeueNtfnWaiter_eq_objects (st : SystemState) (tid : SeLe4n.ThreadId)
    (n : SeLe4n.ObjId) : ∃ objs, requeueNtfnWaiter st tid n = { st with objects := objs } := by
  unfold requeueNtfnWaiter
  split
  · split
    · exact ⟨st.objects, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨st.objects, rfl⟩

/-- The re-queue keeps the object store well-formed. -/
theorem requeueNtfnWaiter_preserves_objects_invExt (st : SystemState) (tid : SeLe4n.ThreadId)
    (n : SeLe4n.ObjId) (hInv : st.objects.invExt) :
    (requeueNtfnWaiter st tid n).objects.invExt := by
  unfold requeueNtfnWaiter
  split
  · split
    · exact hInv
    · exact linkNtfnWaiter_preserves_objects_invExt
        (SystemState.rewriteObject_preserves_objects_invExt _ _ _ _ hInv) rfl
  · exact hInv

/-- The endpoint re-queue rewrites the object store alone. -/
theorem requeueEpWaiter_eq_objects (st : SystemState) (tid : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) : ∃ objs, requeueEpWaiter st tid e = { st with objects := objs } := by
  unfold requeueEpWaiter
  split
  · exact ⟨_, rfl⟩
  · exact ⟨st.objects, rfl⟩

/-- The endpoint re-queue keeps the object store well-formed. -/
theorem requeueEpWaiter_preserves_objects_invExt (st : SystemState) (tid : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) (hInv : st.objects.invExt) :
    (requeueEpWaiter st tid e).objects.invExt := by
  unfold requeueEpWaiter
  split
  · exact linkNtfnWaiter_preserves_objects_invExt
      (SystemState.rewriteObject_preserves_objects_invExt _ _ _ _ hInv) rfl
  · exact hInv

/-- **The endpoint re-queue is an endpoint ring write** wherever its endpoint
is one, so every carriage stated for ring writes applies to it. -/
theorem requeueEpWaiter_ringWrite (st : SystemState) (tid : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) {ep : Endpoint} (hE : st.objects[e]? = some (.endpoint ep)) :
    EndpointRingWrite st (requeueEpWaiter st tid e) e := by
  have hEg : st.getEndpoint? e = some ep := (SystemState.getEndpoint?_eq_some_iff st e ep).mpr hE
  unfold requeueEpWaiter
  rw [SystemState.getEndpointWitnessed?_eq_some hEg]
  dsimp only
  refine ⟨rfl, ⟨ep, hE⟩, fun hInv => ?_, fun hInv => ?_⟩
  · have hInv1 := SystemState.rewriteObject_preserves_objects_invExt st e _
      (SystemState.rewriteAdmissible_endpoint hEg
        { ep with waitHeadCode := WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word })
      hInv
    have hL := WaitRing.LinkRewrite.insertLinks
      (st.rewriteObject e _ (SystemState.rewriteAdmissible_endpoint hEg
        { ep with waitHeadCode := WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word })).objects
      ep.waitHeadCode tid.word
      (WaitRing.insertPoint (st.rewriteObject e _ (SystemState.rewriteAdmissible_endpoint hEg
        { ep with waitHeadCode := WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word })).objects
        ep.waitHeadCode tid.word)
    have hE1 := SystemState.rewriteObject_objects_self st e _
      (SystemState.rewriteAdmissible_endpoint hEg
        { ep with waitHeadCode := WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word })
      hInv
    refine ⟨hL.1 hInv1,
      ⟨{ ep with waitHeadCode := WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word }, ?_⟩,
      fun k hk => ?_⟩
    · show (WaitRing.insertLinks _ _ _ _)[e]? = _
      rw [hL.non_tcb (fun t h => by rw [hE1] at h; cases h)]; exact hE1
    · show (WaitRing.insertLinks _ _ _ _)[k]? = _ ∨ _
      have hNe := SystemState.rewriteObject_objects_ne st e k _
        (SystemState.rewriteAdmissible_endpoint hEg
          { ep with waitHeadCode := WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word })
        (Ne.symm hk) hInv
      rcases hL.2.2 k with h | ⟨t, t', h1, h2, r⟩
      · exact Or.inl (h.trans hNe)
      · exact Or.inr ⟨t, t', hNe ▸ h1, h2, r⟩
  · have hInv1 := SystemState.rewriteObject_preserves_objects_invExt st e _
      (SystemState.rewriteAdmissible_endpoint hEg
        { ep with waitHeadCode := WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word })
      hInv
    have hL := WaitRing.LinkRewrite.insertLinks
      (st.rewriteObject e _ (SystemState.rewriteAdmissible_endpoint hEg
        { ep with waitHeadCode := WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word })).objects
      ep.waitHeadCode tid.word
      (WaitRing.insertPoint (st.rewriteObject e _ (SystemState.rewriteAdmissible_endpoint hEg
        { ep with waitHeadCode := WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word })).objects
        ep.waitHeadCode tid.word)
    exact (SystemState.rewriteObject_kindPreservingWrite _ _ _ _ hInv
        (fun _ h => by rw [hE] at h; cases h; rfl)
        (fun _ h => by rw [hE] at h; cases h; rfl)
        (fun _ h => by rw [hE] at h; cases h; rfl)
        (fun _ h => by rw [hE] at h; cases h; rfl)
        (fun _ h => by rw [hE] at h; cases h; rfl)).trans
      ((ntfnLinksRewritten.refl hInv1).ofLinkRewrite hL |>.kindPreserving
        (Nat.le_of_eq hL.2.1.symm))

/-- The priority write rewrites the object store alone, on every path. -/
theorem reprioritiseThread_eq_objects (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (p : SeLe4n.Priority) :
    ∃ objs, reprioritiseThread st tid tcb p = { st with objects := objs } := by
  unfold reprioritiseThread
  have hU := fun (s : SystemState) => updatePrioritySource_only_modifies_objects s tid tcb p
  have hE : ∀ e, ∃ objs, requeueEpWaiter
      (updatePrioritySource (removeFromBlockingEndpoint st tid e) tid tcb p) tid e =
        { st with objects := objs } := fun e => by
    obtain ⟨o1, e1⟩ := removeFromBlockingEndpoint_eq_objects st tid e
    obtain ⟨o2, e2⟩ := hU (removeFromBlockingEndpoint st tid e)
    obtain ⟨o3, e3⟩ := requeueEpWaiter_eq_objects
      (updatePrioritySource (removeFromBlockingEndpoint st tid e) tid tcb p) tid e
    refine ⟨o3, ?_⟩
    rw [e3, e2, e1]
  split
  · split
    · obtain ⟨o1, e1⟩ := removeFromNotificationWaitQueue_eq_objects st tid
      obtain ⟨o2, e2⟩ := hU (removeFromNotificationWaitQueue st tid)
      obtain ⟨o3, e3⟩ := requeueNtfnWaiter_eq_objects
        (updatePrioritySource (removeFromNotificationWaitQueue st tid) tid tcb p) tid _
      refine ⟨o3, ?_⟩
      rw [e3, e2, e1]
    · exact hE _
    · exact hE _
    · exact hE _
    · exact hU st
  · exact hU st

/-- The priority write keeps the object store well-formed. -/
theorem reprioritiseThread_preserves_objects_invExt (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (p : SeLe4n.Priority) (hInv : st.objects.invExt) :
    (reprioritiseThread st tid tcb p).objects.invExt := by
  unfold reprioritiseThread
  have hE : ∀ e, (requeueEpWaiter
      (updatePrioritySource (removeFromBlockingEndpoint st tid e) tid tcb p) tid e).objects.invExt :=
    fun e => requeueEpWaiter_preserves_objects_invExt _ _ _
      (updatePrioritySource_preserves_objects_invExt _ _ _ _
        (removeFromBlockingEndpoint_preserves_objects_invExt _ _ _ hInv))
  split
  · split
    · exact requeueNtfnWaiter_preserves_objects_invExt _ _ _
        (updatePrioritySource_preserves_objects_invExt _ _ _ _
          (removeFromNotificationWaitQueue_preserves_objects_invExt _ _ hInv))
    · exact hE _
    · exact hE _
    · exact hE _
    · exact updatePrioritySource_preserves_objects_invExt _ _ _ _ hInv
  · exact updatePrioritySource_preserves_objects_invExt _ _ _ _ hInv

/-- A thread waiting on no ring gets the priority write alone. -/
theorem reprioritiseThread_of_not_waiting (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (p : SeLe4n.Priority)
    (h : ∀ t, st.getTcb? tid = some t → t.ipcState.ringWait? = none) :
    reprioritiseThread st tid tcb p = updatePrioritySource st tid tcb p := by
  unfold reprioritiseThread
  split
  · rename_i t hT
    have hN := h t hT
    split <;> first
      | rfl
      | (rename_i hS; rw [hS] at hN; cases hN)
  · rfl

/-! ## The re-sort's reach: the plain write, up to ring writes -/

/-- A TCB update whose field writes commute with a ring-link rewrite carries the
unlink's reach: the same update on both sides keeps every slot related. -/
theorem ringRewriteReach_updateTcb_congr {a b : SystemState} (h : ringRewriteReach a b)
    (hInvA : a.objects.invExt) (p : SeLe4n.ThreadId) (f : TCB → TCB)
    (hf : ∀ t t', tcbNtfnLinkRewrite t' t → tcbNtfnLinkRewrite (f t') (f t)) :
    ringRewriteReach (a.updateTcb p f) (b.updateTcb p f) := by
  obtain ⟨hInvB, hRel⟩ := h
  have hP := hRel p.toObjId
  cases hA : a.getTcb? p with
  | none =>
    rw [SystemState.updateTcb_eq_self_of_none hA]
    have hB : b.getTcb? p = none := by
      rw [SystemState.getTcb?_eq_none_iff] at hA ⊢
      rcases hP with e | ⟨n, n', h0, h1, -⟩ | ⟨ep, c, h0, h1⟩ | ⟨t, t', h0, -, -⟩
      · rw [e]; exact hA
      · exact Or.inr ⟨_, h1, fun t e => by cases e⟩
      · exact Or.inr ⟨_, h1, fun t e => by cases e⟩
      · rcases hA with e | ⟨o, ho, hn⟩
        · rw [h0] at e; cases e
        · rw [h0] at ho; cases ho; exact absurd rfl (hn t)
    rw [SystemState.updateTcb_eq_self_of_none hB]
    exact ⟨hInvB, hRel⟩
  | some t =>
    have hA' := (SystemState.getTcb?_eq_some_iff a p t).mp hA
    rw [hA'] at hP
    obtain ⟨t', hB', hR⟩ : ∃ t', b.objects[p.toObjId]? = some (.tcb t') ∧
        tcbNtfnLinkRewrite t' t := by
      rcases hP with e | ⟨n, n', h0, -, -⟩ | ⟨ep, c, h0, -⟩ | ⟨t0, t1, h0, h1, hr⟩
      · exact ⟨t, e, tcbNtfnLinkRewrite.refl t⟩
      · cases h0
      · cases h0
      · cases h0; exact ⟨t1, h1, hr⟩
    rw [SystemState.updateTcb_eq_of_some hA,
      SystemState.updateTcb_eq_of_some ((SystemState.getTcb?_eq_some_iff b p t').mpr hB')]
    refine ⟨ObjectStore.invExt_insert _ _ _ hInvB, fun k => ?_⟩
    by_cases hk : p.toObjId = k
    · subst hk
      show ringRewriteSlotRel ((a.objects.insert p.toObjId _)[p.toObjId]?)
        ((b.objects.insert p.toObjId _)[p.toObjId]?)
      rw [ObjectStore.getElem?_insert_self _ _ _ hInvA,
        ObjectStore.getElem?_insert_self _ _ _ hInvB]
      exact Or.inr (Or.inr (Or.inr ⟨f t, f t', rfl, rfl, hf t t' hR⟩))
    · show ringRewriteSlotRel ((a.objects.insert p.toObjId _)[k]?)
        ((b.objects.insert p.toObjId _)[k]?)
      rw [ObjectStore.getElem?_insert_ne _ _ (Ne.symm hk) hInvA,
        ObjectStore.getElem?_insert_ne _ _ (Ne.symm hk) hInvB]
      exact hRel k

/-- A priority write commutes with a ring-link rewrite. -/
theorem tcbNtfnLinkRewrite_priority {t t' : TCB} (p : SeLe4n.Priority)
    (h : tcbNtfnLinkRewrite t' t) :
    tcbNtfnLinkRewrite { t' with priority := p } { t with priority := p } := by
  obtain ⟨np, nn, lp, ln, rfl⟩ := h
  exact ⟨np, nn, lp, ln, rfl⟩

/-- The re-queue's reach: the notification's first waiter and state rewritten,
its badge, bound thread and context kept, and its well-formedness carried; then
link-only writes. -/
theorem requeueNtfnWaiter_reach (st : SystemState) (tid : SeLe4n.ThreadId) (n : SeLe4n.ObjId)
    (hInv : st.objects.invExt) : ntfnUnlinkReach st (requeueNtfnWaiter st tid n) := by
  unfold requeueNtfnWaiter
  split
  · rename_i notif hN _
    split
    · exact ⟨hInv, fun _ => Or.inl rfl⟩
    · rename_i hP
      have hN' := (SystemState.getNotification?_eq_some_iff st n notif).mp hN
      have h1 := ntfnUnlinkReach_rewriteNotification hInv n notif
        (notificationRejoined notif (WaitRing.headAfterInsert st.objects notif.waitHeadCode tid.word))
        hN' (by simp [notificationRejoined, Notification.pendingBadge, hP]) rfl ?_ rfl
        (SystemState.rewriteAdmissible_notification hN _)
      · refine h1.trans ?_
        exact ntfnUnlinkReach_ofLinkRewrite h1.1 (WaitRing.LinkRewrite.insertLinks _ _ _ _)
      · intro _
        unfold notificationQueueWellFormed notificationRejoined
        by_cases h0 : WaitRing.headAfterInsert st.objects notif.waitHeadCode tid.word = 0
        · simp [Notification.pendingBadge, Notification.waitHead, hP, h0]
        · simp [Notification.pendingBadge, Notification.waitHead, hP, h0,
            SeLe4n.ThreadId.ofLinkCode]
  · exact ⟨hInv, fun _ => Or.inl rfl⟩

/-- The endpoint re-queue's reach: the endpoint's word rewritten, its side
kept; then link-only writes. -/
theorem requeueEpWaiter_reach (st : SystemState) (tid : SeLe4n.ThreadId) (e : SeLe4n.ObjId)
    (hInv : st.objects.invExt) : ringRewriteReach st (requeueEpWaiter st tid e) := by
  unfold requeueEpWaiter
  split
  · rename_i ep hE _
    have hE' := (SystemState.getEndpoint?_eq_some_iff st e ep).mp hE
    have hInv1 := SystemState.rewriteObject_preserves_objects_invExt st e _
      (SystemState.rewriteAdmissible_endpoint hE
        { ep with waitHeadCode := WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word })
      hInv
    have h1 : ringRewriteReach st (st.rewriteObject e
        (.endpoint { ep with waitHeadCode := WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word })
        (SystemState.rewriteAdmissible_endpoint hE _)) := by
      refine ⟨hInv1, fun k => ?_⟩
      by_cases hk : e = k
      · subst hk
        rw [SystemState.rewriteObject_objects_self _ _ _ _ hInv, hE']
        exact Or.inr (Or.inr (Or.inl ⟨ep, _, rfl, rfl⟩))
      · rw [SystemState.rewriteObject_objects_ne _ _ _ _ _ hk hInv]
        exact Or.inl rfl
    refine h1.trans ?_
    exact (ntfnUnlinkReach_ofLinkRewrite h1.1 (WaitRing.LinkRewrite.insertLinks _ _ _ _)).toRing
  · exact ringRewriteReach.refl hInv

/-- **The re-sort is the plain priority write up to ring writes**: every slot
of the result is the plain write's, the ring holder the waiter waits on (a
notification with its badge, bound thread and context kept, or an endpoint
whose word alone moves), or a thread whose ring links alone differ.  So every
frame a ring write keeps, the re-sort keeps over the plain write. -/
theorem reprioritiseThread_reach (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (p : SeLe4n.Priority) (hInv : st.objects.invExt) :
    ringRewriteReach (updatePrioritySource st tid tcb p) (reprioritiseThread st tid tcb p) := by
  have hU := updatePrioritySource_preserves_objects_invExt st tid tcb p hInv
  have hE : ∀ e, ringRewriteReach (updatePrioritySource st tid tcb p) (requeueEpWaiter
      (updatePrioritySource (removeFromBlockingEndpoint st tid e) tid tcb p) tid e) := fun e => by
    have hR := (removeFromBlockingEndpoint_reach st tid e hInv).toRing
    have hC := ringRewriteReach_updateTcb_congr hR hInv tid (fun t => { t with priority := p })
      (fun _ _ h => tcbNtfnLinkRewrite_priority p h)
    exact hC.trans (requeueEpWaiter_reach _ tid _ hC.1)
  unfold reprioritiseThread
  split
  · split
    · have hR := (removeFromNotificationWaitQueue_reach st tid hInv).toRing
      have hC := ringRewriteReach_updateTcb_congr hR hInv tid (fun t => { t with priority := p })
        (fun _ _ h => tcbNtfnLinkRewrite_priority p h)
      exact hC.trans ((requeueNtfnWaiter_reach _ tid _ hC.1).toRing)
    · exact hE _
    · exact hE _
    · exact hE _
    · exact ringRewriteReach.refl hU
  · exact ringRewriteReach.refl hU

/-- The re-sort writes no machine state. -/
@[simp] theorem reprioritiseThread_machine (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (p : SeLe4n.Priority) : (reprioritiseThread st tid tcb p).machine = st.machine := by
  obtain ⟨_, h⟩ := reprioritiseThread_eq_objects st tid tcb p; rw [h]

/-- The re-sort writes no scheduler state. -/
@[simp] theorem reprioritiseThread_scheduler (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (p : SeLe4n.Priority) : (reprioritiseThread st tid tcb p).scheduler = st.scheduler := by
  obtain ⟨_, h⟩ := reprioritiseThread_eq_objects st tid tcb p; rw [h]

/-- Every thread field a ring-link rewrite keeps reads the same across a step
inside the unlink's reach. -/
theorem _root_.SeLe4n.Kernel.ringRewriteReach.getTcb_map {α : Type} {a b : SystemState}
    (h : ringRewriteReach a b)
    (f : TCB → α) (hf : ∀ t t', tcbNtfnLinkRewrite t' t → f t' = f t) (y : SeLe4n.ThreadId) :
    (b.getTcb? y).map f = (a.getTcb? y).map f := by
  unfold SystemState.getTcb?
  rcases h.2 y.toObjId with e | ⟨n, n', h0, h1, -⟩ | ⟨ep, c, h0, h1⟩ | ⟨t, t', h0, h1, r⟩
  · rw [e]
  · rw [h0, h1]
  · rw [h0, h1]
  · rw [h0, h1]; exact congrArg some (hf t t' r)

/-- The re-sort reads every thread field a ring-link rewrite keeps as the plain
priority write does. -/
theorem reprioritiseThread_getTcb_map {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (p : SeLe4n.Priority) (hInv : st.objects.invExt) (f : TCB → α)
    (hf : ∀ t t', tcbNtfnLinkRewrite t' t → f t' = f t) (y : SeLe4n.ThreadId) :
    ((reprioritiseThread st tid tcb p).getTcb? y).map f =
      ((updatePrioritySource st tid tcb p).getTcb? y).map f :=
  ringRewriteReach.getTcb_map (reprioritiseThread_reach st tid tcb p hInv) f hf y

/-- A notification stored over a notification moves no thread's ring fields. -/
theorem ringFieldsAgree_insert_notification {o : ObjectStore} {n : SeLe4n.ObjId}
    {notif notif' : Notification} (hO : o[n]? = some (.notification notif)) (hInv : o.invExt) :
    WaitRing.RingFieldsAgree o (o.insert n (.notification notif')) := by
  intro k
  by_cases hk : k = n
  · subst hk
    exact .inl ⟨fun t e => (by rw [hO] at e; cases e),
      fun t e => (by rw [ObjectStore.getElem?_insert_self _ _ _ hInv] at e; cases e)⟩
  · rw [ObjectStore.getElem?_insert_ne _ _ hk hInv]
    cases h : o[k]? with
    | none => exact .inl ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
    | some x =>
      cases x
      case tcb t => exact .inr ⟨t, t, rfl, rfl, WaitRing.RingFieldsKept.refl t⟩
      all_goals exact .inl ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩

/-- An endpoint stored over an endpoint moves no thread's ring fields. -/
theorem ringFieldsAgree_insert_endpoint {o : ObjectStore} {e : SeLe4n.ObjId}
    {ep ep' : Endpoint} (hO : o[e]? = some (.endpoint ep)) (hInv : o.invExt) :
    WaitRing.RingFieldsAgree o (o.insert e (.endpoint ep')) := by
  intro k
  by_cases hk : k = e
  · subst hk
    exact .inl ⟨fun t h => (by rw [hO] at h; cases h),
      fun t h => (by rw [ObjectStore.getElem?_insert_self _ _ _ hInv] at h; cases h)⟩
  · rw [ObjectStore.getElem?_insert_ne _ _ hk hInv]
    cases h : o[k]? with
    | none => exact .inl ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    | some x =>
      cases x
      case tcb t => exact .inr ⟨t, t, rfl, rfl, WaitRing.RingFieldsKept.refl t⟩
      all_goals exact .inl ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- WS-WQ WQ3.3: a store of a non-TCB object over a non-TCB object changes no
thread's link word. -/
theorem tcbWordAt_insert_notTcb {o : ObjectStore} {e : SeLe4n.ObjId} {x y : KernelObject}
    (hO : o[e]? = some x) (hx : ∀ t, x ≠ .tcb t) (hy : ∀ t, y ≠ .tcb t) (hInv : o.invExt)
    (f : TCB → UInt64) (w : WaitRing.Word) :
    WaitRing.tcbWordAt (o.insert e y) f w = WaitRing.tcbWordAt o f w := by
  unfold WaitRing.tcbWordAt
  by_cases hk : WaitRing.keyOf w = e
  · rw [hk, ObjectStore.getElem?_insert_self _ _ _ hInv, hO]
    cases y <;> cases x <;> first | rfl | exact absurd rfl (hy _) | exact absurd rfl (hx _)
  · rw [ObjectStore.getElem?_insert_ne _ _ hk hInv]

end SeLe4n.Kernel.SchedContext.PriorityManagement
