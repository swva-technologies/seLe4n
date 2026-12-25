-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Invariant.Defs

/-!
# The notification rings' consistency, by the objects a step writes

WS-ZA ZA4.4, WS-WQ.  A notification's waiters are a ring through their TCBs
(`notificationRing`), and `notificationWaiterConsistent` says each ring holds
exactly the threads blocked on its notification.  A ring reads, of each member,
its IPC state, its four wait-queue links and its priority
(`WaitRing.SameRingFields`), and of the notification its first waiter's word.
Every step that touches a ring is one of three shapes, each stated here over
the objects it leaves behind rather than over the operation that wrote them, so
the live, per-core and cleanup forms all discharge through the same theorem:

* a frame — every member keeps what its ring reads, and no thread joins
  (`notificationWaiterConsistent_of_ringFrame` and its corollaries);
* a removal of one waiter from anywhere in its ring
  (`notificationWaiterConsistent_of_ringRemove`: a signal's wake, a cancel);
* an insertion of one waiter in priority order
  (`notificationWaiterConsistent_of_ringInsert`: a wait's block).

The removal and the insertion write links only at the ring's own members and
the newcomer (`WaitRing.removeLinks_get_of_not_mem`,
`WaitRing.insertLinks_get_of_not_mem`), so every other ring is framed.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- A TCB read through an agreement off the run-queue fields keeps its IPC
state and everything its ring reads. -/
theorem tcb_ring_of_map_withoutRunLinks {a b : Option KernelObject} {t : TCB}
    (h : a.map KernelObject.withoutRunLinks = b.map KernelObject.withoutRunLinks)
    (hb : b = some (.tcb t)) :
    ∃ t', a = some (.tcb t') ∧ t'.ipcState = t.ipcState ∧ WaitRing.SameRingFields t' t := by
  obtain ⟨t', ha, e⟩ := KernelObject.map_withoutRunLinks_tcb h hb
  exact ⟨t', ha, TCB.proj_eq_of_withoutRunLinks_eq (·.ipcState) e,
    TCB.proj_eq_of_withoutRunLinks_eq (·.waitNextCode) e,
    TCB.proj_eq_of_withoutRunLinks_eq (·.waitPrevCode) e,
    TCB.proj_eq_of_withoutRunLinks_eq (·.runLeadNextCode) e,
    TCB.proj_eq_of_withoutRunLinks_eq (·.runLeadPrevCode) e,
    TCB.proj_eq_of_withoutRunLinks_eq (·.priority) e⟩

theorem WaitRing.SameRingFields.refl (t : TCB) : WaitRing.SameRingFields t t :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem WaitRing.SameRingFields.trans {a b c : TCB} (h1 : WaitRing.SameRingFields a b)
    (h2 : WaitRing.SameRingFields b c) : WaitRing.SameRingFields a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h1.2.2.2.2.trans h2.2.2.2.2⟩

/-- A link rewrite keeps a TCB's IPC state. -/
theorem tcbNtfnLinkRewrite.ipcState {a b : TCB} (h : tcbNtfnLinkRewrite a b) :
    a.ipcState = b.ipcState := by
  obtain ⟨_, _, _, _, rfl⟩ := h; rfl

/-- A notification's first waiter's word is read off its first waiter. -/
theorem Notification.waitHeadCode_congr {n n' : Notification} (h : n'.waitHead = n.waitHead) :
    n'.waitHeadCode = n.waitHeadCode := by
  rw [← Notification.linkCode_waitHead, ← Notification.linkCode_waitHead n, h]

/-- **One ring carried across a step**: the notification keeps its first
waiter's word, every member keeps its IPC state and what its ring reads, and a
thread blocked on the notification after was blocked on it before. -/
theorem notificationRing.transfer {st st' : SystemState} {oid : SeLe4n.ObjId}
    {n n' : Notification} {q : List WaitRing.Word} (hq : notificationRing st oid n q)
    (hH : n'.waitHeadCode = n.waitHeadCode)
    (hFwd : ∀ x ∈ q, ∀ ty, st.objects[WaitRing.keyOf x]? = some (.tcb ty) →
      ∃ tx, st'.objects[WaitRing.keyOf x]? = some (.tcb tx) ∧ tx.ipcState = ty.ipcState ∧
        WaitRing.SameRingFields tx ty)
    (hBwd : ∀ x tx, st'.objects[WaitRing.keyOf x]? = some (.tcb tx) →
      tx.ipcState = .blockedOnNotification oid →
      ∃ ty, st.objects[WaitRing.keyOf x]? = some (.tcb ty) ∧
        ty.ipcState = .blockedOnNotification oid) :
    notificationRing st' oid n' q := by
  refine ⟨?_, fun x => ⟨fun hx => ?_, fun ⟨tx, hTx, hBx⟩ => (hq.2 x).mpr (hBwd x tx hTx hBx)⟩⟩
  · rw [hH]
    exact hq.1.view_ringFields (fun x hx => hq.live hx) fun x hx ty hy =>
      let ⟨tx, hTx, _, hS⟩ := hFwd x hx ty hy
      ⟨tx, hTx, hS⟩
  · obtain ⟨ty, hTy, hBy⟩ := (hq.2 x).mp hx
    obtain ⟨tx, hTx, hI, _⟩ := hFwd x hx ty hTy
    exact ⟨tx, hTx, hI.trans hBy⟩

/-- **The ring frame.**  Each notification after the step stood before with the
same first waiter; a thread blocked on a notification before is a TCB blocked
on it after with the same ring fields, and one blocked after was blocked on it
before; a notification a blocked thread names is still a notification. -/
theorem notificationWaiterConsistent_of_ringFrame {st st' : SystemState}
    (hInv : notificationWaiterConsistent st)
    (hNtfnBack : ∀ (k : SeLe4n.ObjId) (n' : Notification),
      st'.objects[k]? = some (.notification n') →
      ∃ n, st.objects[k]? = some (.notification n) ∧ n'.waitHeadCode = n.waitHeadCode)
    (hNtfnFwd : ∀ (k : SeLe4n.ObjId) (n : Notification) (tid : SeLe4n.ThreadId) (tcb : TCB),
      st.objects[k]? = some (.notification n) → st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.ipcState = .blockedOnNotification k → ∃ n', st'.objects[k]? = some (.notification n'))
    (hFwd : ∀ (tid : SeLe4n.ThreadId) (ty : TCB) (oid : SeLe4n.ObjId),
      st.objects[tid.toObjId]? = some (.tcb ty) → ty.ipcState = .blockedOnNotification oid →
      ∃ tx, st'.objects[tid.toObjId]? = some (.tcb tx) ∧ tx.ipcState = ty.ipcState ∧
        WaitRing.SameRingFields tx ty)
    (hBwd : ∀ (tid : SeLe4n.ThreadId) (tx : TCB) (oid : SeLe4n.ObjId),
      st'.objects[tid.toObjId]? = some (.tcb tx) → tx.ipcState = .blockedOnNotification oid →
      ∃ ty, st.objects[tid.toObjId]? = some (.tcb ty) ∧
        ty.ipcState = .blockedOnNotification oid)
    (hOff : ∀ (tid : SeLe4n.ThreadId) (tx : TCB), st'.objects[tid.toObjId]? = some (.tcb tx) →
      (∀ oid, tx.ipcState ≠ .blockedOnNotification oid) →
      (tx.waitPrevCode = 0 ∧ tx.waitNextCode = 0) ∨
        ∃ ty, st.objects[tid.toObjId]? = some (.tcb ty) ∧
          (∀ oid, ty.ipcState ≠ .blockedOnNotification oid) ∧
          tx.waitPrevCode = ty.waitPrevCode ∧ tx.waitNextCode = ty.waitNextCode) :
    notificationWaiterConsistent st' := by
  refine ⟨fun oid n' hN' => ?_, fun tid tcb oid hT hB => ?_, fun tid tx hT hNB => ?_⟩
  · obtain ⟨n, hN, hH⟩ := hNtfnBack oid n' hN'
    obtain ⟨q, hq⟩ := hInv.1 oid n hN
    refine ⟨q, hq.transfer hH (fun x hx ty hy => ?_) fun x tx hx hb => hBwd ⟨x⟩ tx oid hx hb⟩
    obtain ⟨ty', hTy', hBy'⟩ := (hq.2 x).mp hx
    rw [hy] at hTy'; cases hTy'
    exact hFwd ⟨x⟩ ty oid hy hBy'
  · obtain ⟨ty, hTy, hBy⟩ := hBwd tid tcb oid hT hB
    obtain ⟨n, hN⟩ := hInv.2.1 tid ty oid hTy hBy
    exact hNtfnFwd oid n tid ty hN hTy hBy
  · rcases hOff tid tx hT hNB with h0 | ⟨ty, hTy, hNBy, hP, hN⟩
    · exact h0
    · obtain ⟨hP0, hN0⟩ := hInv.offRing hTy hNBy
      exact ⟨hP.trans hP0, hN.trans hN0⟩

/-- The frame: a step that changes no notification, keeps every notification a
blocked thread names, and changes no TCB blocked on a notification, before or
after, keeps the rings. -/
theorem notificationWaiterConsistent_frame {st st' : SystemState}
    (hInv : notificationWaiterConsistent st)
    (hNtfnBack : ∀ (noid : SeLe4n.ObjId) (ntfn : Notification),
      st'.objects[noid]? = some (.notification ntfn) →
      st.objects[noid]? = some (.notification ntfn))
    (hNtfnFwd : ∀ (noid : SeLe4n.ObjId) (ntfn : Notification) (tid : SeLe4n.ThreadId) (tcb : TCB),
      st.objects[noid]? = some (.notification ntfn) →
      st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.ipcState = .blockedOnNotification noid →
      st'.objects[noid]? = some (.notification ntfn))
    (hBlockedPre : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (oid : SeLe4n.ObjId),
      st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.ipcState = .blockedOnNotification oid →
      st'.objects[tid.toObjId]? = st.objects[tid.toObjId]?)
    (hBlockedPost : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (oid : SeLe4n.ObjId),
      st'.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.ipcState = .blockedOnNotification oid →
      st'.objects[tid.toObjId]? = st.objects[tid.toObjId]?)
    (hUnblocked : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
      st'.objects[tid.toObjId]? = some (.tcb tcb) →
      (∀ oid, tcb.ipcState ≠ .blockedOnNotification oid) →
      st'.objects[tid.toObjId]? = st.objects[tid.toObjId]? ∨
        (tcb.waitPrevCode = 0 ∧ tcb.waitNextCode = 0)) :
    notificationWaiterConsistent st' :=
  notificationWaiterConsistent_of_ringFrame hInv
    (fun k n hN => ⟨n, hNtfnBack k n hN, rfl⟩)
    (fun k n tid tcb hN hT hB => ⟨n, hNtfnFwd k n tid tcb hN hT hB⟩)
    (fun tid ty oid hT hB => ⟨ty, (hBlockedPre tid ty oid hT hB).trans hT, rfl, .refl ty⟩)
    (fun tid tx oid hT hB => ⟨tx, (hBlockedPost tid tx oid hT hB).symm.trans hT, hB⟩)
    (fun tid tx hT hNB => (hUnblocked tid tx hT hNB).elim
      (fun e => .inr ⟨tx, e.symm.trans hT, hNB, rfl, rfl⟩) .inl)

/-- WS-ZA ZA4.5: a step that writes nothing but run-queue fields keeps the
rings — every one reads notifications and the TCBs' IPC state, wait-queue links
and priority, none of which a run-queue write touches. -/
theorem notificationWaiterConsistent_of_objectsAgreeOffRunLinks {st st' : SystemState}
    (h : st'.objectsAgreeOffRunLinks st) (hInv : notificationWaiterConsistent st) :
    notificationWaiterConsistent st' :=
  notificationWaiterConsistent_of_ringFrame hInv
    (fun _ n hN => ⟨n, h.get_notification_iff.mp hN, rfl⟩)
    (fun _ n _ _ hN _ _ => ⟨n, h.get_notification_iff.mpr hN⟩)
    (fun tid _ _ hT _ => tcb_ring_of_map_withoutRunLinks (h tid.toObjId) hT)
    (fun tid _ _ hT hB =>
      let ⟨ty, hTy, hI, _⟩ := tcb_ring_of_map_withoutRunLinks (h tid.toObjId).symm hT
      ⟨ty, hTy, hI.trans hB⟩)
    (fun tid _ hT hNB =>
      let ⟨ty, hTy, hI, hS⟩ := tcb_ring_of_map_withoutRunLinks (h tid.toObjId).symm hT
      .inr ⟨ty, hTy, fun o e => hNB o (hI.symm.trans e), hS.2.1.symm, hS.1.symm⟩)

/-- One object written, at a key that holds a TCB blocked on no notification
before the write and after it: the rings are untouched. -/
theorem notificationWaiterConsistent_of_unblocked_tcb_write {st st' : SystemState}
    {tid : SeLe4n.ThreadId}
    (hInv : notificationWaiterConsistent st)
    (hPre : ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) ∧
      ∀ oid, tcb.ipcState ≠ .blockedOnNotification oid)
    (hPost : ∃ tcb, st'.objects[tid.toObjId]? = some (.tcb tcb) ∧
      ∀ oid, tcb.ipcState ≠ .blockedOnNotification oid)
    (hLinks : ∀ t0 t1, st.objects[tid.toObjId]? = some (.tcb t0) →
      st'.objects[tid.toObjId]? = some (.tcb t1) →
      t1.waitPrevCode = t0.waitPrevCode ∧ t1.waitNextCode = t0.waitNextCode)
    (hOther : ∀ x, x ≠ tid.toObjId → st'.objects[x]? = st.objects[x]?) :
    notificationWaiterConsistent st' := by
  obtain ⟨t0, hT0, hNB0⟩ := hPre
  obtain ⟨t1, hT1, hNB1⟩ := hPost
  refine notificationWaiterConsistent_frame hInv ?_ ?_ ?_ ?_ ?_
  · intro noid ntfn hN
    by_cases h : noid = tid.toObjId
    · subst h; rw [hT1] at hN; cases hN
    · rwa [hOther noid h] at hN
  · intro noid ntfn _ _ hN _ _
    by_cases h : noid = tid.toObjId
    · subst h; rw [hT0] at hN; cases hN
    · rwa [hOther noid h]
  · intro x tcb oid hT hB
    by_cases h : x.toObjId = tid.toObjId
    · rw [h, hT0] at hT; cases hT; exact absurd hB (hNB0 oid)
    · exact hOther _ h
  · intro x tcb oid hT hB
    by_cases h : x.toObjId = tid.toObjId
    · rw [h, hT1] at hT; cases hT; exact absurd hB (hNB1 oid)
    · exact hOther _ h
  · intro x tcb hT _
    by_cases h : x.toObjId = tid.toObjId
    · rw [h, hT1] at hT; cases hT
      obtain ⟨hP, hN⟩ := hLinks t0 t1 hT0 hT1
      obtain ⟨hP0, hN0⟩ := hInv.offRing hT0 hNB0
      exact .inr ⟨hP.trans hP0, hN.trans hN0⟩
    · exact .inl (hOther _ h)

/-- A notification rewritten with the same first waiter, and nothing else
changed (`notificationSignal`'s merge, `notificationWait` consuming a badge):
the rings are untouched. -/
theorem notificationWaiterConsistent_of_queueEnds_write {st st' : SystemState}
    {nid : SeLe4n.ObjId} {ntfn n' : Notification}
    (hInv : notificationWaiterConsistent st)
    (hN : st.objects[nid]? = some (.notification ntfn))
    (hPostN : st'.objects[nid]? = some (.notification n'))
    (hH : n'.waitHead = ntfn.waitHead)
    (hO : ∀ x, x ≠ nid → st'.objects[x]? = st.objects[x]?) :
    notificationWaiterConsistent st' := by
  have hTcb : ∀ (x : SeLe4n.ObjId) (t : TCB), st.objects[x]? = some (.tcb t) → x ≠ nid :=
    fun x t hx e => by rw [e, hN] at hx; cases hx
  have hTcb' : ∀ (x : SeLe4n.ObjId) (t : TCB), st'.objects[x]? = some (.tcb t) → x ≠ nid :=
    fun x t hx e => by rw [e, hPostN] at hx; cases hx
  refine notificationWaiterConsistent_of_ringFrame hInv (fun k n hk => ?_) (fun k n _ _ hk _ _ => ?_)
    (fun tid ty _ hT _ => ⟨ty, by rw [hO _ (hTcb _ _ hT)]; exact hT, rfl, .refl ty⟩)
    (fun tid tx _ hT hB => ⟨tx, by rw [← hO _ (hTcb' _ _ hT)]; exact hT, hB⟩)
    (fun tid tx hT hNB => .inr ⟨tx, by rw [← hO _ (hTcb' _ _ hT)]; exact hT, hNB, rfl, rfl⟩)
  · by_cases e : k = nid
    · subst e; rw [hPostN] at hk; cases hk
      exact ⟨ntfn, hN, Notification.waitHeadCode_congr hH⟩
    · exact ⟨n, by rw [← hO k e]; exact hk, rfl⟩
  · by_cases e : k = nid
    · subst e; exact ⟨n', hPostN⟩
    · exact ⟨n, by rw [hO k e]; exact hk⟩

/-- A well-formed notification holding a pending badge has no waiters. -/
theorem notificationQueueWellFormed_waitHead_of_pendingBadge {ntfn : Notification}
    {b : SeLe4n.Badge} (hWF : notificationQueueWellFormed ntfn)
    (hB : ntfn.pendingBadge = some b) : ntfn.waitHead = none := by
  unfold notificationQueueWellFormed at hWF
  cases hs : ntfn.state <;> rw [hs] at hWF <;> simp_all

/-- **The notification-blocking frame**: notifications unchanged, and every TCB,
read in either direction, is blocked on the same notifications, and read
forward keeps what a ring reads of it.  The rings read a thread's IPC state
only through "blocked on this notification", so a step may move a thread
between states the rings do not name — a reply-blocked caller made `.ready` —
and keep them consistent whichever threads it writes. -/
theorem notificationWaiterConsistent_of_ntfnBlockFrame {st st' : SystemState}
    (hInv : notificationWaiterConsistent st)
    (hNtfnBack : ∀ (k : SeLe4n.ObjId) (n : Notification),
      st'.objects[k]? = some (.notification n) → st.objects[k]? = some (.notification n))
    (hNtfnFwd : ∀ (k : SeLe4n.ObjId) (n : Notification),
      st.objects[k]? = some (.notification n) → st'.objects[k]? = some (.notification n))
    (hFwd : ∀ (k : SeLe4n.ObjId) (ty : TCB), st.objects[k]? = some (.tcb ty) →
      ∃ tx, st'.objects[k]? = some (.tcb tx) ∧
        (∀ o, tx.ipcState = .blockedOnNotification o ↔ ty.ipcState = .blockedOnNotification o) ∧
        WaitRing.SameRingFields tx ty)
    (hBwd : ∀ (k : SeLe4n.ObjId) (tx : TCB), st'.objects[k]? = some (.tcb tx) →
      ∃ ty, st.objects[k]? = some (.tcb ty) ∧
        (∀ o, tx.ipcState = .blockedOnNotification o ↔ ty.ipcState = .blockedOnNotification o) ∧
        tx.waitPrevCode = ty.waitPrevCode ∧ tx.waitNextCode = ty.waitNextCode) :
    notificationWaiterConsistent st' :=
  notificationWaiterConsistent_of_ringFrame hInv
    (fun k n hN => ⟨n, hNtfnBack k n hN, rfl⟩)
    (fun k n _ _ hN _ _ => ⟨n, hNtfnFwd k n hN⟩)
    (fun _ ty _ hT hB =>
      let ⟨tx, hTx, hI, hS⟩ := hFwd _ ty hT
      ⟨tx, hTx, ((hI _).mpr hB).trans hB.symm, hS⟩)
    (fun _ tx _ hT hB =>
      let ⟨ty, hTy, hI, _⟩ := hBwd _ tx hT
      ⟨ty, hTy, (hI _).mp hB⟩)
    (fun _ tx hT hNB =>
      let ⟨ty, hTy, hI, hP, hN⟩ := hBwd _ tx hT
      .inr ⟨ty, hTy, fun o e => hNB o ((hI o).mpr e), hP, hN⟩)

/-- The field frame: notifications unchanged, and every TCB, read in either
direction, keeps its IPC state, and read forward keeps what a ring reads of it.
A step that rewrites only fields the rings do not read (a reply link, a
scheduling binding) keeps them consistent whichever threads it writes
(`notificationWaiterConsistent_of_ntfnBlockFrame`, the IPC state kept
outright). -/
theorem notificationWaiterConsistent_of_tcbLinkFrame {st st' : SystemState}
    (hInv : notificationWaiterConsistent st)
    (hNtfnBack : ∀ (k : SeLe4n.ObjId) (n : Notification),
      st'.objects[k]? = some (.notification n) → st.objects[k]? = some (.notification n))
    (hNtfnFwd : ∀ (k : SeLe4n.ObjId) (n : Notification),
      st.objects[k]? = some (.notification n) → st'.objects[k]? = some (.notification n))
    (hFwd : ∀ (k : SeLe4n.ObjId) (ty : TCB), st.objects[k]? = some (.tcb ty) →
      ∃ tx, st'.objects[k]? = some (.tcb tx) ∧ tx.ipcState = ty.ipcState ∧
        WaitRing.SameRingFields tx ty)
    (hBwd : ∀ (k : SeLe4n.ObjId) (tx : TCB), st'.objects[k]? = some (.tcb tx) →
      ∃ ty, st.objects[k]? = some (.tcb ty) ∧ tx.ipcState = ty.ipcState ∧
        tx.waitPrevCode = ty.waitPrevCode ∧ tx.waitNextCode = ty.waitNextCode) :
    notificationWaiterConsistent st' :=
  notificationWaiterConsistent_of_ntfnBlockFrame hInv hNtfnBack hNtfnFwd
    (fun k ty hy => let ⟨tx, hx, hI, hS⟩ := hFwd k ty hy
      ⟨tx, hx, fun _ => by rw [hI], hS⟩)
    (fun k tx hx => let ⟨ty, hy, hI, hP, hN⟩ := hBwd k tx hx
      ⟨ty, hy, fun _ => by rw [hI], hP, hN⟩)

/-- The rings read the object store and nothing else. -/
theorem notificationWaiterConsistent_of_objects_eq {st st' : SystemState}
    (h : st'.objects = st.objects) (hInv : notificationWaiterConsistent st) :
    notificationWaiterConsistent st' :=
  notificationWaiterConsistent_frame hInv (fun _ _ hN => by rwa [h] at hN)
    (fun _ _ _ _ hN _ _ => by rwa [h]) (fun _ _ _ _ _ => by rw [h]) (fun _ _ _ _ _ => by rw [h])
    (fun _ _ _ _ => .inl (by rw [h]))

/-- Two keys of TCB words are one key exactly when the words are one. -/
theorem WaitRing.keyOf_eq_toObjId {x : WaitRing.Word} {t : SeLe4n.ThreadId}
    (h : WaitRing.keyOf x = t.toObjId) : x = t.word :=
  congrArg SeLe4n.ObjId.word h

/-- **A waiter leaves its ring** (a signal's wake, a cancel; seL4's
`tcbEPDequeue`).  `t`, blocked on `nid`, is unlinked from wherever it waits
(`WaitRing.removeLinks`), the notification takes the ring's new first waiter
(`WaitRing.removeHead`), `t` is blocked on no notification after, and every
other object agrees, off its run-queue fields, with the unlinked store. -/
theorem notificationWaiterConsistent_of_ringRemove {st st' : SystemState}
    {nid : SeLe4n.ObjId} {ntfn n' : Notification} {t : SeLe4n.ThreadId} {tt : TCB}
    (hInv : notificationWaiterConsistent st)
    (hN : st.objects[nid]? = some (.notification ntfn))
    (hT : st.objects[t.toObjId]? = some (.tcb tt))
    (hB : tt.ipcState = .blockedOnNotification nid)
    (hPostN : st'.objects[nid]? = some (.notification n'))
    (hH : n'.waitHeadCode = WaitRing.removeHead st.objects ntfn.waitHeadCode t.word)
    (hPostT : ∃ t', st'.objects[t.toObjId]? = some (.tcb t') ∧
      (∀ oid, t'.ipcState ≠ .blockedOnNotification oid) ∧
      t'.waitPrevCode = 0 ∧ t'.waitNextCode = 0)
    (hPostO : ∀ x, x ≠ nid → x ≠ t.toObjId →
      (st'.objects[x]?).map KernelObject.withoutRunLinks =
        ((WaitRing.removeLinks st.objects ntfn.waitHeadCode t.word)[x]?).map
          KernelObject.withoutRunLinks) :
    notificationWaiterConsistent st' := by
  obtain ⟨t', hT', hNB', hP0', hN0'⟩ := hPostT
  have hL := WaitRing.LinkRewrite.removeLinks st.objects ntfn.waitHeadCode t.word
  obtain ⟨q, hq⟩ := hInv.1 nid ntfn hN
  have htq : t.word ∈ q := hq.mem_of_blocked hT hB
  have hlive : ∀ x ∈ q, WaitRing.Live st.objects x := fun x hx => hq.live hx
  obtain ⟨l1, l2, hqe, hI1⟩ := WaitRing.remove_inv hq.1 hlive htq
  have hfoot : ∀ y, y ∉ q →
      (WaitRing.removeLinks st.objects ntfn.waitHeadCode t.word)[WaitRing.keyOf y]? =
        st.objects[WaitRing.keyOf y]? := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0; exact WaitRing.removeLinks_get_zero _ _ _
    · exact WaitRing.removeLinks_get_of_not_mem hq.1 hlive htq hy hy0
  have hlive1 : ∀ x ∈ q, WaitRing.Live (WaitRing.removeLinks st.objects ntfn.waitHeadCode t.word) x :=
    fun x hx => WaitRing.live_removeLinks.mpr (hlive x hx)
  generalize WaitRing.removeLinks st.objects ntfn.waitHeadCode t.word = o₁ at hL hI1 hfoot hPostO hlive1
  -- keys that hold TCBs are neither the notification's nor, after, `t`'s
  have hNid : ∀ {k : SeLe4n.ObjId} {x : TCB}, st.objects[k]? = some (.tcb x) → k ≠ nid :=
    fun hk e => by rw [e, hN] at hk; cases hk
  have hNid' : ∀ {k : SeLe4n.ObjId} {x : TCB}, st'.objects[k]? = some (.tcb x) → k ≠ nid :=
    fun hk e => by rw [e, hPostN] at hk; cases hk
  -- a thread blocked after was blocked on the same notification before, and is not `t`
  have back : ∀ (x : WaitRing.Word) (tx : TCB) (oid : SeLe4n.ObjId),
      st'.objects[WaitRing.keyOf x]? = some (.tcb tx) → tx.ipcState = .blockedOnNotification oid →
      x ≠ t.word ∧ ∃ ty, st.objects[WaitRing.keyOf x]? = some (.tcb ty) ∧
        ty.ipcState = .blockedOnNotification oid := by
    intro x tx oid hx hb
    have hxt : WaitRing.keyOf x ≠ t.toObjId := by
      intro e; rw [e, hT'] at hx; cases hx; exact hNB' oid hb
    obtain ⟨t1, h1, hI1', _⟩ := tcb_ring_of_map_withoutRunLinks (hPostO _ (hNid' hx) hxt).symm hx
    obtain ⟨t0, h0, r⟩ := hL.tcb_bwd h1
    exact ⟨fun e => hxt (by rw [e]; rfl), t0, h0, ((tcbNtfnLinkRewrite.ipcState r).symm.trans hI1').trans hb⟩
  -- a thread blocked before, other than `t`, keeps its state and ring fields
  -- wherever the unlinking kept its object
  have fwd : ∀ (x : WaitRing.Word) (ty t1 : TCB), x ≠ t.word →
      st.objects[WaitRing.keyOf x]? = some (.tcb ty) → o₁[WaitRing.keyOf x]? = some (.tcb t1) →
      ∃ tx, st'.objects[WaitRing.keyOf x]? = some (.tcb tx) ∧ tx.ipcState = t1.ipcState ∧
        WaitRing.SameRingFields tx t1 := by
    intro x ty t1 hxt hy h1
    exact tcb_ring_of_map_withoutRunLinks (hPostO _ (hNid hy) fun e => hxt
      (WaitRing.keyOf_eq_toObjId e)) h1
  have hnd := hq.1.nodup
  rw [hqe] at hnd
  have htl : t.word ∉ l1 ++ l2 := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact (List.nodup_append.mp hnd).2.2 _ h _ (by simp) rfl
    · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 h
  have hsub : ∀ x ∈ l1 ++ l2, x ∈ q := by
    intro x hx; rw [hqe]; simp only [List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  refine ⟨fun oid n2 hN2 => ?_, fun tid tcb oid hTt hBt => ?_, fun tid tx hTx hNBx => ?_⟩
  · by_cases e : oid = nid
    · subst oid; rw [hPostN] at hN2; cases hN2
      refine ⟨l1 ++ l2, ?_, fun x => ⟨fun hx => ?_, fun ⟨tx, hTx, hBx⟩ => ?_⟩⟩
      · rw [hH]
        refine hI1.view_ringFields (fun x hx => hlive1 x (hsub x hx)) (fun x hx t1 h1 => ?_)
        obtain ⟨ty, hy⟩ := (hlive x (hsub x hx)).2
        obtain ⟨tx, hTx, _, hS⟩ := fwd x ty t1 (fun e => htl (e ▸ hx)) hy h1
        exact ⟨tx, hTx, hS⟩
      · obtain ⟨ty, hy, hby⟩ := (hq.2 x).mp (hsub x hx)
        obtain ⟨t1, h1, r⟩ := hL.tcb_fwd hy
        obtain ⟨tx, hTx, hI, _⟩ := fwd x ty t1 (fun e => htl (e ▸ hx)) hy h1
        exact ⟨tx, hTx, hI.trans ((tcbNtfnLinkRewrite.ipcState r).trans hby)⟩
      · obtain ⟨hxt, ty, hy, hby⟩ := back x tx nid hTx hBx
        have hx := (hq.2 x).mpr ⟨ty, hy, hby⟩
        rw [hqe] at hx
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with h | h | h
        · exact Or.inl h
        · exact absurd h hxt
        · exact Or.inr h
    · have hoT : oid ≠ t.toObjId := fun e' => by rw [e', hT'] at hN2; cases hN2
      have hO1 : o₁[oid]? = some (.notification n2) :=
        KernelObject.map_withoutRunLinks_of_not_tcb (hPostO oid e hoT).symm hN2
          (fun _ h => KernelObject.noConfusion h)
      have hS0 : st.objects[oid]? = some (.notification n2) := by
        rcases hL.2.2 oid with h | ⟨t0, t1, _, h1, _⟩
        · rw [← h]; exact hO1
        · rw [hO1] at h1; cases h1
      obtain ⟨q2, hq2⟩ := hInv.1 oid n2 hS0
      refine ⟨q2, hq2.transfer rfl (fun x hx ty hy => ?_) fun x tx hx hb => (back x tx oid hx hb).2⟩
      obtain ⟨ty', hy', hby⟩ := (hq2.2 x).mp hx
      rw [hy] at hy'; cases hy'
      have hxq : x ∉ q := fun h => by
        obtain ⟨tz, hz, hbz⟩ := (hq.2 x).mp h
        rw [hy] at hz; cases hz
        exact e (ThreadIpcState.blockedOnNotification.inj (hby.symm.trans hbz))
      have h1 : o₁[WaitRing.keyOf x]? = some (.tcb ty) :=
        (hfoot x hxq).trans hy
      exact fwd x ty ty (fun h => hxq (h ▸ htq)) hy h1
  · obtain ⟨_, ty, hy, hby⟩ := back tid.word tcb oid hTt hBt
    obtain ⟨n, hn⟩ := hInv.2.1 tid ty oid hy hby
    by_cases e : oid = nid
    · subst oid; exact ⟨n', hPostN⟩
    · have hoT : oid ≠ t.toObjId := fun e' => by rw [e', hT] at hn; cases hn
      have hO1 : o₁[oid]? = st.objects[oid]? := hL.non_tcb fun x h => by rw [hn] at h; cases h
      exact ⟨n, KernelObject.map_withoutRunLinks_of_not_tcb (hPostO oid e hoT) (by rw [hO1, hn])
        (fun _ h => KernelObject.noConfusion h)⟩
  · -- a thread waiting nowhere after holds no link: `t` had its own cleared, and
    -- any other was off every ring before and kept its links
    by_cases e : tid.toObjId = t.toObjId
    · rw [e, hT'] at hTx; cases hTx; exact ⟨hP0', hN0'⟩
    · obtain ⟨t1, h1, hI1', hS1⟩ :=
        tcb_ring_of_map_withoutRunLinks (hPostO _ (hNid' hTx) e).symm hTx
      by_cases hm : tid.word ∈ q
      · obtain ⟨ty, hy, hby⟩ := (hq.2 _).mp hm
        obtain ⟨t1', h1', r⟩ := hL.tcb_fwd hy
        have h1k : o₁[WaitRing.keyOf tid.word]? = some (.tcb t1) := h1
        rw [h1k] at h1'; cases h1'
        exact absurd (hI1'.symm.trans ((tcbNtfnLinkRewrite.ipcState r).trans hby)) (hNBx nid)
      · have h0 : st.objects[tid.toObjId]? = some (.tcb t1) := (hfoot _ hm).symm.trans h1
        obtain ⟨hP, hN⟩ := hInv.offRing h0 (fun o e' => hNBx o (hI1'.symm.trans e'))
        exact ⟨hS1.2.1.symm.trans hP, hS1.1.symm.trans hN⟩

/-- **A waiter joins a ring in priority order** (a wait's block; seL4 MCS's
`tcbEPAppend` of an ordered queue).  `w`, blocked on no notification before,
is parked: `stP` holds the notification with the ring's first waiter once `w`
has joined (`WaitRing.headAfterInsert`), `w` blocked on it with its ring fields
kept, and every other object as before off its run-queue fields.  Then `w` is
linked in behind every waiter of its priority or higher
(`WaitRing.insertLinks`). -/
theorem notificationWaiterConsistent_of_ringInsert {st stP st' : SystemState}
    {nid : SeLe4n.ObjId} {ntfn n' : Notification} {w : SeLe4n.ThreadId} {wt : TCB}
    (hInv : notificationWaiterConsistent st)
    (hN : st.objects[nid]? = some (.notification ntfn))
    (hW : st.objects[w.toObjId]? = some (.tcb wt)) (hw0 : w.word ≠ 0)
    (hWNB : ∀ oid, wt.ipcState ≠ .blockedOnNotification oid)
    (hPN : stP.objects[nid]? = some (.notification n'))
    (hH : n'.waitHeadCode = WaitRing.headAfterInsert st.objects ntfn.waitHeadCode w.word)
    (hPW : ∃ t', stP.objects[w.toObjId]? = some (.tcb t') ∧
      t'.ipcState = .blockedOnNotification nid ∧ WaitRing.SameRingFields t' wt)
    (hPO : ∀ x, x ≠ nid → x ≠ w.toObjId →
      (stP.objects[x]?).map KernelObject.withoutRunLinks =
        (st.objects[x]?).map KernelObject.withoutRunLinks)
    (hO : st'.objects = WaitRing.insertLinks stP.objects ntfn.waitHeadCode w.word
      (WaitRing.insertPoint stP.objects ntfn.waitHeadCode w.word)) :
    notificationWaiterConsistent st' := by
  obtain ⟨tw, hTw, hBw, hSw⟩ := hPW
  obtain ⟨q, hq⟩ := hInv.1 nid ntfn hN
  have hNid : ∀ {k : SeLe4n.ObjId} {x : TCB}, st.objects[k]? = some (.tcb x) → k ≠ nid :=
    fun hk e => by rw [e, hN] at hk; cases hk
  have hNidP : ∀ {k : SeLe4n.ObjId} {x : TCB}, stP.objects[k]? = some (.tcb x) → k ≠ nid :=
    fun hk e => by rw [e, hPN] at hk; cases hk
  have hwq : w.word ∉ q := fun h => by
    obtain ⟨tz, hz, hbz⟩ := (hq.2 w.word).mp h
    have hz' : st.objects[w.toObjId]? = some (.tcb tz) := hz
    rw [hW] at hz'; cases hz'; exact hWNB nid hbz
  -- a thread other than `w` keeps, through the park, its state and ring fields
  have park : ∀ (x : WaitRing.Word) (ty : TCB), x ≠ w.word →
      st.objects[WaitRing.keyOf x]? = some (.tcb ty) →
      ∃ tx, stP.objects[WaitRing.keyOf x]? = some (.tcb tx) ∧ tx.ipcState = ty.ipcState ∧
        WaitRing.SameRingFields tx ty := fun x ty hxw hy =>
    tcb_ring_of_map_withoutRunLinks (hPO _ (hNid hy) fun e => hxw (WaitRing.keyOf_eq_toObjId e)) hy
  have hlive : ∀ x ∈ q, WaitRing.Live st.objects x := fun x hx => hq.live hx
  have hxw : ∀ x ∈ q, x ≠ w.word := fun x hx e => hwq (e ▸ hx)
  have hIP : WaitRing.Inv (WaitRing.view stP.objects ntfn.waitHeadCode) q :=
    hq.1.view_ringFields hlive fun x hx ty hy =>
      let ⟨tx, hTx, _, hS⟩ := park x ty (hxw x hx) hy
      ⟨tx, hTx, hS⟩
  have hliveP : ∀ x ∈ q, WaitRing.Live stP.objects x := fun x hx =>
    let ⟨ty, hy⟩ := (hlive x hx).2
    let ⟨tx, hTx, _⟩ := park x ty (hxw x hx) hy
    ⟨(hlive x hx).1, tx, hTx⟩
  have hTw' : stP.objects[WaitRing.keyOf w.word]? = some (.tcb tw) := hTw
  have hW' : st.objects[WaitRing.keyOf w.word]? = some (.tcb wt) := hW
  obtain ⟨l1, l2, hqe, _, _, hI1⟩ := WaitRing.insert_inv hIP hliveP ⟨hw0, tw, hTw'⟩ hwq
  -- the park read the new first waiter without the walk
  have hHead : WaitRing.insertHead ntfn.waitHeadCode w.word
      (WaitRing.insertPoint stP.objects ntfn.waitHeadCode w.word) = n'.waitHeadCode := by
    rw [WaitRing.insertHead_insertPoint hIP, hH]
    have hpw : WaitRing.prioAt stP.objects w.word = WaitRing.prioAt st.objects w.word := by
      simp only [WaitRing.prioAt, hTw', hW', hSw.2.2.2.2]
    unfold WaitRing.headAfterInsert
    by_cases h0 : ntfn.waitHeadCode = 0
    · simp [h0]
    · have hhq : ntfn.waitHeadCode ∈ q := by
        have hh := hq.head
        cases q with
        | nil => exact absurd hh h0
        | cons a r => simp only [List.headD_cons] at hh; rw [hh]; exact List.mem_cons_self
      obtain ⟨ty, hy⟩ := (hlive _ hhq).2
      obtain ⟨tx, hTx, _, hS⟩ := park _ ty (hxw _ hhq) hy
      have hph : WaitRing.prioAt stP.objects ntfn.waitHeadCode =
          WaitRing.prioAt st.objects ntfn.waitHeadCode := by
        simp only [WaitRing.prioAt, hTx, hy, hS.2.2.2.2]
      rw [hph, hpw]
  have hL := WaitRing.LinkRewrite.insertLinks stP.objects ntfn.waitHeadCode w.word
    (WaitRing.insertPoint stP.objects ntfn.waitHeadCode w.word)
  have hfoot : ∀ y, y ∉ q → y ≠ w.word →
      (WaitRing.insertLinks stP.objects ntfn.waitHeadCode w.word
        (WaitRing.insertPoint stP.objects ntfn.waitHeadCode w.word))[WaitRing.keyOf y]? =
        stP.objects[WaitRing.keyOf y]? := by
    intro y hy hyw
    by_cases hy0 : y = 0
    · subst hy0; exact WaitRing.insertLinks_get_zero _ _ _ _
    · exact WaitRing.insertLinks_get_of_not_mem hIP hliveP hy hyw hy0
  rw [hHead] at hI1
  rw [← hO] at hL hI1 hfoot
  have hNst' : st'.objects[nid]? = some (.notification n') := by
    rw [hL.non_tcb fun x h => by rw [hPN] at h; cases h]; exact hPN
  -- a thread blocked after is `w` on this notification, or was blocked on the same before
  have back : ∀ (x : WaitRing.Word) (tx : TCB) (oid : SeLe4n.ObjId),
      st'.objects[WaitRing.keyOf x]? = some (.tcb tx) → tx.ipcState = .blockedOnNotification oid →
      (x = w.word ∧ oid = nid) ∨ (x ≠ w.word ∧ ∃ ty, st.objects[WaitRing.keyOf x]? = some (.tcb ty) ∧
        ty.ipcState = .blockedOnNotification oid) := by
    intro x tx oid hx hb
    obtain ⟨t1, h1, r⟩ := hL.tcb_bwd hx
    have hb1 : t1.ipcState = .blockedOnNotification oid :=
      (tcbNtfnLinkRewrite.ipcState r).symm.trans hb
    by_cases e : x = w.word
    · subst e; rw [hTw'] at h1; cases h1
      exact Or.inl ⟨rfl, ThreadIpcState.blockedOnNotification.inj (hb1.symm.trans hBw)⟩
    · obtain ⟨ty, hy, hI, _⟩ := tcb_ring_of_map_withoutRunLinks
        (hPO _ (hNidP h1) fun e' => e (WaitRing.keyOf_eq_toObjId e')).symm h1
      exact Or.inr ⟨e, ty, hy, hI.trans hb1⟩
  have hsub : ∀ x ∈ q, x ∈ l1 ++ w.word :: l2 := by
    intro x hx; rw [hqe] at hx; simp only [List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  refine ⟨fun oid n2 hN2 => ?_, fun tid tcb oid hTt hBt => ?_, fun tid tx hTx hNBx => ?_⟩
  · by_cases e : oid = nid
    · subst oid
      rw [hNst'] at hN2; cases hN2
      refine ⟨l1 ++ w.word :: l2, hI1, fun x => ⟨fun hx => ?_, fun ⟨tx, hTx, hBx⟩ => ?_⟩⟩
      · by_cases e : x = w.word
        · subst e
          obtain ⟨t1, h1, r⟩ := hL.tcb_fwd hTw'
          exact ⟨t1, h1, (tcbNtfnLinkRewrite.ipcState r).trans hBw⟩
        · have hxq : x ∈ q := by
            rw [hqe]; simp only [List.mem_append, List.mem_cons] at hx ⊢
            rcases hx with h | h | h
            · exact Or.inl h
            · exact absurd h e
            · exact Or.inr h
          obtain ⟨ty, hy, hby⟩ := (hq.2 x).mp hxq
          obtain ⟨tx, hTx, hI, _⟩ := park x ty e hy
          obtain ⟨t1, h1, r⟩ := hL.tcb_fwd hTx
          exact ⟨t1, h1, ((tcbNtfnLinkRewrite.ipcState r).trans hI).trans hby⟩
      · rcases back x tx nid hTx hBx with ⟨h, _⟩ | ⟨_, ty, hy, hby⟩
        · rw [h]; simp
        · exact hsub x ((hq.2 x).mpr ⟨ty, hy, hby⟩)
    · have hNP : stP.objects[oid]? = some (.notification n2) := by
        rcases hL.2.2 oid with h | ⟨_, _, _, h1, _⟩
        · rw [← h]; exact hN2
        · rw [hN2] at h1; cases h1
      have hoW : oid ≠ w.toObjId := fun e' => by rw [e', hTw] at hNP; cases hNP
      have hS0 : st.objects[oid]? = some (.notification n2) :=
        KernelObject.map_withoutRunLinks_of_not_tcb (hPO oid e hoW).symm hNP
          (fun _ h => KernelObject.noConfusion h)
      obtain ⟨q2, hq2⟩ := hInv.1 oid n2 hS0
      refine ⟨q2, hq2.transfer rfl (fun x hx ty hy => ?_) fun x tx hx hb => ?_⟩
      · obtain ⟨ty', hy', hby⟩ := (hq2.2 x).mp hx
        rw [hy] at hy'; cases hy'
        have hxq : x ∉ q := fun h => by
          obtain ⟨tz, hz, hbz⟩ := (hq.2 x).mp h
          rw [hy] at hz; cases hz
          exact e (ThreadIpcState.blockedOnNotification.inj (hby.symm.trans hbz))
        have hxw' : x ≠ w.word := fun h => by
          subst h; rw [hW'] at hy; cases hy; exact hWNB oid hby
        obtain ⟨tx, hTx, hI, hS⟩ := park x ty hxw' hy
        exact ⟨tx, (hfoot x hxq hxw').trans hTx, hI, hS⟩
      · rcases back x tx oid hx hb with ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd h e
        · exact h
  · rcases back tid.word tcb oid hTt hBt with ⟨_, h⟩ | ⟨_, ty, hy, hby⟩
    · rw [h]; exact ⟨n', hNst'⟩
    · obtain ⟨n, hn⟩ := hInv.2.1 tid ty oid hy hby
      by_cases e : oid = nid
      · rw [e]; exact ⟨n', hNst'⟩
      · have hoW : oid ≠ w.toObjId := fun e' => by rw [e', hW] at hn; cases hn
        have hNP : stP.objects[oid]? = some (.notification n) :=
          KernelObject.map_withoutRunLinks_of_not_tcb (hPO oid e hoW) hn
            (fun _ h => KernelObject.noConfusion h)
        exact ⟨n, by rw [hL.non_tcb fun x h => by rw [hNP] at h; cases h]; exact hNP⟩
  · -- a thread waiting nowhere after is neither `w` nor a member, so nothing
    -- wrote its links
    have hTx' : st'.objects[WaitRing.keyOf tid.word]? = some (.tcb tx) := hTx
    obtain ⟨t1, h1, r⟩ := hL.tcb_bwd hTx'
    have hI1 : tx.ipcState = t1.ipcState := tcbNtfnLinkRewrite.ipcState r
    have hxw : tid.word ≠ w.word := fun e => by
      rw [e, hTw'] at h1; cases h1; exact hNBx nid (hI1.trans hBw)
    have hxq : tid.word ∉ q := fun h => by
      obtain ⟨ty, hy, hby⟩ := (hq.2 _).mp h
      obtain ⟨tx', hTx', hI, _⟩ := park _ ty hxw hy
      rw [h1] at hTx'; cases hTx'
      exact hNBx nid (hI1.trans (hI.trans hby))
    have hEq : st'.objects[WaitRing.keyOf tid.word]? = stP.objects[WaitRing.keyOf tid.word]? := by
      exact hfoot _ hxq hxw
    rw [hEq, h1] at hTx'; cases hTx'
    obtain ⟨ty, hy, hI, hS⟩ := tcb_ring_of_map_withoutRunLinks
      (hPO _ (hNidP h1) fun e' => hxw (WaitRing.keyOf_eq_toObjId e')).symm h1
    obtain ⟨hP, hN⟩ := hInv.offRing (tid := tid) hy (fun o e' => hNBx o (hI.symm.trans e'))
    exact ⟨hS.2.1.symm.trans hP, hS.1.symm.trans hN⟩

/-- WS-WQ: a park that blocked keeps everything a ring reads: the notification
stays a notification, the waiter keeps its links and priority, and every other
slot agrees off its run-queue fields. -/
theorem notificationWaitPark_ringFieldsAgree {st stP : SystemState} {nid : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} (hObjInv : st.objects.invExt)
    (hP : notificationWaitPark nid waiter st = .ok (none, stP)) :
    WaitRing.RingFieldsAgree st.objects stP.objects := by
  obtain ⟨ntfn, tcb, hN, _, hLk, _, hPN, ⟨tw, hTw, hTwE⟩, hPO⟩ :=
    notificationWaitPark_block_objects hObjInv hP
  have hW0 := lookupTcb_some_objects st waiter tcb hLk
  intro k
  by_cases hkn : k = nid
  · subst hkn
    exact Or.inl ⟨fun t e => (by rw [hN] at e; cases e), fun t e => (by rw [hPN] at e; cases e)⟩
  by_cases hkw : k = waiter.toObjId
  · subst hkw
    refine Or.inr ⟨tcb, tw, hW0, hTw, ?_, ?_, ?_, ?_, ?_⟩
    · rw [TCB.proj_eq_of_withoutRunLinks_eq TCB.waitNextCode hTwE]
    · rw [TCB.proj_eq_of_withoutRunLinks_eq TCB.waitPrevCode hTwE]
    · rw [TCB.proj_eq_of_withoutRunLinks_eq TCB.runLeadNextCode hTwE]
    · rw [TCB.proj_eq_of_withoutRunLinks_eq TCB.runLeadPrevCode hTwE]
    · rw [TCB.proj_eq_of_withoutRunLinks_eq TCB.priority hTwE]
  have hk := hPO k hkn hkw
  cases hT : st.objects[k]? with
  | some o =>
    cases o with
    | tcb t =>
      obtain ⟨t', h', _, hs⟩ := tcb_ring_of_map_withoutRunLinks hk hT
      exact Or.inr ⟨t, t', rfl, h', hs⟩
    | _ =>
      refine Or.inl ⟨fun t e => (by cases e), fun t e => ?_⟩
      obtain ⟨t0, h0, _⟩ := KernelObject.map_withoutRunLinks_tcb hk.symm e
      rw [hT] at h0; cases h0
  | none =>
    refine Or.inl ⟨fun t e => (by cases e), fun t e => ?_⟩
    obtain ⟨t0, h0, _⟩ := KernelObject.map_withoutRunLinks_tcb hk.symm e
    rw [hT] at h0; cases h0

/-- WS-WQ: agreement on ring reads is reflexive. -/
theorem WaitRing.RingFieldsAgree.refl (o : ObjectStore) : WaitRing.RingFieldsAgree o o := by
  intro k
  cases h : o[k]? with
  | none => exact Or.inl ⟨fun t e => (by cases e), fun t e => (by cases e)⟩
  | some obj =>
    cases obj with
    | tcb t => exact Or.inr ⟨t, t, rfl, rfl, WaitRing.SameRingFields.refl t⟩
    | _ => exact Or.inl ⟨fun t e => (by cases e), fun t e => (by cases e)⟩

/-- WS-WQ: …and transitive. -/
theorem WaitRing.RingFieldsAgree.trans {o1 o2 o3 : ObjectStore}
    (h1 : WaitRing.RingFieldsAgree o1 o2) (h2 : WaitRing.RingFieldsAgree o2 o3) :
    WaitRing.RingFieldsAgree o1 o3 := by
  intro k
  rcases h1 k with ⟨a1, a2⟩ | ⟨t1, t2, e1, e2, s12⟩ <;>
    rcases h2 k with ⟨b2, b3⟩ | ⟨u2, u3, f2, f3, s23⟩
  · exact Or.inl ⟨a1, b3⟩
  · exact absurd f2 (a2 _)
  · exact absurd e2 (b2 _)
  · rw [e2] at f2; cases f2
    exact Or.inr ⟨t1, u3, e1, f3, s23.trans s12⟩

/-- WS-WQ: a TCB write that keeps the ring fields keeps every ring read. -/
theorem ringFieldsAgree_of_modifyTcb {st st' : SystemState} {tid : SeLe4n.ThreadId}
    {f : TCB → TCB} (hf : ∀ t, WaitRing.SameRingFields (f t) t) (hObjInv : st.objects.invExt)
    (h : modifyTcb st tid f = .ok st') : WaitRing.RingFieldsAgree st.objects st'.objects := by
  obtain ⟨tcb, _, hPre, hAt, hFrame⟩ := modifyTcb_objects hObjInv h
  intro k
  by_cases hk : k = tid.toObjId
  · subst hk; exact Or.inr ⟨tcb, f tcb, hPre, hAt, hf tcb⟩
  · rw [hFrame k hk]; exact WaitRing.RingFieldsAgree.refl _ k

/-- WS-WQ: a store of a non-TCB object over a non-TCB object keeps every ring
read. -/
theorem ringFieldsAgree_of_storeObject_nonTcb {st st' : SystemState} {id : SeLe4n.ObjId}
    {obj : KernelObject} (hOld : ∀ t, st.objects[id]? ≠ some (.tcb t))
    (hNew : ∀ t, obj ≠ .tcb t) (hObjInv : st.objects.invExt)
    (h : storeObject id obj st = .ok ((), st')) :
    WaitRing.RingFieldsAgree st.objects st'.objects := by
  intro k
  by_cases hk : k = id
  · subst hk
    rw [storeObject_objects_eq st st' k obj hObjInv h]
    exact Or.inl ⟨hOld, fun t e => hNew t (Option.some.inj e)⟩
  · rw [storeObject_objects_ne st st' id k obj hk hObjInv h]
    exact WaitRing.RingFieldsAgree.refl _ k

/-- WS-WQ: **the write set of a wait's link-in**, over any state that agrees
with the pre-state on ring reads: the link-in writes the waiter and the ring
neighbours the footprint names (`notificationWaitRing`, read before the park);
every other key holds what it held. -/
theorem linkNtfnWaiter_objects_off_of_agree {st stP : SystemState} {nid : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} (hA : WaitRing.RingFieldsAgree st.objects stP.objects)
    (k : SeLe4n.ObjId) (hkW : waiter.toObjId ≠ k)
    (hR : ∀ t, (notificationWaitRing st nid waiter).Names t → t.toObjId ≠ k) :
    (linkNtfnWaiter stP waiter (notificationWaitHeadCode st nid)).objects[k]? =
      stP.objects[k]? := by
  show (WaitRing.insertLinks stP.objects _ waiter.word
      (WaitRing.insertPoint stP.objects _ waiter.word))[WaitRing.keyOf k.word]? =
    stP.objects[WaitRing.keyOf k.word]?
  by_cases hk0 : k.word = 0
  · rw [hk0]; exact WaitRing.insertLinks_get_zero _ _ _ _
  have hNe : ∀ (w : UInt64), (∀ t, SeLe4n.ThreadId.ofLinkCode w = some t →
      (notificationWaitRing st nid waiter).Names t) → k.word ≠ w := fun w hw =>
    SeLe4n.ThreadId.word_ne_of_ofLinkCode hk0 fun t ht => hR t (hw t ht)
  have hRing : ∀ h, notificationWaitHeadCode st nid = h → h ≠ 0 →
      notificationWaitRing st nid waiter =
        let o := st.objects
        let b := WaitRing.insertPoint o h waiter.word
        let c := if b ≠ 0 then b else h
        let pc := WaitRing.tcbWordAt o TCB.waitPrevCode c
        let startsRun := (b ≠ 0 ∧ b = h) ∨ WaitRing.prioAt o pc ≠ WaitRing.prioAt o waiter.word
        { waitPrev := SeLe4n.ThreadId.ofLinkCode pc
          waitNext := SeLe4n.ThreadId.ofLinkCode c
          leadPrev := if startsRun then
            SeLe4n.ThreadId.ofLinkCode (WaitRing.tcbWordAt o TCB.runLeadPrevCode c) else none } := by
    intro h e h0; unfold notificationWaitRing; rw [e, ite_eq_right h0]
  rw [hA.insertPoint]
  refine WaitRing.insertLinks_get_off (fun e => hkW (by cases k; cases e; rfl)) ?_ ?_ ?_
  · intro h0
    refine hNe _ fun t ht => ?_
    rw [hRing _ rfl h0]; exact Or.inr (Or.inl ht)
  · intro h0
    rw [hA.tcbWordAt (fun _ _ hs => hs.2.1)]
    refine hNe _ fun t ht => ?_
    rw [hRing _ rfl h0]; exact Or.inl ht
  · intro h0 hS
    rw [hA.tcbWordAt (fun _ _ hs => hs.2.2.2.1)]
    rw [hA.tcbWordAt (fun _ _ hs => hs.2.1), hA.prioAt, hA.prioAt] at hS
    refine hNe _ fun t ht => ?_
    rw [hRing _ rfl h0]
    refine Or.inr (Or.inr (Or.inl ?_))
    show (if _ then _ else none) = some t
    rw [ite_eq_left hS]; exact ht

/-- WS-WQ: …in particular after a park that blocked. -/
theorem linkNtfnWaiter_objects_off {st stP : SystemState} {nid : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} (hObjInv : st.objects.invExt)
    (hP : notificationWaitPark nid waiter st = .ok (none, stP)) (k : SeLe4n.ObjId)
    (hkW : waiter.toObjId ≠ k)
    (hR : ∀ t, (notificationWaitRing st nid waiter).Names t → t.toObjId ≠ k) :
    (linkNtfnWaiter stP waiter (notificationWaitHeadCode st nid)).objects[k]? =
      stP.objects[k]? :=
  linkNtfnWaiter_objects_off_of_agree (notificationWaitPark_ringFieldsAgree hObjInv hP) k hkW hR

end SeLe4n.Kernel
