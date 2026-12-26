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
# The wait rings' consistency, by the objects a step writes

WS-ZA ZA4.4, WS-WQ.  A notification's or an endpoint's waiters are a ring
through their TCBs (`waitRing`), all rings through the same four links, and
`waitRingsConsistent` says each ring holds exactly the threads waiting on its
object.  A ring reads, of each member, its IPC state, its four wait-queue links
and its priority (`WaitRing.SameRingFields`), and of the object holding it its
first waiter's word.  Every step that touches a ring is one of three shapes,
each stated here over the objects it leaves behind rather than over the
operation that wrote them, so notifications and endpoints, and the live,
per-core and cleanup forms, all discharge through the same theorem:

* a frame — every member keeps what its ring reads, and no thread joins
  (`waitRingsConsistent_of_ringFrame` and its corollaries);
* a removal of one waiter from anywhere in its ring
  (`waitRingsConsistent_of_ringRemove`: a signal's wake, a rendezvous, a
  cancel);
* an insertion of one waiter in priority order
  (`waitRingsConsistent_of_ringInsert`: a wait, send, call or receive that
  blocks).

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

/-- Two IPC states the rings cannot tell apart: the same state, or two states
waiting on nothing. -/
def ringStateAgree (a b : ThreadIpcState) : Prop :=
  a = b ∨ (a.ringWait? = none ∧ b.ringWait? = none)

theorem ringStateAgree.refl (a : ThreadIpcState) : ringStateAgree a a := .inl rfl

theorem ringStateAgree.of_eq {a b : ThreadIpcState} (h : a = b) : ringStateAgree a b := .inl h

theorem ringStateAgree.symm {a b : ThreadIpcState} (h : ringStateAgree a b) :
    ringStateAgree b a :=
  h.elim (fun e => .inl e.symm) (fun ⟨x, y⟩ => .inr ⟨y, x⟩)

theorem ringStateAgree.ringWait? {a b : ThreadIpcState} (h : ringStateAgree a b) :
    a.ringWait? = b.ringWait? :=
  h.elim (fun e => by rw [e]) (fun ⟨x, y⟩ => by rw [x, y])

theorem ringStateAgree.trans {a b c : ThreadIpcState} (h₁ : ringStateAgree a b)
    (h₂ : ringStateAgree b c) : ringStateAgree a c := by
  rcases h₁ with rfl | ⟨x, y⟩
  · exact h₂
  · rcases h₂ with rfl | ⟨_, z⟩
    · exact .inr ⟨x, y⟩
    · exact .inr ⟨x, z⟩

/-- Two states agreeing on the ring a thread waits on agree outright when it
waits on one. -/
theorem ringStateAgree.eq_of_waits {a b : ThreadIpcState} (h : ringStateAgree a b)
    {o : SeLe4n.ObjId} (hw : a.ringWait? = some o) : a = b :=
  h.elim id (fun ⟨x, _⟩ => by rw [x] at hw; cases hw)

/-- **One ring carried across a step**: the holder keeps its first waiter's
word, every member keeps its IPC state and what its ring reads, and a thread
waiting on the object after waited on it before. -/
theorem waitRing.transfer {st st' : SystemState} {oid : SeLe4n.ObjId}
    {h h' : UInt64} {q : List WaitRing.Word} (hq : waitRing st oid h q)
    (hH : h' = h)
    (hFwd : ∀ x ∈ q, ∀ ty, st.objects[WaitRing.keyOf x]? = some (.tcb ty) →
      ∃ tx, st'.objects[WaitRing.keyOf x]? = some (.tcb tx) ∧ tx.ipcState = ty.ipcState ∧
        WaitRing.SameRingFields tx ty)
    (hBwd : ∀ x tx, st'.objects[WaitRing.keyOf x]? = some (.tcb tx) →
      tx.ipcState.ringWait? = some oid →
      ∃ ty, st.objects[WaitRing.keyOf x]? = some (.tcb ty) ∧ ty.ipcState.ringWait? = some oid) :
    waitRing st' oid h' q := by
  refine ⟨?_, fun x => ⟨fun hx => ?_, fun ⟨tx, hTx, hBx⟩ => (hq.2 x).mpr (hBwd x tx hTx hBx)⟩,
    hq.fits⟩
  · rw [hH]
    exact hq.1.view_ringFields (fun x hx => hq.live hx) fun x hx ty hy =>
      let ⟨tx, hTx, _, hS⟩ := hFwd x hx ty hy
      ⟨tx, hTx, hS⟩
  · obtain ⟨ty, hTy, hBy⟩ := (hq.2 x).mp hx
    obtain ⟨tx, hTx, hI, _⟩ := hFwd x hx ty hTy
    exact ⟨tx, hTx, by rw [hI]; exact hBy⟩

/-- **The ring frame.**  Each ring holder after the step stood before as a
ring holder with the same first waiter; the object a waiter names still holds
it on its side; a waiter before is a TCB in the same state after with the same
ring fields, and a waiter after was one in the same state before; a thread
waiting on nothing after holds no link, or waited on nothing before with the
same links. -/
theorem waitRingsConsistent_of_ringFrame {st st' : SystemState}
    (hInv : waitRingsConsistent st)
    (hHolderBack : ∀ (k : SeLe4n.ObjId) (obj' : KernelObject),
      st'.objects[k]? = some obj' → obj'.isRingHolder →
      ∃ obj, st.objects[k]? = some obj ∧ obj.isRingHolder ∧ obj'.ringHeadCode = obj.ringHeadCode)
    (hHolderFwd : ∀ (k : SeLe4n.ObjId) (obj : KernelObject) (tid : SeLe4n.ThreadId) (tcb : TCB),
      st.objects[k]? = some obj → st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.ipcState.ringWait? = some k → tcb.ipcState.ringHolderFits obj →
      ∃ obj', st'.objects[k]? = some obj' ∧ tcb.ipcState.ringHolderFits obj')
    (hFwd : ∀ (tid : SeLe4n.ThreadId) (ty : TCB) (oid : SeLe4n.ObjId),
      st.objects[tid.toObjId]? = some (.tcb ty) → ty.ipcState.ringWait? = some oid →
      ∃ tx, st'.objects[tid.toObjId]? = some (.tcb tx) ∧ tx.ipcState = ty.ipcState ∧
        WaitRing.SameRingFields tx ty)
    (hBwd : ∀ (tid : SeLe4n.ThreadId) (tx : TCB) (oid : SeLe4n.ObjId),
      st'.objects[tid.toObjId]? = some (.tcb tx) → tx.ipcState.ringWait? = some oid →
      ∃ ty, st.objects[tid.toObjId]? = some (.tcb ty) ∧ ty.ipcState = tx.ipcState)
    (hOff : ∀ (tid : SeLe4n.ThreadId) (tx : TCB), st'.objects[tid.toObjId]? = some (.tcb tx) →
      tx.ipcState.ringWait? = none →
      (tx.waitPrevCode = 0 ∧ tx.waitNextCode = 0) ∨
        ∃ ty, st.objects[tid.toObjId]? = some (.tcb ty) ∧ ty.ipcState.ringWait? = none ∧
          tx.waitPrevCode = ty.waitPrevCode ∧ tx.waitNextCode = ty.waitNextCode) :
    waitRingsConsistent st' := by
  refine waitRingsConsistent.intro (fun oid obj' hO' hH' => ?_) (fun tid tcb oid hT hB => ?_)
    (fun tid tx hT hNB => ?_)
  · obtain ⟨obj, hO, hH, hc⟩ := hHolderBack oid obj' hO' hH'
    obtain ⟨q, hq⟩ := hInv.holderRing hO hH
    refine ⟨q, hq.transfer hc (fun x hx ty hy => ?_) fun x tx hx hb => ?_⟩
    · obtain ⟨ty', hTy', hBy'⟩ := (hq.2 x).mp hx
      rw [hy] at hTy'; cases hTy'
      exact hFwd ⟨x⟩ ty oid hy hBy'
    · obtain ⟨ty, hy, hI⟩ := hBwd ⟨x⟩ tx oid hx hb
      exact ⟨ty, hy, by rw [hI]; exact hb⟩
  · obtain ⟨ty, hTy, hI⟩ := hBwd tid tcb oid hT hB
    have hBy : ty.ipcState.ringWait? = some oid := by rw [hI]; exact hB
    obtain ⟨obj, hO, hF⟩ := hInv.holder hTy hBy
    obtain ⟨obj', hO', hF'⟩ := hHolderFwd oid obj tid ty hO hTy hBy hF
    exact ⟨obj', hO', by rw [← hI]; exact hF'⟩
  · rcases hOff tid tx hT hNB with h0 | ⟨ty, hTy, hNBy, hP, hN⟩
    · exact h0
    · obtain ⟨hP0, hN0⟩ := hInv.offRing hTy hNBy
      exact ⟨hP.trans hP0, hN.trans hN0⟩

/-- The frame: a step that changes no ring holder, keeps every object a waiter
names, and changes no waiting TCB, before or after, keeps the rings. -/
theorem waitRingsConsistent_frame {st st' : SystemState}
    (hInv : waitRingsConsistent st)
    (hHolderBack : ∀ (k : SeLe4n.ObjId) (obj : KernelObject),
      st'.objects[k]? = some obj → obj.isRingHolder → st.objects[k]? = some obj)
    (hHolderFwd : ∀ (k : SeLe4n.ObjId) (obj : KernelObject) (tid : SeLe4n.ThreadId) (tcb : TCB),
      st.objects[k]? = some obj → st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.ipcState.ringWait? = some k → st'.objects[k]? = some obj)
    (hWaitPre : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (oid : SeLe4n.ObjId),
      st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.ipcState.ringWait? = some oid →
      st'.objects[tid.toObjId]? = st.objects[tid.toObjId]?)
    (hWaitPost : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (oid : SeLe4n.ObjId),
      st'.objects[tid.toObjId]? = some (.tcb tcb) → tcb.ipcState.ringWait? = some oid →
      st'.objects[tid.toObjId]? = st.objects[tid.toObjId]?)
    (hUnblocked : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
      st'.objects[tid.toObjId]? = some (.tcb tcb) → tcb.ipcState.ringWait? = none →
      st'.objects[tid.toObjId]? = st.objects[tid.toObjId]? ∨
        (tcb.waitPrevCode = 0 ∧ tcb.waitNextCode = 0)) :
    waitRingsConsistent st' :=
  waitRingsConsistent_of_ringFrame hInv
    (fun k obj hO hH => ⟨obj, hHolderBack k obj hO hH, hH, rfl⟩)
    (fun k obj tid tcb hO hT hB hF => ⟨obj, hHolderFwd k obj tid tcb hO hT hB, hF⟩)
    (fun tid ty oid hT hB => ⟨ty, (hWaitPre tid ty oid hT hB).trans hT, rfl, .refl ty⟩)
    (fun tid tx oid hT hB => ⟨tx, (hWaitPost tid tx oid hT hB).symm.trans hT, rfl⟩)
    (fun tid tx hT hNB => (hUnblocked tid tx hT hNB).elim
      (fun e => .inr ⟨tx, e.symm.trans hT, hNB, rfl, rfl⟩) .inl)

/-- A ring holder read through an agreement off the run-queue fields is the
same object. -/
theorem holder_of_map_withoutRunLinks {a b : Option KernelObject} {obj : KernelObject}
    (h : a.map KernelObject.withoutRunLinks = b.map KernelObject.withoutRunLinks)
    (hb : b = some obj) (hH : obj.isRingHolder) : a = some obj :=
  KernelObject.map_withoutRunLinks_of_not_tcb h hb (fun t e => by
    subst e; exact absurd hH (by simp [KernelObject.isRingHolder]))

/-- WS-ZA ZA4.5: a step that writes nothing but run-queue fields keeps the
rings — every one reads notifications, endpoints and the TCBs' IPC state,
wait-queue links and priority, none of which a run-queue write touches. -/
theorem waitRingsConsistent_of_objectsAgreeOffRunLinks {st st' : SystemState}
    (h : st'.objectsAgreeOffRunLinks st) (hInv : waitRingsConsistent st) :
    waitRingsConsistent st' :=
  waitRingsConsistent_of_ringFrame hInv
    (fun k obj hO hH => ⟨obj, holder_of_map_withoutRunLinks (h k).symm hO hH, hH, rfl⟩)
    (fun k obj _ _ hO _ _ hF =>
      ⟨obj, holder_of_map_withoutRunLinks (h k) hO (ThreadIpcState.isRingHolder_of_fits hF), hF⟩)
    (fun tid _ _ hT _ => tcb_ring_of_map_withoutRunLinks (h tid.toObjId) hT)
    (fun tid _ _ hT _ =>
      let ⟨ty, hTy, hI, _⟩ := tcb_ring_of_map_withoutRunLinks (h tid.toObjId).symm hT
      ⟨ty, hTy, hI⟩)
    (fun tid _ hT hNB =>
      let ⟨ty, hTy, hI, hS⟩ := tcb_ring_of_map_withoutRunLinks (h tid.toObjId).symm hT
      .inr ⟨ty, hTy, by rw [hI]; exact hNB, hS.2.1.symm, hS.1.symm⟩)

/-- One object written, at a key that holds a TCB waiting on nothing before the
write and after it: the rings are untouched. -/
theorem waitRingsConsistent_of_unblocked_tcb_write {st st' : SystemState}
    {tid : SeLe4n.ThreadId}
    (hInv : waitRingsConsistent st)
    (hPre : ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState.ringWait? = none)
    (hPost : ∃ tcb, st'.objects[tid.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState.ringWait? = none)
    (hLinks : ∀ t0 t1, st.objects[tid.toObjId]? = some (.tcb t0) →
      st'.objects[tid.toObjId]? = some (.tcb t1) →
      t1.waitPrevCode = t0.waitPrevCode ∧ t1.waitNextCode = t0.waitNextCode)
    (hOther : ∀ x, x ≠ tid.toObjId → st'.objects[x]? = st.objects[x]?) :
    waitRingsConsistent st' := by
  obtain ⟨t0, hT0, hNB0⟩ := hPre
  obtain ⟨t1, hT1, hNB1⟩ := hPost
  refine waitRingsConsistent_frame hInv ?_ ?_ ?_ ?_ ?_
  · intro k obj hO hH
    by_cases h : k = tid.toObjId
    · subst h; rw [hT1] at hO; cases hO; exact absurd hH (by simp [KernelObject.isRingHolder])
    · rwa [hOther k h] at hO
  · intro k obj x tcb hO hT hB
    by_cases h : k = tid.toObjId
    · subst h
      obtain ⟨o, hO', hF⟩ := hInv.holder hT hB
      rw [hT0] at hO'; cases hO'
      exact absurd (ThreadIpcState.isRingHolder_of_fits hF) (by simp [KernelObject.isRingHolder])
    · rwa [hOther k h]
  · intro x tcb oid hT hB
    by_cases h : x.toObjId = tid.toObjId
    · rw [h, hT0] at hT; cases hT; rw [hNB0] at hB; cases hB
    · exact hOther _ h
  · intro x tcb oid hT hB
    by_cases h : x.toObjId = tid.toObjId
    · rw [h, hT1] at hT; cases hT; rw [hNB1] at hB; cases hB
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
theorem waitRingsConsistent_of_queueEnds_write {st st' : SystemState}
    {nid : SeLe4n.ObjId} {ntfn n' : Notification}
    (hInv : waitRingsConsistent st)
    (hN : st.objects[nid]? = some (.notification ntfn))
    (hPostN : st'.objects[nid]? = some (.notification n'))
    (hH : n'.waitHead = ntfn.waitHead)
    (hO : ∀ x, x ≠ nid → st'.objects[x]? = st.objects[x]?) :
    waitRingsConsistent st' := by
  have hTcb : ∀ (x : SeLe4n.ObjId) (t : TCB), st.objects[x]? = some (.tcb t) → x ≠ nid :=
    fun x t hx e => by rw [e, hN] at hx; cases hx
  have hTcb' : ∀ (x : SeLe4n.ObjId) (t : TCB), st'.objects[x]? = some (.tcb t) → x ≠ nid :=
    fun x t hx e => by rw [e, hPostN] at hx; cases hx
  refine waitRingsConsistent_of_ringFrame hInv (fun k obj hk hHk => ?_)
    (fun k obj _ _ hk _ _ hF => ?_)
    (fun tid ty _ hT _ => ⟨ty, by rw [hO _ (hTcb _ _ hT)]; exact hT, rfl, .refl ty⟩)
    (fun tid tx _ hT _ => ⟨tx, by rw [← hO _ (hTcb' _ _ hT)]; exact hT, rfl⟩)
    (fun tid tx hT hNB => .inr ⟨tx, by rw [← hO _ (hTcb' _ _ hT)]; exact hT, hNB, rfl, rfl⟩)
  · by_cases e : k = nid
    · subst e; rw [hPostN] at hk; cases hk
      exact ⟨_, hN, trivial, Notification.waitHeadCode_congr hH⟩
    · exact ⟨obj, by rw [← hO k e]; exact hk, hHk, rfl⟩
  · by_cases e : k = nid
    · subst e; rw [hN] at hk; cases hk
      refine ⟨_, hPostN, ?_⟩
      revert hF; cases ‹TCB›.ipcState <;> simp [ThreadIpcState.ringHolderFits]
    · exact ⟨obj, by rw [hO k e]; exact hk, hF⟩

/-- A well-formed notification holding a pending badge has no waiters. -/
theorem notificationQueueWellFormed_waitHead_of_pendingBadge {ntfn : Notification}
    {b : SeLe4n.Badge} (hWF : notificationQueueWellFormed ntfn)
    (hB : ntfn.pendingBadge = some b) : ntfn.waitHead = none := by
  unfold notificationQueueWellFormed at hWF
  cases hs : ntfn.state <;> rw [hs] at hWF <;> simp_all

/-- **The ring-state frame**: ring holders unchanged, and every TCB, read in
either direction, is in a state the rings cannot tell apart
(`ringStateAgree`), and read forward keeps what a ring reads of it.  A step may
move a thread between states the rings do not name — a reply-blocked caller
made `.ready` — and keep them consistent whichever threads it writes. -/
theorem waitRingsConsistent_of_ringStateFrame {st st' : SystemState}
    (hInv : waitRingsConsistent st)
    (hHolderBack : ∀ (k : SeLe4n.ObjId) (obj : KernelObject),
      st'.objects[k]? = some obj → obj.isRingHolder → st.objects[k]? = some obj)
    (hHolderFwd : ∀ (k : SeLe4n.ObjId) (obj : KernelObject),
      st.objects[k]? = some obj → obj.isRingHolder → st'.objects[k]? = some obj)
    (hFwd : ∀ (k : SeLe4n.ObjId) (ty : TCB), st.objects[k]? = some (.tcb ty) →
      ∃ tx, st'.objects[k]? = some (.tcb tx) ∧ ringStateAgree tx.ipcState ty.ipcState ∧
        WaitRing.SameRingFields tx ty)
    (hBwd : ∀ (k : SeLe4n.ObjId) (tx : TCB), st'.objects[k]? = some (.tcb tx) →
      ∃ ty, st.objects[k]? = some (.tcb ty) ∧ ringStateAgree tx.ipcState ty.ipcState ∧
        tx.waitPrevCode = ty.waitPrevCode ∧ tx.waitNextCode = ty.waitNextCode) :
    waitRingsConsistent st' :=
  waitRingsConsistent_of_ringFrame hInv
    (fun k obj hO hH => ⟨obj, hHolderBack k obj hO hH, hH, rfl⟩)
    (fun k obj _ _ hO _ _ hF => ⟨obj, hHolderFwd k obj hO (ThreadIpcState.isRingHolder_of_fits hF), hF⟩)
    (fun _ ty _ hT hB =>
      let ⟨tx, hTx, hI, hS⟩ := hFwd _ ty hT
      ⟨tx, hTx, hI.symm.eq_of_waits hB |>.symm, hS⟩)
    (fun _ tx _ hT hB =>
      let ⟨ty, hTy, hI, _⟩ := hBwd _ tx hT
      ⟨ty, hTy, (hI.eq_of_waits hB).symm⟩)
    (fun _ tx hT hNB =>
      let ⟨ty, hTy, hI, hP, hN⟩ := hBwd _ tx hT
      .inr ⟨ty, hTy, by rw [← hI.ringWait?]; exact hNB, hP, hN⟩)

/-- The field frame: ring holders unchanged, and every TCB, read in either
direction, keeps its IPC state, and read forward keeps what a ring reads of it.
A step that rewrites only fields the rings do not read (a reply link, a
scheduling binding) keeps them consistent whichever threads it writes. -/
theorem waitRingsConsistent_of_tcbLinkFrame {st st' : SystemState}
    (hInv : waitRingsConsistent st)
    (hHolderBack : ∀ (k : SeLe4n.ObjId) (obj : KernelObject),
      st'.objects[k]? = some obj → obj.isRingHolder → st.objects[k]? = some obj)
    (hHolderFwd : ∀ (k : SeLe4n.ObjId) (obj : KernelObject),
      st.objects[k]? = some obj → obj.isRingHolder → st'.objects[k]? = some obj)
    (hFwd : ∀ (k : SeLe4n.ObjId) (ty : TCB), st.objects[k]? = some (.tcb ty) →
      ∃ tx, st'.objects[k]? = some (.tcb tx) ∧ tx.ipcState = ty.ipcState ∧
        WaitRing.SameRingFields tx ty)
    (hBwd : ∀ (k : SeLe4n.ObjId) (tx : TCB), st'.objects[k]? = some (.tcb tx) →
      ∃ ty, st.objects[k]? = some (.tcb ty) ∧ tx.ipcState = ty.ipcState ∧
        tx.waitPrevCode = ty.waitPrevCode ∧ tx.waitNextCode = ty.waitNextCode) :
    waitRingsConsistent st' :=
  waitRingsConsistent_of_ringStateFrame hInv hHolderBack hHolderFwd
    (fun k ty hy => let ⟨tx, hx, hI, hS⟩ := hFwd k ty hy
      ⟨tx, hx, .of_eq hI, hS⟩)
    (fun k tx hx => let ⟨ty, hy, hI, hP, hN⟩ := hBwd k tx hx
      ⟨ty, hy, .of_eq hI, hP, hN⟩)

/-- The rings read the object store and nothing else. -/
theorem waitRingsConsistent_of_objects_eq {st st' : SystemState}
    (h : st'.objects = st.objects) (hInv : waitRingsConsistent st) :
    waitRingsConsistent st' :=
  waitRingsConsistent_frame hInv (fun _ _ hO _ => by rwa [h] at hO)
    (fun _ _ _ _ hO _ _ => by rwa [h]) (fun _ _ _ _ _ => by rw [h]) (fun _ _ _ _ _ => by rw [h])
    (fun _ _ _ _ => .inl (by rw [h]))

/-- Two keys of TCB words are one key exactly when the words are one. -/
theorem WaitRing.keyOf_eq_toObjId {x : WaitRing.Word} {t : SeLe4n.ThreadId}
    (h : WaitRing.keyOf x = t.toObjId) : x = t.word :=
  congrArg SeLe4n.ObjId.word h

/-- **A waiter leaves its ring** (a signal's wake, a rendezvous, a cancel;
seL4's `tcbEPDequeue`).  `t`, waiting on `nid`, is unlinked from wherever it
waits (`WaitRing.removeLinks`), the holder takes the ring's new first waiter
(`WaitRing.removeHead`) and still fits every waiter on it, `t` waits on nothing
after, and every other object agrees, off its run-queue fields, with the
unlinked store. -/
theorem waitRingsConsistent_of_ringRemove {st st' : SystemState}
    {nid : SeLe4n.ObjId} {obj obj' : KernelObject} {t : SeLe4n.ThreadId} {tt : TCB}
    (hInv : waitRingsConsistent st)
    (hN : st.objects[nid]? = some obj) (hNH : obj.isRingHolder)
    (hT : st.objects[t.toObjId]? = some (.tcb tt))
    (hB : tt.ipcState.ringWait? = some nid)
    (hPostN : st'.objects[nid]? = some obj') (hPostNH : obj'.isRingHolder)
    (hH : obj'.ringHeadCode = WaitRing.removeHead st.objects obj.ringHeadCode t.word)
    (hFits : ∀ s : ThreadIpcState, s.ringWait? = some nid → s.ringHolderFits obj →
      s.ringHolderFits obj')
    (hPostT : ∃ t', st'.objects[t.toObjId]? = some (.tcb t') ∧
      t'.ipcState.ringWait? = none ∧ t'.waitPrevCode = 0 ∧ t'.waitNextCode = 0)
    (hPostO : ∀ x, x ≠ nid → x ≠ t.toObjId →
      (st'.objects[x]?).map KernelObject.withoutRunLinks =
        ((WaitRing.removeLinks st.objects obj.ringHeadCode t.word)[x]?).map
          KernelObject.withoutRunLinks) :
    waitRingsConsistent st' := by
  obtain ⟨t', hT', hNB', hP0', hN0'⟩ := hPostT
  have hL := WaitRing.LinkRewrite.removeLinks st.objects obj.ringHeadCode t.word
  obtain ⟨q, hq⟩ := hInv.holderRing hN hNH
  have htq : t.word ∈ q := hq.mem_of_waits hT hB
  have hlive : ∀ x ∈ q, WaitRing.Live st.objects x := fun x hx => hq.live hx
  obtain ⟨l1, l2, hqe, hI1⟩ := WaitRing.remove_inv hq.1 hlive htq
  have hfoot : ∀ y, y ∉ q →
      (WaitRing.removeLinks st.objects obj.ringHeadCode t.word)[WaitRing.keyOf y]? =
        st.objects[WaitRing.keyOf y]? := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0; exact WaitRing.removeLinks_get_zero _ _ _
    · exact WaitRing.removeLinks_get_of_not_mem hq.1 hlive htq hy hy0
  have hlive1 : ∀ x ∈ q,
      WaitRing.Live (WaitRing.removeLinks st.objects obj.ringHeadCode t.word) x :=
    fun x hx => WaitRing.live_removeLinks.mpr (hlive x hx)
  generalize WaitRing.removeLinks st.objects obj.ringHeadCode t.word = o₁
    at hL hI1 hfoot hPostO hlive1
  -- keys that hold TCBs are neither the holder's nor, after, `t`'s
  have hNid : ∀ {k : SeLe4n.ObjId} {x : TCB}, st.objects[k]? = some (.tcb x) → k ≠ nid :=
    fun hk e => by rw [e, hN] at hk; cases hk; exact absurd hNH (by simp [KernelObject.isRingHolder])
  have hNid' : ∀ {k : SeLe4n.ObjId} {x : TCB}, st'.objects[k]? = some (.tcb x) → k ≠ nid :=
    fun hk e => by
      rw [e, hPostN] at hk; cases hk; exact absurd hPostNH (by simp [KernelObject.isRingHolder])
  -- a thread waiting after waited in the same state before, and is not `t`
  have back : ∀ (x : WaitRing.Word) (tx : TCB) (oid : SeLe4n.ObjId),
      st'.objects[WaitRing.keyOf x]? = some (.tcb tx) → tx.ipcState.ringWait? = some oid →
      x ≠ t.word ∧ ∃ ty, st.objects[WaitRing.keyOf x]? = some (.tcb ty) ∧
        ty.ipcState = tx.ipcState := by
    intro x tx oid hx hb
    have hxt : WaitRing.keyOf x ≠ t.toObjId := by
      intro e; rw [e, hT'] at hx; cases hx; rw [hNB'] at hb; cases hb
    obtain ⟨t1, h1, hI1', _⟩ := tcb_ring_of_map_withoutRunLinks (hPostO _ (hNid' hx) hxt).symm hx
    obtain ⟨t0, h0, r⟩ := hL.tcb_bwd h1
    exact ⟨fun e => hxt (by rw [e]; rfl), t0, h0,
      ((tcbNtfnLinkRewrite.ipcState r).symm.trans hI1')⟩
  -- a thread other than `t` keeps its state and ring fields wherever the
  -- unlinking kept its object
  have fwd : ∀ (x : WaitRing.Word) (ty t1 : TCB), x ≠ t.word →
      st.objects[WaitRing.keyOf x]? = some (.tcb ty) → o₁[WaitRing.keyOf x]? = some (.tcb t1) →
      ∃ tx, st'.objects[WaitRing.keyOf x]? = some (.tcb tx) ∧ tx.ipcState = t1.ipcState ∧
        WaitRing.SameRingFields tx t1 := by
    intro x ty t1 hxt hy h1
    exact tcb_ring_of_map_withoutRunLinks (hPostO _ (hNid hy) fun e => hxt
      (WaitRing.keyOf_eq_toObjId e)) h1
  -- an object at a key other than the holder's and `t`'s that is no TCB stood
  -- there before
  have other : ∀ (k : SeLe4n.ObjId) (o : KernelObject), k ≠ nid → k ≠ t.toObjId →
      (∀ x, o ≠ .tcb x) → st'.objects[k]? = some o → st.objects[k]? = some o := by
    intro k o hk hkt hnt hO
    have hO1 : o₁[k]? = some o :=
      KernelObject.map_withoutRunLinks_of_not_tcb (hPostO k hk hkt).symm hO
        (fun x e => hnt x e)
    rcases hL.2.2 k with h | ⟨t0, t1, _, h1, _⟩
    · rw [← h]; exact hO1
    · rw [hO1] at h1; cases h1; exact absurd rfl (hnt t1)
  have other_fwd : ∀ (k : SeLe4n.ObjId) (o : KernelObject), k ≠ nid → k ≠ t.toObjId →
      (∀ x, o ≠ .tcb x) → st.objects[k]? = some o → st'.objects[k]? = some o := by
    intro k o hk hkt hnt hO
    have hO1 : o₁[k]? = st.objects[k]? := hL.non_tcb fun x h => by
      rw [hO] at h; cases h; exact hnt x rfl
    exact KernelObject.map_withoutRunLinks_of_not_tcb (hPostO k hk hkt) (by rw [hO1, hO])
      (fun x e => hnt x e)
  have hnt : ∀ {o : KernelObject}, o.isRingHolder → ∀ x, o ≠ .tcb x := fun hH x e => by
    subst e; exact absurd hH (by simp [KernelObject.isRingHolder])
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
  refine waitRingsConsistent.intro (fun oid o2 hO2 hH2 => ?_) (fun tid tcb oid hTt hBt => ?_)
    (fun tid tx hTx hNBx => ?_)
  · by_cases e : oid = nid
    · subst oid; rw [hPostN] at hO2; cases hO2
      refine ⟨l1 ++ l2, ?_, fun x => ⟨fun hx => ?_, fun ⟨tx, hTx, hBx⟩ => ?_⟩,
        fun x hx => hq.fits x (hsub x hx)⟩
      · rw [hH]
        refine hI1.view_ringFields (fun x hx => hlive1 x (hsub x hx)) (fun x hx t1 h1 => ?_)
        obtain ⟨ty, hy⟩ := (hlive x (hsub x hx)).2
        obtain ⟨tx, hTx, _, hS⟩ := fwd x ty t1 (fun e => htl (e ▸ hx)) hy h1
        exact ⟨tx, hTx, hS⟩
      · obtain ⟨ty, hy, hby⟩ := (hq.2 x).mp (hsub x hx)
        obtain ⟨t1, h1, r⟩ := hL.tcb_fwd hy
        obtain ⟨tx, hTx, hI, _⟩ := fwd x ty t1 (fun e => htl (e ▸ hx)) hy h1
        exact ⟨tx, hTx, by rw [hI, tcbNtfnLinkRewrite.ipcState r]; exact hby⟩
      · obtain ⟨hxt, ty, hy, hI⟩ := back x tx nid hTx hBx
        have hx := (hq.2 x).mpr ⟨ty, hy, by rw [hI]; exact hBx⟩
        rw [hqe] at hx
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with h | h | h
        · exact Or.inl h
        · exact absurd h hxt
        · exact Or.inr h
    · have hoT : oid ≠ t.toObjId := fun e' => by rw [e', hT'] at hO2; cases hO2; exact hnt hH2 _ rfl
      have hS0 := other oid o2 e hoT (hnt hH2) hO2
      obtain ⟨q2, hq2⟩ := hInv.holderRing hS0 hH2
      refine ⟨q2, hq2.transfer rfl (fun x hx ty hy => ?_) fun x tx hx hb => ?_⟩
      · obtain ⟨ty', hy', hby⟩ := (hq2.2 x).mp hx
        rw [hy] at hy'; cases hy'
        have hxq : x ∉ q := fun h => by
          obtain ⟨tz, hz, hbz⟩ := (hq.2 x).mp h
          rw [hy] at hz; cases hz
          rw [hby] at hbz; exact e (Option.some.inj hbz)
        have h1 : o₁[WaitRing.keyOf x]? = some (.tcb ty) :=
          (hfoot x hxq).trans hy
        exact fwd x ty ty (fun h => hxq (h ▸ htq)) hy h1
      · obtain ⟨_, ty, hy, hI⟩ := back x tx oid hx hb
        exact ⟨ty, hy, by rw [hI]; exact hb⟩
  · obtain ⟨_, ty, hy, hI⟩ := back tid.word tcb oid hTt hBt
    have hBy : ty.ipcState.ringWait? = some oid := by rw [hI]; exact hBt
    obtain ⟨o, hO, hF⟩ := hInv.holder hy hBy
    rw [hI] at hF hBy
    by_cases e : oid = nid
    · subst oid; rw [hN] at hO; cases hO
      exact ⟨obj', hPostN, hFits _ hBy hF⟩
    · have hH0 := ThreadIpcState.isRingHolder_of_fits hF
      have hoT : oid ≠ t.toObjId := fun e' => by rw [e', hT] at hO; cases hO; exact hnt hH0 _ rfl
      exact ⟨o, other_fwd oid o e hoT (hnt hH0) hO, hF⟩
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
        rw [← hI1', tcbNtfnLinkRewrite.ipcState r, hby] at hNBx; cases hNBx
      · have h0 : st.objects[tid.toObjId]? = some (.tcb t1) := (hfoot _ hm).symm.trans h1
        obtain ⟨hP, hN⟩ := hInv.offRing h0 (by rw [hI1']; exact hNBx)
        exact ⟨hS1.2.1.symm.trans hP, hS1.1.symm.trans hN⟩

/-- **A waiter joins a ring in priority order** (a wait, send, call or receive
that blocks; seL4 MCS's `tcbEPAppend` of an ordered queue).  `w`, waiting on
nothing before, is parked: `stP` holds the ring holder with the ring's first
waiter once `w` has joined (`WaitRing.headAfterInsert`), fitting every waiter
on it, `w` waiting on it with its ring fields kept, and every other object as
before off its run-queue fields.  Then `w` is linked in behind every waiter of
its priority or higher (`WaitRing.insertLinks`). -/
theorem waitRingsConsistent_of_ringInsert {st stP st' : SystemState}
    {nid : SeLe4n.ObjId} {obj obj' : KernelObject} {w : SeLe4n.ThreadId} {wt : TCB}
    (hInv : waitRingsConsistent st)
    (hN : st.objects[nid]? = some obj) (hNH : obj.isRingHolder)
    (hW : st.objects[w.toObjId]? = some (.tcb wt)) (hw0 : w.word ≠ 0) (hwF : WaitRing.Fits w.word)
    (hWNB : wt.ipcState.ringWait? = none)
    (hPN : stP.objects[nid]? = some obj') (hPNH : obj'.isRingHolder)
    (hH : obj'.ringHeadCode = WaitRing.headAfterInsert st.objects obj.ringHeadCode w.word)
    (hFits : ∀ (k : SeLe4n.ObjId) (ty : TCB), st.objects[k]? = some (.tcb ty) →
      ty.ipcState.ringWait? = some nid → ty.ipcState.ringHolderFits obj')
    (hPW : ∃ t', stP.objects[w.toObjId]? = some (.tcb t') ∧
      t'.ipcState.ringWait? = some nid ∧ t'.ipcState.ringHolderFits obj' ∧
      WaitRing.SameRingFields t' wt)
    (hPO : ∀ x, x ≠ nid → x ≠ w.toObjId →
      (stP.objects[x]?).map KernelObject.withoutRunLinks =
        (st.objects[x]?).map KernelObject.withoutRunLinks)
    (hO : st'.objects = WaitRing.insertLinks stP.objects obj.ringHeadCode w.word
      (WaitRing.insertPoint stP.objects obj.ringHeadCode w.word)) :
    waitRingsConsistent st' := by
  obtain ⟨tw, hTw, hBw, hFw, hSw⟩ := hPW
  obtain ⟨q, hq⟩ := hInv.holderRing hN hNH
  have hnt : ∀ {o : KernelObject}, o.isRingHolder → ∀ x, o ≠ .tcb x := fun hH x e => by
    subst e; exact absurd hH (by simp [KernelObject.isRingHolder])
  have hNid : ∀ {k : SeLe4n.ObjId} {x : TCB}, st.objects[k]? = some (.tcb x) → k ≠ nid :=
    fun hk e => by rw [e, hN] at hk; cases hk; exact hnt hNH _ rfl
  have hNidP : ∀ {k : SeLe4n.ObjId} {x : TCB}, stP.objects[k]? = some (.tcb x) → k ≠ nid :=
    fun hk e => by rw [e, hPN] at hk; cases hk; exact hnt hPNH _ rfl
  have hwq : w.word ∉ q := fun h => by
    obtain ⟨tz, hz, hbz⟩ := (hq.2 w.word).mp h
    have hz' : st.objects[w.toObjId]? = some (.tcb tz) := hz
    rw [hW] at hz'; cases hz'; rw [hWNB] at hbz; cases hbz
  -- a thread other than `w` keeps, through the park, its state and ring fields
  have park : ∀ (x : WaitRing.Word) (ty : TCB), x ≠ w.word →
      st.objects[WaitRing.keyOf x]? = some (.tcb ty) →
      ∃ tx, stP.objects[WaitRing.keyOf x]? = some (.tcb tx) ∧ tx.ipcState = ty.ipcState ∧
        WaitRing.SameRingFields tx ty := fun x ty hxw hy =>
    tcb_ring_of_map_withoutRunLinks (hPO _ (hNid hy) fun e => hxw (WaitRing.keyOf_eq_toObjId e)) hy
  have hlive : ∀ x ∈ q, WaitRing.Live st.objects x := fun x hx => hq.live hx
  have hxw : ∀ x ∈ q, x ≠ w.word := fun x hx e => hwq (e ▸ hx)
  have hIP : WaitRing.Inv (WaitRing.view stP.objects obj.ringHeadCode) q :=
    hq.1.view_ringFields hlive fun x hx ty hy =>
      let ⟨tx, hTx, _, hS⟩ := park x ty (hxw x hx) hy
      ⟨tx, hTx, hS⟩
  have hliveP : ∀ x ∈ q, WaitRing.Live stP.objects x := fun x hx =>
    let ⟨ty, hy⟩ := (hlive x hx).2
    let ⟨tx, hTx, _⟩ := park x ty (hxw x hx) hy
    ⟨(hlive x hx).1, tx, hTx⟩
  have hTw' : stP.objects[WaitRing.keyOf w.word]? = some (.tcb tw) := hTw
  have hW' : st.objects[WaitRing.keyOf w.word]? = some (.tcb wt) := hW
  obtain ⟨l1, l2, hqe, _, _, hI1⟩ := WaitRing.insert_inv hIP hliveP hq.fits ⟨hw0, tw, hTw'⟩ hwF hwq
  -- the park read the new first waiter without the walk
  have hHead : WaitRing.insertHead obj.ringHeadCode w.word
      (WaitRing.insertPoint stP.objects obj.ringHeadCode w.word) = obj'.ringHeadCode := by
    rw [WaitRing.insertHead_insertPoint hIP, hH]
    have hpw : WaitRing.prioAt stP.objects w.word = WaitRing.prioAt st.objects w.word := by
      simp only [WaitRing.prioAt, hTw', hW', hSw.2.2.2.2]
    unfold WaitRing.headAfterInsert
    by_cases h0 : obj.ringHeadCode = 0
    · simp [h0]
    · have hhq : obj.ringHeadCode ∈ q := hq.word_mem h0
      obtain ⟨ty, hy⟩ := (hlive _ hhq).2
      obtain ⟨tx, hTx, _, hS⟩ := park _ ty (hxw _ hhq) hy
      have hph : WaitRing.prioAt stP.objects obj.ringHeadCode =
          WaitRing.prioAt st.objects obj.ringHeadCode := by
        simp only [WaitRing.prioAt, hTx, hy, hS.2.2.2.2]
      rw [hph, hpw]
  have hL := WaitRing.LinkRewrite.insertLinks stP.objects obj.ringHeadCode w.word
    (WaitRing.insertPoint stP.objects obj.ringHeadCode w.word)
  have hfoot : ∀ y, y ∉ q → y ≠ w.word →
      (WaitRing.insertLinks stP.objects obj.ringHeadCode w.word
        (WaitRing.insertPoint stP.objects obj.ringHeadCode w.word))[WaitRing.keyOf y]? =
        stP.objects[WaitRing.keyOf y]? := by
    intro y hy hyw
    by_cases hy0 : y = 0
    · subst hy0; exact WaitRing.insertLinks_get_zero _ _ _ _
    · exact WaitRing.insertLinks_get_of_not_mem hIP hliveP hq.fits hwF hy hyw hy0
  rw [hHead] at hI1
  rw [← hO] at hL hI1 hfoot
  have hNst' : st'.objects[nid]? = some obj' := by
    rw [hL.non_tcb fun x h => by rw [hPN] at h; cases h; exact hnt hPNH _ rfl]; exact hPN
  -- an object that is no TCB, at a key other than the holder's and `w`'s,
  -- stood there before and stands there after
  have otherB : ∀ (k : SeLe4n.ObjId) (o : KernelObject), k ≠ nid → k ≠ w.toObjId →
      (∀ x, o ≠ .tcb x) → st'.objects[k]? = some o → st.objects[k]? = some o := by
    intro k o hk hkw hnto hO'
    have hP : stP.objects[k]? = some o := by
      rcases hL.2.2 k with h | ⟨_, t1, _, h1, _⟩
      · rw [← h]; exact hO'
      · rw [hO'] at h1; cases h1; exact absurd rfl (hnto t1)
    exact KernelObject.map_withoutRunLinks_of_not_tcb (hPO k hk hkw).symm hP (fun x e => hnto x e)
  have otherF : ∀ (k : SeLe4n.ObjId) (o : KernelObject), k ≠ nid → k ≠ w.toObjId →
      (∀ x, o ≠ .tcb x) → st.objects[k]? = some o → st'.objects[k]? = some o := by
    intro k o hk hkw hnto hO0
    have hP : stP.objects[k]? = some o :=
      KernelObject.map_withoutRunLinks_of_not_tcb (hPO k hk hkw) hO0 (fun x e => hnto x e)
    rw [hL.non_tcb fun x h => by rw [hP] at h; cases h; exact hnto x rfl]; exact hP
  -- a thread waiting after is `w` on the holder, or waited in the same state before
  have back : ∀ (x : WaitRing.Word) (tx : TCB) (oid : SeLe4n.ObjId),
      st'.objects[WaitRing.keyOf x]? = some (.tcb tx) → tx.ipcState.ringWait? = some oid →
      (x = w.word ∧ oid = nid ∧ tx.ipcState = tw.ipcState) ∨
        (x ≠ w.word ∧ ∃ ty, st.objects[WaitRing.keyOf x]? = some (.tcb ty) ∧
          ty.ipcState = tx.ipcState) := by
    intro x tx oid hx hb
    obtain ⟨t1, h1, r⟩ := hL.tcb_bwd hx
    have hI1 : tx.ipcState = t1.ipcState := tcbNtfnLinkRewrite.ipcState r
    by_cases e : x = w.word
    · subst e; rw [hTw'] at h1; cases h1
      rw [hI1, hBw] at hb
      exact Or.inl ⟨rfl, (Option.some.inj hb).symm, hI1⟩
    · obtain ⟨ty, hy, hI, _⟩ := tcb_ring_of_map_withoutRunLinks
        (hPO _ (hNidP h1) fun e' => e (WaitRing.keyOf_eq_toObjId e')).symm h1
      exact Or.inr ⟨e, ty, hy, hI.trans hI1.symm⟩
  have hsub : ∀ x ∈ q, x ∈ l1 ++ w.word :: l2 := by
    intro x hx; rw [hqe] at hx; simp only [List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  refine waitRingsConsistent.intro (fun oid o2 hO2 hH2 => ?_) (fun tid tcb oid hTt hBt => ?_)
    (fun tid tx hTx hNBx => ?_)
  · by_cases e : oid = nid
    · subst oid
      rw [hNst'] at hO2; cases hO2
      refine ⟨l1 ++ w.word :: l2, hI1, fun x => ⟨fun hx => ?_, fun ⟨tx, hTx, hBx⟩ => ?_⟩,
        fun x hx => ?_⟩
      rotate_left 2
      · rw [hqe] at hq
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with h | h | h
        · exact hq.fits x (List.mem_append_left _ h)
        · exact h ▸ hwF
        · exact hq.fits x (List.mem_append_right _ h)
      · by_cases e : x = w.word
        · subst e
          obtain ⟨t1, h1, r⟩ := hL.tcb_fwd hTw'
          exact ⟨t1, h1, by rw [tcbNtfnLinkRewrite.ipcState r]; exact hBw⟩
        · have hxq : x ∈ q := by
            rw [hqe]; simp only [List.mem_append, List.mem_cons] at hx ⊢
            rcases hx with h | h | h
            · exact Or.inl h
            · exact absurd h e
            · exact Or.inr h
          obtain ⟨ty, hy, hby⟩ := (hq.2 x).mp hxq
          obtain ⟨tx, hTx, hI, _⟩ := park x ty e hy
          obtain ⟨t1, h1, r⟩ := hL.tcb_fwd hTx
          exact ⟨t1, h1, by rw [tcbNtfnLinkRewrite.ipcState r, hI]; exact hby⟩
      · rcases back x tx nid hTx hBx with ⟨h, _⟩ | ⟨_, ty, hy, hI⟩
        · rw [h]; simp
        · exact hsub x ((hq.2 x).mpr ⟨ty, hy, by rw [hI]; exact hBx⟩)
    · have hoW : oid ≠ w.toObjId := fun e' => by
        rw [e'] at hO2
        obtain ⟨t1, h1, _⟩ := hL.tcb_fwd hTw'
        have : st'.objects[w.toObjId]? = some (.tcb t1) := h1
        rw [this] at hO2; cases hO2; exact hnt hH2 _ rfl
      have hS0 := otherB oid o2 e hoW (hnt hH2) hO2
      obtain ⟨q2, hq2⟩ := hInv.holderRing hS0 hH2
      refine ⟨q2, hq2.transfer rfl (fun x hx ty hy => ?_) fun x tx hx hb => ?_⟩
      · obtain ⟨ty', hy', hby⟩ := (hq2.2 x).mp hx
        rw [hy] at hy'; cases hy'
        have hxq : x ∉ q := fun h => by
          obtain ⟨tz, hz, hbz⟩ := (hq.2 x).mp h
          rw [hy] at hz; cases hz
          rw [hby] at hbz; exact e (Option.some.inj hbz)
        have hxw' : x ≠ w.word := fun h => by
          subst h; rw [hW'] at hy; cases hy; rw [hWNB] at hby; cases hby
        obtain ⟨tx, hTx, hI, hS⟩ := park x ty hxw' hy
        exact ⟨tx, (hfoot x hxq hxw').trans hTx, hI, hS⟩
      · rcases back x tx oid hx hb with ⟨_, h, _⟩ | ⟨_, ty, hy, hI⟩
        · exact absurd h e
        · exact ⟨ty, hy, by rw [hI]; exact hb⟩
  · rcases back tid.word tcb oid hTt hBt with ⟨_, h, hI⟩ | ⟨_, ty, hy, hI⟩
    · subst h; exact ⟨obj', hNst', by rw [hI]; exact hFw⟩
    · have hBy : ty.ipcState.ringWait? = some oid := by rw [hI]; exact hBt
      by_cases e : oid = nid
      · subst e; exact ⟨obj', hNst', by rw [← hI]; exact hFits _ ty hy hBy⟩
      · obtain ⟨o, hO0, hF⟩ := hInv.holder hy hBy
        have hH0 := ThreadIpcState.isRingHolder_of_fits hF
        have hoW : oid ≠ w.toObjId := fun e' => by rw [e', hW] at hO0; cases hO0; exact hnt hH0 _ rfl
        exact ⟨o, otherF oid o e hoW (hnt hH0) hO0, by rw [← hI]; exact hF⟩
  · -- a thread waiting nowhere after is neither `w` nor a member, so nothing
    -- wrote its links
    have hTx' : st'.objects[WaitRing.keyOf tid.word]? = some (.tcb tx) := hTx
    obtain ⟨t1, h1, r⟩ := hL.tcb_bwd hTx'
    have hI1 : tx.ipcState = t1.ipcState := tcbNtfnLinkRewrite.ipcState r
    have hxw : tid.word ≠ w.word := fun e => by
      rw [e, hTw'] at h1; cases h1; rw [hI1, hBw] at hNBx; cases hNBx
    have hxq : tid.word ∉ q := fun h => by
      obtain ⟨ty, hy, hby⟩ := (hq.2 _).mp h
      obtain ⟨tx', hTx', hI, _⟩ := park _ ty hxw hy
      rw [h1] at hTx'; cases hTx'
      rw [hI1, hI, hby] at hNBx; cases hNBx
    have hEq : st'.objects[WaitRing.keyOf tid.word]? = stP.objects[WaitRing.keyOf tid.word]? := by
      exact hfoot _ hxq hxw
    rw [hEq, h1] at hTx'; cases hTx'
    obtain ⟨ty, hy, hI, hS⟩ := tcb_ring_of_map_withoutRunLinks
      (hPO _ (hNidP h1) fun e' => hxw (WaitRing.keyOf_eq_toObjId e')).symm h1
    obtain ⟨hP, hN⟩ := hInv.offRing (tid := tid) hy (by rw [hI]; first | exact hNBx | (rw [← hI1]; exact hNBx) | (rw [hI1] at hNBx; exact hNBx))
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
    · rw [TCB.proj_eq_of_withoutRunLinks_eq TCB.waitNextCode hTwE]; rfl
    · rw [TCB.proj_eq_of_withoutRunLinks_eq TCB.waitPrevCode hTwE]; rfl
    · rw [TCB.proj_eq_of_withoutRunLinks_eq TCB.runLeadNextCode hTwE]; rfl
    · rw [TCB.proj_eq_of_withoutRunLinks_eq TCB.runLeadPrevCode hTwE]; rfl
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

/-- WS-WQ: **the write set of a ring insertion**, over any table that agrees
with the one the neighbours are read from on ring reads: the link-in writes the
waiter and the ring neighbours `ringJoinNeighbours` names for the ring's first
waiter `h`; every other key holds what it held.  A notification wait and an
endpoint block are both this insertion. -/
theorem linkNtfnWaiter_objects_off_ring {o : ObjectStore} {stP : SystemState} {h : UInt64}
    {waiter : SeLe4n.ThreadId} (hA : WaitRing.RingFieldsAgree o stP.objects)
    (k : SeLe4n.ObjId) (hkW : waiter.toObjId ≠ k)
    (hR : ∀ t, (ringJoinNeighbours o h waiter).Names t → t.toObjId ≠ k) :
    (linkNtfnWaiter stP waiter h).objects[k]? = stP.objects[k]? := by
  show (WaitRing.insertLinks stP.objects _ waiter.word
      (WaitRing.insertPoint stP.objects _ waiter.word))[WaitRing.keyOf k.word]? =
    stP.objects[WaitRing.keyOf k.word]?
  by_cases hk0 : k.word = 0
  · rw [hk0]; exact WaitRing.insertLinks_get_zero _ _ _ _
  have hNe : ∀ (w : UInt64), (∀ t, SeLe4n.ThreadId.ofLinkCode w = some t →
      (ringJoinNeighbours o h waiter).Names t) → k.word ≠ w := fun w hw =>
    SeLe4n.ThreadId.word_ne_of_ofLinkCode hk0 fun t ht => hR t (hw t ht)
  have hRing : ∀ h', h = h' → h' ≠ 0 →
      ringJoinNeighbours o h waiter =
        let b := WaitRing.insertPoint o h' waiter.word
        let c := if b ≠ 0 then b else h'
        let pc := WaitRing.tcbWordAt o TCB.waitPrevCode c
        let startsRun := (b ≠ 0 ∧ b = h') ∨ WaitRing.prioAt o pc ≠ WaitRing.prioAt o waiter.word
        { waitPrev := SeLe4n.ThreadId.ofLinkCode pc
          waitNext := SeLe4n.ThreadId.ofLinkCode c
          leadPrev := if startsRun then
            SeLe4n.ThreadId.ofLinkCode (WaitRing.tcbWordAt o TCB.runLeadPrevCode c) else none } := by
    intro h' e h0; unfold ringJoinNeighbours; rw [e, ite_eq_right h0]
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

/-- WS-WQ: **the write set of a wait's link-in**, over any state that agrees
with the pre-state on ring reads: the link-in writes the waiter and the ring
neighbours the footprint names (`notificationWaitRing`, read before the park);
every other key holds what it held. -/
theorem linkNtfnWaiter_objects_off_of_agree {st stP : SystemState} {nid : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} (hA : WaitRing.RingFieldsAgree st.objects stP.objects)
    (k : SeLe4n.ObjId) (hkW : waiter.toObjId ≠ k)
    (hR : ∀ t, (notificationWaitRing st nid waiter).Names t → t.toObjId ≠ k) :
    (linkNtfnWaiter stP waiter (notificationWaitHeadCode st nid)).objects[k]? =
      stP.objects[k]? :=
  linkNtfnWaiter_objects_off_ring hA k hkW hR

/-- WS-WQ: …in particular after a park that blocked. -/
theorem linkNtfnWaiter_objects_off {st stP : SystemState} {nid : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} (hObjInv : st.objects.invExt)
    (hP : notificationWaitPark nid waiter st = .ok (none, stP)) (k : SeLe4n.ObjId)
    (hkW : waiter.toObjId ≠ k)
    (hR : ∀ t, (notificationWaitRing st nid waiter).Names t → t.toObjId ≠ k) :
    (linkNtfnWaiter stP waiter (notificationWaitHeadCode st nid)).objects[k]? =
      stP.objects[k]? :=
  linkNtfnWaiter_objects_off_of_agree (notificationWaitPark_ringFieldsAgree hObjInv hP) k hkW hR

/-- WS-WQ: a donation return rewrites only a TCB's binding words, so every
ring read is kept. -/
theorem ringFieldsAgree_of_donationPopFrame {st st' : SystemState}
    (h : donationPopFrame st st') : WaitRing.RingFieldsAgree st.objects st'.objects := by
  intro k
  cases hk : st.objects[k]? with
  | some o =>
    cases o with
    | tcb t =>
      obtain ⟨t', h', c, w, rfl⟩ := h.tcbFwd k t hk
      exact Or.inr ⟨t, _, rfl, h', ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    | _ =>
      refine Or.inl ⟨fun t e => (by cases e), fun t' e => ?_⟩
      obtain ⟨t, e', _⟩ := h.tcbBack k t' e
      rw [hk] at e'; cases e'
  | none =>
    refine Or.inl ⟨fun t e => (by cases e), fun t' e => ?_⟩
    obtain ⟨t, e', _⟩ := h.tcbBack k t' e
    rw [hk] at e'; cases e'

/-- WS-WQ: the pre-receive cleanup keeps every ring read. -/
theorem ringFieldsAgree_cleanupPreReceiveDonation {st : SystemState}
    (receiver : SeLe4n.ThreadId) (hObjInv : st.objects.invExt) :
    WaitRing.RingFieldsAgree st.objects (cleanupPreReceiveDonation st receiver).objects :=
  cleanupPreReceiveDonation_elimFrame (P := fun s => WaitRing.RingFieldsAgree st.objects s.objects)
    hObjInv (WaitRing.RingFieldsAgree.refl _) fun _ h => ringFieldsAgree_of_donationPopFrame h

/-- WS-WQ: the neighbours a join reads are ring reads. -/
theorem ringJoinNeighbours_of_agree {o o' : ObjectStore} (hA : WaitRing.RingFieldsAgree o o')
    (h : UInt64) (waiter : SeLe4n.ThreadId) :
    ringJoinNeighbours o' h waiter = ringJoinNeighbours o h waiter := by
  unfold ringJoinNeighbours
  simp only [hA.insertPoint, hA.prioAt,
    hA.tcbWordAt (f := TCB.waitPrevCode) (fun _ _ hs => hs.2.1),
    hA.tcbWordAt (f := TCB.runLeadPrevCode) (fun _ _ hs => hs.2.2.2.1)]

/-- WS-WQ: a write that changes only run-queue links keeps every ring read. -/
theorem ringFieldsAgree_of_objectsAgreeOffRunLinks {st st' : SystemState}
    (h : SystemState.objectsAgreeOffRunLinks st' st) :
    WaitRing.RingFieldsAgree st.objects st'.objects := by
  intro k
  have hk := h k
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

/-- WS-WQ: a thread-state and message write keeps every ring read. -/
theorem ringFieldsAgree_of_storeTcbIpcStateAndMessage {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {s : ThreadIpcState} {msg : Option IpcMessage}
    (hObjInv : st.objects.invExt) (h : storeTcbIpcStateAndMessage st tid s msg = .ok st') :
    WaitRing.RingFieldsAgree st.objects st'.objects :=
  ringFieldsAgree_of_modifyTcb
    (f := fun tcb => TCB.setIpcState { tcb with pendingMessage := msg } s)
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) hObjInv h

/-- WS-WQ: two states that agree on ring reads and hold the same endpoint join
the same neighbours. -/
theorem endpointJoinNeighbours_of_agree {st st' : SystemState} {eid : SeLe4n.ObjId}
    (hA : WaitRing.RingFieldsAgree st.objects st'.objects)
    (hE : ∀ ep, st'.objects[eid]? = some (.endpoint ep) ↔ st.objects[eid]? = some (.endpoint ep))
    (waiter : SeLe4n.ThreadId) :
    endpointJoinNeighbours st' eid waiter = endpointJoinNeighbours st eid waiter := by
  have hG : st'.getEndpoint? eid = st.getEndpoint? eid := by
    unfold SystemState.getEndpoint?
    split <;> split
    · next ep1 hC _ ep2 hS => rw [(hE ep2).mpr hS] at hC; cases hC; rfl
    · next ep1 hC _ hS => exact absurd ((hE ep1).mp hC) (hS ep1)
    · next hC _ ep2 hS => exact absurd ((hE ep2).mpr hS) (hC ep2)
    · rfl
  unfold endpointJoinNeighbours
  rw [hG]
  split
  · exact ringJoinNeighbours_of_agree hA _ _
  · rfl

/-- WS-WQ: two TCBs with the same ring fields name the same ring neighbours. -/
theorem WaitRing.SameRingFields.ringNeighbours {t' t : TCB} (h : WaitRing.SameRingFields t' t) :
    t'.ringNeighbours = t.ringNeighbours := by
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  unfold TCB.ringNeighbours; rw [h1, h2, h3, h4]

/-- WS-WQ: a TCB of the later table is a TCB of the earlier with the same ring
fields. -/
theorem WaitRing.RingFieldsAgree.tcb_back {o o' : ObjectStore} (hA : WaitRing.RingFieldsAgree o o')
    {k : SeLe4n.ObjId} {t' : TCB} (h : o'[k]? = some (.tcb t')) :
    ∃ t, o[k]? = some (.tcb t) ∧ WaitRing.SameRingFields t' t := by
  rcases hA k with ⟨_, h2⟩ | ⟨t, u, e1, e2, hs⟩
  · exact absurd h (h2 t')
  · rw [h] at e2; cases e2; exact ⟨t, e1, hs⟩

/-- WS-WQ: a write that carries every TCB forward with its ring fields and
creates none keeps every ring read. -/
theorem ringFieldsAgree_of_tcbFwdBack {o o' : ObjectStore}
    (hF : ∀ (k : SeLe4n.ObjId) (t : TCB), o[k]? = some (.tcb t) →
      ∃ t', o'[k]? = some (.tcb t') ∧ WaitRing.SameRingFields t' t)
    (hB : ∀ (k : SeLe4n.ObjId) (t' : TCB), o'[k]? = some (.tcb t') →
      ∃ t, o[k]? = some (.tcb t)) :
    WaitRing.RingFieldsAgree o o' := by
  intro k
  cases hk : o[k]? with
  | some x =>
    cases x with
    | tcb t =>
      obtain ⟨t', h', hs⟩ := hF k t hk
      exact Or.inr ⟨t, t', rfl, h', hs⟩
    | _ =>
      refine Or.inl ⟨fun t e => (by cases e), fun t' e => ?_⟩
      obtain ⟨t, e'⟩ := hB k t' e
      rw [hk] at e'; cases e'
  | none =>
    refine Or.inl ⟨fun t e => (by cases e), fun t' e => ?_⟩
    obtain ⟨t, e'⟩ := hB k t' e
    rw [hk] at e'; cases e'

/-- WS-WQ: every neighbour a join names in a later state is named by the same
join in an earlier one that agrees on ring reads and held the endpoint (a later
state with no endpoint there names none). -/
theorem endpointJoinNeighbours_names_of_back {st st' : SystemState} {eid : SeLe4n.ObjId}
    (hA : WaitRing.RingFieldsAgree st.objects st'.objects)
    (hB : ∀ ep, st'.objects[eid]? = some (.endpoint ep) → st.objects[eid]? = some (.endpoint ep))
    {waiter t : SeLe4n.ThreadId} (h : (endpointJoinNeighbours st' eid waiter).Names t) :
    (endpointJoinNeighbours st eid waiter).Names t := by
  unfold endpointJoinNeighbours SystemState.getEndpoint? at h ⊢
  cases hE : st'.objects[eid]? with
  | some o =>
    cases o with
    | endpoint ep =>
      simp only [hE] at h
      simp only [hB ep hE]
      rw [← ringJoinNeighbours_of_agree hA]; exact h
    | _ => simp [hE, RingNeighbours.Names] at h
  | none => simp [hE, RingNeighbours.Names] at h

/-- WS-WQ: the pre-receive cleanup leaves the neighbours an endpoint join reads. -/
theorem endpointJoinNeighbours_cleanupPreReceiveDonation {st : SystemState}
    (receiver : SeLe4n.ThreadId) (hObjInv : st.objects.invExt) (eid : SeLe4n.ObjId)
    (waiter : SeLe4n.ThreadId) :
    endpointJoinNeighbours (cleanupPreReceiveDonation st receiver) eid waiter =
      endpointJoinNeighbours st eid waiter :=
  endpointJoinNeighbours_of_agree (ringFieldsAgree_cleanupPreReceiveDonation receiver hObjInv)
    (fun ep => ⟨cleanupPreReceiveDonation_endpoint_backward st receiver hObjInv eid ep,
      cleanupPreReceiveDonation_endpoint_forward st receiver hObjInv eid ep⟩) waiter

end SeLe4n.Kernel
