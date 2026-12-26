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
state and the ring fields that are no run link: its leader links and its
priority.  WS-WQ WQ3.3: the wait pair is the run links too, so the agreement
says nothing of it (`tcb_ring_of_map_withoutRunLinks`). -/
theorem tcb_ipc_of_map_withoutRunLinks {a b : Option KernelObject} {t : TCB}
    (h : a.map KernelObject.withoutRunLinks = b.map KernelObject.withoutRunLinks)
    (hb : b = some (.tcb t)) :
    ∃ t', a = some (.tcb t') ∧ t'.ipcState = t.ipcState ∧
      t'.runLeadNextCode = t.runLeadNextCode ∧ t'.runLeadPrevCode = t.runLeadPrevCode ∧
      t'.priority = t.priority := by
  obtain ⟨t', ha, e⟩ := KernelObject.map_withoutRunLinks_tcb h hb
  exact ⟨t', ha, TCB.proj_eq_of_withoutRunLinks_eq (·.ipcState) e,
    TCB.proj_eq_of_withoutRunLinks_eq (·.runLeadNextCode) e,
    TCB.proj_eq_of_withoutRunLinks_eq (·.runLeadPrevCode) e,
    TCB.proj_eq_of_withoutRunLinks_eq (·.priority) e⟩

/-- A TCB read through an agreement off the run-queue fields, whose wait pair
the step kept, keeps its IPC state and everything its ring reads. -/
theorem tcb_ring_of_map_withoutRunLinks {a b : Option KernelObject} {t : TCB}
    (h : a.map KernelObject.withoutRunLinks = b.map KernelObject.withoutRunLinks)
    (hb : b = some (.tcb t))
    (hP : ∀ t', a = some (.tcb t') → t'.ipcState = t.ipcState →
      t'.waitPrevWord = t.waitPrevWord ∧ t'.waitNextWord = t.waitNextWord) :
    ∃ t', a = some (.tcb t') ∧ t'.ipcState = t.ipcState ∧ WaitRing.SameRingFields t' t := by
  obtain ⟨t', ha, hI, hGn, hGp, hPr⟩ := tcb_ipc_of_map_withoutRunLinks h hb
  obtain ⟨hPv, hNx⟩ := hP t' ha hI
  exact ⟨t', ha, hI, by simp only [TCB.waitNextCode, hNx], by simp only [TCB.waitPrevCode, hPv],
    hGn, hGp, hPr⟩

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

/-- A link rewrite keeps a TCB's run core. -/
theorem tcbNtfnLinkRewrite.runCoreCode {a b : TCB} (h : tcbNtfnLinkRewrite a b) :
    a.runCoreCode = b.runCoreCode := by
  obtain ⟨_, _, _, _, rfl⟩ := h; rfl

/-- WS-WQ WQ3.3: a run write leaves the pair and the run core of a thread on no
run queue that waits on a ring. -/
theorem _root_.SeLe4n.Model.TCB.RunPairStep.kept_of_waiting {tx ty : TCB} {oid : SeLe4n.ObjId}
    (h : tx.RunPairStep ty) (hq : SeLe4n.Kernel.Concurrency.numCores ≤ ty.runCoreCode)
    (hB : ty.ipcState.ringWait? = some oid) :
    tx.waitPrevWord = ty.waitPrevWord ∧ tx.waitNextWord = ty.waitNextWord ∧
      tx.runCoreCode = ty.runCoreCode := by
  rcases h with h | ⟨hq' | hr, _⟩
  · exact h
  · exact absurd hq' (Nat.not_lt.mpr hq)
  · rw [hr] at hB; cases hB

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
      tx.ipcState.ringWait? = none → SeLe4n.Kernel.Concurrency.numCores ≤ tx.runCoreCode →
      (tx.waitPrevCode = 0 ∧ tx.waitNextCode = 0) ∨
        ∃ ty, st.objects[tid.toObjId]? = some (.tcb ty) ∧ ty.ipcState.ringWait? = none ∧
          SeLe4n.Kernel.Concurrency.numCores ≤ ty.runCoreCode ∧
          tx.waitPrevCode = ty.waitPrevCode ∧ tx.waitNextCode = ty.waitNextCode)
    (hUnq : ∀ (tid : SeLe4n.ThreadId) (tx : TCB) (oid : SeLe4n.ObjId),
      st'.objects[tid.toObjId]? = some (.tcb tx) → tx.ipcState.ringWait? = some oid →
      SeLe4n.Kernel.Concurrency.numCores ≤ tx.runCoreCode) :
    waitRingsConsistent st' := by
  refine waitRingsConsistent.intro (fun oid obj' hO' hH' => ?_) (fun tid tcb oid hT hB => ?_)
    (fun tid tx hT hNB hNQ => ?_) hUnq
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
  · rcases hOff tid tx hT hNB hNQ with h0 | ⟨ty, hTy, hNBy, hNQy, hP, hN⟩
    · exact h0
    · obtain ⟨hP0, hN0⟩ := hInv.offRing hTy hNBy hNQy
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
      SeLe4n.Kernel.Concurrency.numCores ≤ tcb.runCoreCode →
      st'.objects[tid.toObjId]? = st.objects[tid.toObjId]? ∨
        (tcb.waitPrevCode = 0 ∧ tcb.waitNextCode = 0)) :
    waitRingsConsistent st' :=
  waitRingsConsistent_of_ringFrame hInv
    (fun k obj hO hH => ⟨obj, hHolderBack k obj hO hH, hH, rfl⟩)
    (fun k obj tid tcb hO hT hB hF => ⟨obj, hHolderFwd k obj tid tcb hO hT hB, hF⟩)
    (fun tid ty oid hT hB => ⟨ty, (hWaitPre tid ty oid hT hB).trans hT, rfl, .refl ty⟩)
    (fun tid tx oid hT hB => ⟨tx, (hWaitPost tid tx oid hT hB).symm.trans hT, rfl⟩)
    (fun tid tx hT hNB hNQ => (hUnblocked tid tx hT hNB hNQ).elim
      (fun e => .inr ⟨tx, e.symm.trans hT, hNB, hNQ, rfl, rfl⟩) .inl)
    (fun tid tx oid hT hB => hInv.unqueued ((hWaitPost tid tx oid hT hB).symm.trans hT) hB)

/-- A ring holder read through an agreement off the run-queue fields is the
same object. -/
theorem holder_of_map_withoutRunLinks {a b : Option KernelObject} {obj : KernelObject}
    (h : a.map KernelObject.withoutRunLinks = b.map KernelObject.withoutRunLinks)
    (hb : b = some obj) (hH : obj.isRingHolder) : a = some obj :=
  KernelObject.map_withoutRunLinks_of_not_tcb h hb (fun t e => by
    subst e; exact absurd hH (by simp [KernelObject.isRingHolder]))

/-- WS-WQ WQ3.3: a run write leaves a waiter's pair alone.  A waiter is on no
run queue (the ring invariant's ownership clause) and is not ready, so a run step
(`objectsRunStep`) keeps its pair and its run core. -/
theorem waiter_kept_of_runPairStep {st : SystemState} (hInv : waitRingsConsistent st)
    {k : SeLe4n.ThreadId} {tx ty : TCB} {oid : SeLe4n.ObjId}
    (hy : st.objects[k.toObjId]? = some (.tcb ty)) (hB : ty.ipcState.ringWait? = some oid)
    (h : tx.RunPairStep ty) :
    tx.waitPrevWord = ty.waitPrevWord ∧ tx.waitNextWord = ty.waitNextWord ∧
      tx.runCoreCode = ty.runCoreCode :=
  h.kept_of_waiting (hInv.unqueued hy hB) hB

/-- WS-WQ WQ3.3: **what the wait rings read of a thread's shared pair**, kept by
a step.  A thread waiting on a ring off every run queue keeps its pair and run
core; a thread left off every run queue either holds an empty pair or was off
every run queue before with the same pair.  A run write (`TCB.RunPairStep`)
keeps it, and, unlike a run write, two of these in turn are one whenever the
thread waits on the same ring throughout. -/
def _root_.SeLe4n.Model.TCB.WaitPairKept (tx ty : TCB) : Prop :=
  (∀ oid, ty.ipcState.ringWait? = some oid →
      SeLe4n.Kernel.Concurrency.numCores ≤ ty.runCoreCode →
      tx.waitPrevWord = ty.waitPrevWord ∧ tx.waitNextWord = ty.waitNextWord ∧
        tx.runCoreCode = ty.runCoreCode) ∧
    (SeLe4n.Kernel.Concurrency.numCores ≤ tx.runCoreCode →
      (tx.waitPrevWord = 0 ∧ tx.waitNextWord = 0) ∨
        (SeLe4n.Kernel.Concurrency.numCores ≤ ty.runCoreCode ∧
          tx.waitPrevWord = ty.waitPrevWord ∧ tx.waitNextWord = ty.waitNextWord))

theorem _root_.SeLe4n.Model.TCB.WaitPairKept.of_kept {tx ty : TCB}
    (hP : tx.waitPrevWord = ty.waitPrevWord) (hN : tx.waitNextWord = ty.waitNextWord)
    (hC : tx.runCoreCode = ty.runCoreCode) : tx.WaitPairKept ty :=
  ⟨fun _ _ _ => ⟨hP, hN, hC⟩, fun hq => .inr ⟨hC ▸ hq, hP, hN⟩⟩

theorem _root_.SeLe4n.Model.TCB.WaitPairKept.refl (t : TCB) : t.WaitPairKept t :=
  .of_kept rfl rfl rfl

/-- A run write keeps what the rings read of the pair. -/
theorem _root_.SeLe4n.Model.TCB.WaitPairKept.of_runPairStep {tx ty : TCB}
    (h : tx.RunPairStep ty) : tx.WaitPairKept ty := by
  refine ⟨fun _ hB hq => h.kept_of_waiting hq hB, fun hq => ?_⟩
  rcases h with ⟨hP, hN, hC⟩ | ⟨_, h0⟩
  · exact .inr ⟨hC ▸ hq, hP, hN⟩
  · exact .inl (h0 hq)

/-- Two steps in turn, the middle thread waiting where the first did. -/
theorem _root_.SeLe4n.Model.TCB.WaitPairKept.trans {x y z : TCB} (h₂ : x.WaitPairKept y)
    (h₁ : y.WaitPairKept z) (hW : y.ipcState.ringWait? = z.ipcState.ringWait?) :
    x.WaitPairKept z := by
  refine ⟨fun oid hB hq => ?_, fun hq => ?_⟩
  · obtain ⟨hP₁, hN₁, hC₁⟩ := h₁.1 oid hB hq
    obtain ⟨hP₂, hN₂, hC₂⟩ := h₂.1 oid (hW ▸ hB) (hC₁ ▸ hq)
    exact ⟨hP₂.trans hP₁, hN₂.trans hN₁, hC₂.trans hC₁⟩
  · rcases h₂.2 hq with h0 | ⟨hqy, hP₂, hN₂⟩
    · exact .inl h0
    · rcases h₁.2 hqy with ⟨hP₁, hN₁⟩ | ⟨hqz, hP₁, hN₁⟩
      · exact .inl ⟨hP₂.trans hP₁, hN₂.trans hN₁⟩
      · exact .inr ⟨hqz, hP₂.trans hP₁, hN₂.trans hN₁⟩

/-- WS-WQ WQ3.3: **what the wait rings read of a thread's links**, kept by a
step: its shared pair as `TCB.WaitPairKept` says, and its two run-leader
links. -/
def _root_.SeLe4n.Model.TCB.RingLinksStep (tx ty : TCB) : Prop :=
  tx.WaitPairKept ty ∧ tx.runLeadPrevWord = ty.runLeadPrevWord ∧
    tx.runLeadNextWord = ty.runLeadNextWord

theorem _root_.SeLe4n.Model.TCB.RingLinksStep.refl (t : TCB) : t.RingLinksStep t :=
  ⟨.refl t, rfl, rfl⟩

theorem _root_.SeLe4n.Model.TCB.RingLinksStep.trans {x y z : TCB} (h₂ : x.RingLinksStep y)
    (h₁ : y.RingLinksStep z) (hW : y.ipcState.ringWait? = z.ipcState.ringWait?) :
    x.RingLinksStep z :=
  ⟨h₂.1.trans h₁.1 hW, h₂.2.1.trans h₁.2.1, h₂.2.2.trans h₁.2.2⟩

/-- A run write keeping the run-leader links. -/
theorem _root_.SeLe4n.Model.TCB.RingLinksStep.of_runPairStep {tx ty : TCB}
    (h : tx.RunPairStep ty) (hP : tx.runLeadPrevWord = ty.runLeadPrevWord)
    (hN : tx.runLeadNextWord = ty.runLeadNextWord) : tx.RingLinksStep ty :=
  ⟨.of_runPairStep h, hP, hN⟩

/-- The same four links and the same run core. -/
theorem _root_.SeLe4n.Model.TCB.RingLinksStep.of_ringLinks {tx ty : TCB}
    (h : tx.ringLinks = ty.ringLinks) (hC : tx.runCoreCode = ty.runCoreCode) :
    tx.RingLinksStep ty := by
  simp only [TCB.ringLinks, TCB.waitPrevCode, TCB.waitNextCode, TCB.runLeadPrevCode,
    TCB.runLeadNextCode, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨.of_kept (UInt32.toUInt64_inj.mp h1) (UInt32.toUInt64_inj.mp h2) hC,
    UInt32.toUInt64_inj.mp h3, UInt32.toUInt64_inj.mp h4⟩

/-- What a ring reads of a waiter, off every run queue, under such a step. -/
theorem _root_.SeLe4n.Model.TCB.RingLinksStep.sameRingFields {tx ty : TCB} {oid : SeLe4n.ObjId}
    (h : tx.RingLinksStep ty) (hB : ty.ipcState.ringWait? = some oid)
    (hq : SeLe4n.Kernel.Concurrency.numCores ≤ ty.runCoreCode)
    (hPr : tx.priority = ty.priority) : WaitRing.SameRingFields tx ty := by
  obtain ⟨hP, hN, -⟩ := h.1.1 oid hB hq
  exact ⟨by simp only [TCB.waitNextCode, hN], by simp only [TCB.waitPrevCode, hP],
    by simp only [TCB.runLeadNextCode, h.2.2], by simp only [TCB.runLeadPrevCode, h.2.1], hPr⟩
/-- WS-WQ WQ3.3: **a ring removal keeps every core's run queue**, followed by
writes to the ring's holder and to the leaving thread alone, which stays off
every run queue: the removal writes no queued thread (its ring holds none). -/
theorem runQueueRefinedOnCore_of_ringRemove {st st' : SystemState}
    {nid : SeLe4n.ObjId} {obj : KernelObject} {t : SeLe4n.ThreadId} {tt : TCB}
    {c : SeLe4n.Kernel.Concurrency.CoreId}
    (hInv : waitRingsConsistent st)
    (hN : st.objects[nid]? = some obj) (hNH : obj.isRingHolder)
    (hT : st.objects[t.toObjId]? = some (.tcb tt)) (hB : tt.ipcState.ringWait? = some nid)
    (hS : st'.scheduler = st.scheduler)
    (hPostN : ∀ t', st'.objects[nid]? ≠ some (.tcb t'))
    (hPostT : ∀ t', st'.objects[t.toObjId]? = some (.tcb t') →
      SeLe4n.Kernel.Concurrency.numCores ≤ t'.runCoreCode)
    (hPostO : ∀ x, x ≠ nid → x ≠ t.toObjId →
      st'.objects[x]? = (WaitRing.removeLinks st.objects obj.ringHeadCode t.word)[x]?)
    (h : st.runQueueRefinedOnCore c) : st'.runQueueRefinedOnCore c := by
  obtain ⟨q, hq⟩ := hInv.holderRing hN hNH
  have htq : t.word ∈ q := hq.mem_of_waits hT hB
  have hUt := hInv.unqueued hT hB
  have hNid : ∀ {k : SeLe4n.ObjId} {x : TCB}, st.objects[k]? = some (.tcb x) → k ≠ nid :=
    fun hk e => by
      subst e; rw [hN] at hk; cases hk
      exact absurd hNH (by simp [KernelObject.isRingHolder])
  refine SystemState.runQueueRefinedOnCore_of_queuedKept hS (fun k t' h' hq' => ?_)
    (fun k t0 h0 hq0 => ?_) h
  · by_cases hkn : k = nid
    · subst hkn; exact absurd h' (hPostN t')
    by_cases hkt : k = t.toObjId
    · subst hkt; have := hPostT t' h'; omega
    rw [hPostO k hkn hkt] at h'
    rcases (WaitRing.LinkRewrite.removeLinks st.objects obj.ringHeadCode t.word).2.2 k with
      e | ⟨t0, t1, h0, h1, r⟩
    · rw [← e]; exact h'
    · rw [h1] at h'; cases h'
      have hc : t'.runCoreCode = t0.runCoreCode := r.field TCB.runCoreCode (fun _ _ _ _ _ => rfl)
      rw [← hInv.removeLinks_get_queued hq htq h0 (hc ▸ hq'), h1]
  · have hkt : k ≠ t.toObjId := fun e => by subst e; rw [hT] at h0; cases h0; omega
    rw [hPostO k (hNid h0) hkt]
    exact hInv.removeLinks_get_queued hq htq h0 hq0


/-- WS-WQ WQ3.3: a step of the run-queue frame keeps the wait pair of a thread
on a ring. -/
theorem pair_kept_of_runPairStep {st : SystemState} (hInv : waitRingsConsistent st)
    {k : SeLe4n.ObjId} {tx ty : TCB} (hy : st.objects[k]? = some (.tcb ty))
    (hr : WaitRing.OnRing ty.ipcState) (h : tx.RunPairStep ty) :
    tx.waitPrevWord = ty.waitPrevWord ∧ tx.waitNextWord = ty.waitNextWord := by
  obtain ⟨oid, hB⟩ := (ThreadIpcState.onRing_iff _).mp hr
  have hy' : st.objects[(SeLe4n.ThreadId.ofObjId k).toObjId]? = some (.tcb ty) := hy
  obtain ⟨hP, hN, _⟩ := waiter_kept_of_runPairStep hInv hy' hB h
  exact ⟨hP, hN⟩

/-- WS-WQ WQ3.3: a TCB read through an agreement off the run-queue fields keeps
what the rings read of it, given its pair is kept while it waits on a ring. -/
theorem tcb_kept_of_map_withoutRunLinks {a b : Option KernelObject} {t : TCB}
    (h : a.map KernelObject.withoutRunLinks = b.map KernelObject.withoutRunLinks)
    (hb : b = some (.tcb t))
    (hP : ∀ t', a = some (.tcb t') → WaitRing.OnRing t.ipcState →
      t'.waitPrevWord = t.waitPrevWord ∧ t'.waitNextWord = t.waitNextWord) :
    ∃ t', a = some (.tcb t') ∧ WaitRing.RingFieldsKept t' t := by
  obtain ⟨t', ha, hI, hGn, hGp, hPr⟩ := tcb_ipc_of_map_withoutRunLinks h hb
  refine ⟨t', ha, hGn, hGp, hPr, fun hr => ?_⟩
  obtain ⟨hPv, hNx⟩ := hP t' ha hr
  exact ⟨hI, by simp only [TCB.waitNextCode, hNx], by simp only [TCB.waitPrevCode, hPv]⟩

/-- WS-ZA ZA4.5: a step that writes nothing but run-queue fields keeps the
rings — every one reads notifications, endpoints and the TCBs' IPC state, wait
links and priority.  WS-WQ WQ3.3: the run queue shares the wait pair, so the
step must also be a run step (`objectsRunStep`): it writes the pair of queued or
ready threads alone, never a waiter's. -/
theorem waitRingsConsistent_of_objectsAgreeOffRunLinks {st st' : SystemState}
    (h : st'.objectsAgreeOffRunLinks st) (hS : st'.objectsRunStep st)
    (hInv : waitRingsConsistent st) :
    waitRingsConsistent st' :=
  waitRingsConsistent_of_ringFrame hInv
    (fun k obj hO hH => ⟨obj, holder_of_map_withoutRunLinks (h k).symm hO hH, hH, rfl⟩)
    (fun k obj _ _ hO _ _ hF =>
      ⟨obj, holder_of_map_withoutRunLinks (h k) hO (ThreadIpcState.isRingHolder_of_fits hF), hF⟩)
    (fun tid ty _ hT hB => tcb_ring_of_map_withoutRunLinks (h tid.toObjId) hT
      fun tx hx _ =>
        let ⟨hP, hN, _⟩ := waiter_kept_of_runPairStep hInv hT hB (hS _ tx ty hx hT)
        ⟨hP, hN⟩)
    (fun tid _ _ hT _ =>
      let ⟨ty, hTy, hI, _⟩ := tcb_ipc_of_map_withoutRunLinks (h tid.toObjId).symm hT
      ⟨ty, hTy, hI⟩)
    (fun tid tx hT hNB hNQ => by
      obtain ⟨ty, hTy, hI, -⟩ := tcb_ipc_of_map_withoutRunLinks (h tid.toObjId).symm hT
      rcases hS _ tx ty hT hTy with ⟨hP, hN, hC⟩ | ⟨-, h0⟩
      · exact .inr ⟨ty, hTy, hI ▸ hNB, hC ▸ hNQ, by simp only [TCB.waitPrevCode, hP],
          by simp only [TCB.waitNextCode, hN]⟩
      · obtain ⟨hP, hN⟩ := h0 hNQ
        exact .inl ⟨by simp only [TCB.waitPrevCode, hP]; rfl,
          by simp only [TCB.waitNextCode, hN]; rfl⟩)
    (fun tid tx oid hT hB => by
      obtain ⟨ty, hTy, hI, -⟩ := tcb_ipc_of_map_withoutRunLinks (h tid.toObjId).symm hT
      have hBy : ty.ipcState.ringWait? = some oid := hI ▸ hB
      obtain ⟨-, -, hC⟩ := waiter_kept_of_runPairStep hInv hTy hBy (hS _ tx ty hT hTy)
      exact hC ▸ hInv.unqueued hTy hBy)

/-- One object written, at a key that holds a TCB waiting on nothing before the
write and after it: the rings are untouched. -/
theorem waitRingsConsistent_of_unblocked_tcb_write {st st' : SystemState}
    {tid : SeLe4n.ThreadId}
    (hInv : waitRingsConsistent st)
    (hPre : ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState.ringWait? = none)
    (hPost : ∃ tcb, st'.objects[tid.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState.ringWait? = none)
    (hLinks : ∀ t0 t1, st.objects[tid.toObjId]? = some (.tcb t0) →
      st'.objects[tid.toObjId]? = some (.tcb t1) →
      t1.waitPrevCode = t0.waitPrevCode ∧ t1.waitNextCode = t0.waitNextCode ∧
        t1.runCoreCode = t0.runCoreCode)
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
  · intro x tcb hT _ hNQ
    by_cases h : x.toObjId = tid.toObjId
    · rw [h, hT1] at hT; cases hT
      obtain ⟨hP, hN, hC⟩ := hLinks t0 t1 hT0 hT1
      obtain ⟨hP0, hN0⟩ := hInv.offRing hT0 hNB0 (hC ▸ hNQ)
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
    (fun tid tx hT hNB hNQ => .inr ⟨tx, by rw [← hO _ (hTcb' _ _ hT)]; exact hT, hNB, hNQ, rfl, rfl⟩)
    (fun tid tx _ hT hB => hInv.unqueued (by rw [← hO _ (hTcb' _ _ hT)]; exact hT) hB)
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
        tx.waitPrevCode = ty.waitPrevCode ∧ tx.waitNextCode = ty.waitNextCode ∧
        tx.runCoreCode = ty.runCoreCode) :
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
    (fun _ tx hT hNB hNQ =>
      let ⟨ty, hTy, hI, hP, hN, hC⟩ := hBwd _ tx hT
      .inr ⟨ty, hTy, by rw [← hI.ringWait?]; exact hNB, hC ▸ hNQ, hP, hN⟩)
    (fun _ tx _ hT hB =>
      let ⟨ty, hTy, hI, _, _, hC⟩ := hBwd _ tx hT
      hC ▸ hInv.unqueued hTy (by rw [← hI.ringWait?]; exact hB))

/-- WS-WQ WQ3.3: **the ring-step frame**: ring holders unchanged, and every
TCB, read in either direction, in a state the rings cannot tell apart, with
its links stepped as `TCB.RingLinksStep` says, and read forward with its
priority.  A run write to a queued or ready thread, and a write to fields the
rings do not read, are both such steps. -/
theorem waitRingsConsistent_of_ringStepFrame {st st' : SystemState}
    (hInv : waitRingsConsistent st)
    (hHolderBack : ∀ (k : SeLe4n.ObjId) (obj : KernelObject),
      st'.objects[k]? = some obj → obj.isRingHolder → st.objects[k]? = some obj)
    (hHolderFwd : ∀ (k : SeLe4n.ObjId) (obj : KernelObject),
      st.objects[k]? = some obj → obj.isRingHolder → st'.objects[k]? = some obj)
    (hFwd : ∀ (k : SeLe4n.ObjId) (ty : TCB), st.objects[k]? = some (.tcb ty) →
      ∃ tx, st'.objects[k]? = some (.tcb tx) ∧ ringStateAgree tx.ipcState ty.ipcState ∧
        tx.RingLinksStep ty ∧ tx.priority = ty.priority)
    (hBwd : ∀ (k : SeLe4n.ObjId) (tx : TCB), st'.objects[k]? = some (.tcb tx) →
      ∃ ty, st.objects[k]? = some (.tcb ty) ∧ ringStateAgree tx.ipcState ty.ipcState ∧
        tx.RingLinksStep ty) :
    waitRingsConsistent st' :=
  waitRingsConsistent_of_ringFrame hInv
    (fun k obj hO hH => ⟨obj, hHolderBack k obj hO hH, hH, rfl⟩)
    (fun k obj _ _ hO _ _ hF => ⟨obj, hHolderFwd k obj hO (ThreadIpcState.isRingHolder_of_fits hF), hF⟩)
    (fun _ ty _ hT hB =>
      let ⟨tx, hTx, hI, hS, hPr⟩ := hFwd _ ty hT
      ⟨tx, hTx, hI.symm.eq_of_waits hB |>.symm, hS.sameRingFields hB (hInv.unqueued hT hB) hPr⟩)
    (fun _ tx _ hT hB =>
      let ⟨ty, hTy, hI, _⟩ := hBwd _ tx hT
      ⟨ty, hTy, (hI.eq_of_waits hB).symm⟩)
    (fun _ tx hT hNB hNQ => by
      obtain ⟨ty, hTy, hI, hS⟩ := hBwd _ tx hT
      rcases hS.1.2 hNQ with ⟨hP, hN⟩ | ⟨hqy, hP, hN⟩
      · exact .inl ⟨by simp only [TCB.waitPrevCode, hP]; rfl,
          by simp only [TCB.waitNextCode, hN]; rfl⟩
      · exact .inr ⟨ty, hTy, by rw [← hI.ringWait?]; exact hNB, hqy,
          by simp only [TCB.waitPrevCode, hP], by simp only [TCB.waitNextCode, hN]⟩)
    (fun _ tx _ hT hB => by
      obtain ⟨ty, hTy, hI, hS⟩ := hBwd _ tx hT
      have hBy := hI.ringWait? ▸ hB
      have hq := hInv.unqueued hTy hBy
      exact (hS.1.1 _ hBy hq).2.2 ▸ hq)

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
        tx.waitPrevCode = ty.waitPrevCode ∧ tx.waitNextCode = ty.waitNextCode ∧
        tx.runCoreCode = ty.runCoreCode) :
    waitRingsConsistent st' :=
  waitRingsConsistent_of_ringStateFrame hInv hHolderBack hHolderFwd
    (fun k ty hy => let ⟨tx, hx, hI, hS⟩ := hFwd k ty hy
      ⟨tx, hx, .of_eq hI, hS⟩)
    (fun k tx hx => let ⟨ty, hy, hI, hP, hN, hC⟩ := hBwd k tx hx
      ⟨ty, hy, .of_eq hI, hP, hN, hC⟩)

/-- A thread rewritten keeping its IPC state and its notification links keeps the
notification queues. -/
theorem waitRingsConsistent_updateTcb_keeping {st : SystemState} {t : SeLe4n.ThreadId}
    {f : TCB → TCB} (hInv : st.objects.invExt) (hC : waitRingsConsistent st)
    (hf : ∀ x, (f x).ipcState = x.ipcState ∧ WaitRing.SameRingFields (f x) x ∧
      (f x).runCoreCode = x.runCoreCode) :
    waitRingsConsistent (st.updateTcb t f) := by
  cases hG : st.getTcb? t with
  | none => rw [SystemState.updateTcb_eq_self_of_none hG]; exact hC
  | some x =>
    have hT := (SystemState.getTcb?_eq_some_iff st t x).mp hG
    have hS := updateTcb_objects_self_of_tcb f hInv hT
    have hO : ∀ k, t.toObjId ≠ k → (st.updateTcb t f).objects[k]? = st.objects[k]? :=
      fun k hk => SystemState.updateTcb_objects_ne _ _ _ k hk hInv
    refine waitRingsConsistent_of_tcbLinkFrame hC ?_ ?_ ?_ ?_
    · intro k obj hk hH
      by_cases e : t.toObjId = k
      · subst e; rw [hS] at hk; cases hk; exact absurd hH id
      · rwa [hO k e] at hk
    · intro k obj hk hH
      by_cases e : t.toObjId = k
      · subst e; rw [hT] at hk; cases hk; exact absurd hH id
      · rwa [hO k e]
    · intro k ty hk
      by_cases e : t.toObjId = k
      · subst e; rw [hT] at hk; cases hk
        exact ⟨f x, hS, (hf x).1, (hf x).2.1⟩
      · exact ⟨ty, by rw [hO k e]; exact hk, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro k tx hk
      by_cases e : t.toObjId = k
      · subst e; rw [hS] at hk; cases hk
        exact ⟨x, hT, (hf x).1, (hf x).2.1.2.1, (hf x).2.1.1, (hf x).2.2⟩
      · exact ⟨tx, by rw [← hO k e]; exact hk, rfl, rfl, rfl, rfl⟩

/-- The rings read the object store and nothing else. -/
theorem waitRingsConsistent_of_objects_eq {st st' : SystemState}
    (h : st'.objects = st.objects) (hInv : waitRingsConsistent st) :
    waitRingsConsistent st' :=
  waitRingsConsistent_frame hInv (fun _ _ hO _ => by rwa [h] at hO)
    (fun _ _ _ _ hO _ _ => by rwa [h]) (fun _ _ _ _ _ => by rw [h]) (fun _ _ _ _ _ => by rw [h])
    (fun _ _ _ _ _ => .inl (by rw [h]))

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
          KernelObject.withoutRunLinks)
    (hPostS : ∀ x, x ≠ nid → x ≠ t.toObjId → ∀ tx ty, st'.objects[x]? = some (.tcb tx) →
      (WaitRing.removeLinks st.objects obj.ringHeadCode t.word)[x]? = some (.tcb ty) →
      tx.RunPairStep ty) :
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
    at hL hI1 hfoot hPostO hPostS hlive1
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
    obtain ⟨t1, h1, hI1', _⟩ := tcb_ipc_of_map_withoutRunLinks (hPostO _ (hNid' hx) hxt).symm hx
    obtain ⟨t0, h0, r⟩ := hL.tcb_bwd h1
    exact ⟨fun e => hxt (by rw [e]; rfl), t0, h0,
      ((tcbNtfnLinkRewrite.ipcState r).symm.trans hI1')⟩
  -- a thread other than `t` keeps its state and ring fields wherever the
  -- unlinking kept its object
  have fwd : ∀ (x : WaitRing.Word) (ty t1 : TCB), x ≠ t.word →
      st.objects[WaitRing.keyOf x]? = some (.tcb ty) → o₁[WaitRing.keyOf x]? = some (.tcb t1) →
      ∀ oid', ty.ipcState.ringWait? = some oid' →
      ∃ tx, st'.objects[WaitRing.keyOf x]? = some (.tcb tx) ∧ tx.ipcState = t1.ipcState ∧
        WaitRing.SameRingFields tx t1 := by
    intro x ty t1 hxt hy h1 oid' hb
    have hk1 := hPostO _ (hNid hy) fun e => hxt (WaitRing.keyOf_eq_toObjId e)
    obtain ⟨t1', h1', r⟩ := hL.tcb_fwd hy
    rw [h1] at h1'; cases h1'
    refine tcb_ring_of_map_withoutRunLinks hk1 h1 fun tx hx _ => ?_
    have hS := hPostS _ (hNid hy) (fun e => hxt (WaitRing.keyOf_eq_toObjId e)) tx t1 hx h1
    obtain ⟨hP, hN, -⟩ := hS.kept_of_waiting
      (by rw [tcbNtfnLinkRewrite.runCoreCode r]; exact hInv.unqueued (tid := ⟨x⟩) hy hb)
      (by rw [tcbNtfnLinkRewrite.ipcState r]; exact hb)
    exact ⟨hP, hN⟩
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
    (fun tid tx hTx hNBx hNQx => ?_) (fun tid tx oid hTx hBx => ?_)
  · by_cases e : oid = nid
    · subst oid; rw [hPostN] at hO2; cases hO2
      refine ⟨l1 ++ l2, ?_, fun x => ⟨fun hx => ?_, fun ⟨tx, hTx, hBx⟩ => ?_⟩,
        fun x hx => hq.fits x (hsub x hx)⟩
      · rw [hH]
        refine hI1.view_ringFields (fun x hx => hlive1 x (hsub x hx)) (fun x hx t1 h1 => ?_)
        obtain ⟨ty, hy, hby⟩ := (hq.2 x).mp (hsub x hx)
        obtain ⟨tx, hTx, _, hS⟩ := fwd x ty t1 (fun e => htl (e ▸ hx)) hy h1 _ hby
        exact ⟨tx, hTx, hS⟩
      · obtain ⟨ty, hy, hby⟩ := (hq.2 x).mp (hsub x hx)
        obtain ⟨t1, h1, r⟩ := hL.tcb_fwd hy
        obtain ⟨tx, hTx, hI, _⟩ := fwd x ty t1 (fun e => htl (e ▸ hx)) hy h1 _ hby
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
        exact fwd x ty ty (fun h => hxq (h ▸ htq)) hy h1 _ hby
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
    · obtain ⟨t1, h1, hI1', -⟩ :=
        tcb_ipc_of_map_withoutRunLinks (hPostO _ (hNid' hTx) e).symm hTx
      rcases hPostS _ (hNid' hTx) e tx t1 hTx h1 with ⟨hP1, hN1, hC1⟩ | ⟨-, h0⟩
      · by_cases hm : tid.word ∈ q
        · obtain ⟨ty, hy, hby⟩ := (hq.2 _).mp hm
          obtain ⟨t1', h1', r⟩ := hL.tcb_fwd hy
          have h1k : o₁[WaitRing.keyOf tid.word]? = some (.tcb t1) := h1
          rw [h1k] at h1'; cases h1'
          rw [← hI1', tcbNtfnLinkRewrite.ipcState r, hby] at hNBx; cases hNBx
        · have h0 : st.objects[tid.toObjId]? = some (.tcb t1) := (hfoot _ hm).symm.trans h1
          obtain ⟨hP, hN⟩ := hInv.offRing h0 (by rw [hI1']; exact hNBx) (hC1 ▸ hNQx)
          exact ⟨by simp only [TCB.waitPrevCode, hP1] at hP ⊢; exact hP,
            by simp only [TCB.waitNextCode, hN1] at hN ⊢; exact hN⟩
      · obtain ⟨hP, hN⟩ := h0 hNQx
        exact ⟨by simp only [TCB.waitPrevCode, hP]; rfl, by simp only [TCB.waitNextCode, hN]; rfl⟩
  · -- a thread waiting after is on no run queue: it waited before, and the
    -- run step kept its core
    have hxt : tid.toObjId ≠ t.toObjId := by
      intro e; rw [e, hT'] at hTx; cases hTx; rw [hNB'] at hBx; cases hBx
    obtain ⟨t1, h1, hI1', -⟩ :=
      tcb_ipc_of_map_withoutRunLinks (hPostO _ (hNid' hTx) hxt).symm hTx
    obtain ⟨t0, h0, r⟩ := hL.tcb_bwd h1
    have hB0 : t0.ipcState.ringWait? = some oid := by
      rw [← tcbNtfnLinkRewrite.ipcState r, hI1']; exact hBx
    have hU1 : SeLe4n.Kernel.Concurrency.numCores ≤ t1.runCoreCode := by
      rw [tcbNtfnLinkRewrite.runCoreCode r]; exact hInv.unqueued h0 hB0
    obtain ⟨-, -, hC⟩ := (hPostS _ (hNid' hTx) hxt tx t1 hTx h1).kept_of_waiting hU1
      (by rw [hI1']; exact hBx)
    exact hC ▸ hU1

/-- **A waiter joins a ring in priority order** (a wait, send, call or receive
that blocks; seL4 MCS's `tcbEPAppend` of an ordered queue).  `w`, waiting on
nothing before, is parked: `stP` holds the ring holder with the ring's first
waiter once `w` has joined (`WaitRing.headAfterInsert`), fitting every waiter
on it, `w` waiting on it at its priority and off every run queue, and every
other object as before off its run-queue fields.  Then `w` is linked in behind every waiter of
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
      t'.priority = wt.priority ∧ SeLe4n.Kernel.Concurrency.numCores ≤ t'.runCoreCode)
    (hPO : ∀ x, x ≠ nid → x ≠ w.toObjId →
      (stP.objects[x]?).map KernelObject.withoutRunLinks =
        (st.objects[x]?).map KernelObject.withoutRunLinks)
    (hPS : ∀ x, x ≠ nid → x ≠ w.toObjId → ∀ tx ty, stP.objects[x]? = some (.tcb tx) →
      st.objects[x]? = some (.tcb ty) → tx.RunPairStep ty)
    (hO : st'.objects = WaitRing.insertLinks stP.objects obj.ringHeadCode w.word
      (WaitRing.insertPoint stP.objects obj.ringHeadCode w.word)) :
    waitRingsConsistent st' := by
  obtain ⟨tw, hTw, hBw, hFw, hSw, hUw⟩ := hPW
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
      st.objects[WaitRing.keyOf x]? = some (.tcb ty) → ∀ oid', ty.ipcState.ringWait? = some oid' →
      ∃ tx, stP.objects[WaitRing.keyOf x]? = some (.tcb tx) ∧ tx.ipcState = ty.ipcState ∧
        WaitRing.SameRingFields tx ty := fun x ty hxw hy oid' hb => by
    have hkw : WaitRing.keyOf x ≠ w.toObjId := fun e => hxw (WaitRing.keyOf_eq_toObjId e)
    refine tcb_ring_of_map_withoutRunLinks (hPO _ (hNid hy) hkw) hy fun tx hx _ => ?_
    obtain ⟨hP, hN, -⟩ := waiter_kept_of_runPairStep (k := ⟨x⟩) hInv hy hb
      (hPS _ (hNid hy) hkw tx ty hx hy)
    exact ⟨hP, hN⟩
  have hlive : ∀ x ∈ q, WaitRing.Live st.objects x := fun x hx => hq.live hx
  have hxw : ∀ x ∈ q, x ≠ w.word := fun x hx e => hwq (e ▸ hx)
  have memWait : ∀ x ∈ q, ∀ ty, st.objects[WaitRing.keyOf x]? = some (.tcb ty) →
      ty.ipcState.ringWait? = some nid := fun x hx ty hy => by
    obtain ⟨ty', hy', hby⟩ := (hq.2 x).mp hx
    rw [hy] at hy'; cases hy'; exact hby
  have hIP : WaitRing.Inv (WaitRing.view stP.objects obj.ringHeadCode) q :=
    hq.1.view_ringFields hlive fun x hx ty hy =>
      let ⟨tx, hTx, _, hS⟩ := park x ty (hxw x hx) hy _ (memWait x hx ty hy)
      ⟨tx, hTx, hS⟩
  have hliveP : ∀ x ∈ q, WaitRing.Live stP.objects x := fun x hx =>
    let ⟨ty, hy⟩ := (hlive x hx).2
    let ⟨tx, hTx, _⟩ := park x ty (hxw x hx) hy _ (memWait x hx ty hy)
    ⟨(hlive x hx).1, tx, hTx⟩
  have hTw' : stP.objects[WaitRing.keyOf w.word]? = some (.tcb tw) := hTw
  have hW' : st.objects[WaitRing.keyOf w.word]? = some (.tcb wt) := hW
  obtain ⟨l1, l2, hqe, _, _, hI1⟩ := WaitRing.insert_inv hIP hliveP hq.fits ⟨hw0, tw, hTw'⟩ hwF hwq
  -- the park read the new first waiter without the walk
  have hHead : WaitRing.insertHead obj.ringHeadCode w.word
      (WaitRing.insertPoint stP.objects obj.ringHeadCode w.word) = obj'.ringHeadCode := by
    rw [WaitRing.insertHead_insertPoint hIP, hH]
    have hpw : WaitRing.prioAt stP.objects w.word = WaitRing.prioAt st.objects w.word := by
      simp only [WaitRing.prioAt, hTw', hW', hSw]
    unfold WaitRing.headAfterInsert
    by_cases h0 : obj.ringHeadCode = 0
    · simp [h0]
    · have hhq : obj.ringHeadCode ∈ q := hq.word_mem h0
      obtain ⟨ty, hy⟩ := (hlive _ hhq).2
      obtain ⟨tx, hTx, _, hS⟩ := park _ ty (hxw _ hhq) hy _ (memWait _ hhq ty hy)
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
    · obtain ⟨ty, hy, hI, _⟩ := tcb_ipc_of_map_withoutRunLinks
        (hPO _ (hNidP h1) fun e' => e (WaitRing.keyOf_eq_toObjId e')).symm h1
      exact Or.inr ⟨e, ty, hy, hI.trans hI1.symm⟩
  have hsub : ∀ x ∈ q, x ∈ l1 ++ w.word :: l2 := by
    intro x hx; rw [hqe] at hx; simp only [List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  refine waitRingsConsistent.intro (fun oid o2 hO2 hH2 => ?_) (fun tid tcb oid hTt hBt => ?_)
    (fun tid tx hTx hNBx hNQx => ?_) (fun tid tx oid hTx hBx => ?_)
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
          obtain ⟨tx, hTx, hI, _⟩ := park x ty e hy _ hby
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
        obtain ⟨tx, hTx, hI, hS⟩ := park x ty hxw' hy _ hby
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
      obtain ⟨tx', hTx', hI, _⟩ := park _ ty hxw hy _ hby
      rw [h1] at hTx'; cases hTx'
      rw [hI1, hI, hby] at hNBx; cases hNBx
    have hEq : st'.objects[WaitRing.keyOf tid.word]? = stP.objects[WaitRing.keyOf tid.word]? := by
      exact hfoot _ hxq hxw
    rw [hEq, h1] at hTx'; cases hTx'
    have hkw : tid.toObjId ≠ w.toObjId := fun e' => hxw (WaitRing.keyOf_eq_toObjId e')
    obtain ⟨ty, hy, hI, -⟩ := tcb_ipc_of_map_withoutRunLinks (hPO _ (hNidP h1) hkw).symm h1
    rcases hPS _ (hNidP h1) hkw tx ty h1 hy with ⟨hP1, hN1, hC1⟩ | ⟨-, h0⟩
    · obtain ⟨hP, hN⟩ := hInv.offRing (tid := tid) hy (by rw [hI]; exact hNBx) (hC1 ▸ hNQx)
      exact ⟨by simp only [TCB.waitPrevCode, hP1] at hP ⊢; exact hP,
        by simp only [TCB.waitNextCode, hN1] at hN ⊢; exact hN⟩
    · obtain ⟨hP, hN⟩ := h0 hNQx
      exact ⟨by simp only [TCB.waitPrevCode, hP]; rfl, by simp only [TCB.waitNextCode, hN]; rfl⟩
  · -- a thread waiting after is `w`, taken off every run queue before it
    -- parked, or a waiter before, whose core the park kept
    have hTx' : st'.objects[WaitRing.keyOf tid.word]? = some (.tcb tx) := hTx
    obtain ⟨t1, h1, r⟩ := hL.tcb_bwd hTx'
    rw [tcbNtfnLinkRewrite.runCoreCode r]
    by_cases e : tid.word = w.word
    · rw [e, hTw'] at h1; cases h1; exact hUw
    · have hkw : tid.toObjId ≠ w.toObjId := fun e' => e (WaitRing.keyOf_eq_toObjId e')
      obtain ⟨ty, hy, hI, -⟩ := tcb_ipc_of_map_withoutRunLinks (hPO _ (hNidP h1) hkw).symm h1
      have hBy : ty.ipcState.ringWait? = some oid := by
        rw [hI, ← tcbNtfnLinkRewrite.ipcState r]; exact hBx
      obtain ⟨-, -, hC⟩ := waiter_kept_of_runPairStep hInv hy hBy (hPS _ (hNidP h1) hkw t1 ty h1 hy)
      exact hC ▸ hInv.unqueued hy hBy

/-- WS-WQ: a park that blocked keeps everything a ring reads: the notification
stays a notification, the waiter, on no ring before, keeps its run leaders and
priority, and every other slot keeps them too, and its wait pair while it waits
on a ring (the dequeue that ends the park writes only queued threads). -/
theorem notificationWaitPark_ringFieldsAgree {st stP : SystemState} {nid : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} (hObjInv : st.objects.invExt) (hInv : waitRingsConsistent st)
    (hRQ : st.runQueueRefinedOnCore SeLe4n.Kernel.Concurrency.bootCoreId)
    (hWNB : ∀ t, st.objects[waiter.toObjId]? = some (.tcb t) → t.ipcState.ringWait? = none)
    (hP : notificationWaitPark nid waiter st = .ok (none, stP)) :
    WaitRing.RingFieldsAgree st.objects stP.objects := by
  have hS := (notificationWaitPark_block_objectsRunStep hObjInv hRQ hP).1
  obtain ⟨ntfn, tcb, hN, _, hLk, _, hPN, ⟨tw, hTw, hTwE⟩, hPO⟩ :=
    notificationWaitPark_block_objects hObjInv hP
  have hW0 := lookupTcb_some_objects st waiter tcb hLk
  intro k
  by_cases hkn : k = nid
  · subst hkn
    exact Or.inl ⟨fun t e => (by rw [hN] at e; cases e), fun t e => (by rw [hPN] at e; cases e)⟩
  by_cases hkw : k = waiter.toObjId
  · subst hkw
    refine Or.inr ⟨tcb, tw, hW0, hTw, ?_, ?_, ?_, fun hr => ?_⟩
    · rw [TCB.proj_eq_of_withoutRunLinks_eq TCB.runLeadNextCode hTwE]; rfl
    · rw [TCB.proj_eq_of_withoutRunLinks_eq TCB.runLeadPrevCode hTwE]; rfl
    · rw [TCB.proj_eq_of_withoutRunLinks_eq TCB.priority hTwE]
    · obtain ⟨oid, hB⟩ := (ThreadIpcState.onRing_iff _).mp hr
      rw [hWNB tcb hW0] at hB; cases hB
  have hk := hPO k hkn hkw
  cases hT : st.objects[k]? with
  | some o =>
    cases o with
    | tcb t =>
      obtain ⟨t', h', hs⟩ := tcb_kept_of_map_withoutRunLinks hk hT
        fun t' ht' hr => pair_kept_of_runPairStep hInv hT hr (hS k t' t ht' hT)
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
    | tcb t => exact Or.inr ⟨t, t, rfl, rfl, WaitRing.RingFieldsKept.refl t⟩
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
    {f : TCB → TCB}
    (hf : ∀ t, st.objects[tid.toObjId]? = some (.tcb t) → WaitRing.RingFieldsKept (f t) t)
    (hObjInv : st.objects.invExt)
    (h : modifyTcb st tid f = .ok st') : WaitRing.RingFieldsAgree st.objects st'.objects := by
  obtain ⟨tcb, _, hPre, hAt, hFrame⟩ := modifyTcb_objects hObjInv h
  intro k
  by_cases hk : k = tid.toObjId
  · subst hk; exact Or.inr ⟨tcb, f tcb, hPre, hAt, hf tcb hPre⟩
  · rw [hFrame k hk]; exact WaitRing.RingFieldsAgree.refl _ k

/-- WS-WQ WQ3.3: a TCB rewrite that keeps a link field keeps every reading of
it. -/
theorem tcbWordAt_of_modifyTcb {st st' : SystemState} {tid : SeLe4n.ThreadId}
    {f : TCB → TCB} {fld : TCB → UInt64} (hf : ∀ t, fld (f t) = fld t)
    (hObjInv : st.objects.invExt) (h : modifyTcb st tid f = .ok st') (x : WaitRing.Word) :
    WaitRing.tcbWordAt st'.objects fld x = WaitRing.tcbWordAt st.objects fld x := by
  obtain ⟨tcb, _, hPre, hAt, hFrame⟩ := modifyTcb_objects hObjInv h
  unfold WaitRing.tcbWordAt
  by_cases hk : WaitRing.keyOf x = tid.toObjId
  · rw [hk, hPre, hAt]; exact hf tcb
  · rw [hFrame _ hk]

/-- WS-WQ WQ3.3: a TCB rewrite that keeps the run-leader links and the priority
keeps every read an insertion's walk makes. -/
theorem leadsAgree_of_modifyTcb {st st' : SystemState} {tid : SeLe4n.ThreadId}
    {f : TCB → TCB}
    (hf : ∀ t, (f t).runLeadNextCode = t.runLeadNextCode ∧
      (f t).runLeadPrevCode = t.runLeadPrevCode ∧ (f t).priority = t.priority)
    (hObjInv : st.objects.invExt)
    (h : modifyTcb st tid f = .ok st') : WaitRing.LeadsAgree st.objects st'.objects := by
  obtain ⟨tcb, _, hPre, hAt, hFrame⟩ := modifyTcb_objects hObjInv h
  intro k
  by_cases hk : k = tid.toObjId
  · subst hk; exact Or.inr ⟨tcb, f tcb, hPre, hAt, hf tcb⟩
  · rw [hFrame k hk]; exact WaitRing.LeadsAgree.refl _ k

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

/-- WS-WQ WQ3.3: …and every link word. -/
theorem tcbWordAt_of_storeObject_nonTcb {st st' : SystemState} {id : SeLe4n.ObjId}
    {obj : KernelObject} (hOld : ∀ t, st.objects[id]? ≠ some (.tcb t))
    (hNew : ∀ t, obj ≠ .tcb t) (hObjInv : st.objects.invExt)
    (h : storeObject id obj st = .ok ((), st')) (f : TCB → UInt64) (x : WaitRing.Word) :
    WaitRing.tcbWordAt st'.objects f x = WaitRing.tcbWordAt st.objects f x := by
  unfold WaitRing.tcbWordAt
  by_cases hk : WaitRing.keyOf x = id
  · rw [hk, storeObject_objects_eq st st' id obj hObjInv h]
    cases hO : st.objects[id]? with
    | none => cases obj <;> first | rfl | exact absurd rfl (hNew _)
    | some o =>
      cases o <;> cases obj <;> first | rfl | exact absurd rfl (hNew _) | exact absurd hO (hOld _)
  · rw [storeObject_objects_ne st st' id _ obj hk hObjInv h]

/-- WS-WQ WQ3.3: the thread a wait's join reads its neighbours off waits on
the notification. -/
theorem notificationWait_joinOnRing {st : SystemState} (hInv : waitRingsConsistent st)
    (nid : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId) :
    WaitRing.JoinOnRing st.objects (notificationWaitHeadCode st nid) waiter.word := by
  unfold notificationWaitHeadCode SystemState.getNotification?
  split
  · next ntfn hG =>
    split at hG
    · next n hN =>
      cases hG
      split
      · intro h0; exact absurd rfl h0
      · obtain ⟨q, hq⟩ := hInv.holderRing hN trivial
        exact hq.joinOnRing _
    · cases hG
  · intro h0; exact absurd rfl h0

/-- WS-WQ: **the write set of a ring insertion**, over any table that agrees
with the one the neighbours are read from on ring reads: the link-in writes the
waiter and the ring neighbours `ringJoinNeighbours` names for the ring's first
waiter `h`; every other key holds what it held.  A notification wait and an
endpoint block are both this insertion. -/
theorem linkNtfnWaiter_objects_off_ring {o : ObjectStore} {stP : SystemState} {h : UInt64}
    {waiter : SeLe4n.ThreadId} (hA : WaitRing.LeadsAgree o stP.objects)
    (hJ : WaitRing.JoinPrevAgrees o stP.objects h waiter.word)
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
    rw [hJ h0]
    refine hNe _ fun t ht => ?_
    rw [hRing _ rfl h0]; exact Or.inl ht
  · intro h0 hS
    rw [hA.tcbWordAt (fun _ _ _ e => e)]
    rw [hJ h0, hA.prioAt, hA.prioAt] at hS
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
    (hInv : waitRingsConsistent st)
    (k : SeLe4n.ObjId) (hkW : waiter.toObjId ≠ k)
    (hR : ∀ t, (notificationWaitRing st nid waiter).Names t → t.toObjId ≠ k) :
    (linkNtfnWaiter stP waiter (notificationWaitHeadCode st nid)).objects[k]? =
      stP.objects[k]? :=
  linkNtfnWaiter_objects_off_ring hA.leads (hA.joinPrevAgrees (notificationWait_joinOnRing hInv nid waiter))
    k hkW hR

/-- WS-WQ: …in particular after a park that blocked. -/
theorem linkNtfnWaiter_objects_off {st stP : SystemState} {nid : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} (hObjInv : st.objects.invExt) (hInv : waitRingsConsistent st)
    (hRQ : st.runQueueRefinedOnCore SeLe4n.Kernel.Concurrency.bootCoreId)
    (hWNB : ∀ t, st.objects[waiter.toObjId]? = some (.tcb t) → t.ipcState.ringWait? = none)
    (hP : notificationWaitPark nid waiter st = .ok (none, stP)) (k : SeLe4n.ObjId)
    (hkW : waiter.toObjId ≠ k)
    (hR : ∀ t, (notificationWaitRing st nid waiter).Names t → t.toObjId ≠ k) :
    (linkNtfnWaiter stP waiter (notificationWaitHeadCode st nid)).objects[k]? =
      stP.objects[k]? :=
  linkNtfnWaiter_objects_off_of_agree
    (notificationWaitPark_ringFieldsAgree hObjInv hInv hRQ hWNB hP) hInv k hkW hR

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
      exact Or.inr ⟨t, _, rfl, h', rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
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

/-- WS-WQ: the neighbours a join reads are the walk's reads and the join
point's predecessor. -/
theorem ringJoinNeighbours_of_agree {o o' : ObjectStore} (hA : WaitRing.LeadsAgree o o')
    (h : UInt64) (waiter : SeLe4n.ThreadId) (hJ : WaitRing.JoinPrevAgrees o o' h waiter.word) :
    ringJoinNeighbours o' h waiter = ringJoinNeighbours o h waiter := by
  unfold ringJoinNeighbours
  by_cases h0 : h = 0
  · simp only [h0, ite_true]
  · simp only [h0, ite_false, hA.insertPoint, hA.prioAt, hJ h0,
      hA.tcbWordAt (f := TCB.runLeadPrevCode) (fun _ _ _ e => e)]

/-- WS-WQ: a write that changes only run-queue links keeps every ring read. -/
theorem ringFieldsAgree_of_objectsAgreeOffRunLinks {st st' : SystemState}
    (h : SystemState.objectsAgreeOffRunLinks st' st) (hS : st'.objectsRunStep st)
    (hInv : waitRingsConsistent st) :
    WaitRing.RingFieldsAgree st.objects st'.objects := by
  intro k
  have hk := h k
  cases hT : st.objects[k]? with
  | some o =>
    cases o with
    | tcb t =>
      obtain ⟨t', h', hs⟩ := tcb_kept_of_map_withoutRunLinks hk hT
        fun t' ht' hr => pair_kept_of_runPairStep hInv hT hr (hS k t' t ht' hT)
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
    (hObjInv : st.objects.invExt)
    (hS : ∀ t, st.objects[tid.toObjId]? = some (.tcb t) → WaitRing.OnRing t.ipcState →
      s = t.ipcState)
    (h : storeTcbIpcStateAndMessage st tid s msg = .ok st') :
    WaitRing.RingFieldsAgree st.objects st'.objects :=
  ringFieldsAgree_of_modifyTcb
    (f := fun tcb => TCB.setIpcState { tcb with pendingMessage := msg } s)
    (fun t ht => ⟨rfl, rfl, rfl, fun hr => ⟨by rw [TCB.ipcState_setIpcState]; exact hS t ht hr,
      rfl, rfl⟩⟩) hObjInv h

/-- WS-WQ: two states that agree on ring reads and hold the same endpoint join
the same neighbours. -/
theorem endpointJoinNeighbours_of_agree {st st' : SystemState} {eid : SeLe4n.ObjId}
    (hA : WaitRing.LeadsAgree st.objects st'.objects)
    (hE : ∀ ep, st'.objects[eid]? = some (.endpoint ep) ↔ st.objects[eid]? = some (.endpoint ep))
    (waiter : SeLe4n.ThreadId)
    (hJ : ∀ h, WaitRing.JoinPrevAgrees st.objects st'.objects h waiter.word) :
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
  · next ep hEp =>
    unfold SystemState.getEndpoint? at hEp
    split at hEp
    · next e hO =>
      cases hEp
      exact ringJoinNeighbours_of_agree hA _ _ (hJ _)
    · cases hEp
  · rfl

/-- WS-WQ: a TCB that keeps the ring fields of a thread on a ring names the same
ring neighbours. -/
theorem WaitRing.RingFieldsKept.ringNeighbours {t' t : TCB} (h : WaitRing.RingFieldsKept t' t)
    (hr : WaitRing.OnRing t.ipcState) : t'.ringNeighbours = t.ringNeighbours := by
  obtain ⟨h1, h2, _, h4⟩ := h
  obtain ⟨_, h5, h6⟩ := h4 hr
  unfold TCB.ringNeighbours; rw [h1, h2, h5, h6]

/-- WS-WQ: an endpoint's first sender waits on its ring. -/
theorem waitRingsConsistent.sendHead_onRing {st : SystemState} (hR : waitRingsConsistent st)
    {k : SeLe4n.ObjId} {ep : Endpoint} (hE : st.objects[k]? = some (.endpoint ep))
    {s : SeLe4n.ThreadId} (hH : ep.sendHead = some s) {t : TCB}
    (hT : st.objects[s.toObjId]? = some (.tcb t)) : WaitRing.OnRing t.ipcState := by
  obtain ⟨tcb, hT', -, h2⟩ := hR.epHead_waits hE (isReceiveQ := false) (by simpa [Endpoint.headOf] using hH)
  rw [hT] at hT'; cases hT'
  rcases h2 rfl with h | h <;> rw [h] <;> trivial

/-- WS-WQ: two TCBs with the same ring fields name the same ring neighbours. -/
theorem WaitRing.SameRingFields.ringNeighbours {t' t : TCB} (h : WaitRing.SameRingFields t' t) :
    t'.ringNeighbours = t.ringNeighbours := by
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  unfold TCB.ringNeighbours; rw [h1, h2, h3, h4]

/-- WS-WQ: a TCB of the later table is a TCB of the earlier with the same ring
fields. -/
theorem WaitRing.RingFieldsAgree.tcb_back {o o' : ObjectStore} (hA : WaitRing.RingFieldsAgree o o')
    {k : SeLe4n.ObjId} {t' : TCB} (h : o'[k]? = some (.tcb t')) :
    ∃ t, o[k]? = some (.tcb t) ∧ WaitRing.RingFieldsKept t' t := by
  rcases hA k with ⟨_, h2⟩ | ⟨t, u, e1, e2, hs⟩
  · exact absurd h (h2 t')
  · rw [h] at e2; cases e2; exact ⟨t, e1, hs⟩

/-- WS-WQ: a write that carries every TCB forward with its ring fields and
creates none keeps every ring read. -/
theorem ringFieldsAgree_of_tcbFwdBack {o o' : ObjectStore}
    (hF : ∀ (k : SeLe4n.ObjId) (t : TCB), o[k]? = some (.tcb t) →
      ∃ t', o'[k]? = some (.tcb t') ∧ WaitRing.RingFieldsKept t' t)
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
    (hInv : waitRingsConsistent st)
    {waiter t : SeLe4n.ThreadId} (h : (endpointJoinNeighbours st' eid waiter).Names t) :
    (endpointJoinNeighbours st eid waiter).Names t := by
  unfold endpointJoinNeighbours SystemState.getEndpoint? at h ⊢
  cases hE : st'.objects[eid]? with
  | some o =>
    cases o with
    | endpoint ep =>
      simp only [hE] at h
      simp only [hB ep hE]
      obtain ⟨q, hq⟩ := hInv.holderRing (hB ep hE) trivial
      rw [← ringJoinNeighbours_of_agree hA.leads ep.waitHeadCode waiter
        (hA.joinPrevAgrees (hq.joinOnRing _))]; exact h
    | _ => simp [hE, RingNeighbours.Names] at h
  | none => simp [hE, RingNeighbours.Names] at h

/-- WS-WQ: the donation return rewrites binding words alone, so every thread's
wait pair reads as it did. -/
theorem tcbWordAt_cleanupPreReceiveDonation {st : SystemState} (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt) (x : WaitRing.Word) :
    WaitRing.tcbWordAt (cleanupPreReceiveDonation st receiver).objects TCB.waitPrevCode x =
      WaitRing.tcbWordAt st.objects TCB.waitPrevCode x :=
  cleanupPreReceiveDonation_elimFrame
    (P := fun s => ∀ x, WaitRing.tcbWordAt s.objects TCB.waitPrevCode x =
      WaitRing.tcbWordAt st.objects TCB.waitPrevCode x)
    hObjInv (fun _ => rfl)
    (fun _ hD y => WaitRing.tcbWordAt_congr y
      (fun t h1 => by
        obtain ⟨t', h', c, o, rfl⟩ := hD.tcbFwd _ t h1
        exact ⟨_, h', rfl⟩)
      (fun t' h2 => by
        obtain ⟨t, e', _⟩ := hD.tcbBack _ t' h2
        exact ⟨t, e'⟩)) x

/-- WS-WQ: a donation pop keeps the wait rings: it writes contexts, replies and
the binding words of threads, none of which a ring reads. -/
theorem waitRingsConsistent_of_donationPopFrame {st st' : SystemState}
    (hD : donationPopFrame st st') (hR : waitRingsConsistent st) : waitRingsConsistent st' := by
  have hNot : ∀ o : KernelObject, o.isRingHolder → ¬ donationReturnWritesKind o := by
    intro o hH; cases o <;> simp_all [KernelObject.isRingHolder, donationReturnWritesKind]
  refine waitRingsConsistent_of_tcbLinkFrame hR
    (fun k o hk hH => (hD.kind k o (hNot o hH)).mp hk)
    (fun k o hk hH => (hD.kind k o (hNot o hH)).mpr hk)
    (fun k ty hy => ?_) (fun k tx hx => ?_)
  · obtain ⟨tx, hx, c, o, rfl⟩ := hD.tcbFwd k ty hy
    exact ⟨_, hx, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨ty, hy, c, o, rfl⟩ := hD.tcbBack k tx hx
    exact ⟨ty, hy, rfl, rfl, rfl, rfl⟩

/-- WS-WQ: the pre-receive cleanup keeps the wait rings. -/
theorem waitRingsConsistent_cleanupPreReceiveDonation {st : SystemState}
    (receiver : SeLe4n.ThreadId) (hObjInv : st.objects.invExt) (hR : waitRingsConsistent st) :
    waitRingsConsistent (cleanupPreReceiveDonation st receiver) :=
  cleanupPreReceiveDonation_elimFrame (P := waitRingsConsistent) hObjInv hR
    fun _ hD => waitRingsConsistent_of_donationPopFrame hD hR

/-- WS-WQ: the pre-receive cleanup leaves the neighbours an endpoint join reads. -/
theorem endpointJoinNeighbours_cleanupPreReceiveDonation {st : SystemState}
    (receiver : SeLe4n.ThreadId) (hObjInv : st.objects.invExt)
    (eid : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId) :
    endpointJoinNeighbours (cleanupPreReceiveDonation st receiver) eid waiter =
      endpointJoinNeighbours st eid waiter :=
  endpointJoinNeighbours_of_agree (ringFieldsAgree_cleanupPreReceiveDonation receiver hObjInv).leads
    (fun ep => ⟨cleanupPreReceiveDonation_endpoint_backward st receiver hObjInv eid ep,
      cleanupPreReceiveDonation_endpoint_forward st receiver hObjInv eid ep⟩) waiter
    (fun _ _ => tcbWordAt_cleanupPreReceiveDonation receiver hObjInv _)

end SeLe4n.Kernel
